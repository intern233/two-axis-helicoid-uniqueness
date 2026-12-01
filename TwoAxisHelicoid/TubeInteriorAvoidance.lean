import TwoAxisHelicoid.TubeInteriorAvoidanceContact
import TwoAxisHelicoid.TubePushOffStableDisk
import TwoAxisHelicoid.TubeDistanceRegular
import TwoAxisHelicoid.ConformalDomainMorrey
import TwoAxisHelicoid.HarmonicStrictDiskHull

/-!
Interior avoidance (IA) for the F6 push-off disk whose loop lies on the
boundary of the flat core (branch-point study §4.1 and §6 item C1).

`tube_pushoff_stable_disk` uses the barrier `tubeBarrier Ω Σ x₀ R ℓ` (core
`{d ≥ ℓ}`) and the loop `φ + 3ℓ n` at distance `3ℓ` from `Σ`, inside the
core. Here the barrier parameter equals the push-off distance: the barrier
is `tubeBarrier Ω Σ x₀ R (3ℓ)`, an `IsTubeRegionBarrier … (6ℓ) …`
(`tube_transverse_region_barrier` at `3ℓ`), and the loop `φ + 3ℓ n` lies on
the boundary `{d = 3ℓ}` of its core `{d ≥ 3ℓ}`. The ball factor of the
barrier needs the margin `R - ‖φ + 3ℓ n - x₀‖ > 6ℓ`
(`tube_interior_avoid_pushoff_margin`, new: `tube_pushoff_disk` only gives
`2ℓ`).

Main theorem `tube_interior_avoid_pushoff_stable_disk`: for small `ℓ` the
Morrey disk of the conformal domain metric spanning this loop lies in the
core, is harmonic, never meets the ball part of the core boundary at an
interior point, and either
* maps the open disk into the open core
  `{y ∈ Ω | 3ℓ < d y ∧ 3ℓ < f y}` (`f` the ball function) and misses the
  loop — this is (IA); or
* maps the closed disk into the parallel surface `{d = 3ℓ}`.

The dichotomy is the strong maximum principle against the mean-convex
parallel surfaces (`tube_interior_avoid_dichotomy`, from
`tube_shape_trace_nonpos` through `tube_distance_regular_compact`). The ball
part uses `harmonic_closed_disk_constant_of_sphere_contact` and the strict
margin of the loop.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Function Manifold Bundle MeasureTheory Topology InnerProductSpace Metric
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Topology
open scoped Topology ContDiff Manifold TwoAxisHelicoid.PlateauOperators RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-- The open core of the region barrier with parameter `L`: the points of `Ω`
farther than `L` from `S` whose ball function exceeds `L`. -/
def tube_interior_avoid_open_core (Ω S : Set 𝔼) (x₀ : 𝔼) (R L : ℝ) : Set 𝔼 :=
  {y | y∈Ω ∧ L < infDist y S ∧ L< tubeBallFunction x₀ R y}

theorem tube_interior_avoid_mem_open_core {Ω S : Set 𝔼} {x₀ : 𝔼} {R L : ℝ} {y : 𝔼} :
    y∈tube_interior_avoid_open_core Ω S x₀ R L ↔
      y∈Ω ∧ L < infDist y S ∧ L< tubeBallFunction x₀ R y :=
  Iff.rfl

theorem tube_interior_avoid_open_core_isOpen {Ω : Set 𝔼} (hΩ : IsOpen Ω) (S : Set 𝔼) (x₀ : 𝔼)
    (R L : ℝ) : IsOpen (tube_interior_avoid_open_core Ω S x₀ R L) :=
  hΩ.inter ((isOpen_lt continuous_const (continuous_infDist_pt S)).inter
    (isOpen_lt continuous_const (tubeBallFunction_contDiff x₀ R).continuous))

/-- The flat core of the barrier with parameter `L`. -/
theorem tube_interior_avoid_barrier_eq_one {Ω S : Set 𝔼} {x₀ : 𝔼} {R L : ℝ} (hL : 0< L)
    {y : 𝔼} :
    tubeBarrier Ω S x₀ R L y=1 ↔ y∈Ω ∧ L ≤ infDist y S ∧ L≤ tubeBallFunction x₀ R y := by
  constructor
  · intro hy
    have a1 := tubeInnerFactor_le_one Ω S L y
    have a0 := tubeInnerFactor_nonneg Ω S L y
    have b1 := tubeProfile_le_one L (tubeBallFunction x₀ R y)
    have b0 := tubeProfile_nonneg L (tubeBallFunction x₀ R y)
    unfold tubeBarrier tubeBallFactor at hy
    have inner1 : tubeInnerFactor Ω S L y=1 := by nlinarith
    have ball1 : tubeProfile L (tubeBallFunction x₀ R y)=1 := by nlinarith
    have yΩ : y∈Ω := by
      by_contra hyΩ
      rw [tubeInnerFactor_of_not_mem hyΩ] at inner1
      exact zero_ne_one inner1
    rw [tubeInnerFactor_of_mem yΩ] at inner1
    refine ⟨yΩ,?_,?_⟩
    · by_contra hd
      push Not at hd
      have := tubeProfile_lt_one_of_lt hL hd
      linarith
    · by_contra hf
      push Not at hf
      have := tubeProfile_lt_one_of_lt hL hf
      linarith
  · rintro ⟨yΩ,hd,hf⟩
    unfold tubeBarrier tubeBallFactor
    rw [tubeInnerFactor_of_mem yΩ,tubeProfile_of_ge hL hd,tubeProfile_of_ge hL hf,one_mul]

theorem tube_interior_avoid_open_core_subset {Ω S : Set 𝔼} {x₀ : 𝔼} {R L : ℝ} (hL : 0< L) :
    tube_interior_avoid_open_core Ω S x₀ R L⊆{y | tubeBarrier Ω S x₀ R L y=1} :=
  fun _ hy => (tube_interior_avoid_barrier_eq_one hL).mpr ⟨hy.1,hy.2.1.le,hy.2.2.le⟩

/-- A point of `Ω` at distance exactly `L` from `S`, more than `2L` inside the
sphere, lies in the flat core of the barrier with parameter `L`, strictly
inside its ball part. -/
theorem tube_interior_avoid_pushoff_core {Ω S : Set 𝔼} {x₀ : 𝔼} {R L : ℝ} (hR : 0< R)
    (hL : 0< L) {y : 𝔼} (hy : y∈Ω) (hd : infDist y S=L) (margin : 2*L< R-‖y-x₀‖) :
    tubeBarrier Ω S x₀ R L y=1 ∧ L< tubeBallFunction x₀ R y := by
  have hb : ‖y-x₀‖≤ R := by linarith
  have := tubeBallFunction_ge_half hR hb
  have hf : L< tubeBallFunction x₀ R y := by linarith
  exact ⟨(tube_interior_avoid_barrier_eq_one hL).mpr ⟨hy,hd.ge,hf.le⟩,hf⟩

/-- The push-off margin: a disk in the open ball, pushed off by `3ℓ` along unit
normals, stays `6ℓ` inside the sphere for small `ℓ`. -/
theorem tube_interior_avoid_pushoff_margin {φ n : ℂ → 𝔼} (continuousφ : Continuous φ)
    (unit : ∀ z∈closedBall (0:ℂ) 1,‖n z‖=1) {x₀ : 𝔼} {R : ℝ}
    (inside : ∀ z∈closedBall (0:ℂ) 1,φ z∈ball x₀ R) :
    ∃ μ>0,∀ ℓ,0< ℓ → ℓ< μ → ∀ z∈closedBall (0:ℂ) 1,6*ℓ< R-‖φ z+(3*ℓ)•n z-x₀‖ := by
  have Ccompact : IsCompact (φ '' closedBall (0:ℂ) 1) :=
    (isCompact_closedBall (0:ℂ) 1).image continuousφ
  obtain ⟨R',hR'R,hR'⟩ := exists_lt_subset_ball Ccompact.isClosed
    (by rintro _ ⟨z,hz,rfl⟩; exact inside z hz)
  refine ⟨(R-R')/9,by linarith,fun ℓ hℓ hℓμ z hz => ?_⟩
  have hzR' : ‖φ z-x₀‖< R' := by rw [← dist_eq_norm]; exact hR' ⟨z,hz,rfl⟩
  have e : ‖(3*ℓ)•n z‖=3*ℓ := by
    rw [norm_smul,unit z hz,mul_one,Real.norm_eq_abs,abs_of_pos (by linarith)]
  have tri := norm_add_le (φ z-x₀) ((3*ℓ)•n z)
  rw [← add_sub_right_comm,e] at tri
  linarith

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ}

/-- **Interior avoidance for the core-boundary push-off disk.** For small `ℓ`,
with the barrier parameter `3ℓ` equal to the push-off distance, the loop
`φ + 3ℓ n` lies on the core boundary `{d = 3ℓ}`, the Morrey disk spanning it
lies in the core, never touches the ball part of the core boundary at an
interior point, and either maps the open disk into the open core (missing the
loop) or maps the closed disk into the parallel surface `{d = 3ℓ}`. -/
theorem tube_interior_avoid_pushoff_stable_disk (embedded : IsClosedEmbedding Y)
    (regular : ∀ q,RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    {x₀ : 𝔼} {R : ℝ} (hR : 0< R)
    (transverse : ∀ q : M,dist (coordinateToEuclidean (Y q)) x₀=R → ∃ p : M,
      q∈(chartAt ℂ p).source ∧ ∃ v : ℂ,
        ⟪coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ p).symm) (chartAt ℂ p q) v),
          x₀-coordinateToEuclidean (Y q)⟫≠0)
    {Ω : Set 𝔼} (hΩ : IsOpen Ω) (hsub : Ω⊆ball x₀ R \ range (coordinateToEuclidean ∘ Y))
    (clopen : IsOpen ((ball x₀ R \ range (coordinateToEuclidean ∘ Y)) \ Ω))
    {φ n : ℂ → 𝔼} (smoothφ : ContDiff ℝ ∞ φ) (smoothn : ContDiff ℝ ∞ n)
    (surface : ∀ z∈closedBall (0:ℂ) 1,∃ m : M,φ z=coordinateToEuclidean (Y m) ∧
      TubeUnitNormalAt Y m (n z))
    (inside : ∀ z∈closedBall (0:ℂ) 1,φ z∈ball x₀ R)
    (injective : InjOn φ (sphere (0:ℂ) 1))
    (immersed : ∀ w∈sphere (0:ℂ) 1,fderiv ℝ φ w (w*I)≠0)
    (side : ∀ᶠ s in 𝓝[>] (0:ℝ),φ 0+s•n 0∈Ω) :
    ∃ ℓ₀>0,∀ ℓ,0< ℓ → ℓ< ℓ₀ →
      ∃ h : IsTubeRegionBarrier (range (coordinateToEuclidean ∘ Y)) Ω x₀ R (6*ℓ)
          (tubeBarrier Ω (range (coordinateToEuclidean ∘ Y)) x₀ R (3*ℓ)),
        ∃ γU : freeLoop h.positive,IsSmoothEmbeddedLoop (E := 𝔼) γU ∧
          (∀ t : ℝ,(γU (t:loopCircle) : 𝔼)=φ (circleMap 0 1 (2*Real.pi*t))+
            (3*ℓ)•n (circleMap 0 1 (2*Real.pi*t))) ∧
          (∀ θ,infDist (γU θ : 𝔼) (range (coordinateToEuclidean ∘ Y))=3*ℓ) ∧
          (∀ θ,tubeBarrier Ω (range (coordinateToEuclidean ∘ Y)) x₀ R (3*ℓ) (γU θ)=1) ∧
          (∀ θ,(γU θ : 𝔼)∉tube_interior_avoid_open_core Ω (range (coordinateToEuclidean ∘ Y))
            x₀ R (3*ℓ)) ∧
          ∃ (q : C(closedDisk,h.positive)) (Q : ℂ → h.positive),
            IsMorreyDisk (canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼)) h.smooth
              h.positive h.mem_positive) γU q ∧
            ∃ _ : SmoothDiskExtension (E := 𝔼) q Q,
              (∀ z∈closedBall (0:ℂ) 1,
                tubeBarrier Ω (range (coordinateToEuclidean ∘ Y)) x₀ R (3*ℓ) (Q z)=1) ∧
              (∀ z∈ball (0:ℂ) 1,HarmonicAt (fun w => (Q w : 𝔼)) z) ∧
              (∀ z∈closedBall (0:ℂ) 1,(Q z : 𝔼)∈Ω∩ball x₀ R) ∧
              (∀ z∈ball (0:ℂ) 1,3*ℓ< tubeBallFunction x₀ R (Q z)) ∧
              ((∀ z∈ball (0:ℂ) 1,(Q z : 𝔼)∈tube_interior_avoid_open_core Ω
                  (range (coordinateToEuclidean ∘ Y)) x₀ R (3*ℓ) ∧ ∀ θ,(Q z : 𝔼)≠(γU θ : 𝔼)) ∨
                ∀ z∈closedBall (0:ℂ) 1,
                  infDist (Q z : 𝔼) (range (coordinateToEuclidean ∘ Y))=3*ℓ) := by
  obtain ⟨ℓ₁,ℓ₁pos,barrier⟩ :=
    tube_transverse_region_barrier embedded regular minimal x₀ hR transverse
  obtain ⟨ℓ₂,ℓ₂pos,push⟩ := tube_pushoff_disk embedded regular hΩ clopen smoothφ smoothn
    surface inside injective immersed side
  obtain ⟨μ,μpos,margin⟩ := tube_interior_avoid_pushoff_margin smoothφ.continuous
    (fun z hz => by obtain ⟨_,_,un,_⟩ := surface z hz; exact un) inside
  obtain ⟨r,rpos,distReg⟩ := tube_distance_regular_compact embedded regular minimal
    (isCompact_closedBall x₀ R)
  refine ⟨min (ℓ₁/3) (min ℓ₂ (min μ (r/3))),
    lt_min (by linarith) (lt_min ℓ₂pos (lt_min μpos (by linarith))),fun ℓ hℓ hℓ' => ?_⟩
  have b₁ : ℓ< ℓ₁/3 := hℓ'.trans_le (min_le_left _ _)
  have b₂ : ℓ< ℓ₂ := hℓ'.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have b₃ : ℓ< μ :=
    hℓ'.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have b₄ : ℓ< r/3 :=
    hℓ'.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have L3 : 0<3*ℓ := by linarith
  have h : IsTubeRegionBarrier (range (coordinateToEuclidean ∘ Y)) Ω x₀ R (6*ℓ)
      (tubeBarrier Ω (range (coordinateToEuclidean ∘ Y)) x₀ R (3*ℓ)) := by
    have h0 := barrier (3*ℓ) L3 (by linarith) Ω hΩ hsub clopen
    rwa [show (2:ℝ)*(3*ℓ)=6*ℓ by ring] at h0
  obtain ⟨disk,inj,imm⟩ := push ℓ hℓ b₂
  -- the push-off of the closed disk lies on the core boundary, strictly inside the ball part
  have core : ∀ z∈closedBall (0:ℂ) 1,
      tubeBarrier Ω (range (coordinateToEuclidean ∘ Y)) x₀ R (3*ℓ) (φ z+(3*ℓ)•n z)=1 ∧
        3*ℓ< tubeBallFunction x₀ R (φ z+(3*ℓ)•n z) := by
    intro z hz
    obtain ⟨inΩ,hd,_⟩ := disk z hz
    exact tube_interior_avoid_pushoff_core hR L3 inΩ hd
      (by have := margin ℓ hℓ b₃ z hz; linarith)
  have insideU : ∀ z∈closedBall (0:ℂ) 1,φ z+(3*ℓ)•n z∈h.positive := by
    intro z hz
    show 0< tubeBarrier Ω (range (coordinateToEuclidean ∘ Y)) x₀ R (3*ℓ) (φ z+(3*ℓ)•n z)
    rw [(core z hz).1]
    exact one_pos
  obtain ⟨v,V,ext,value,loop⟩ := tube_disk_trace_loop (U := h.positive)
    (Φ := fun z => φ z+(3*ℓ)•n z) (by fun_prop) insideU inj imm
  have onBoundary (θ : loopCircle) :
      (diskTrace v θ : 𝔼)=φ (diskBoundary θ)+(3*ℓ)•n (diskBoundary θ) :=
    value (diskBoundary θ)
  have onCore : ∀ θ,
      tubeBarrier Ω (range (coordinateToEuclidean ∘ Y)) x₀ R (3*ℓ) (diskTrace v θ)=1 := by
    intro θ
    rw [onBoundary]
    exact (core _ (diskBoundary θ).2).1
  have loopDist : ∀ θ,
      infDist (diskTrace v θ : 𝔼) (range (coordinateToEuclidean ∘ Y))=3*ℓ := by
    intro θ
    rw [onBoundary]
    exact (disk _ (diskBoundary θ).2).2.1
  have loopBall : ∀ θ,3*ℓ< tubeBallFunction x₀ R (diskTrace v θ : 𝔼) := by
    intro θ
    rw [onBoundary]
    exact (core _ (diskBoundary θ).2).2
  obtain ⟨q,Q,hq,hQ,coreQ,harmonicQ,inΩB⟩ := h.stable_disk (diskTrace v) loop onCore ext rfl
  -- the disk in Euclidean coordinates
  have hQ0 := hQ
  obtain ⟨_,N,_,inN,smoothQ⟩ := hQ0
  have smoothVal : ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,𝔼) ∞ (fun w => (Q w : 𝔼)) N :=
    contMDiff_subtype_val.comp_contMDiffOn smoothQ
  have continuousX : ContinuousOn (fun w => (Q w : 𝔼)) (closedBall (0:ℂ) 1) :=
    (contMDiffOn_iff_contDiffOn.mp smoothVal).continuousOn.mono inN
  have smoothX : ∀ z∈ball (0:ℂ) 1,ContDiffAt ℝ 2 (fun w => (Q w : 𝔼)) z :=
    fun z hz => (harmonicQ z hz).1
  have conformalX : ∀ z∈ball (0:ℂ) 1,
      ⟪fderiv ℝ (fun w => (Q w : 𝔼)) z 1,fderiv ℝ (fun w => (Q w : 𝔼)) z I⟫=0 ∧
        ‖fderiv ℝ (fun w => (Q w : 𝔼)) z 1‖=‖fderiv ℝ (fun w => (Q w : 𝔼)) z I‖ :=
    fun z hz => (canonical_domain_morrey_bridge h.smooth h.positive h.mem_positive hq hQ hz).2.1
  have harmonicX : ∀ z∈ball (0:ℂ) 1,planeSecondPartial (fun w => (Q w : 𝔼)) z 1+
      planeSecondPartial (fun w => (Q w : 𝔼)) z I=0 := by
    intro z hz
    rw [← laplacian_eq_planeSecondPartial (harmonicQ z hz).1]
    exact (harmonicQ z hz).2.self_of_nhds
  have lowerX : ∀ z∈closedBall (0:ℂ) 1,
      3*ℓ ≤ infDist (Q z : 𝔼) (range (coordinateToEuclidean ∘ Y)) :=
    fun z hz => ((tube_interior_avoid_barrier_eq_one L3).mp (coreQ z hz)).2.1
  have regularX : ∀ z∈ball (0:ℂ) 1,
      infDist (Q z : 𝔼) (range (coordinateToEuclidean ∘ Y))=3*ℓ →
        ∀ᶠ y in 𝓝 (Q z : 𝔼),TubeDistanceRegularAt (range (coordinateToEuclidean ∘ Y)) y := by
    intro z hz hc
    have inB : (Q z : 𝔼)∈ball x₀ R := (inΩB z (ball_subset_closedBall hz)).2
    have cd : Continuous (fun y => infDist y (range (coordinateToEuclidean ∘ Y))) :=
      continuous_infDist_pt _
    have pos : (0:ℝ) < infDist (Q z : 𝔼) (range (coordinateToEuclidean ∘ Y)) := by
      rw [hc]
      exact L3
    have small : infDist (Q z : 𝔼) (range (coordinateToEuclidean ∘ Y))< r := by
      rw [hc]
      linarith
    filter_upwards [isOpen_ball.mem_nhds inB,cd.continuousAt.eventually (lt_mem_nhds pos),
      cd.continuousAt.eventually (gt_mem_nhds small)] with y hy h0 h1
    exact distReg y (ball_subset_closedBall hy) h0 h1
  have dichotomy := tube_interior_avoid_dichotomy continuousX smoothX conformalX harmonicX lowerX
    regularX
  -- the ball part of the core boundary is not met at interior points
  have ballPart : ∀ z∈ball (0:ℂ) 1,3*ℓ< tubeBallFunction x₀ R (Q z : 𝔼) := by
    intro z₁ hz₁
    by_contra hle
    push Not at hle
    have ge :=
      ((tube_interior_avoid_barrier_eq_one L3).mp (coreQ z₁ (ball_subset_closedBall hz₁))).2.2
    have eq : tubeBallFunction x₀ R (Q z₁ : 𝔼)=3*ℓ := le_antisymm hle ge
    have bound : ∀ w∈closedBall (0:ℂ) 1,dist (Q w : 𝔼) x₀≤ dist (Q z₁ : 𝔼) x₀ := by
      intro w hw
      have gw := eq.trans_le ((tube_interior_avoid_barrier_eq_one L3).mp (coreQ w hw)).2.2
      unfold tubeBallFunction at gw
      rw [div_le_div_iff_of_pos_right (by positivity)] at gw
      rw [dist_eq_norm,dist_eq_norm]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
    have const := harmonic_closed_disk_constant_of_sphere_contact one_pos continuousX
      (fun w hw => harmonicQ w hw) x₀ bound hz₁ rfl
    obtain ⟨σ,_,traceEq⟩ := hq.trace
    have bpt : (Q (diskBoundary 0 : ℂ) : 𝔼)=(Q z₁ : 𝔼) := const (diskBoundary 0).2
    have onLoop : (Q (diskBoundary 0 : ℂ) : 𝔼)=(diskTrace v (σ 0) : 𝔼) := by
      rw [hQ.1 (diskBoundary 0)]
      exact congrArg (fun γ : freeLoop h.positive => (γ 0 : 𝔼)) traceEq
    have fLoop := loopBall (σ 0)
    rw [← onLoop,bpt,eq] at fLoop
    exact lt_irrefl _ fLoop
  refine ⟨h,diskTrace v,loop,tube_trace_circleMap (Φ := fun z => φ z+(3*ℓ)•n z) value,loopDist,
    onCore,fun θ hθ => ?_,q,Q,hq,hQ,coreQ,harmonicQ,inΩB,ballPart,?_⟩
  · have := (tube_interior_avoid_mem_open_core.mp hθ).2.1
    rw [loopDist θ] at this
    exact lt_irrefl _ this
  · rcases dichotomy with interior|parallel
    · left
      intro z hz
      refine ⟨tube_interior_avoid_mem_open_core.mpr
        ⟨(inΩB z (ball_subset_closedBall hz)).1,interior z hz,ballPart z hz⟩,fun θ heq => ?_⟩
      have := interior z hz
      rw [heq,loopDist θ] at this
      exact lt_irrefl _ this
    · exact Or.inr parallel

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.tube_interior_avoid_barrier_eq_one
#print axioms TwoAxisHelicoid.tube_interior_avoid_pushoff_margin
#print axioms TwoAxisHelicoid.tube_interior_avoid_pushoff_stable_disk
