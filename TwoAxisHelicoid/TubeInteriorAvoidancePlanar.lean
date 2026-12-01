import TwoAxisHelicoid.TubeInteriorAvoidance
import TwoAxisHelicoid.TubeInteriorAvoidanceRigid

/-!
Interior avoidance for the core-boundary F6 push-off disk, with the planar
alternative (branch-point study §4.1, Claim (IA), and §6 item C1).

`tube_interior_avoid_pushoff_stable_disk_planar` strengthens the second
alternative of `tube_interior_avoid_pushoff_stable_disk`: if the Morrey disk
does not map the open disk into the open core, it lies in the parallel surface
`{d = 3ℓ}` and in an affine plane `{⟪n₀, ·⟫ = a}`. The planar step is
`tube_interior_avoid_parallel_planar`, fed by the rigidity of the distance at
small positive distance (`tube_interior_avoid_rigid_compact`, the equality
case of `tube_shape_trace_nonpos`).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Function Manifold Bundle MeasureTheory Topology InnerProductSpace Metric
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Topology
open scoped Topology ContDiff Manifold TwoAxisHelicoid.PlateauOperators RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ}

/-- **Interior avoidance with the planar alternative.** For small `ℓ`, the
Morrey disk spanning the core-boundary push-off loop either maps the open disk
into the open core (missing the loop), or maps the closed disk into the
parallel surface `{d = 3ℓ}` and into an affine plane. -/
theorem tube_interior_avoid_pushoff_stable_disk_planar (embedded : IsClosedEmbedding Y)
    (regular : ∀ q,RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    {x₀ : 𝔼} {R : ℝ} (hR : 0 < R)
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
    ∃ ℓ₀>0,∀ ℓ,0 < ℓ → ℓ < ℓ₀ →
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
              (∀ z∈ball (0:ℂ) 1,3*ℓ < tubeBallFunction x₀ R (Q z)) ∧
              ((∀ z∈ball (0:ℂ) 1,(Q z : 𝔼)∈tube_interior_avoid_open_core Ω
                  (range (coordinateToEuclidean ∘ Y)) x₀ R (3*ℓ) ∧ ∀ θ,(Q z : 𝔼)≠(γU θ : 𝔼)) ∨
                ((∀ z∈closedBall (0:ℂ) 1,
                  infDist (Q z : 𝔼) (range (coordinateToEuclidean ∘ Y))=3*ℓ) ∧
                  ∃ n₀ : 𝔼,‖n₀‖=1 ∧ ∃ a : ℝ,∀ z∈closedBall (0:ℂ) 1,⟪n₀,(Q z : 𝔼)⟫=a)) := by
  obtain ⟨ℓ₀,ℓ₀pos,main⟩ := tube_interior_avoid_pushoff_stable_disk embedded regular minimal hR
    transverse hΩ hsub clopen smoothφ smoothn surface inside injective immersed side
  obtain ⟨r₁,r₁pos,distReg⟩ := tube_distance_regular_compact embedded regular minimal
    (isCompact_closedBall x₀ R)
  obtain ⟨r₂,r₂pos,distRigid⟩ := tube_interior_avoid_rigid_compact embedded regular minimal
    (isCompact_closedBall x₀ R)
  refine ⟨min ℓ₀ (min (r₁/3) (r₂/3)),lt_min ℓ₀pos (lt_min (by linarith) (by linarith)),
    fun ℓ hℓ hℓ' => ?_⟩
  have c₀ : ℓ < ℓ₀ := hℓ'.trans_le (min_le_left _ _)
  have c₁ : ℓ < r₁/3 := hℓ'.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have c₂ : ℓ < r₂/3 := hℓ'.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨h,γU,loop,formula,loopDist,onCore,notCore,q,Q,hq,hQ,coreQ,harmonicQ,inΩB,ballPart,
    dichotomy⟩ := main ℓ hℓ c₀
  refine ⟨h,γU,loop,formula,loopDist,onCore,notCore,q,Q,hq,hQ,coreQ,harmonicQ,inΩB,ballPart,?_⟩
  rcases dichotomy with interior|parallel
  · exact Or.inl interior
  right
  refine ⟨parallel,?_⟩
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
  have inB (z : ℂ) (hz : z∈ball (0:ℂ) 1) : (Q z : 𝔼)∈closedBall x₀ R :=
    ball_subset_closedBall (inΩB z (ball_subset_closedBall hz)).2
  have level (z : ℂ) (hz : z∈ball (0:ℂ) 1) :
      infDist (Q z : 𝔼) (range (coordinateToEuclidean ∘ Y))=3*ℓ :=
    parallel z (ball_subset_closedBall hz)
  have regularX : ∀ z∈ball (0:ℂ) 1,
      TubeDistanceRegularAt (range (coordinateToEuclidean ∘ Y)) (Q z : 𝔼) := fun z hz =>
    distReg _ (inB z hz) (by rw [level z hz]; linarith) (by rw [level z hz]; linarith)
  have rigidX : ∀ z∈ball (0:ℂ) 1,
      tube_interior_avoid_rigid_at (range (coordinateToEuclidean ∘ Y)) (Q z : 𝔼) := fun z hz =>
    distRigid _ (inB z hz) (by rw [level z hz]; linarith) (by rw [level z hz]; linarith)
  exact tube_interior_avoid_parallel_planar continuousX smoothX conformalX harmonicX parallel
    regularX rigidX

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.tube_interior_avoid_pushoff_stable_disk_planar
