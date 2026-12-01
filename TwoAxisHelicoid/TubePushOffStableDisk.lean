import TwoAxisHelicoid.TubeStableDisk
import TwoAxisHelicoid.TubeSphereTransversal
import TwoAxisHelicoid.TubePushOffDisk
import TwoAxisHelicoid.TubeLoopTrace

/-!
The stable push-off disk: the F6 application interface for the Plateau
problems of Colding–Minicozzi (Prop. I.0.16, steps 2 and 3).

Data: a closed embedded regular minimal surface `Σ`, a ball `B(x₀,R)` whose
sphere is transverse to `Σ`, a union `Ω` of components of `B \ Σ` (open and
relatively clopen), and a smooth disk `φ` on `Σ ∩ B` with smooth unit normal
`n`, injective and immersed along the circle, whose normal points into `Ω`.
For small `ℓ` the corner region barrier `δ = tubeBarrier Ω Σ x₀ R ℓ` exists
(`tube_transverse_region_barrier`), the push-off `φ + 3ℓ n` of the closed
disk lies in its flat core (`tube_pushoff_disk`, the core field of the
barrier), so its trace is a smooth embedded loop in `{δ = 1}` spanned by a
smooth finite-energy competitor (`tube_disk_trace_loop`,
`spanningDiskCompetitors_nonempty_of_smoothDiskExtension`). The conformal
domain Plateau problem then gives a Morrey disk in the core, hence in
`Ω ∩ B` (`canonical_domain_barrier_intrinsic_stable_disk`), with the thin-slab
graph conclusion when the boundary curve lies in a slab
(`barrier_regular_locus_thin_component_graph`).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Function Manifold Bundle MeasureTheory Topology InnerProductSpace Metric
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open scoped Topology ContDiff Manifold TwoAxisHelicoid.PlateauOperators RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ}

/-- The push-off competitor: for small `ℓ`, the region barrier exists and
the push-off of the disk by `3ℓ` is a smooth disk in its flat core whose
trace is a smooth embedded loop with a finite-energy spanning competitor. -/
theorem tube_pushoff_competitor (embedded : IsClosedEmbedding Y)
    (regular : ∀ q,RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    {x₀ : 𝔼} {R : ℝ} (hR : 0<R)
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
    ∃ ℓ₀>0,∀ ℓ,0<ℓ → ℓ<ℓ₀ →
      ∃ h : IsTubeRegionBarrier (range (coordinateToEuclidean ∘ Y)) Ω x₀ R (2*ℓ)
          (tubeBarrier Ω (range (coordinateToEuclidean ∘ Y)) x₀ R ℓ),
        ∃ (v : C(closedDisk,h.positive)) (V : ℂ → h.positive),
          SmoothDiskExtension (E := 𝔼) v V ∧
          (∀ z : closedDisk,(v z : 𝔼)=φ z+(3*ℓ)•n z) ∧
          IsSmoothEmbeddedLoop (E := 𝔼) (diskTrace v) ∧
          (∀ θ,tubeBarrier Ω (range (coordinateToEuclidean ∘ Y)) x₀ R ℓ (diskTrace v θ)=1) ∧
          (∀ z : closedDisk,tubeBarrier Ω (range (coordinateToEuclidean ∘ Y)) x₀ R ℓ (v z)=1) ∧
          (spanningDiskCompetitors (canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼))
            h.smooth h.positive h.mem_positive) (diskTrace v)).Nonempty := by
  obtain ⟨ℓ₁,ℓ₁pos,barrier⟩ :=
    tube_transverse_region_barrier embedded regular minimal x₀ hR transverse
  obtain ⟨ℓ₂,ℓ₂pos,push⟩ := tube_pushoff_disk embedded regular hΩ clopen smoothφ smoothn
    surface inside injective immersed side
  refine ⟨min ℓ₁ ℓ₂,lt_min ℓ₁pos ℓ₂pos,fun ℓ hℓ hℓ' => ?_⟩
  have h := barrier ℓ hℓ (hℓ'.trans_le (min_le_left _ _)) Ω hΩ hsub clopen
  obtain ⟨disk,inj,imm⟩ := push ℓ hℓ (hℓ'.trans_le (min_le_right _ _))
  have core : ∀ z∈closedBall (0:ℂ) 1,
      tubeBarrier Ω (range (coordinateToEuclidean ∘ Y)) x₀ R ℓ (φ z+(3*ℓ)•n z)=1 := by
    intro z hz
    obtain ⟨inΩ,hd,margin⟩ := disk z hz
    exact h.core _ inΩ (by rw [hd]; linarith) margin
  have insideU : ∀ z∈closedBall (0:ℂ) 1,φ z+(3*ℓ)•n z∈h.positive := by
    intro z hz
    show 0<tubeBarrier Ω (range (coordinateToEuclidean ∘ Y)) x₀ R ℓ (φ z+(3*ℓ)•n z)
    rw [core z hz]
    exact one_pos
  obtain ⟨v,V,ext,value,loop⟩ := tube_disk_trace_loop (U := h.positive)
    (Φ := fun z => φ z+(3*ℓ)•n z) (by fun_prop) insideU inj imm
  refine ⟨h,v,V,ext,value,loop,fun θ => ?_,fun z => ?_,
    spanningDiskCompetitors_nonempty_of_smoothDiskExtension _ ext rfl⟩
  · show tubeBarrier Ω (range (coordinateToEuclidean ∘ Y)) x₀ R ℓ (v (diskBoundary θ) : 𝔼)=1
    rw [value]
    exact core _ (diskBoundary θ).2
  · rw [value]
    exact core _ z.2

/-- The stable push-off disk: for small `ℓ`, a Morrey disk of the conformal
domain metric of the region barrier spans the push-off loop and lies in the
flat core, hence in `Ω ∩ B`. -/
theorem tube_pushoff_stable_disk (embedded : IsClosedEmbedding Y)
    (regular : ∀ q,RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    {x₀ : 𝔼} {R : ℝ} (hR : 0<R)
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
    ∃ ℓ₀>0,∀ ℓ,0<ℓ → ℓ<ℓ₀ →
      ∃ h : IsTubeRegionBarrier (range (coordinateToEuclidean ∘ Y)) Ω x₀ R (2*ℓ)
          (tubeBarrier Ω (range (coordinateToEuclidean ∘ Y)) x₀ R ℓ),
        ∃ γU : freeLoop h.positive,IsSmoothEmbeddedLoop (E := 𝔼) γU ∧
          (∀ t : ℝ,(γU (t:loopCircle) : 𝔼)=φ (circleMap 0 1 (2*Real.pi*t))+
            (3*ℓ)•n (circleMap 0 1 (2*Real.pi*t))) ∧
          ∃ (q : C(closedDisk,h.positive)) (Q : ℂ → h.positive),
            IsMorreyDisk (canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼)) h.smooth
              h.positive h.mem_positive) γU q ∧
            ∃ _ : SmoothDiskExtension (E := 𝔼) q Q,
              (∀ z∈closedBall (0:ℂ) 1,
                tubeBarrier Ω (range (coordinateToEuclidean ∘ Y)) x₀ R ℓ (Q z)=1) ∧
              (∀ z∈ball (0:ℂ) 1,HarmonicAt (fun w => (Q w : 𝔼)) z) ∧
              ∀ z∈closedBall (0:ℂ) 1,(Q z : 𝔼)∈Ω∩ball x₀ R := by
  obtain ⟨ℓ₀,ℓ₀pos,comp⟩ := tube_pushoff_competitor embedded regular minimal hR transverse hΩ hsub
    clopen smoothφ smoothn surface inside injective immersed side
  refine ⟨ℓ₀,ℓ₀pos,fun ℓ hℓ hℓ' => ?_⟩
  obtain ⟨h,v,V,ext,value,loop,onCore,_,_⟩ := comp ℓ hℓ hℓ'
  exact ⟨h,diskTrace v,loop,tube_trace_circleMap (Φ := fun z => φ z+(3*ℓ)•n z) value,
    h.stable_disk (diskTrace v) loop onCore ext rfl⟩

/-- The thin-slab graph conclusion for the stable push-off disk of a disk
whose boundary curve lies in the slab `|⟪N,x-o⟫| ≤ t`: the push-off loop lies
in the slab of half-width `t+3ℓ`. -/
theorem tube_pushoff_thin_graph (embedded : IsClosedEmbedding Y)
    (regular : ∀ q,RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    {x₀ : 𝔼} {R : ℝ} (hR : 0<R)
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
    (side : ∀ᶠ s in 𝓝[>] (0:ℝ),φ 0+s•n 0∈Ω)
    {N : SurfaceEuclideanSpace} (unit : ‖N‖=1) (o : 𝔼) {t : ℝ} (positiveT : 0<t)
    (slab : ∀ w∈sphere (0:ℂ) 1,|⟪N,φ w-o⟫| ≤ t) :
    ∃ ℓ₀>0,∀ ℓ,0<ℓ → ℓ<ℓ₀ →
      ∃ h : IsTubeRegionBarrier (range (coordinateToEuclidean ∘ Y)) Ω x₀ R (2*ℓ)
          (tubeBarrier Ω (range (coordinateToEuclidean ∘ Y)) x₀ R ℓ),
        ∃ γU : freeLoop h.positive,IsSmoothEmbeddedLoop (E := 𝔼) γU ∧
          (∀ t' : ℝ,(γU (t':loopCircle) : 𝔼)=φ (circleMap 0 1 (2*Real.pi*t'))+
            (3*ℓ)•n (circleMap 0 1 (2*Real.pi*t'))) ∧
          ∃ (q : C(closedDisk,h.positive)) (Q : ℂ → h.positive)
            (_ : IsMorreyDisk (canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼)) h.smooth
              h.positive h.mem_positive) γU q) (hQ : SmoothDiskExtension (E := 𝔼) q Q),
            (∀ z∈closedBall (0:ℂ) 1,(Q z : 𝔼)∈Ω∩ball x₀ R) ∧
            ∀ (p : barrierRegularLocus Q) {ρ : ℝ},0<ρ →
              IsCompact {x : barrierRegularLocus Q |
                riemannianEDistOf (barrierRegularMetric hQ) p x≤ENNReal.ofReal (2*ρ)} →
              2*(t+3*ℓ) ≤ ρ/(393216*universalStableCurvatureConstant) →
              ∃ f : normalReferencePlane N → barrierRegularLocus Q,f 0=p ∧
                IsEmbedding (fun w : ball (0:normalReferencePlane N)
                    (ρ/(131072*universalStableCurvatureConstant)) => (Q (f w) : 𝔼)) ∧
                connectedComponentIn {x : barrierRegularLocus Q | dist (Q x : 𝔼)
                    (Q p : 𝔼)<ρ/(524288*universalStableCurvatureConstant)} p ⊆
                  f '' ball (0:normalReferencePlane N)
                    (ρ/(262144*universalStableCurvatureConstant)) := by
  obtain ⟨ℓ₀,ℓ₀pos,comp⟩ := tube_pushoff_competitor embedded regular minimal hR transverse hΩ hsub
    clopen smoothφ smoothn surface inside injective immersed side
  refine ⟨ℓ₀,ℓ₀pos,fun ℓ hℓ hℓ' => ?_⟩
  obtain ⟨h,v,V,ext,value,loop,onCore,_,_⟩ := comp ℓ hℓ hℓ'
  have boundary : ∀ θ,|⟪N,(diskTrace v θ : 𝔼)-o⟫| ≤ t+3*ℓ := by
    intro θ
    have onB : (diskBoundary θ : ℂ)∈sphere (0:ℂ) 1 := by simp [diskBoundary]
    obtain ⟨_,_,un,_⟩ := surface _ (sphere_subset_closedBall onB)
    have e : (diskTrace v θ : 𝔼)=φ (diskBoundary θ)+(3*ℓ)•n (diskBoundary θ) :=
      value (diskBoundary θ)
    have cs : |⟪N,n (diskBoundary θ)⟫| ≤ 1 := by
      have := abs_real_inner_le_norm N (n (diskBoundary θ))
      rwa [unit,un,one_mul] at this
    rw [e,add_sub_right_comm,inner_add_right,real_inner_smul_right]
    calc |⟪N,φ (diskBoundary θ)-o⟫+3*ℓ*⟪N,n (diskBoundary θ)⟫|
        ≤ |⟪N,φ (diskBoundary θ)-o⟫|+|3*ℓ*⟪N,n (diskBoundary θ)⟫| := abs_add_le _ _
      _ ≤ t+3*ℓ*1 := by
          rw [abs_mul,abs_of_pos (by positivity : (0:ℝ)<3*ℓ)]
          exact add_le_add (slab _ onB) (mul_le_mul_of_nonneg_left cs (by positivity))
      _ = t+3*ℓ := by ring
  exact ⟨h,diskTrace v,loop,tube_trace_circleMap (Φ := fun z => φ z+(3*ℓ)•n z) value,
    h.stable_disk_thin_graph (diskTrace v) loop onCore ext rfl unit o (by positivity) boundary⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.tube_pushoff_competitor
#print axioms TwoAxisHelicoid.tube_pushoff_stable_disk
#print axioms TwoAxisHelicoid.tube_pushoff_thin_graph
