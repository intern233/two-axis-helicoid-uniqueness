import TwoAxisHelicoid.LoopLinkingSpanning
import TwoAxisHelicoid.TubePushOffStableDisk

/-!
The CM configuration for F6 push-off disks (CM I Prop. I.0.16 steps 2–3,
CM IV Lemma II.1.1, and the spacer-route replacement of m1 study §1(b)(iv)).

Data as in `tube_pushoff_stable_disk`: `Σ = range Y` closed embedded regular
minimal, `Ω` a union of components of `B(x₀,R) \ Σ`, `φ` a smooth disk on
`Σ ∩ B` with unit normal `n` pointing into `Ω`. For small `ℓ` the F6 Morrey
disk `q` spans the push-off loop `γU = (φ + 3ℓ n)|∂D` and lies in `Ω`.

`loop_linking_pushoff_disk_meets_segment`: for every curve `μ` **on `Σ`** from
`y₂` to `y₁` and every segment `[y₁, y₂]` which the push-off disk
`φ + 3ℓ n` crosses transversally an odd number of times, the Morrey disk `q`
meets the segment. Proof: `q` and the push-off disk lie in `Ω`, which misses
`Σ ⊇ range μ`, so `loop_linking_traced_disk_meets_segment` applies with the
weakly monotone trace of the Morrey disk.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Function Manifold Bundle MeasureTheory Topology InnerProductSpace Metric
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Topology
open scoped Topology ContDiff Manifold RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ}

/-- The two circle parametrizations agree. -/
theorem loop_linking_orientationRay_coe (t : ℝ) :
    orientationRay (t : OrientationCircle)=circleMap 0 1 (2*Real.pi*t) := by
  simp only [orientationRay,orientationCircleHomeomorph,AddCircle.homeomorphCircle_apply,
    AddCircle.toCircle_apply_mk,Circle.coe_exp,circleMap,zero_add,Complex.ofReal_one,one_mul]
  congr 1
  push_cast
  ring

/-- **CM configuration for F6 disks.** For small `ℓ`, the F6 Morrey disk
spanning the push-off loop of `φ` meets every segment `[y₁, y₂]` whose ends are
joined by a curve on `Σ` and which the push-off disk `φ + 3ℓ n` crosses
transversally an odd number of times. -/
theorem loop_linking_pushoff_disk_meets_segment (embedded : IsClosedEmbedding Y)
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
          ∃ q : C(closedDisk,h.positive),
            IsMorreyDisk (canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼)) h.smooth
              h.positive h.mem_positive) γU q ∧
            (∀ z,(q z : 𝔼)∈Ω) ∧
            (∀ z∈closedBall (0:ℂ) 1,φ z+(3*ℓ)•n z∈Ω) ∧
            ∀ {y₁ y₂ : 𝔼} (μ : Path y₂ y₁),(∀ t,μ t∈range (coordinateToEuclidean ∘ Y)) →
              ∀ C : Finset ℂ,(∀ z∈C,‖z‖<1) → Odd C.card →
              (∀ z∈closedBall (0:ℂ) 1,φ z+(3*ℓ)•n z∈segment ℝ y₁ y₂ ↔ z∈C) →
              (∀ z∈C,∀ ζ : ℂ,∀ t : ℝ,
                fderiv ℝ (fun w => φ w+(3*ℓ)•n w) z ζ=t • (y₂-y₁) → ζ=0) →
              ∃ z : closedDisk,(q z : 𝔼)∈segment ℝ y₁ y₂ := by
  obtain ⟨ℓ₁,hℓ₁,stable⟩ := tube_pushoff_stable_disk embedded regular minimal hR transverse hΩ hsub
    clopen smoothφ smoothn surface inside injective immersed side
  obtain ⟨ℓ₂,hℓ₂,push⟩ := tube_pushoff_disk embedded regular hΩ clopen smoothφ smoothn surface
    inside injective immersed side
  refine ⟨min ℓ₁ ℓ₂,lt_min hℓ₁ hℓ₂,fun ℓ hℓ hℓ' => ?_⟩
  obtain ⟨h,γU,hγ,formula,q,Q,morrey,ext,_,_,inΩ⟩ :=
    stable ℓ hℓ (hℓ'.trans_le (min_le_left _ _))
  obtain ⟨disk,_,_⟩ := push ℓ hℓ (hℓ'.trans_le (min_le_right _ _))
  have qΩ : ∀ z,(q z : 𝔼)∈Ω := fun z => by
    rw [← ext.1 z]
    exact (inΩ z z.2).1
  have SΩ : ∀ z∈closedBall (0:ℂ) 1,φ z+(3*ℓ)•n z∈Ω := fun z hz => (disk z hz).1
  refine ⟨h,γU,hγ,formula,q,morrey,qΩ,SΩ,?_⟩
  intro y₁ y₂ μ onSurface C Cin odd cross transversal
  have hS : Differentiable ℝ (fun w => φ w+(3*ℓ)•n w) :=
    (smoothφ.add (smoothn.const_smul (3*ℓ))).differentiable (by simp)
  have boundary : ∀ θ : loopCircle,(γU θ : 𝔼)=φ (orientationRay θ)+(3*ℓ)•n (orientationRay θ) := by
    intro θ
    obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective θ
    rw [show ((t : ℝ) : loopCircle)=((t : ℝ) : OrientationCircle) from rfl,
      loop_linking_orientationRay_coe t]
    exact formula t
  have offSurface : ∀ x∈Ω,∀ t,x≠μ t := fun x hx t e => (hsub hx).2 (e ▸ onSurface t)
  exact loop_linking_traced_disk_meets_segment morrey.trace hS boundary μ
    (fun z t => offSurface _ (qΩ z) t) (fun t z hz => offSurface _ (SΩ z hz) t) C Cin odd cross transversal

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.loop_linking_pushoff_disk_meets_segment
