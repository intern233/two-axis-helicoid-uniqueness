import TwoAxisHelicoid.TubeTIFalseBranchPlanar
import TwoAxisHelicoid.TubeTIMorreyImmersed
import TwoAxisHelicoid.TubeDiskCrossing
import TwoAxisHelicoid.TubeLoopTrace

/-!
# Bridging Morrey disk traces to `NoFullyFalseBranch`

Connects the conformal-domain Morrey disk interface (`IsMorreyDisk`, `SmoothDiskExtension`,
`IsSmoothEmbeddedLoop`) to `noFullyFalseBranch_of_twin` (`TwoAxisHelicoid.TubeTIMorreyImmersed`) and
discharges the planar alternative via `tube_ti_false_branch_planar_interior_avoid`:

* `tube_ti_false_branch_orientationRay_eq_diskBoundary`: `orientationRay a = (diskBoundary a : ℂ)`.
* `tube_ti_false_branch_loop_data`: extracts `Continuous`, `Injective`, `HasDerivAt`, and
  nonvanishing derivative in `Fin 3 → ℝ` from `IsSmoothEmbeddedLoop (E := 𝔼) γU`.
* `tube_ti_false_branch_of_morrey_avoid`: interior avoidance `∀ z ∈ ball 0 1, ∀ θ, (Q z : 𝔼) ≠ (γU θ : 𝔼)`
  yields `NoFullyFalseBranch (surfaceCartesianEquiv ∘ fun w => (Q w : 𝔼))`.
* `tube_ti_false_branch_morrey_planar_avoid`: if a harmonic conformal Morrey disk lies in an
  affine plane `{y | ⟪n₀, y⟫ = a₀}`, it still satisfies interior avoidance.
* `tube_ti_false_branch_of_morrey_avoid_or_planar`: combines both alternatives into unconditional
  interior avoidance and `NoFullyFalseBranch`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Function Topology Metric InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Topology
open scoped Topology Manifold ContDiff RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-- The orientation-circle ray coincides with the standard unit-disk boundary parametrization. -/
theorem tube_ti_false_branch_orientationRay_eq_diskBoundary (a : OrientationCircle) :
    orientationRay a = (diskBoundary a : ℂ) := by
  simp only [orientationRay, orientationCircleHomeomorph, AddCircle.homeomorphCircle_apply]
  rfl

/-- Smooth embedded loops in an open subset of `𝔼`, transported to `Fin 3 → ℝ`, satisfy the
regularity, injectivity, and immersion hypotheses of `noFullyFalseBranch_of_twin`. -/
theorem tube_ti_false_branch_loop_data {U : TopologicalSpace.Opens 𝔼} {γU : freeLoop U}
    (hγ : IsSmoothEmbeddedLoop (E := 𝔼) γU) :
    Continuous (fun a : OrientationCircle => surfaceCartesianEquiv (γU a : 𝔼)) ∧
    Function.Injective (fun a : OrientationCircle => surfaceCartesianEquiv (γU a : 𝔼)) ∧
    ∃ γ' : ℝ → Fin 3 → ℝ,
      (∀ t : ℝ, HasDerivAt (fun s : ℝ => surfaceCartesianEquiv (γU (s : OrientationCircle) : 𝔼))
        (γ' t) t) ∧
      ∀ t : ℝ, γ' t ≠ 0 := by
  have γcont : Continuous (fun a : OrientationCircle => surfaceCartesianEquiv (γU a : 𝔼)) :=
    surfaceCartesianEquiv.continuous.comp (continuous_subtype_val.comp γU.continuous)
  have γinj : Function.Injective (fun a : OrientationCircle => surfaceCartesianEquiv (γU a : 𝔼)) :=
    surfaceCartesianEquiv.injective.comp (Subtype.val_injective.comp hγ.embedding.injective)
  have smoothVal : ContDiff ℝ ∞ (fun s : ℝ => (γU (s : loopCircle) : 𝔼)) :=
    contMDiff_iff_contDiff.mp (contMDiff_subtype_val.comp hγ.smooth)
  let γ' : ℝ → Fin 3 → ℝ := fun t =>
    surfaceCartesianEquiv (deriv (fun s : ℝ => (γU (s : loopCircle) : 𝔼)) t)
  refine ⟨γcont, γinj, γ', fun t => ?_, fun t h0 => ?_⟩
  · have hdiff : DifferentiableAt ℝ (fun s : ℝ => (γU (s : loopCircle) : 𝔼)) t :=
      smoothVal.differentiable (by simp) t
    exact surfaceCartesianEquiv.hasFDerivAt.comp_hasDerivAt t hdiff.hasDerivAt
  · have e1 : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,𝔼) (fun s : ℝ => (γU (s : loopCircle) : 𝔼)) t =
        mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,𝔼) (fun s : ℝ => γU (s : loopCircle)) t :=
      DifferentialGeometry.mfderiv_subtypeVal_comp (fun s : ℝ => γU (s : loopCircle)) t
    have e2 : fderiv ℝ (fun s : ℝ => (γU (s : loopCircle) : 𝔼)) t 1 =
        mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,𝔼) (fun s : ℝ => (γU (s : loopCircle) : 𝔼)) t 1 := by
      rw [mfderiv_eq_fderiv]
      rfl
    have hval0 : deriv (fun s : ℝ => (γU (s : loopCircle) : 𝔼)) t = 0 :=
      surfaceCartesianEquiv.injective (h0.trans (map_zero surfaceCartesianEquiv).symm)
    rw [← fderiv_apply_one_eq_deriv, e2, e1] at hval0
    exact hγ.immersed t hval0

/-- **No fully false branch points from interior avoidance** for a conformal-domain Morrey disk. -/
theorem tube_ti_false_branch_of_morrey_avoid
    {δ : 𝔼 → ℝ} (hδ : ContMDiff 𝓘(ℝ,𝔼) 𝓘(ℝ,ℝ) ∞ δ)
    (U : TopologicalSpace.Opens 𝔼) (hU : ∀ x, x ∈ U ↔ 0 < δ x)
    {γU : freeLoop U} (hγ : IsSmoothEmbeddedLoop (E := 𝔼) γU)
    {q : C(closedDisk, U)} {Q : ℂ → U}
    (hq : IsMorreyDisk (canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼)) hδ U hU) γU q)
    (hQ : SmoothDiskExtension (E := 𝔼) q Q)
    (harmonic : ∀ z ∈ ball (0:ℂ) 1, HarmonicAt (fun w => (Q w : 𝔼)) z)
    (avoid : ∀ z ∈ ball (0:ℂ) 1, ∀ θ : loopCircle, (Q z : 𝔼) ≠ (γU θ : 𝔼)) :
    NoFullyFalseBranch (surfaceCartesianEquiv ∘ fun w => (Q w : 𝔼)) := by
  let X : ℂ → Fin 3 → ℝ := surfaceCartesianEquiv ∘ fun w => (Q w : 𝔼)
  let γ : OrientationCircle → Fin 3 → ℝ := fun a => surfaceCartesianEquiv (γU a : 𝔼)
  have hQ0 := hQ
  obtain ⟨_, N, _, inN, smoothQ⟩ := hQ0
  have contQ : ContinuousOn (fun w => (Q w : 𝔼)) (closedBall (0:ℂ) 1) :=
    continuous_subtype_val.comp_continuousOn (smoothQ.continuousOn.mono inN)
  have contX : ContinuousOn X (closedBall (0:ℂ) 1) :=
    surfaceCartesianEquiv.continuous.comp_continuousOn contQ
  have data : ∀ z ∈ ball (0:ℂ) 1,
      (∀ j, HarmonicAt (fun w => X w j) z) ∧ ConformalCoordinateDerivatives X z := fun z hz =>
    euclidean_coordinate_data_of_harmonic_conformal (harmonic z hz)
      (canonical_domain_morrey_bridge hδ U hU hq hQ hz).2.1
  obtain ⟨γcont, γinj, γ', γderiv, γimm⟩ := tube_ti_false_branch_loop_data hγ
  obtain ⟨σ, hσmono, hσtrace⟩ := hq.trace
  have trace : ∀ a : OrientationCircle, X (orientationRay a) = γ (σ a) := by
    intro a
    change surfaceCartesianEquiv (Q (orientationRay a) : 𝔼) = surfaceCartesianEquiv (γU (σ a) : 𝔼)
    rw [tube_ti_false_branch_orientationRay_eq_diskBoundary a, hQ.1 (diskBoundary a)]
    have hv : q (diskBoundary a) = γU (σ a) := congrArg (fun f : freeLoop U => f a) hσtrace
    rw [hv]
  have avoidX : ∀ z ∈ ball (0:ℂ) 1, ∀ a : OrientationCircle, X z ≠ γ a := fun z hz a hEq =>
    avoid z hz a (surfaceCartesianEquiv.injective hEq)
  rcases tube_weaklyMonotone_degree hσmono with hdeg | hdeg
  · exact noFullyFalseBranch_of_twin contX (fun z hz => (data z hz).1) (fun z hz => (data z hz).2)
      γcont γinj γderiv γimm hdeg (Or.inl rfl) trace avoidX
  · exact noFullyFalseBranch_of_twin contX (fun z hz => (data z hz).1) (fun z hz => (data z hz).2)
      γcont γinj γderiv γimm hdeg (Or.inr rfl) trace avoidX

/-- **Interior avoidance in the planar case** for a conformal-domain Morrey disk. -/
theorem tube_ti_false_branch_morrey_planar_avoid
    {δ : 𝔼 → ℝ} (hδ : ContMDiff 𝓘(ℝ,𝔼) 𝓘(ℝ,ℝ) ∞ δ)
    (U : TopologicalSpace.Opens 𝔼) (hU : ∀ x, x ∈ U ↔ 0 < δ x)
    {γU : freeLoop U} (hγ : IsSmoothEmbeddedLoop (E := 𝔼) γU)
    {q : C(closedDisk, U)} {Q : ℂ → U}
    (hq : IsMorreyDisk (canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼)) hδ U hU) γU q)
    (hQ : SmoothDiskExtension (E := 𝔼) q Q)
    (harmonic : ∀ z ∈ ball (0:ℂ) 1, HarmonicAt (fun w => (Q w : 𝔼)) z)
    {n₀ : 𝔼} (hn₀ : ‖n₀‖ = 1) {a₀ : ℝ}
    (planar : ∀ z ∈ closedBall (0:ℂ) 1, ⟪n₀, (Q z : 𝔼)⟫ = a₀) :
    ∀ z ∈ ball (0:ℂ) 1, ∀ θ : loopCircle, (Q z : 𝔼) ≠ (γU θ : 𝔼) := by
  have hQ0 := hQ
  obtain ⟨_, N, _, inN, smoothQ⟩ := hQ0
  have contQ : ContinuousOn (fun w => (Q w : 𝔼)) (closedBall (0:ℂ) 1) :=
    continuous_subtype_val.comp_continuousOn (smoothQ.continuousOn.mono inN)
  have confQ : ∀ z ∈ ball (0:ℂ) 1,
      ⟪fderiv ℝ (fun w => (Q w : 𝔼)) z 1, fderiv ℝ (fun w => (Q w : 𝔼)) z I⟫ = 0 ∧
        ‖fderiv ℝ (fun w => (Q w : 𝔼)) z 1‖ = ‖fderiv ℝ (fun w => (Q w : 𝔼)) z I‖ := fun z hz =>
    (canonical_domain_morrey_bridge hδ U hU hq hQ hz).2.1
  obtain ⟨σ, hσmono, hσtrace⟩ := hq.trace
  have γcont : Continuous (fun a : OrientationCircle => (γU a : 𝔼)) :=
    continuous_subtype_val.comp γU.continuous
  have γinj : Function.Injective (fun a : OrientationCircle => (γU a : 𝔼)) :=
    Subtype.val_injective.comp hγ.embedding.injective
  have trace : ∀ a : OrientationCircle, (Q (orientationRay a) : 𝔼) = (γU (σ a) : 𝔼) := by
    intro a
    rw [tube_ti_false_branch_orientationRay_eq_diskBoundary a, hQ.1 (diskBoundary a)]
    have hv : q (diskBoundary a) = γU (σ a) := congrArg (fun f : freeLoop U => f a) hσtrace
    rw [hv]
  exact tube_ti_false_branch_planar_interior_avoid contQ harmonic confQ γcont γinj
    (weak_circle_phase_surjective hσmono) trace hn₀ planar

/-- Either interior avoidance or planarity yields both unconditional interior avoidance and
`NoFullyFalseBranch`. -/
theorem tube_ti_false_branch_of_morrey_avoid_or_planar
    {δ : 𝔼 → ℝ} (hδ : ContMDiff 𝓘(ℝ,𝔼) 𝓘(ℝ,ℝ) ∞ δ)
    (U : TopologicalSpace.Opens 𝔼) (hU : ∀ x, x ∈ U ↔ 0 < δ x)
    {γU : freeLoop U} (hγ : IsSmoothEmbeddedLoop (E := 𝔼) γU)
    {q : C(closedDisk, U)} {Q : ℂ → U}
    (hq : IsMorreyDisk (canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼)) hδ U hU) γU q)
    (hQ : SmoothDiskExtension (E := 𝔼) q Q)
    (harmonic : ∀ z ∈ ball (0:ℂ) 1, HarmonicAt (fun w => (Q w : 𝔼)) z)
    (alt : (∀ z ∈ ball (0:ℂ) 1, ∀ θ : loopCircle, (Q z : 𝔼) ≠ (γU θ : 𝔼)) ∨
      (∃ n₀ : 𝔼, ‖n₀‖ = 1 ∧ ∃ a₀ : ℝ, ∀ z ∈ closedBall (0:ℂ) 1, ⟪n₀, (Q z : 𝔼)⟫ = a₀)) :
    (∀ z ∈ ball (0:ℂ) 1, ∀ θ : loopCircle, (Q z : 𝔼) ≠ (γU θ : 𝔼)) ∧
      NoFullyFalseBranch (surfaceCartesianEquiv ∘ fun w => (Q w : 𝔼)) := by
  have avoid : ∀ z ∈ ball (0:ℂ) 1, ∀ θ : loopCircle, (Q z : 𝔼) ≠ (γU θ : 𝔼) := by
    rcases alt with h | ⟨n₀, hn₀, a₀, planar⟩
    · exact h
    · exact tube_ti_false_branch_morrey_planar_avoid hδ U hU hγ hq hQ harmonic hn₀ planar
  exact ⟨avoid, tube_ti_false_branch_of_morrey_avoid hδ U hU hγ hq hQ harmonic avoid⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.tube_ti_false_branch_orientationRay_eq_diskBoundary
#print axioms TwoAxisHelicoid.tube_ti_false_branch_loop_data
#print axioms TwoAxisHelicoid.tube_ti_false_branch_of_morrey_avoid
#print axioms TwoAxisHelicoid.tube_ti_false_branch_morrey_planar_avoid
#print axioms TwoAxisHelicoid.tube_ti_false_branch_of_morrey_avoid_or_planar
