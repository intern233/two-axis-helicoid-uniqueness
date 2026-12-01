import TwoAxisHelicoid.NormalPlaneProjectionIsomorphism
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

namespace TwoAxisHelicoid
open Complex Set Metric Filter Topology
open scoped Topology ContDiff RealInnerProductSpace

/-- A continuous local section of a regular surface projection is
actually smooth. Near aligned normals its spatial differential has norm
at most two, independently of the original chart's conditioning. -/
theorem regular_surface_plane_section_smooth {M : Type*} [TopologicalSpace M]
    {Y : M → Fin 3 → ℝ} {e : OpenPartialHomeomorph M ℂ}
    (regular : RegularImmersionChart Y e) {n₀ n c : SurfaceEuclideanSpace}
    (unit : ‖n₀‖ = 1) (near : ‖n - n₀‖ ≤ 1/4)
    {s : normalReferencePlane n₀ → M} {u : normalReferencePlane n₀}
    (continuous : ContinuousAt s u) (inside : s u ∈ e.source)
    (tangent : ∀ v : ℂ, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ e.symm) (e (s u)) v), n⟫ = 0)
    (rightInverse : ∀ᶠ v in 𝓝 u, (normalReferencePlane n₀).orthogonalProjectionOnto
      (coordinateToEuclidean (Y (s v)) - c) = v) :
    ContDiffAt ℝ ∞ ((coordinateToEuclidean ∘ Y) ∘ s) u ∧
      ∃ L : normalReferencePlane n₀ →L[ℝ] SurfaceEuclideanSpace,
        HasFDerivAt ((coordinateToEuclidean ∘ Y) ∘ s) L u ∧
        ∀ v, ‖L v‖ ≤ 2 * ‖v‖ := by
  let z := e (s u)
  let P := (normalReferencePlane n₀).orthogonalProjectionOnto
  let D := coordinateToEuclidean.comp (fderiv ℝ (Y ∘ e.symm) z)
  let Z := coordinateToEuclidean ∘ Y ∘ e.symm
  have regularAt := regular z (e.map_source inside)
  have smoothZ : ContDiffAt ℝ ∞ Z z :=
    coordinateToEuclidean.contDiff.contDiffAt.comp _ regularAt.1
  have derivativeZ : HasFDerivAt Z D z := coordinateToEuclidean.hasFDerivAt.comp z
    (regularAt.1.differentiableAt (by simp)).hasFDerivAt
  obtain ⟨d, identifies, bound⟩ := normal_plane_projected_differential_isomorphism
    (D := D) (surfaceCartesianEquiv.symm.injective.comp regularAt.2) unit near tangent
  let G := fun w : ℂ => P (Z w - c)
  have smoothG : ContDiffAt ℝ ∞ G z :=
    P.contDiff.contDiffAt.comp _ (smoothZ.sub contDiffAt_const)
  have derivativeG : HasFDerivAt G (d : ℂ →L[ℝ] normalReferencePlane n₀) z := by
    rw [identifies]
    exact P.hasFDerivAt.comp z (derivativeZ.sub_const c)
  let g := e ∘ s
  have continuousG : ContinuousAt g u := (e.continuousAt inside).comp continuous
  have right : G ∘ g =ᶠ[𝓝 u] id := by
    filter_upwards [continuous.eventually (e.open_source.mem_nhds inside), rightInverse] with v hv hs
    change P (coordinateToEuclidean (Y (e.symm (e (s v)))) - c) = v
    rw [e.left_inv hv]
    exact hs
  have injectiveG : Function.Injective (fderiv ℝ G (g u)) := by
    change Function.Injective (fderiv ℝ G z)
    rw [derivativeG.fderiv]
    exact d.injective
  have smoothInverse : ContDiffAt ℝ ∞ g u := contDiffAt_of_comp_immersion
    smoothG injectiveG continuousG (contDiffAt_id.congr_of_eventuallyEq right)
  have inverseDerivative : HasFDerivAt g (d.symm : normalReferencePlane n₀ →L[ℝ] ℂ) u :=
    HasFDerivAt.of_local_left_inverse continuousG derivativeG right
  have actual : ((coordinateToEuclidean ∘ Y) ∘ s) =ᶠ[𝓝 u] Z ∘ g := by
    filter_upwards [continuous.eventually (e.open_source.mem_nhds inside)] with v hv
    exact (congrArg (fun q => coordinateToEuclidean (Y q)) (e.left_inv hv)).symm
  refine ⟨(smoothZ.comp u smoothInverse).congr_of_eventuallyEq actual,
    D.comp d.symm.toContinuousLinearMap,
    (derivativeZ.comp u inverseDerivative).congr_of_eventuallyEq actual, ?_⟩
  exact bound

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.regular_surface_plane_section_smooth
