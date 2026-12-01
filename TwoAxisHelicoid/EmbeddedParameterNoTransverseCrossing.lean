import TwoAxisHelicoid.EmbeddedParameterTangentRange

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Topology
open scoped Topology ContDiff

/-- Two differentiable parametrizations into the same actual embedded
surface cannot meet transversely in ambient three-space. Their position
difference factors through the same two-dimensional tangent chart. -/
theorem embedded_parameter_difference_not_surjective
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (embedded : IsEmbedding Y)
    (regular : ∀ q,RegularImmersionChart Y (chartAt ℂ q))
    {φ ψ : ℂ → M} {z w : ℂ}
    {A B : ℂ →L[ℝ] (Fin 3 → ℝ)}
    (dφ : HasFDerivAt (Y∘φ) A z) (dψ : HasFDerivAt (Y∘ψ) B w)
    (equal : Y (φ z)=Y (ψ w)) :
    ¬ Function.Surjective (A.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)-
      B.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) := by
  have same : φ z=ψ w := embedded.injective equal
  let e := chartAt ℂ (φ z)
  obtain ⟨D,_,factorD⟩ := embedded_surface_parameter_chart_derivative embedded (regular (φ z))
    (mem_chart_source ℂ (φ z)) dφ
  have inside : ψ w∈e.source := by rw [← same]; exact mem_chart_source ℂ (φ z)
  obtain ⟨H,_,factorH⟩ := embedded_surface_parameter_chart_derivative embedded (regular (φ z)) inside dψ
  have factorH' : (fderiv ℝ (Y∘e.symm) (e (φ z))).comp H=B := by
    change (fderiv ℝ (Y∘e.symm) (e (ψ w))).comp H=B at factorH
    rw [← same] at factorH
    exact factorH
  let L := fderiv ℝ (Y∘e.symm) (e (φ z))
  intro onto
  have surjL : Function.Surjective L := by
    intro y
    obtain ⟨⟨u,v⟩,eq⟩ := onto y
    refine ⟨D u-H v,?_⟩
    have first : L (D u)=A u := congrArg (fun K : ℂ→L[ℝ] (Fin 3→ℝ) => K u) factorD
    have second : L (H v)=B v := congrArg (fun K : ℂ→L[ℝ] (Fin 3→ℝ) => K v) factorH'
    rw [map_sub,first,second]
    exact eq
  have dim := LinearMap.finrank_le_finrank_of_surjective (f:=L.toLinearMap) surjL
  norm_num at dim

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.embedded_parameter_difference_not_surjective
