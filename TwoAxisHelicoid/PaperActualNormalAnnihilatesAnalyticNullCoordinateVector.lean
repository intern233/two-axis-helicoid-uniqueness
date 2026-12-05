import TwoAxisHelicoid.PaperActualChartWeierstrass
import TwoAxisHelicoid.PaperGeometricUnitNormalCore
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Topology Metric
open scoped Topology Manifold ContDiff RealInnerProductSpace

/-- On every maximal chart the actual complex coordinate tangent is
nonzero, null and annihilated by the genuine Euclidean unit normal. -/
theorem actual_maximal_chart_has_analytic_orthogonal_null_coordinates {M:Set E3}
    (surface:IsEmbeddedMinimalPuncturedTorus M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (induced:IsComplexStructureOf M N S) :
    letI:=S
    ∀ c∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M, ∀z∈c.target,
    let Y:ℂ→Fin 3→ℝ:=(fun x:M=>WithLp.ofLp (x:E3)) ∘ c.symm
    let C:=immersionComplexCoefficient Y
    (∀i,AnalyticAt ℂ (fun w=>C w i) z) ∧ C z≠0 ∧ (∑i,C z i^2)=0 ∧
      (∑i,((N (c.symm z:E3) i):ℂ)*C z i)=0 ∧
      ∀i, HasFDerivAt (fun w=>Y w i) (realCoefficientDerivative (C z i)) z := by
  let _:=S
  let _:=induced.1
  intro c hc z hz Y C
  have charts : ∀ d∈atlas ℂ M,HarmonicImmersionChart (fun x:M=>WithLp.ofLp (x:E3)) d := by
    intro d hd w hw
    obtain ⟨reg,harm⟩ := paper_induced_atlas_harmonic surface induced normal.continuous normal.unit d hd
    exact ⟨fun i=>(harm w hw).1.comp_CLM (ContinuousLinearMap.proj i),(harm w hw).2,(reg w hw).2⟩
  obtain ⟨harm,conf,reg⟩:=harmonic_immersion_chart_maximal charts hc z hz
  have diff : DifferentiableAt ℝ Y z:=(analyticAt_pi_iff.mpr fun j=>_root_.HarmonicAt.analyticAt (harm j)).differentiableAt
  have null:=immersionComplexCoefficient_null conf
  refine ⟨fun i=>scalarComplexCoefficient_analyticAt (harm i),immersionComplexCoefficient_regular diff reg,
    by simpa only [Fin.sum_univ_three,ComplexNull] using! null,?_,?_⟩
  · let D:=fderiv ℝ (coordinateToEuclidean ∘ Y) z
    have df:=coordinateToEuclidean.hasFDerivAt.comp z diff.hasFDerivAt
    have orth(v:ℂ):inner ℝ (D v) (N (c.symm z:E3))=0:=by
      apply normal.perpendicular (coordinateToEuclidean ∘ Y) z D _ _ v
      · exact df.differentiableAt.hasFDerivAt
      · exact Eventually.of_forall fun w=>(c.symm w).property
    have coeff(j:Fin 3):C z j=(D 1 j:ℂ)-I*(D I j:ℂ):=by
      have hj:=((ContinuousLinearMap.proj j : (Fin 3→ℝ) →L[ℝ] ℝ).hasFDerivAt.comp z diff.hasFDerivAt).fderiv
      change fderiv ℝ (fun w=>Y w j) z=(ContinuousLinearMap.proj j).comp (fderiv ℝ Y z) at hj
      change scalarComplexCoefficient (fun w=>Y w j) z=_
      unfold scalarComplexCoefficient
      rw [hj]
      dsimp only [D]
      rw [df.fderiv]
      rfl
    have h1:=orth 1
    have hI:=orth I
    simp only [PiLp.inner_apply,Real.inner_apply] at h1 hI
    apply Complex.ext
    · simpa [coeff,Complex.mul_re,mul_comm] using! h1
    · simp only [coeff,Complex.im_sum,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
        Complex.sub_im,Complex.I_re,Complex.I_im,zero_mul,one_mul,mul_zero,add_zero,zero_add,zero_sub,
        mul_neg,Finset.sum_neg_distrib,Complex.zero_im]
      exact neg_eq_zero.mpr (by simpa only [mul_comm] using hI)
  · intro i
    exact scalarComplexCoefficient_hasFDerivAt (((ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ).differentiableAt).comp z diff)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actual_maximal_chart_has_analytic_orthogonal_null_coordinates
