import TwoAxisHelicoid.PaperFCSJacobiTestTransfer
import TwoAxisHelicoid.PaperWeightedEntireStablePlane

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Metric Topology InnerProductSpace MeasureTheory
open scoped Topology ContDiff

/-- Express the test integral on the complex plane in ordinary real
Cartesian coordinates. It applies to every potential and every smooth
compactly supported test on the real parameter plane. -/
theorem product_plane_stability_of_complex_tests {V:ℂ→ℝ}
    (stable:∀ f:ℂ→ℝ,ContDiff ℝ ∞ f → HasCompactSupport f →
      0≤∫ z,planeGradientSq f z-V z*(f z)^2)
    (v:ℝ×ℝ→ℝ) (sv:ContDiff ℝ ∞ v) (cv:HasCompactSupport v) :
    0≤planarQuadraticEnergy (fun p=>V (planeComplex p)) v := by
  let f:=v ∘ Complex.equivRealProdCLM
  have sf:ContDiff ℝ ∞ f:=sv.comp Complex.equivRealProdCLM.contDiff
  have cf:HasCompactSupport f:=cv.comp_homeomorph Complex.equivRealProdCLM.toHomeomorph
  have df (z:ℂ): fderiv ℝ f z=(fderiv ℝ v (z.re,z.im)).comp Complex.equivRealProdCLM.toContinuousLinearMap :=
    (((sv.differentiable (by simp)) (z.re,z.im)).hasFDerivAt.comp z Complex.equivRealProdCLM.hasFDerivAt).fderiv
  let P:=fun p:ℝ×ℝ => (fderiv ℝ v p (1,0))^2+(fderiv ℝ v p (0,1))^2-V (planeComplex p)*(v p)^2
  have eq (z:ℂ):planeGradientSq f z-V z*(f z)^2=P (Complex.measurableEquivRealProd z):=by
    have cz:planeComplex (z.re,z.im)=z:=by simp only [planeComplex,mul_comm I,Complex.re_add_im]
    simp only [P,planeGradientSq,planePartial,df,ContinuousLinearMap.comp_apply,
      Complex.measurableEquivRealProd_apply,cz]
    rfl
  have st:=stable f sf cf
  simp_rw [eq] at st
  rw [Complex.volume_preserving_equiv_real_prod.integral_comp' P] at st
  exact st

end TwoAxisHelicoid.Paper
