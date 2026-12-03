import TwoAxisHelicoid.HarmonicChartUnitNormal
import TwoAxisHelicoid.EuclideanUnitChartNormal
namespace TwoAxisHelicoid.Paper
open Complex Matrix Set Filter Topology Function
open scoped Topology Manifold ContDiff
noncomputable section

/-- The true positive unit normal induces the complex quarter turn on the
tangent plane of a regular harmonic conformal chart. -/
theorem harmonic_chart_cross_normal_action {X:ℂ→Fin 3→ℝ} {z:ℂ} (an:AnalyticAt ℝ X z)
    (conf:ConformalCoordinateDerivatives X z) (rank:Injective (fderiv ℝ X z)) (v:ℂ):
    harmonicChartNormal X z ⨯₃ fderiv ℝ X z v=fderiv ℝ X z (I*v):=by
  let D:=fderiv ℝ X z
  let a:=D 1
  let b:=D I
  let n:=harmonicChartNormal X z
  let m:=a ⬝ᵥ a
  obtain ⟨_,pos,equal,orth,_,_,_,_⟩:=harmonicChartNormal_data an conf rank
  change 0<m at pos
  change m=b ⬝ᵥ b at equal
  change a ⬝ᵥ b=0 at orth
  have ba:b ⬝ᵥ a=0:=(dotProduct_comm _ _).trans orth
  have form:n=m⁻¹ • (a ⨯₃ b):=rfl
  have first:n ⨯₃ a=b:=by
    rw [form,LinearMap.map_smul_of_tower,LinearMap.smul_apply,cross_cross_eq_smul_sub_smul,ba,zero_smul,sub_zero,smul_smul]
    rw [show a ⬝ᵥ a=m from rfl,inv_mul_cancel₀ pos.ne',one_smul]
  have second:n ⨯₃ b= -a:=by
    rw [form,LinearMap.map_smul_of_tower,LinearMap.smul_apply,cross_cross_eq_smul_sub_smul,orth,zero_smul,zero_sub,
      ← equal,smul_neg,smul_smul,inv_mul_cancel₀ pos.ne',one_smul]
  change n ⨯₃ D v=D (I*v)
  rw [real_linear_complex_expansion D v,real_linear_complex_expansion D (I*v)]
  change n ⨯₃ (v.re • a + v.im • b)=(I*v).re • a + (I*v).im • b
  rw [map_add,map_smul,map_smul,first,second]
  simp only [I_mul_re,I_mul_im,neg_smul,smul_neg,add_comm]

end
end TwoAxisHelicoid.Paper
