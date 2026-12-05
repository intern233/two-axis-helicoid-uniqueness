import TwoAxisHelicoid.AntiholomorphicPunctureGerm
import TwoAxisHelicoid.RealCoefficientSymmetry
import TwoAxisHelicoid.PaperMeromorphicDirections
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function Complex Matrix
open scoped Topology ComplexConjugate Manifold ContDiff Matrix
private theorem merReflection {p:ℂ→ℂ}(h:MeromorphicAt p 0):
    MeromorphicAt (fun z=>conj (p (conj z))) 0:=by
  obtain ⟨n,hn⟩:=h
  refine ⟨n,?_⟩
  simpa only [comp_def,map_zero,sub_zero,smul_eq_mul,map_mul,map_pow,starRingEnd_self_apply] using reflected_analytic_germ hn

/-- The coefficient measured from a real height transforms correctly
under an antiholomorphic reflection in the punctured parameter. Both
real heights and their two genuine derivatives occur explicitly. -/
theorem a_genuine_antiholomorphic_puncture_symmetry_carries_meromorphy_between_measured_real_height_differentials
    {u v:ℂ→ℝ}{a b k:ℂ→ℂ}(ak:AnalyticAt ℂ k 0)(k0:k 0=0)
    (kt:Tendsto k (𝓝[≠](0:ℂ)) (𝓝[≠]0))
    (du:∀ᶠ z in 𝓝[≠](0:ℂ),HasFDerivAt u (realCoefficientDerivative (a z)) z)
    (dv:∀ᶠ z in 𝓝[≠](0:ℂ),HasFDerivAt v (realCoefficientDerivative (b z)) z)
    (same:∀ᶠ z in 𝓝[≠](0:ℂ),u (k z)=v (conj z))
    (ma:MeromorphicAt a 0):MeromorphicAt b 0:=by
  let t:=fun z=>a (k z)*deriv k z
  have ma':MeromorphicAt a (k 0):=k0.symm ▸ ma
  have mt:MeromorphicAt t 0:=(ma'.comp_analyticAt ak).mul ak.deriv.meromorphicAt
  have eq:∀ᶠ z in 𝓝[≠](0:ℂ),t z=conj (b (conj z)):=by
    filter_upwards [kt.eventually du,conjugation_tendsto_punctured_origin.eventually dv,
      punctured_germ_eventually_local same,ak.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with z da db loc dk
    have left:=da.comp z (dk.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
    have right:=db.comp z Complex.conjCLE.toContinuousLinearMap.hasFDerivAt
    have shared:=left.unique (right.congr_of_eventuallyEq loc)
    rw [realCoefficientDerivative_conjugation] at shared
    apply realCoefficientDerivative_injective
    calc
      realCoefficientDerivative (t z)=_:=?_ 
      _=realCoefficientDerivative (conj (b (conj z))):=shared
    ext w
    change (w*(a (k z)*deriv k z)).re=((w*deriv k z)*a (k z)).re
    congr 1
    ring
  apply (merReflection mt).congr
  filter_upwards [conjugation_tendsto_punctured_origin.eventually eq] with z e
  simpa only [starRingEnd_self_apply] using congrArg conj e

/-- Dotting the true null differential with a real direction gives the
actual real derivative of the physical coordinate in that direction. -/
theorem the_actual_directional_cartesian_projection_has_real_derivative_of_its_measured_null_coefficient
    {Y:ℂ→Fin 3→ℝ}{z:ℂ}(d:DifferentiableAt ℝ Y z)(e:Fin 3→ℝ):
    HasFDerivAt (fun w=>e ⬝ᵥ Y w)
      (realCoefficientDerivative ((fun j=>(e j:ℂ)) ⬝ᵥ immersionComplexCoefficient Y z)) z:=by
  let L:(Fin 3→ℝ)→L[ℝ]ℝ:=∑j,e j • (ContinuousLinearMap.proj j)
  have der:=L.hasFDerivAt.comp z (immersionComplexCoefficient_hasFDerivAt d)
  have eval(v:Fin 3→ℝ):L v=e ⬝ᵥ v:=by simp [L,dotProduct,Fin.sum_univ_three]
  have same:(L ∘ Y)=(fun w=>e ⬝ᵥ Y w):=funext (fun w=>eval (Y w))
  rw [same] at der
  convert der using 1
  ext w
  change (w*((fun j=>(e j:ℂ)) ⬝ᵥ immersionComplexCoefficient Y z)).re=L (nullRealDerivative _ w)
  rw [eval]
  simp [vec3_dotProduct,Complex.mul_re,Complex.mul_im]
  ring
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_genuine_antiholomorphic_puncture_symmetry_carries_meromorphy_between_measured_real_height_differentials
#print axioms TwoAxisHelicoid.Paper.the_actual_directional_cartesian_projection_has_real_derivative_of_its_measured_null_coefficient
