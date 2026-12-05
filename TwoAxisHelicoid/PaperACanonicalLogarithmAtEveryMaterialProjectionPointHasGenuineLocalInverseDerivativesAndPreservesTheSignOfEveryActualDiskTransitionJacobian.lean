import TwoAxisHelicoid.PaperOnEachActualCartesianGraphTheTwoGlobalHolomorphicHorizontalComponentsHaveComplementaryDifferentialsDeterminedByTheTrueCartesianHeightGradient
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace
open scoped Topology RealInnerProductSpace
def materialHorizontalLogProjection (R:ℝ)(z:ℂ):ℂ:=Complex.exp z*(R:ℂ)
def materialHorizontalLogInverse (R:ℝ)(z t:ℂ):ℂ:=z+Complex.log (t/materialHorizontalLogProjection R z)
def materialHorizontalDiskDet (V:ℂ→L[ℝ]ℂ):ℝ:=(V 1).re*(V I).im-(V 1).im*(V I).re
def materialCartesianSlopeOfLogHeight (h:ℂ→ℝ)(R:ℝ)(z:ℂ):ℂ:=
  ⟨fderiv ℝ (h∘materialHorizontalLogInverse R z) (materialHorizontalLogProjection R z) 1,
   fderiv ℝ (h∘materialHorizontalLogInverse R z) (materialHorizontalLogProjection R z) I⟩
theorem the_true_logarithmic_horizontal_projection_has_a_canonical_two_sided_inverse_germ_and_cartesian_derivative
    {R:ℝ}(rp:0<R)(z:ℂ):
    let E:=materialHorizontalLogProjection R
    let Q:=materialHorizontalLogInverse R z
    let q:=E z
    q≠0 ∧ Q q=z ∧ HasDerivAt E q z ∧ HasDerivAt Q q⁻¹ q ∧
      ((E∘Q)=ᶠ[𝓝 q] id) ∧ ((Q∘E)=ᶠ[𝓝 z] id):=by
  let E:=materialHorizontalLogProjection R
  let Q:=materialHorizontalLogInverse R z
  let q:=E z
  have qn:q≠0:=mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr rp.ne')
  have ok:Q q=z:=by simp [Q,materialHorizontalLogInverse,q,E,qn]
  have e:HasDerivAt E q z:=(Complex.hasDerivAt_exp z).mul_const _
  have l:HasDerivAt Q q⁻¹ q:=by
    let S(t:ℂ):ℂ:=t/q
    have d:HasDerivAt S (1/q) q:=(hasDerivAt_id' q).div_const q
    have hd:HasDerivAt Complex.log 1 (S q):=by change HasDerivAt Complex.log 1 (q/q);rw [div_self qn];simpa using Complex.hasDerivAt_log (z:=1) (by simp)
    change HasDerivAt (fun t:ℂ=>z+Complex.log (t/q)) q⁻¹ q
    simpa only [S,one_mul,one_div,Function.comp_def] using (hd.comp q d).const_add z
  refine ⟨qn,ok,e,l,?_,?_⟩
  · filter_upwards [eventually_ne_nhds qn] with t ht
    change Complex.exp (z+Complex.log (t/q))*(R:ℂ)=t
    rw [Complex.exp_add,Complex.exp_log (div_ne_zero ht qn)]
    change Complex.exp z*(t/q)*(R:ℂ)=t
    calc
      _=t/q*q:=by dsimp only [q,E,materialHorizontalLogProjection];ring
      _=t:=by field_simp
  · have small:∀ᶠt in 𝓝 z,(t-z).im∈Ioo (-Real.pi) Real.pi:=by
      have tm:Tendsto (fun t:ℂ=>(t-z).im) (𝓝 z) (𝓝 0):=by
        simpa only [Function.comp_def,id_eq,sub_self,Complex.zero_im] using Complex.continuous_im.continuousAt.tendsto.comp ((tendsto_id (x:=𝓝 z)).sub_const z)
      exact tm (Ioo_mem_nhds (show -Real.pi<0 by linarith [Real.pi_pos]) Real.pi_pos)
    filter_upwards [small] with t ht
    change z+Complex.log (E t/q)=t
    have eq:E t/q=Complex.exp (t-z):=by
      rw [Complex.exp_sub];dsimp only [E,q,materialHorizontalLogProjection];field_simp [rp.ne']
    rw [eq,Complex.log_exp ht.1 ht.2.le]
    abel
/-- Pullback of a real disk parameter through this logarithmic branch has strictly positive determinant multiplier. The physical orientation branch therefore persists exactly in the unwrapped coordinates. -/
theorem the_true_cartesian_inverse_of_log_projection_multiplies_an_actual_real_disk_jacobian_by_a_strictly_positive_norm_square
    (G:ℂ→ℂ){R:ℝ}(rp:0<R)(z:ℂ)(dg:DifferentiableAt ℝ G z):
    let q:=materialHorizontalLogProjection R z
    let V:=fderiv ℝ G z
    let A:=fderiv ℝ (G∘materialHorizontalLogInverse R z) q
    materialHorizontalDiskDet A=materialHorizontalDiskDet V*‖q⁻¹‖^2:=by
  let q:=materialHorizontalLogProjection R z
  let Q:=materialHorizontalLogInverse R z
  let V:=fderiv ℝ G z
  obtain ⟨qn,ok,_,l,_,_⟩:=the_true_logarithmic_horizontal_projection_has_a_canonical_two_sided_inverse_germ_and_cartesian_derivative rp z
  have d:HasFDerivAt G V (Q q):=by have oe:Q q=z:=ok;rw [oe];exact dg.hasFDerivAt
  have app(v:ℂ):fderiv ℝ (G∘Q) q v=V (v*q⁻¹):=by rw [(d.comp q (l.hasFDerivAt.restrictScalars ℝ)).fderiv];rfl
  have co(v:ℂ):V v=v.re • V 1+v.im • V I:=by
    have vw:v=v.re • (1:ℂ)+v.im • I:=by apply Complex.ext <;>simp
    conv_lhs=>rw [vw,map_add,map_smul,map_smul]
  change materialHorizontalDiskDet (fderiv ℝ (G∘Q) q)=materialHorizontalDiskDet V*‖q⁻¹‖^2
  simp only [materialHorizontalDiskDet,app,one_mul,Complex.sq_norm,Complex.normSq_apply]
  rw [co (q⁻¹),co (I*q⁻¹)]
  simp [Complex.mul_re,Complex.mul_im,Complex.real_smul]
  ring
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_true_logarithmic_horizontal_projection_has_a_canonical_two_sided_inverse_germ_and_cartesian_derivative
#print axioms TwoAxisHelicoid.Paper.the_true_cartesian_inverse_of_log_projection_multiplies_an_actual_real_disk_jacobian_by_a_strictly_positive_norm_square
