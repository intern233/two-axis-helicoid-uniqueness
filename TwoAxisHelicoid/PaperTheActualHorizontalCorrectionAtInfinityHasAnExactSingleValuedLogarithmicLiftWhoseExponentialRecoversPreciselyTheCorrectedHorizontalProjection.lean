import TwoAxisHelicoid.PaperACanonicalLogarithmAtEveryMaterialProjectionPointHasGenuineLocalInverseDerivativesAndPreservesTheSignOfEveryActualDiskTransitionJacobian
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- This fixed branch is centered at one. The physical corrected projective base point is its exact exponential. -/
def materialNormalizedLogHorizontalShift (U:ℂ→ℂ)(b:ℂ)(R:ℝ)(z:ℂ):ℂ:=
  -Complex.log (1+(b-U z)/materialHorizontalLogProjection R z)
theorem the_logarithmic_lift_of_the_actual_normalized_horizontal_coordinate_has_exact_exponential_and_small_displacement
    (U:ℂ→ℂ)(b:ℂ){R:ℝ}(rp:0<R)(z:ℂ)
    (small:‖b-U z‖≤‖materialHorizontalLogProjection R z‖/16):
    let q:=materialHorizontalLogProjection R z
    let k:=(b-U z)/q
    let S:=materialNormalizedLogHorizontalShift U b R
    1+k∈Complex.slitPlane ∧ 1/2≤‖1+k‖ ∧ ‖S z‖≤2*‖k‖ ∧ ‖S z‖≤1/8 ∧
      materialHorizontalLogProjection R (z-S z)=q-U z+b:=by
  let q:=materialHorizontalLogProjection R z
  let k:=(b-U z)/q
  let S:=materialNormalizedLogHorizontalShift U b R
  have qp:0<‖q‖:=norm_pos_iff.mpr (mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr rp.ne'))
  have kn:‖k‖≤1/16:=by
    change ‖(b-U z)/q‖≤1/16
    rw [norm_div,div_le_iff₀ qp]
    linarith
  have pos:0<(1+k).re:=by
    rw [Complex.add_re,Complex.one_re]
    linarith [Complex.abs_re_le_norm k,neg_abs_le k.re]
  have slit:1+k∈Complex.slitPlane:=Or.inl pos
  have lb:1/2≤‖1+k‖:=by
    have norm:‖(1:ℂ)‖≤‖1+k‖+‖k‖:=by simpa only [add_sub_cancel_right] using norm_sub_le (1+k) k
    rw [norm_one] at norm
    linarith
  have lk:‖Complex.log (1+k)‖≤2*‖k‖:=by
    have h:=Complex.norm_log_one_add_sub_self_le (show ‖k‖<1 by linarith)
    have rhs:‖k‖^2*(1-‖k‖)⁻¹/2≤‖k‖:=by
      rw [←div_eq_mul_inv,div_div,div_le_iff₀ (by linarith : 0<(1-‖k‖)*2)]
      nlinarith [mul_le_mul_of_nonneg_right kn (norm_nonneg k)]
    have tri:=norm_sub_le_norm_sub_add_norm_sub (Complex.log (1+k)) k 0
    simp only [sub_zero] at tri
    linarith
  have e:materialHorizontalLogProjection R (z-S z)=q-U z+b:=by
    change Complex.exp (z-(-Complex.log (1+k)))*(R:ℂ)=_
    rw [sub_neg_eq_add,Complex.exp_add,Complex.exp_log (norm_pos_iff.mp (by linarith))]
    calc
      _=q*(1+k):=by dsimp only [q,materialHorizontalLogProjection];ring
      _=q-U z+b:=by dsimp only [k];field_simp [norm_pos_iff.mp qp];ring
  have sn:‖S z‖=‖Complex.log (1+k)‖:=norm_neg _
  exact ⟨slit,lb,sn▸lk,by rw [sn];linarith,e⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_logarithmic_lift_of_the_actual_normalized_horizontal_coordinate_has_exact_exponential_and_small_displacement
