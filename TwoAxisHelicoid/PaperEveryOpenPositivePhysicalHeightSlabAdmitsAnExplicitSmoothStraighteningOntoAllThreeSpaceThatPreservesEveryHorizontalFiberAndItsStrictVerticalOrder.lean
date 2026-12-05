import TwoAxisHelicoid.PaperAllLowPositiveSheetsOfTheWholePrimarySupportOverAnyRegularClosedFacePathHaveBidirectionalTrueLeafReturnsWithOneCommonThresholdAndStrictTransportOfTheirEntireHeightOrder
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function InnerProductSpace
open scoped RealInnerProductSpace ContDiff Topology

/-- A smooth straightening of a finite open physical slab, with a globally smooth inverse.
Both maps preserve the horizontal projection. The forward coordinate is strictly increasing on every vertical line. -/
theorem every_open_physical_slab_has_a_smooth_vertical_straightening_with_a_globally_smooth_inverse_and_unchanged_horizontal_projection
    {n:E3}(u:‖n‖=1){b:ℝ}(bp:0<b):
    let H:=innerSL ℝ n
    let P:=concentrationPlaneProjection u
    let V:={x:E3|H x∈Ioo (0:ℝ) b}
    ∃F G:E3→E3, (∀x∈V,ContDiffAt ℝ ∞ F x) ∧ ContDiff ℝ ∞ G ∧
      (∀x∈V,G (F x)=x) ∧ (∀y,F (G y)=y ∧ G y∈V) ∧
      (∀x,P (F x)=P x ∧ P (G x)=P x) ∧
      ∀x∈V,∀y∈V,H (F x)<H (F y) ↔ H x<H y:=by
  intro H P V
  let f:=fun t:ℝ=>Real.log (t/(b-t))
  let g:=fun t:ℝ=>b*Real.exp t/(1+Real.exp t)
  have den(t:ℝ):0<1+Real.exp t:=by positivity
  have gin(t:ℝ):g t∈Ioo (0:ℝ) b:=by
    refine ⟨div_pos (mul_pos bp (Real.exp_pos _)) (den t),(div_lt_iff₀ (den t)).mpr ?_⟩
    nlinarith only [bp]
  have dif (t:ℝ):b-g t=b/(1+Real.exp t):=by
    dsimp [g]
    field_simp [ne_of_gt (den t)]
    ring
  have fg (t:ℝ):f (g t)=t:=by
    dsimp only [f]
    rw [dif]
    have eq:g t/(b/(1+Real.exp t))=Real.exp t:=by
      dsimp only [g]
      field_simp [bp.ne',ne_of_gt (den t)]
    rw [eq,Real.log_exp]
  have gf (t:ℝ)(ht:t∈Ioo (0:ℝ) b):g (f t)=t:=by
    have d:=sub_pos.mpr ht.2
    have ep:Real.exp (f t)=t/(b-t):=Real.exp_log (div_pos ht.1 d)
    change b*Real.exp (f t)/(1+Real.exp (f t))=t
    rw [ep]
    have ne:1+t/(b-t)≠0:=(add_pos zero_lt_one (div_pos ht.1 d)).ne'
    apply (div_eq_iff ne).mpr
    field_simp [d.ne']
    ring
  have mono:StrictMonoOn f (Ioo (0:ℝ) b):=by
    intro x hx y hy xy
    apply Real.log_lt_log (div_pos hx.1 (sub_pos.mpr hx.2))
    apply (div_lt_div_iff₀ (sub_pos.mpr hx.2) (sub_pos.mpr hy.2)).mpr
    nlinarith only [mul_lt_mul_of_pos_right xy bp]
  have nn:H n=1:=by change inner ℝ n n=1;rw [real_inner_self_eq_norm_sq,u,one_pow]
  let W:=fun (φ:ℝ→ℝ) (x:E3)=>x+(φ (H x)-H x) • n
  have wh(φ:ℝ→ℝ)(x:E3):H (W φ x)=φ (H x):=by
    simp only [W,H.map_add,H.map_smul,nn,smul_eq_mul,mul_one]
    ring
  have inv(φ ψ:ℝ→ℝ)(x:E3)(eq:ψ (φ (H x))=H x):W ψ (W φ x)=x:=by
    change W φ x+(ψ (H (W φ x))-H (W φ x)) • n=x
    rw [wh,eq]
    change x+(φ (H x)-H x) • n+(H x-φ (H x)) • n=x
    rw [add_assoc,←add_smul,sub_add_sub_cancel,sub_self,zero_smul,add_zero]
  have wp(φ:ℝ→ℝ)(x:E3):P (W φ x)=P x:=by
    change P (x+(φ (H x)-H x) • n)=P x
    rw [P.map_add,P.map_smul,show P n=0 from (concentrationPlaneProjection_properties u).2.1,smul_zero,add_zero]
  refine ⟨W f,W g,?_,?_,fun x hx=>inv f g x (gf _ hx),fun y=>⟨inv g f y (fg _),?_⟩,fun x=>⟨wp f x,wp g x⟩,?_⟩
  · intro x hx
    have t:H x∈Ioo (0:ℝ) b:=hx
    have ch:ContDiffAt ℝ ∞ (fun z=>f (H z)) x:=
      (H.contDiff.contDiffAt.div (contDiffAt_const.sub H.contDiff.contDiffAt) (sub_pos.mpr t.2).ne').log (div_pos t.1 (sub_pos.mpr t.2)).ne'
    exact contDiffAt_id.add ((ch.sub H.contDiff.contDiffAt).smul contDiffAt_const)
  · have ex:ContDiff ℝ ∞ (fun z=>Real.exp (H z)):=Real.contDiff_exp.comp H.contDiff
    have cg:ContDiff ℝ ∞ (fun z=>g (H z)):=(contDiff_const.mul ex).div (contDiff_const.add ex) (fun z=>(den (H z)).ne')
    exact contDiff_id.add ((cg.sub H.contDiff).smul contDiff_const)
  · change H (W g y)∈Ioo (0:ℝ) b
    rw [wh]
    exact gin _
  · intro x hx y hy
    rw [wh,wh]
    exact mono.lt_iff_lt hx hy

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_open_physical_slab_has_a_smooth_vertical_straightening_with_a_globally_smooth_inverse_and_unchanged_horizontal_projection

