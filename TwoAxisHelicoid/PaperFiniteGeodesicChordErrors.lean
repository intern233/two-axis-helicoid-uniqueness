import TwoAxisHelicoid.PaperSquaredRadiusCurveConvexity
import Mathlib.Analysis.Calculus.MeanValue
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric
open scoped Topology ContDiff RealInnerProductSpace

set_option backward.isDefEq.respectTransparency false

/-- On a unit parameter interval, a bounded physical acceleration controls
the error in both the transported velocity and the straight chord. -/
theorem physical_curve_velocity_and_chord_errors {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Z:ℝ→E} {B:ℝ}
    (smooth:∀ t∈Icc 0 1,ContDiffAt ℝ 2 Z t)
    (bound:∀ t∈Icc 0 1,‖deriv (deriv Z) t‖≤B) :
    ∀ s∈Icc 0 1,‖deriv Z s-deriv Z 0‖≤B*s ∧
      ‖Z s-(Z 0+s • deriv Z 0)‖≤B*s := by
  have bp:0≤B:=(norm_nonneg _).trans (bound 0 ⟨le_rfl,zero_le_one⟩)
  have v (s:ℝ) (hs:s∈Icc 0 1):‖deriv Z s-deriv Z 0‖≤B*s:=by
    have d (t) (ht:t∈Icc 0 1):HasDerivAt (deriv Z) (deriv (deriv Z) t) t:=
      (((smooth t ht).derivWithin (m:=1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
    simpa only [sub_zero] using norm_image_sub_le_of_norm_deriv_le_segment'
      (fun t ht=>(d t ht).hasDerivWithinAt) (fun t ht=>bound t (Ico_subset_Icc_self ht)) s hs
  intro s hs
  refine ⟨v s hs,?_⟩
  let F:=fun t:ℝ=>Z t-t • deriv Z 0
  have d (t) (ht:t∈Icc 0 1):HasDerivAt F (deriv Z t-deriv Z 0) t:=by
    simpa only [F,Pi.sub_def,id_eq,one_smul] using (((smooth t ht).differentiableAt (by norm_num)).hasDerivAt.sub ((hasDerivAt_id t).smul_const (deriv Z 0)))
  have h:=norm_image_sub_le_of_norm_deriv_le_segment' (fun t ht=>(d t ht).hasDerivWithinAt)
    (fun t ht=>(v t (Ico_subset_Icc_self ht)).trans ((mul_le_mul_of_nonneg_left ht.2.le bp).trans_eq (mul_one B))) s hs
  simpa only [F,zero_smul,sub_zero,show Z s-s • deriv Z 0-Z 0=Z s-(Z 0+s • deriv Z 0) by abel] using h

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.physical_curve_velocity_and_chord_errors
