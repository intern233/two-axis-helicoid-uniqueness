import TwoAxisHelicoid.PaperTheActualSignedAngularDerivativeOfEveryShallowPhysicalMinimalLogarithmicGraphSatisfiesTheScaleInvariantInteriorHarnackBoundAboveEveryLocalFloor
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped Topology ContDiff
def angularVelocityHarnackBound:ℝ:=max 2 minimalGraphSeparationHarnackConstant
def angularVelocityOscillationFactor:ℝ:=1-(angularVelocityHarnackBound)⁻¹
theorem actual_angular_velocity_oscillation_factor_belongs_to_the_open_unit_interval:
    angularVelocityOscillationFactor∈Ioo (0:ℝ) 1:=by
  have bound:(2:ℝ)≤angularVelocityHarnackBound:=le_max_left _ _
  have pos:0<angularVelocityHarnackBound:=by linarith
  unfold angularVelocityOscillationFactor
  have inv:0<angularVelocityHarnackBound⁻¹:=inv_pos.mpr pos
  constructor
  · apply sub_pos.mpr
    rw [inv_lt_one₀ pos];linarith
  · linarith
theorem every_two_sided_angular_velocity_budget_for_a_true_shallow_minimal_graph_shrinks_by_one_universal_factor_on_each_fourfold_smaller_concentric_logarithmic_disk
    (h:ℂ→ℝ)(a:ℂ){R:ℝ}(rp:0<R)(s:ℝ)(su:|s|=1)
    (field:∀z∈ball a R,ContDiffAt ℝ 2 h z ∧ coordinateMeanCurvature (logarithmicGraph h) z=0 ∧ sublinearSepGradSq h z≤Real.exp (2*z.re)/4)
    (l u:ℝ)(bounds:∀z∈ball a R,fderiv ℝ h z (s • I)∈Icc l u):
    ∃l' u':ℝ,l≤l' ∧ u'≤u ∧ u'-l'=angularVelocityOscillationFactor*(u-l) ∧
      ∀z∈ball a (R/4),fderiv ℝ h z (s • I)∈Icc l' u':=by
  let A(z:ℂ):=fderiv ℝ h z (s • I)
  let C:=angularVelocityHarnackBound
  have cp:0<C:=lt_of_lt_of_le (by norm_num : (0:ℝ)<2) (le_max_left _ _)
  have big:minimalGraphSeparationHarnackConstant≤C:=le_max_right _ _
  have atA:A a∈Icc l u:=bounds a (mem_ball_self rp)
  let l':=l+(A a-l)/C
  let u':=u-(u-A a)/C
  refine ⟨l',u',le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr atA.1) cp.le),sub_le_self _ (div_nonneg (sub_nonneg.mpr atA.2) cp.le),?_,?_⟩
  · dsimp only [l',u',angularVelocityOscillationFactor,C]
    ring
  · intro z hz
    have hz':z∈ball a ((R/2)/2):=by rwa [show (R/2)/2=R/4 by ring]
    have atz:A z∈Icc l u:=bounds z (ball_subset_ball (by linarith : R/4≤R) hz)
    have f':∀v∈ball a (2*(R/2)),ContDiffAt ℝ 2 h v ∧ coordinateMeanCurvature (logarithmicGraph h) v=0 ∧ sublinearSepGradSq h v≤Real.exp (2*v.re)/4:=by rwa [show 2*(R/2)=R by ring]
    have aa:=mem_ball_self (x:=a) (show 0<(R/2)/2 by positivity)
    have lb:=the_signed_angular_derivative_of_a_genuine_shallow_physical_minimal_log_graph_satisfies_the_universal_scale_independent_harnack_inequality_above_any_weak_lower_bound h a (half_pos rp) s su l f' (fun v hv=>(bounds v (by rwa [show 2*(R/2)=R by ring] at hv)).1) aa hz'
    have neg(v:ℂ):fderiv ℝ h v ((-s) • I)= -A v:=by simp [A,neg_smul]
    have ub:=the_signed_angular_derivative_of_a_genuine_shallow_physical_minimal_log_graph_satisfies_the_universal_scale_independent_harnack_inequality_above_any_weak_lower_bound h a (half_pos rp) (-s) (by rw [abs_neg,su]) (-u) f' (fun v hv=>by rw [neg];exact neg_le_neg (bounds v (by rwa [show 2*(R/2)=R by ring] at hv)).2) aa hz'
    rw [neg,neg] at ub
    have bl:A a-l≤ C*(A z-l):=lb.trans (mul_le_mul_of_nonneg_right big (sub_nonneg.mpr atz.1))
    have bu:u-A a≤ C*(u-A z):=by
      have t: -A a- -u≤ C*(-A z- -u):=ub.trans (mul_le_mul_of_nonneg_right big (by linarith only [atz.2]))
      linarith
    have lo:(A a-l)/C≤A z-l:=(div_le_iff₀ cp).mpr ((mul_comm C (A z-l)) ▸ bl)
    have hi:(u-A a)/C≤u-A z:=(div_le_iff₀ cp).mpr ((mul_comm C (u-A z)) ▸ bu)
    change l+(A a-l)/C≤A z ∧ A z≤u-(u-A a)/C
    constructor <;> linarith
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_two_sided_angular_velocity_budget_for_a_true_shallow_minimal_graph_shrinks_by_one_universal_factor_on_each_fourfold_smaller_concentric_logarithmic_disk
