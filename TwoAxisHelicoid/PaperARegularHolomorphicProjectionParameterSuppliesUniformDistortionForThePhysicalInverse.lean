import TwoAxisHelicoid.PaperLogProjectionDiskDistortion
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology ContDiff
/-- The condition number of the actual projection controls its inverse also in any regular holomorphic parameter. -/
theorem every_regular_holomorphic_projection_parameter_gives_the_same_distortion_bound_for_an_actual_section
    {Y G F:ℂ→ℂ}{z:ℂ}(hf:AnalyticAt ℂ F z)(hn:deriv F z≠0)(cont:ContinuousAt G z)
    (smooth:ContDiffAt ℝ ∞ Y (G z)) {lam:ℝ}(lp:0<lam)
    (bd:∀v:ℂ,(lam/2)*‖v‖≤‖fderiv ℝ Y (G z) v‖ ∧ ‖fderiv ℝ Y (G z) v‖≤lam*‖v‖)
    (eq:Y ∘ G=ᶠ[𝓝 z] F) :
    ContDiffAt ℝ ∞ G z ∧ Injective (fderiv ℝ G z) ∧
      ∀v:ℂ,‖fderiv ℝ G z v‖^2≤4*|(fderiv ℝ G z).det| *‖v‖^2:=by
  let D:=fderiv ℝ Y (G z)
  let A:=fderiv ℝ G z
  have DI:Injective D:=by
    intro u v e
    have h:=(bd (u-v)).1
    change lam/2*‖u-v‖≤‖D (u-v)‖ at h
    rw [map_sub,e,sub_self,norm_zero] at h
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right h (half_pos lp)) (norm_nonneg _)))
  have sc:ContDiffAt ℝ ∞ F z:=(hf.contDiffAt (n:=∞)).restrict_scalars ℝ
  have sg:=contDiffAt_of_comp_immersion smooth DI cont (sc.congr_of_eventuallyEq eq)
  have cg:=hf.differentiableAt.hasDerivAt
  have de:(fderiv ℝ (Y ∘ G) z)=D.comp A:=fderiv_comp z (smooth.differentiableAt (by simp)) (sg.differentiableAt (by simp))
  have val(v:ℂ):D (A v)=v*(deriv F z):=by
    change (D.comp A) v=_
    rw [←de,eq.fderiv_eq,(cg.hasFDerivAt.restrictScalars ℝ).fderiv]
    rfl
  have cn:0<‖deriv F z‖:=norm_pos_iff.mpr hn
  have ai:Injective A:=by
    intro v w e
    have eqD:=congrArg D e
    rw [val,val] at eqD
    exact mul_right_cancel₀ (norm_pos_iff.mp cn) eqD
  refine ⟨sg,ai,?_⟩
  intro v
  apply directional_distortion_of_conformal_bounds A (m:=lam^2) (c:=‖deriv F z‖^2) (sq_pos_of_pos lp) _ v
  intro w
  have b:=bd (A w)
  change lam/2*‖A w‖≤‖D (A w)‖ ∧ ‖D (A w)‖≤lam*‖A w‖ at b
  rw [val,norm_mul] at b
  have lb:=(sq_le_sq₀ (mul_nonneg (half_pos lp).le (norm_nonneg _)) (mul_nonneg (norm_nonneg _) cn.le)).mpr b.1
  have ub:=(sq_le_sq₀ (mul_nonneg (norm_nonneg _) cn.le) (mul_nonneg lp.le (norm_nonneg _))).mpr b.2
  constructor <;> nlinarith [mul_nonneg (sq_nonneg lam) (sq_nonneg ‖A w‖)]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_regular_holomorphic_projection_parameter_gives_the_same_distortion_bound_for_an_actual_section
