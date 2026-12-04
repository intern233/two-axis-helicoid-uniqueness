import TwoAxisHelicoid.PaperTransverseLeafProjection
import TwoAxisHelicoid.PaperUniformBoundedDiskDistortion
import TwoAxisHelicoid.PlaneMetricDirectionalDistortion
import TwoAxisHelicoid.SmoothImmersionLeftInverse

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology ContDiff

/-- Distortion of the inverse to a projected immersion in an exponential
coordinate. Only the two pointwise singular-value bounds for the
physical projection are needed. -/
theorem logarithmic_projection_section_bounded_distortion
    {Y G:ℂ→ℂ}{z p:ℂ}(pn:p≠0)(cont:ContinuousAt G z)
    (smooth:ContDiffAt ℝ ∞ Y (G z)) {lam:ℝ}(lp:0<lam)
    (bd:∀v:ℂ,(lam/2)*‖v‖≤‖fderiv ℝ Y (G z) v‖ ∧ ‖fderiv ℝ Y (G z) v‖≤lam*‖v‖)
    (eq:Y ∘ G=ᶠ[𝓝 z] fun v=>Complex.exp v*p) :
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
  have sc:ContDiffAt ℝ ∞ (fun v:ℂ=>Complex.exp v*p) z:=by fun_prop
  have sg:=contDiffAt_of_comp_immersion smooth DI cont (sc.congr_of_eventuallyEq eq)
  have cg:HasDerivAt (fun v:ℂ=>Complex.exp v*p) (Complex.exp z*p) z:=(Complex.hasDerivAt_exp z).mul_const _
  have de:(fderiv ℝ (Y ∘ G) z)=D.comp A:=fderiv_comp z (smooth.differentiableAt (by simp)) (sg.differentiableAt (by simp))
  have val(v:ℂ):D (A v)=v*(Complex.exp z*p):=by
    change (D.comp A) v=_
    rw [←de,eq.fderiv_eq,(cg.hasFDerivAt.restrictScalars ℝ).fderiv]
    rfl
  have cn:0<‖Complex.exp z*p‖:=norm_pos_iff.mpr (mul_ne_zero (Complex.exp_ne_zero _) pn)
  have ai:Injective A:=by
    intro v w e
    have eqD:=congrArg D e
    rw [val,val] at eqD
    exact mul_right_cancel₀ (norm_pos_iff.mp cn) eqD
  refine ⟨sg,ai,?_⟩
  intro v
  apply directional_distortion_of_conformal_bounds A (m:=lam^2) (c:=‖Complex.exp z*p‖^2) (sq_pos_of_pos lp) _ v
  intro w
  have b:=bd (A w)
  change lam/2*‖A w‖≤‖D (A w)‖ ∧ ‖D (A w)‖≤lam*‖A w‖ at b
  rw [val,norm_mul] at b
  have lb:=(sq_le_sq₀ (mul_nonneg (half_pos lp).le (norm_nonneg _)) (mul_nonneg (norm_nonneg _) cn.le)).mpr b.1
  have ub:=(sq_le_sq₀ (mul_nonneg (norm_nonneg _) cn.le) (mul_nonneg lp.le (norm_nonneg _))).mpr b.2
  constructor <;> nlinarith [mul_nonneg (sq_nonneg lam) (sq_nonneg ‖A w‖)]

/-- An injective smooth local parametrization with nonsingular derivative
on an open set is exactly the forward map of an open partial homeomorphism
with that source. -/
theorem regular_injective_planar_chart {G:ℂ→ℂ}{U:Set ℂ} (op:IsOpen U)
    (sm:∀z∈U,ContDiffAt ℝ ∞ G z)(di:∀z∈U,Injective (fderiv ℝ G z))(inj:InjOn G U):
    ∃e:OpenPartialHomeomorph ℂ ℂ,e.source=U ∧ (e:ℂ→ℂ)=G:=by
  classical
  have loc:IsLocalHomeomorphOn G U:=IsLocalHomeomorphOn.mk G U fun z hz=>by
    let D:=fderiv ℝ G z
    let L:ℂ≃L[ℝ]ℂ:=(LinearEquiv.ofBijective D.toLinearMap
      ⟨di z hz,LinearMap.surjective_of_injective (f:=D.toLinearMap) (di z hz)⟩).toContinuousLinearEquiv
    have d:HasStrictFDerivAt G (L:ℂ→L[ℝ]ℂ) z:=(sm z hz).hasStrictFDerivAt (by simp)
    exact ⟨d.toOpenPartialHomeomorph G,d.mem_toOpenPartialHomeomorph_source,fun _ _=>rfl⟩
  let e:=OpenPartialHomeomorph.ofContinuousOpenRestrict inj.toPartialEquiv loc.continuousOn
    (local_homeomorph_on_open_domain op loc).isOpenMap op
  exact ⟨e,rfl,rfl⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.logarithmic_projection_section_bounded_distortion
#print axioms TwoAxisHelicoid.Paper.regular_injective_planar_chart
