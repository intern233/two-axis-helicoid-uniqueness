import TwoAxisHelicoid.PaperPhysicalAssociateLevelVelocity
import TwoAxisHelicoid.RegularGraphCoordinates
import TwoAxisHelicoid.PaperQuadraticOscillatoryRay

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Complex

private theorem equatorial_horizontal_velocity (θ : ℝ) (w : ℂ) :
    spatialGraphProjection 0 1
      (nullRealDerivative (weierstrassTriple (exp ((θ:ℂ)*I)) 1) w) =
      -I * exp ((θ:ℂ)*I) * (w.im:ℂ) := by
  have split : w.re • (1:ℂ) + w.im • I = w := by
    apply Complex.ext <;> simp [Complex.real_smul]
  obtain ⟨dx,dy⟩ := weierstrass_exp_real_tangents ((θ:ℂ)*I)
  conv_lhs => rw [←split,map_add,map_smul,map_smul,dx,dy]
  apply Complex.ext
  · change w.re * logGaussTangentX _ _ 0 + w.im * logGaussTangentY _ _ 0 = _
    simp [logGaussTangentX,logGaussTangentY,Complex.mul_re,Complex.mul_im]
    ring
  · change w.re * logGaussTangentX _ _ 1 + w.im * logGaussTangentY _ _ 1 = _
    simp [logGaussTangentX,logGaussTangentY,Complex.mul_re,Complex.mul_im]
    ring

/-- Along a quadratic anti-Stokes ray the actual horizontal projection of
the immersion remains in a bounded disk. Its height coordinate is allowed to
have an inverse-coordinate analytic correction in any direction. -/
theorem quadratic_gauss_ray_horizontal_bound {p : ℝ → ℂ} {X : ℂ → Fin 3 → ℝ}
    {A : ℝ → ℂ} (an : AnalyticAt ℝ A 0) {a : ℝ} (na : a ≠ 0)
    (heightRay : ∀ᶠ t in atTop, p t=(t:ℂ)*A t⁻¹)
    (measure : ∀ᶠ t in atTop, HasFDerivAt X
      (nullRealDerivative (weierstrassTriple (exp (((a*t^2:ℝ):ℂ)*I)) 1)) (p t)) :
    ∃ C : ℝ, ∀ᶠ t in atTop, ‖spatialGraphProjection 0 1 (X (p t))‖ ≤ C := by
  let V := fun u : ℝ => A u - (u:ℂ)*deriv A u
  have av : AnalyticAt ℝ V 0 := an.sub ((ofRealCLM.analyticAt 0).mul an.deriv)
  let B := fun u : ℝ => -I*((V u).im:ℂ)
  have ab : AnalyticAt ℝ B 0 := analyticAt_const.mul
    ((ofRealCLM.analyticAt _).comp ((imCLM.analyticAt _).comp av))
  apply quadratic_oscillatory_ray_bounded (A:=B) na ab
  have invlim : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have localEq : ∀ᶠ t in atTop, p =ᶠ[𝓝 t] (fun s : ℝ => (s:ℂ)*A s⁻¹) := by
    obtain ⟨R,tail⟩ := eventually_atTop.mp heightRay
    filter_upwards [eventually_gt_atTop R] with t ht
    exact (lt_mem_nhds ht).mono fun s hs => tail s hs.le
  filter_upwards [localEq,invlim.eventually an.eventually_analyticAt,measure,eventually_gt_atTop (0:ℝ)]
    with t eq atA dx pos
  have dp : HasDerivAt p (V t⁻¹) t := by
    apply HasDerivAt.congr_of_eventuallyEq _ eq
    have dA := atA.differentiableAt.hasDerivAt.scomp t (hasDerivAt_inv pos.ne')
    have prod := (Complex.ofRealCLM.hasDerivAt).mul dA
    convert prod using 1
    · rfl
    · dsimp [V]
      push_cast
      field_simp [ofReal_ne_zero.mpr pos.ne']
      ring
  have d := ((spatialGraphProjection 0 1).hasFDerivAt.comp _ dx).comp_hasDerivAt t dp
  apply d.congr_deriv
  rw [ContinuousLinearMap.comp_apply,equatorial_horizontal_velocity]
  dsimp [B]
  ring

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.quadratic_gauss_ray_horizontal_bound
