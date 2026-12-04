import TwoAxisHelicoid.PaperQuadraticGaussHorizontalDisplacement
import Mathlib.Analysis.Calculus.Deriv.Slope

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Complex

/-- A vertical leading complex height gives bounded physical height along
the ray. Reciprocals of the very same height values tend to the puncture. -/
theorem vertical_polar_ray_height_limit {p A : ℝ → ℂ} (an : AnalyticAt ℝ A 0)
    (nonzero : A 0 ≠ 0) (vert : (A 0).re=0)
    (form : ∀ᶠ t in atTop, p t = (t:ℂ)*A t⁻¹) :
    Tendsto (fun t => (p t)⁻¹) atTop (𝓝[≠] (0:ℂ)) ∧
    Tendsto (fun t => (p t).re) atTop (𝓝 (deriv A 0).re) := by
  have small : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have unit := an.continuousAt.tendsto.comp small
  have rc : Tendsto (fun t : ℝ => ((t⁻¹:ℝ):ℂ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using continuous_ofReal.continuousAt.tendsto.comp small
  have nz : ∀ᶠ t : ℝ in atTop, t ≠ 0 := (eventually_gt_atTop (0:ℝ)).mono fun _ h => h.ne'
  have punct : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝[≠] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨small,nz.mono fun _ h => inv_ne_zero h⟩
  constructor
  · apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have lim := rc.mul (unit.inv₀ nonzero)
      simp only [zero_mul] at lim
      apply lim.congr'
      filter_upwards [form] with t eq
      simp [eq,mul_comm]
    · filter_upwards [form,nz,unit.eventually_ne nonzero] with t eq ne nA
      exact inv_ne_zero (eq ▸ mul_ne_zero (ofReal_ne_zero.mpr ne) nA)
  · have lim := (continuous_re.continuousAt.tendsto.comp
      (an.differentiableAt.hasDerivAt.tendsto_slope.comp punct))
    apply lim.congr'
    filter_upwards [form] with t eq
    simp [Function.comp_def,slope_def_module,Complex.real_smul,eq,Complex.mul_re,vert]

/-- Properness rules out the exceptional vertical quadratic unit-Gauss
ray through its actual horizontal projection and height. -/
theorem proper_height_exterior_excludes_vertical_quadratic_ray
    {p A : ℝ → ℂ} {X : ℂ → Fin 3 → ℝ} (an : AnalyticAt ℝ A 0)
    (nz : A 0 ≠ 0) (vert : (A 0).re=0) (form : ∀ᶠ t in atTop, p t = (t:ℂ)*A t⁻¹)
    {a : ℝ} (na : a ≠ 0)
    (measure : ∀ᶠ t in atTop, HasFDerivAt X
      (nullRealDerivative (weierstrassTriple (exp (((a*t^2:ℝ):ℂ)*I)) 1)) (p t))
    (height : ∀ᶠ t in atTop, X (p t) 2 = (p t).re)
    (escape : Tendsto (fun z : ℂ => ‖X z⁻¹‖) (𝓝[≠] (0:ℂ)) atTop) : False := by
  obtain ⟨inverse,hlim⟩ := vertical_polar_ray_height_limit an nz vert form
  obtain ⟨H,horiz⟩ := quadratic_gauss_ray_horizontal_bound an na form measure
  let C := max 0 (max H (‖(deriv A 0).re‖+1))
  have far : ∀ᶠ t in atTop, C < ‖X (p t)‖ := by
    simpa [Function.comp_def] using (escape.comp inverse).eventually_gt_atTop C
  obtain ⟨t,large,xy,z,zh⟩ := (far.and (horiz.and
    (height.and (hlim.norm.eventually_lt_const (lt_add_one ‖(deriv A 0).re‖))))).exists
  apply large.not_ge
  apply (pi_norm_le_iff_of_nonneg (le_max_left 0 _)).mpr
  intro j
  have hC : H ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have vC : ‖(deriv A 0).re‖+1 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  fin_cases j
  · exact (abs_re_le_norm (spatialGraphProjection 0 1 (X (p t)))).trans (xy.trans hC)
  · exact (abs_im_le_norm (spatialGraphProjection 0 1 (X (p t)))).trans (xy.trans hC)
  · change ‖X (p t) 2‖ ≤ C
    rw [z]
    exact zh.le.trans vC

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.vertical_polar_ray_height_limit
#print axioms TwoAxisHelicoid.Paper.proper_height_exterior_excludes_vertical_quadratic_ray
