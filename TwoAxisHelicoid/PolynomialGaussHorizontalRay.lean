import TwoAxisHelicoid.OscillatoryPowerPrimitive
import TwoAxisHelicoid.PolynomialPolarSpirals

namespace TwoAxisHelicoid
open Complex Set Filter Topology
open scoped ComplexConjugate Topology

private theorem pure_exponential_conj {μ : ℂ} (imag : μ.re=0) (t : ℝ) :
    conj (exp (μ*(t:ℂ)))=(exp (μ*(t:ℂ)))⁻¹ := by
  have cm : conj μ= -μ := Complex.ext (by simp [imag]) (by simp)
  rw [←exp_conj,←exp_neg]
  simp only [map_mul,conj_ofReal,cm,neg_mul]

/-- For a true horizontal section, even the reciprocal Gauss term has
the same unit complex frequency. With nonzero polynomial growth the
measured position escapes and the angular speed tends to the imaginary
part of the exponent. -/
theorem positive_polynomial_gauss_ray {W : ℝ → ℂ} (n : ℕ) (pn : 0<n)
    {μ v : ℂ} (imag : μ.re=0) (nz : μ≠0) (vn : v≠0) (pure : conj v= -v)
    {b : ℝ → ℂ} (db : DifferentiableAt ℝ b 0) (bn : b 0≠0)
    (speed : ∀ᶠ t in atTop, let g := exponentialPowerRay (n:ℤ) μ t*b t⁻¹
      HasDerivAt W ((conj (v/g)-v*g)/2) t) :
    Nonempty (MeasuredAngularRay W μ.im) := by
  let A (s : ℝ) := (-v/2)*(b s+(s:ℂ)^(2*n)*(conj (b s))⁻¹)
  have dc : DifferentiableAt ℝ (fun s => conj (b s)) 0 :=
    Complex.conjCLE.differentiableAt.comp 0 db
  have ds : DifferentiableAt ℝ (fun s : ℝ => (s:ℂ)) 0 := Complex.ofRealCLM.differentiableAt
  have da : DifferentiableAt ℝ A 0 := (db.add ((ds.pow _).mul (dc.inv ((map_ne_zero conj).mpr bn)))).const_mul _
  have twop : 0<2*n := by omega
  have A0 : A 0=(-v/2)*b 0 := by simp [A,zero_pow twop.ne']
  have an : A 0≠0 := A0 ▸ mul_ne_zero (div_ne_zero (neg_ne_zero.mpr vn) (by norm_num)) bn
  let U := exponentialPowerRay (n:ℤ) μ
  have non (t : ℝ) (hp : 0<t) : U t≠0 := mul_ne_zero
    (ofReal_ne_zero.mpr (zpow_ne_zero _ hp.ne')) (exp_ne_zero _)
  have d : ∀ᶠ t in atTop, HasDerivAt W (U t*A t⁻¹) t := by
    filter_upwards [speed,eventually_gt_atTop (0:ℝ)] with t measured ht
    change HasDerivAt W ((conj (v/(U t*b t⁻¹))-v*(U t*b t⁻¹))/2) t at measured
    convert measured using 1
    simp only [A,U,exponentialPowerRay,zpow_natCast,ofReal_pow,ofReal_inv,
      div_eq_mul_inv,map_mul,map_inv₀,conj_ofReal,map_pow,pure,
      pure_exponential_conj imag,mul_inv_rev,inv_inv]
    rw [show 2*n=n+n from by omega,pow_add,inv_pow]
    have p : (t:ℂ)^n≠0 := pow_ne_zero _ (ofReal_ne_zero.mpr ht.ne')
    field_simp [p]
    ring
  have pz : (0:ℤ)<n := by exact_mod_cast pn
  have position := oscillatory_power_primitive_ratio (W:=W) (n:ℤ) pz imag nz da.hasDerivAt d
  have limit : Tendsto (fun t : ℝ => A t⁻¹) atTop (𝓝 (A 0)) := da.continuousAt.tendsto.comp tendsto_inv_atTop_zero
  apply oscillatory_polynomial_polar_ray (n:ℤ) pz imag (div_ne_zero an nz) d position
  rw [mul_div_cancel₀ _ nz]
  apply limit.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  change A t⁻¹=U t*A t⁻¹/U t
  field_simp [non t ht]

/-- Negative powers reduce to positive powers by replacing the Gauss
map with its reciprocal conjugate, which gives exactly the same
horizontal Weierstrass velocity along an imaginary parameter ray. -/
theorem signed_polynomial_gauss_ray {W : ℝ → ℂ} (m : ℤ) (nonzero : m≠0)
    {μ v : ℂ} (imag : μ.re=0) (nz : μ≠0) (vn : v≠0) (pure : conj v= -v)
    {b : ℝ → ℂ} (db : DifferentiableAt ℝ b 0) (bn : b 0≠0)
    (speed : ∀ᶠ t in atTop, let g := exponentialPowerRay m μ t*b t⁻¹
      HasDerivAt W ((conj (v/g)-v*g)/2) t) : Nonempty (MeasuredAngularRay W μ.im) := by
  rcases lt_or_gt_of_ne nonzero with neg|pos
  · let n := (-m).toNat
    have ne : (n:ℤ)= -m := Int.toNat_of_nonneg (neg_nonneg.mpr neg.le)
    have np : 0<n := by omega
    let b' := fun s => (conj (b s))⁻¹
    have dn : DifferentiableAt ℝ b' 0 :=
      (Complex.conjCLE.differentiableAt.comp 0 db).inv ((map_ne_zero conj).mpr bn)
    apply positive_polynomial_gauss_ray n np imag nz vn pure dn (inv_ne_zero ((map_ne_zero conj).mpr bn))
    filter_upwards [speed] with t dt
    let g := exponentialPowerRay m μ t*b t⁻¹
    have relation : exponentialPowerRay (n:ℤ) μ t*b' t⁻¹=(conj g)⁻¹ := by
      simp only [g,ne,exponentialPowerRay,zpow_neg,ofReal_inv,b',map_mul,conj_ofReal,
        pure_exponential_conj imag,mul_inv_rev,inv_inv]
      ring
    dsimp only
    rw [relation]
    convert dt using 1
    change (conj (v/(conj g)⁻¹)-v*(conj g)⁻¹)/2=(conj (v/g)-v*g)/2
    simp [div_eq_mul_inv,pure]
    ring
  · have eq : (m.toNat:ℤ)=m := Int.toNat_of_nonneg pos.le
    have p : 0<m.toNat := by omega
    apply positive_polynomial_gauss_ray m.toNat p imag nz vn pure db bn
    simpa only [eq] using speed

end TwoAxisHelicoid
