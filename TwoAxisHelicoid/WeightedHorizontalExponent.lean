import TwoAxisHelicoid.EmbeddedHorizontalLevelRays

namespace TwoAxisHelicoid
open Complex Set Filter Bornology
open scoped Topology ComplexConjugate

def heightParameterRay (v : ℂ) (t : ℝ) := (t:ℂ)*v

theorem heightRay_at_infinity {v : ℂ} (vne : v≠0) : Tendsto (heightParameterRay v) atTop (cobounded ℂ) := by
  apply tendsto_norm_atTop_iff_cobounded.mp
  apply (tendsto_id.atTop_mul_const (norm_pos_iff.mpr vne)).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t pos
  simp [heightParameterRay,abs_of_pos pos]

/-- Extract the polynomial as well as the exponential growth rate of the
Gauss function on an actual parameter ray. -/
theorem weighted_gauss_ray_limit {B : ℂ → ℂ} (ba : ContinuousAt B 0) (m : ℤ) (c v : ℂ) (vne : v≠0) :
    Tendsto (fun t : ℝ => let w := (t:ℂ)*v
      (w^m*exp (c*w)*B w⁻¹)/exponentialPowerRay m (c*v) t) atTop (𝓝 (v^m*B 0)) := by
  have near := ba.tendsto.comp (tendsto_inv₀_cobounded.comp (heightRay_at_infinity vne))
  apply (near.const_mul (v^m)).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  change v^m*B ((t:ℂ)*v)⁻¹=( ((t:ℂ)*v)^m*exp (c*((t:ℂ)*v))*B ((t:ℂ)*v)⁻¹)/exponentialPowerRay m (c*v) t
  unfold exponentialPowerRay
  rw [mul_zpow,ofReal_zpow,show c*((t:ℂ)*v)=c*v*t by ring]
  field_simp [zpow_ne_zero m (ofReal_ne_zero.mpr ht.ne'),exp_ne_zero]

private theorem reciprocal_power_scale (m : ℤ) (μ : ℂ) (t : ℝ) :
    exponentialPowerRay (-m) (conj μ) t=(conj (exponentialPowerRay m (-μ) t))⁻¹ := by
  dsimp [exponentialPowerRay]
  rw [map_mul,mul_inv_rev,←exp_conj,←exp_neg]
  simp [zpow_neg,map_mul,mul_comm]

theorem exterior_horizontal_ray_derivative {Y : ℂ → Fin 3 → ℝ} {G : ℂ → ℂ}
    (forms : ∀ᶠ w in cobounded ℂ, HasFDerivAt Y (nullRealDerivative (weierstrassTriple (G w) 1)) w)
    {v : ℂ} (vne : v≠0) :
    ∀ᶠ t in atTop, HasDerivAt (fun t => spatialGraphProjection 0 1 (Y (heightParameterRay v t)))
      ((conj (v/G (heightParameterRay v t))-v*G (heightParameterRay v t))/2) t := by
  filter_upwards [(heightRay_at_infinity vne).eventually forms] with t data
  have line : HasDerivAt (heightParameterRay v) v t := by simpa using! (Complex.ofRealCLM.hasDerivAt (x:=t)).mul_const v
  exact (weierstrass_horizontal_velocity _ v) ▸
    (spatialGraphProjection 0 1).hasFDerivAt.comp_hasDerivAt t (data.comp_hasDerivAt t line)

/-- For any integral Gauss factor in the true height coordinate, a
nonreal exponential coefficient must be purely imaginary. Otherwise
the two opposite rays of one actual horizontal section intersect. -/
theorem embedded_weighted_height_exponent {Y : ℂ → Fin 3 → ℝ} {R h : ℝ}
    (inj : InjOn Y {w : ℂ | R<‖w‖}) (height : ∀ᶠ w in cobounded ℂ, Y w 2=h+w.re)
    (m : ℤ) {c : ℂ} (imaginary : c.im≠0) {B : ℂ → ℂ} (ba : ContinuousAt B 0) (bn : B 0≠0)
    (forms : ∀ᶠ w in cobounded ℂ, HasFDerivAt Y
      (nullRealDerivative (weierstrassTriple (w^m*exp (c*w)*B w⁻¹) 1)) w) : c.re=0 := by
  by_contra non
  let v := if c.im<0 then I else -I
  let μ := c*v
  have vn : v≠0 := by dsimp [v]; split <;> simp
  have pure : conj v= -v := by dsimp [v]; split <;> simp
  have vr : v.re=0 := by dsimp [v]; split <;> simp
  have pos : 0<μ.re := by
    by_cases sign : c.im<0
    · simp [μ,v,sign,Complex.mul_re]
    · have hp : 0<c.im := lt_of_le_of_ne (le_of_not_gt sign) (Ne.symm imaginary)
      simp [μ,v,sign,Complex.mul_re,hp]
  have freq : μ.im≠0 := by dsimp [μ,v]; split <;> simp_all [Complex.mul_im]
  let G (w : ℂ) := w^m*exp (c*w)*B w⁻¹
  let W (z : ℂ) (t : ℝ) := spatialGraphProjection 0 1 (Y (heightParameterRay z t))
  let J (t : ℝ) := (conj (G (heightParameterRay (-v) t)))⁻¹
  have negv := neg_ne_zero.mpr vn
  have leftA : v^m*B 0≠0 := mul_ne_zero (zpow_ne_zero _ vn) bn
  have rightA : conj ((-v)^m*B 0)≠0 := (map_ne_zero _).mpr (mul_ne_zero (zpow_ne_zero _ negv) bn)
  have l : Tendsto (fun t => G (heightParameterRay v t)/exponentialPowerRay m μ t) atTop (𝓝 (v^m*B 0)) :=
    weighted_gauss_ray_limit ba m c v vn
  have r : Tendsto (fun t => G (heightParameterRay (-v) t)/exponentialPowerRay m (-μ) t) atTop (𝓝 ((-v)^m*B 0)) := by
    simpa only [G,heightParameterRay,μ,mul_neg] using weighted_gauss_ray_limit ba m c (-v) negv
  have r' : Tendsto (fun t => J t/exponentialPowerRay (-m) (conj μ) t) atTop (𝓝 (conj ((-v)^m*B 0))⁻¹) := by
    apply ((continuous_conj.continuousAt.tendsto.comp r).inv₀ rightA).congr
    intro t
    rw [reciprocal_power_scale]
    simp [J,Function.comp_apply,div_eq_mul_inv,mul_comm]
  obtain ⟨left⟩ := growing_weierstrass_ray_spirals m pos leftA vn l (exterior_horizontal_ray_derivative forms vn)
  have vel : ∀ᶠ t in atTop, HasDerivAt (W (-v)) ((conj ((-v)/J t)-(-v)*J t)/2) t := by
    filter_upwards [exterior_horizontal_ray_derivative forms negv] with t dt
    convert dt using 1
    change (conj ((-v)/(conj (G (heightParameterRay (-v) t)))⁻¹)-(-v)*(conj (G (heightParameterRay (-v) t)))⁻¹)/2=_
    simp [div_eq_mul_inv,pure,G]
    ring
  have pos' : 0<(conj μ).re := by simpa using pos
  obtain ⟨right⟩ := growing_weierstrass_ray_spirals (-m) pos' (inv_ne_zero rightA) negv r' vel
  have right' : PlanarSpiralTail (W (-v)) (-μ.im) := by simpa only [conj_im] using right
  have both : ∀ᶠ w in cobounded ℂ, R<‖w‖ ∧ Y w 2=h+w.re :=
    (tendsto_norm_cobounded_atTop.eventually_gt_atTop R).and height
  obtain ⟨a,ev⟩ := eventually_atTop.mp (((heightRay_at_infinity vn).eventually both).and
    (((heightRay_at_infinity negv).eventually both).and (eventually_gt_atTop (0:ℝ))))
  obtain ⟨t,ht,u,hu,same⟩ := opposite_horizontal_spiral_tails_intersect freq left right' a
  have eq : Y (heightParameterRay v t)=Y (heightParameterRay (-v) u) := by
    funext i
    fin_cases i
    · exact congrArg Complex.re same
    · exact congrArg Complex.im same
    · change Y (heightParameterRay v t) 2=Y (heightParameterRay (-v) u) 2
      rw [(ev t ht).1.2,(ev u hu).2.1.2]
      simp [heightParameterRay,Complex.mul_re,vr]
  have hit := inj (ev t ht).1.1 (ev u hu).2.1.1 eq
  change (t:ℂ)*v=(u:ℂ)*(-v) at hit
  rw [mul_neg,←neg_mul] at hit
  have impossible := congrArg Complex.re (mul_right_cancel₀ vn hit)
  simp only [ofReal_re,neg_re] at impossible
  linarith [(ev t ht).2.2,(ev u hu).2.2]

end TwoAxisHelicoid
