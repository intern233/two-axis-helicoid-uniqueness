import TwoAxisHelicoid.GrowingHorizontalRaySpirals
import TwoAxisHelicoid.RealGaussFrequencyHorizontalRay
import TwoAxisHelicoid.CartesianHelicoidRay

namespace TwoAxisHelicoid
open Complex Set Filter Bornology
open scoped Topology ComplexConjugate

private def horizontalParameterRay (v : ℂ) (t : ℝ) := (t:ℂ)*v

private theorem horizontalParameterRay_escapes {v : ℂ} (vn : v≠0) :
    Tendsto (horizontalParameterRay v) atTop (cobounded ℂ) := by
  apply tendsto_norm_atTop_iff_cobounded.mp
  apply (tendsto_id.atTop_mul_const (norm_pos_iff.mpr vn)).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  simp [horizontalParameterRay,abs_of_pos ht]

private theorem measured_horizontal_parameter_ray {Y : ℂ → Fin 3 → ℝ} {G : ℂ → ℂ}
    (der : ∀ᶠ w in cobounded ℂ, HasFDerivAt Y (nullRealDerivative (weierstrassTriple (G w) 1)) w)
    {v : ℂ} (vn : v≠0) :
    ∀ᶠ t in atTop, HasDerivAt (fun t => spatialGraphProjection 0 1 (Y (horizontalParameterRay v t)))
      ((conj (v/G (horizontalParameterRay v t))-v*G (horizontalParameterRay v t))/2) t := by
  filter_upwards [(horizontalParameterRay_escapes vn).eventually der] with t d
  have dr : HasDerivAt (horizontalParameterRay v) v t := by
    simpa using! (Complex.ofRealCLM.hasDerivAt (x:=t)).mul_const v
  exact (weierstrass_horizontal_velocity _ v) ▸
    (spatialGraphProjection 0 1).hasFDerivAt.comp_hasDerivAt t (d.comp_hasDerivAt t dr)

private theorem imaginary_velocity_reciprocal (v g : ℂ) (im : conj v = -v) :
    (conj (v/(conj g)⁻¹)-v*(conj g)⁻¹)/2=(conj (v/g)-v*g)/2 := by
  simp [div_eq_mul_inv,im]
  ring

/-- If both components of the exponential coefficient are nonzero, the
two halves of a horizontal level contain counter-rotating planar spirals.
Their intersections contradict injectivity on every exterior disk. -/
theorem nonreal_exponential_embedded_level_forces_pure_imaginary
    {Y : ℂ → Fin 3 → ℝ} {R h : ℝ} (inj : InjOn Y {w : ℂ | R<‖w‖})
    (height : ∀ᶠ w in cobounded ℂ, Y w 2=h+w.re) {c : ℂ} (hi : c.im≠0)
    {B : ℂ → ℂ} (ba : ContinuousAt B 0) (bn : B 0≠0)
    (der : ∀ᶠ w in cobounded ℂ, HasFDerivAt Y
      (nullRealDerivative (weierstrassTriple (exp (c*w)*B w⁻¹) 1)) w) : c.re=0 := by
  by_contra non
  let v := if c.im<0 then I else -I
  let μ := c*v
  have vn : v≠0 := by dsimp [v]; split <;> simp
  have pure : conj v= -v := by dsimp [v]; split <;> simp
  have vr : v.re=0 := by dsimp [v]; split <;> simp
  have pos : 0<μ.re := by
    by_cases sign : c.im<0
    · simp [μ,v,sign,Complex.mul_re]
    · have hp : 0<c.im := lt_of_le_of_ne (le_of_not_gt sign) (Ne.symm hi)
      simp [μ,v,sign,Complex.mul_re,hp]
  have freq : μ.im≠0 := by dsimp [μ,v]; split <;> simp_all [Complex.mul_im]
  let G := fun w : ℂ => exp (c*w)*B w⁻¹
  let W := fun (v : ℂ) (t : ℝ) => spatialGraphProjection 0 1 (Y (horizontalParameterRay v t))
  have lim (z : ℂ) (nz : z≠0) : Tendsto (fun t => B (horizontalParameterRay z t)⁻¹) atTop (𝓝 (B 0)) :=
    ba.tendsto.comp (tendsto_inv₀_cobounded.comp (horizontalParameterRay_escapes nz))
  have growth : Tendsto (fun t => G (horizontalParameterRay v t)/exponentialPowerRay 0 μ t) atTop (𝓝 (B 0)) := by
    apply (lim v vn).congr
    intro t
    simp [exponentialPowerRay,G,horizontalParameterRay,μ,show c*((t:ℂ)*v)=c*v*t by ring]
  let J (t : ℝ) := (conj (G (horizontalParameterRay (-v) t)))⁻¹
  have negv := neg_ne_zero.mpr vn
  have extra : (conj (B 0))⁻¹≠0 := inv_ne_zero ((map_ne_zero _).mpr bn)
  have growth' : Tendsto (fun t => J t/exponentialPowerRay 0 (conj μ) t) atTop (𝓝 ((conj (B 0))⁻¹)) := by
    apply ((continuous_conj.continuousAt.tendsto.comp (lim (-v) negv)).inv₀ ((map_ne_zero _).mpr bn)).congr
    intro t
    have law : -(conj (c*((t:ℂ)*(-v))))=conj μ*(t:ℂ) := by simp [μ,map_mul]; ring
    let b := B (horizontalParameterRay (-v) t)⁻¹
    let e := exp (c*horizontalParameterRay (-v) t)
    have ex : (conj e)⁻¹=exp (conj μ*(t:ℂ)) := by
      change (conj (exp (c*((t:ℂ)*(-v)))))⁻¹=_
      rw [←exp_conj,←exp_neg,law]
    change (conj b)⁻¹=(conj (e*b))⁻¹/exponentialPowerRay 0 (conj μ) t
    rw [map_mul,mul_inv_rev (conj e) (conj b),ex]
    simp [exponentialPowerRay,exp_ne_zero]
  obtain ⟨left⟩ := growing_weierstrass_ray_spirals 0 pos bn vn growth (measured_horizontal_parameter_ray der vn)
  have p' : 0<(conj μ).re := by simpa using pos
  have vel' : ∀ᶠ t in atTop, HasDerivAt (W (-v)) ((conj ((-v)/J t)-(-v)*J t)/2) t := by
    filter_upwards [measured_horizontal_parameter_ray der negv] with t k
    rw [show (conj ((-v)/J t)-(-v)*J t)/2=(conj ((-v)/G (horizontalParameterRay (-v) t))-(-v)*G (horizontalParameterRay (-v) t))/2 from
      imaginary_velocity_reciprocal _ _ (by simp [pure])]
    exact k
  obtain ⟨right⟩ := growing_weierstrass_ray_spirals 0 p' extra negv growth' vel'
  have right' : PlanarSpiralTail (W (-v)) (-μ.im) := by simpa only [conj_im] using right
  have conditions : ∀ᶠ w in cobounded ℂ, R<‖w‖ ∧ Y w 2=h+w.re :=
    (tendsto_norm_cobounded_atTop.eventually_gt_atTop R).and height
  obtain ⟨a,tail⟩ := eventually_atTop.mp (((horizontalParameterRay_escapes vn).eventually conditions).and
    (((horizontalParameterRay_escapes negv).eventually conditions).and (eventually_gt_atTop (0:ℝ))))
  obtain ⟨t,ht,u,hu,eq⟩ := opposite_horizontal_spiral_tails_intersect freq left right' a
  have equal : Y (horizontalParameterRay v t)=Y (horizontalParameterRay (-v) u) := by
    funext i
    fin_cases i
    · exact congrArg Complex.re eq
    · exact congrArg Complex.im eq
    · change Y (horizontalParameterRay v t) 2=Y (horizontalParameterRay (-v) u) 2
      rw [(tail t ht).1.2,(tail u hu).2.1.2]
      simp [horizontalParameterRay,Complex.mul_re,vr]
  have hit := inj (tail t ht).1.1 (tail u hu).2.1.1 equal
  change (t:ℂ)*v=(u:ℂ)*(-v) at hit
  rw [mul_neg,←neg_mul] at hit
  have no := congrArg Complex.re (mul_right_cancel₀ vn hit)
  simp only [ofReal_re,neg_re] at no
  linarith [(tail t ht).2.2,(tail u hu).2.2]

/-- On a proper exterior with unit true height differential and a
single-valued logarithm of the Gauss map, embeddedness forces the
linear Gauss exponent to be purely imaginary. This includes the case of
a real candidate exponent, ruled out by bounded horizontal primitives. -/
theorem embedded_height_exterior_forces_imaginary_exponent {Y : ℂ → Fin 3 → ℝ} {R h : ℝ}
    (inj : InjOn Y {w : ℂ | R<‖w‖})
    (properEnd : Tendsto (fun w => ‖Y w‖) (cobounded ℂ) atTop)
    (height : ∀ᶠ w in cobounded ℂ, Y w 2=h+w.re) {c : ℂ} {B : ℂ → ℂ}
    (ba : AnalyticAt ℂ B 0) (bn : B 0≠0)
    (der : ∀ᶠ w in cobounded ℂ, HasFDerivAt Y
      (nullRealDerivative (weierstrassTriple (exp (c*w)*B w⁻¹) 1)) w) : c.re=0 := by
  by_cases hz : c.im=0
  · by_contra nr
    have eq : c=(c.re:ℂ) := Complex.ext rfl (by simpa using hz)
    let W := fun t => spatialGraphProjection 0 1 (Y (horizontalParameterRay I t))
    have vel := measured_horizontal_parameter_ray der I_ne_zero
    have normalized : ∀ᶠ t in atTop, let g := exp (((c.re*t:ℝ):ℂ)*I)*B ((-I)*((t⁻¹:ℝ):ℂ))
        HasDerivAt W ((conj (I/g)-I*g)/2) t := by
      filter_upwards [vel] with t d
      have a : c*horizontalParameterRay I t=((c.re*t:ℝ):ℂ)*I := by
        rw [eq]; simp [horizontalParameterRay,mul_assoc]
      have b : (horizontalParameterRay I t)⁻¹=(-I)*((t⁻¹:ℝ):ℂ) := by
        simp [horizontalParameterRay,mul_inv_rev]
      simpa only [a,b] using d
    obtain ⟨L,lim⟩ := real_gauss_frequency_bounds_horizontal_position nr ba bn normalized
    let K := max L |h|
    have far := (properEnd.comp (horizontalParameterRay_escapes I_ne_zero)).eventually_gt_atTop K
    have contradicts : ∀ᶠ (_t : ℝ) in atTop, False := by
      filter_upwards [lim,far,(horizontalParameterRay_escapes I_ne_zero).eventually height] with t bound beyond height'
      have size : ‖Y (horizontalParameterRay I t)‖≤K := by
        apply (pi_norm_le_iff_of_nonneg ((abs_nonneg h).trans (le_max_right L |h|))).mpr
        intro i
        fin_cases i
        · exact ((Complex.abs_re_le_norm (W t)).trans bound).trans (le_max_left _ _)
        · exact ((Complex.abs_im_le_norm (W t)).trans bound).trans (le_max_left _ _)
        · change |Y (horizontalParameterRay I t) 2|≤K
          have zero : (horizontalParameterRay I t).re=0 := by simp [horizontalParameterRay,Complex.mul_re]
          rw [height',zero,add_zero]
          exact le_max_right L |h|
      exact beyond.not_ge size
    exact contradicts.exists.choose_spec
  · exact nonreal_exponential_embedded_level_forces_pure_imaginary inj height hz ba.continuousAt bn der

end TwoAxisHelicoid
