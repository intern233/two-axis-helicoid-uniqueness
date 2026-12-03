import TwoAxisHelicoid.GrowingSpiralAsymptotics
import TwoAxisHelicoid.OppositePlanarSpirals

namespace TwoAxisHelicoid
open Complex Set Filter Bornology
open scoped Topology ComplexConjugate

/-- The actual horizontal velocity on a growing Weierstrass ray has the
same exponential scale as the Gauss map, including its reciprocal term. -/
theorem horizontal_velocity_on_growing_ray (m : ℤ) {μ ζ A : ℂ} {g : ℝ → ℂ}
    (positive : 0<μ.re) (na : A≠0)
    (gauss : Tendsto (fun t => g t/exponentialPowerRay m μ t) atTop (𝓝 A)) :
    Tendsto (fun t => ((conj (ζ/g t)-ζ*g t)/2)/exponentialPowerRay m μ t)
      atTop (𝓝 (-(ζ*A)/2)) := by
  let U := exponentialPowerRay m μ
  have escape := exponentialPowerRay_escape m positive
  have invU : Tendsto (fun t => (U t)⁻¹) atTop (𝓝 0) := tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.mp escape)
  have invG : Tendsto (fun t => (g t)⁻¹) atTop (𝓝 0) := by
    have l := (gauss.inv₀ na).mul invU
    simp only [mul_zero] at l
    apply l.congr'
    filter_upwards [escape.eventually_gt_atTop 0] with t h
    change (g t/U t)⁻¹*(U t)⁻¹=(g t)⁻¹
    rw [inv_div,div_eq_mul_inv,mul_right_comm,mul_inv_cancel₀ (norm_pos_iff.mp h),one_mul]
  have tiny : Tendsto (fun t => conj (ζ/g t)/U t) atTop (𝓝 0) := by
    have l := (continuous_conj.continuousAt.tendsto.comp (invG.const_mul ζ)).mul invU
    simpa only [Function.comp_apply,mul_zero,map_zero,zero_mul,div_eq_mul_inv] using l
  have speed : Tendsto (fun t => ((conj (ζ/g t)-ζ*g t)/2)/U t) atTop (𝓝 (-(ζ*A)/2)) := by
    have l := (tiny.sub (gauss.const_mul ζ)).div_const 2
    simp only [zero_sub] at l
    exact l.congr fun t => by dsimp [U]; ring
  exact speed

/-- An escaping planar branch with continuous polar angle asymptotic to
a linear function of the ray parameter. -/
structure PlanarSpiralTail (W : ℝ → ℂ) (speed : ℝ) where
  angle : ℝ → ℝ
  regular : ∀ᶠ t in atTop, ContinuousAt W t ∧ ContinuousAt angle t ∧
    W t=‖W t‖*exp ((angle t:ℂ)*I)
  radius_escape : Tendsto (fun t => ‖W t‖) atTop atTop
  radius_increasing : ∃ b : ℝ, StrictMonoOn (fun t => ‖W t‖) (Ici b)
  phase_limit : ∃ α : ℝ, Tendsto (fun t => angle t-speed*t) atTop (𝓝 α)

theorem growing_weierstrass_ray_spirals (m : ℤ) {μ ζ A : ℂ} {g W : ℝ → ℂ}
    (positive : 0<μ.re) (na : A≠0) (nz : ζ≠0)
    (gauss : Tendsto (fun t => g t/exponentialPowerRay m μ t) atTop (𝓝 A))
    (horizontal : ∀ᶠ t in atTop, HasDerivAt W ((conj (ζ/g t)-ζ*g t)/2) t) :
    Nonempty (PlanarSpiralTail W μ.im) := by
  let q := (-(ζ*A)/2)/μ
  have hn : μ≠0 := fun e => positive.ne' (by rw [e,Complex.zero_re])
  have n : q≠0 := div_ne_zero (div_ne_zero (neg_ne_zero.mpr (mul_ne_zero nz na)) two_ne_zero) hn
  have wr := horizontal_position_on_growing_ray m positive na gauss horizontal
  have speed := horizontal_velocity_on_growing_ray (ζ:=ζ) m positive na gauss
  have dq : μ*q= -(ζ*A)/2 := by dsimp [q]; field_simp [hn]
  rw [←dq] at speed
  have cw := horizontal.mono fun _ d => d.continuousAt
  obtain ⟨θ,polar,relative⟩ := growing_ray_continuous_angle m n cw wr
  obtain ⟨escape,inc⟩ := growing_ray_eventually_increasing_radius n positive
    (exponentialPowerRay_escape m positive) horizontal wr speed
  exact ⟨⟨θ,cw.and polar,escape,inc,q.arg,relative⟩⟩

private theorem increasing_spiral_meets_decreasing {W V : ℝ → ℂ} {a b : ℝ}
    (w : PlanarSpiralTail W a) (v : PlanarSpiralTail V b) (ha : 0<a) (hb : b<0) :
    ∀ cutoff : ℝ, ∃ t≥cutoff, ∃ u≥cutoff, W t=V u := by
  obtain ⟨c,lc⟩ := w.phase_limit
  obtain ⟨d,ld⟩ := v.phase_limit
  have up : Tendsto w.angle atTop atTop := by
    have l := (tendsto_id.const_mul_atTop ha).atTop_add lc
    exact l.congr fun t => by dsimp; ring
  have down : Tendsto v.angle atTop atBot := by
    have l := (tendsto_id.const_mul_atTop_of_neg hb).atBot_add ld
    exact l.congr fun t => by dsimp; ring
  apply oppositely_winding_rays_meet _ w.radius_increasing w.radius_escape v.radius_escape up down
  filter_upwards [w.regular,v.regular] with t wt vt
  exact ⟨wt.1,vt.1,wt.2.1,vt.2.1,wt.2.2,vt.2.2⟩

/-- Counter-rotating branches of an actual horizontal level cannot be
disjoint beyond a compact set. Either choice of orientation is allowed. -/
theorem opposite_horizontal_spiral_tails_intersect {W V : ℝ → ℂ} {a : ℝ} (na : a≠0)
    (w : PlanarSpiralTail W a) (v : PlanarSpiralTail V (-a)) :
    ∀ cutoff : ℝ, ∃ t≥cutoff, ∃ u≥cutoff, W t=V u := by
  rcases lt_or_gt_of_ne na with neg | pos
  · intro cutoff
    obtain ⟨u,hu,t,ht,eq⟩ := increasing_spiral_meets_decreasing v w (neg_pos.mpr neg) neg cutoff
    exact ⟨t,ht,u,hu,eq.symm⟩
  · exact increasing_spiral_meets_decreasing w v pos (neg_neg_of_pos pos)

end TwoAxisHelicoid
