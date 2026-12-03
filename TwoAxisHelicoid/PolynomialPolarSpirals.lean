import TwoAxisHelicoid.GrowingSpiralAsymptotics
import TwoAxisHelicoid.MeasuredPolarAngleDerivative
import TwoAxisHelicoid.OppositeMonotonePolarAngles

namespace TwoAxisHelicoid
open Complex Set Filter Topology

/-- An escaping plane curve with measured limiting angular velocity. -/
structure MeasuredAngularRay (W : ℝ → ℂ) (v : ℝ) where
  angle : ℝ → ℝ
  regular : ∀ᶠ t in atTop, ContinuousAt W t ∧ ContinuousAt angle t ∧
    W t=(‖W t‖:ℂ)*exp ((angle t:ℂ)*I)
  escape : Tendsto (fun t => ‖W t‖) atTop atTop
  angular_speed : Tendsto (deriv angle) atTop (𝓝 v)
  phase : ∃ b : ℝ, Tendsto (fun t => angle t-v*t) atTop (𝓝 b)

/-- When position and velocity have a common oscillatory polynomial
asymptote, both the angular speed and the unbounded radius are measured
on the spatial curve. -/
theorem oscillatory_polynomial_polar_ray {W D : ℝ → ℂ} (n : ℤ) (pn : 0<n)
    {μ q : ℂ} (imag : μ.re=0) (nq : q≠0)
    (velocity : ∀ᶠ t in atTop, HasDerivAt W (D t) t)
    (position : Tendsto (fun t => W t/exponentialPowerRay n μ t) atTop (𝓝 q))
    (speed : Tendsto (fun t => D t/exponentialPowerRay n μ t) atTop (𝓝 (μ*q))) :
    Nonempty (MeasuredAngularRay W μ.im) := by
  let U := exponentialPowerRay n μ
  have esc : Tendsto (fun t => ‖U t‖) atTop atTop := by
    apply (tendsto_rpow_atTop (show (0:ℝ)<(n:ℝ) by exact_mod_cast pn)).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    rw [exponentialPowerRay_norm n μ ht,imag,zero_mul,Real.exp_zero,mul_one,Real.rpow_intCast]
  have wn : ∀ᶠ t in atTop, W t≠0 := (position.eventually_ne nq).mono
    (fun t h zero => h (by rw [zero,zero_div]))
  have escape : Tendsto (fun t => ‖W t‖) atTop atTop := by
    apply (esc.atTop_mul_pos (norm_pos_iff.mpr nq) position.norm).congr'
    filter_upwards [esc.eventually_gt_atTop 0] with t ht
    change ‖U t‖*‖W t/U t‖=‖W t‖
    rw [norm_div]
    field_simp [ht.ne']
  have ratio : Tendsto (fun t => D t/W t) atTop (𝓝 μ) := by
    have lim := speed.div position nq
    rw [mul_div_cancel_right₀ _ nq] at lim
    apply lim.congr'
    filter_upwards [esc.eventually_gt_atTop 0,wn] with t ht non
    change (D t/U t)/(W t/U t)=D t/W t
    field_simp [norm_pos_iff.mp ht,non]
  obtain ⟨θ,polar,phase⟩ := growing_ray_continuous_angle n nq (velocity.mono fun _ h => h.continuousAt) position
  have re := velocity.and polar
  obtain ⟨b,all⟩ := eventually_atTop.mp re
  have angular : Tendsto (deriv θ) atTop (𝓝 μ.im) := by
    apply (continuous_im.continuousAt.tendsto.comp ratio).congr'
    filter_upwards [eventually_gt_atTop b,wn] with t ht non
    have germ := (lt_mem_nhds ht).mono fun s h => (all s h.le).2.2
    exact (measured_polar_angle_hasDerivAt (all t ht.le).1 non (all t ht.le).2.1 germ).deriv.symm
  exact ⟨⟨θ,re.mono (fun _ h => ⟨h.1.continuousAt,h.2⟩),escape,angular,q.arg,phase⟩⟩

private theorem strict_angle_of_positive_derivative {θ : ℝ → ℝ} {v : ℝ}
    (vpos : 0<v) (reg : ∀ᶠ t in atTop, ContinuousAt θ t)
    (velocity : Tendsto (deriv θ) atTop (𝓝 v)) : ∃ a, StrictMonoOn θ (Ici a) := by
  obtain ⟨a,all⟩ := eventually_atTop.mp (reg.and (velocity.eventually (lt_mem_nhds vpos)))
  exact ⟨a,strictMonoOn_of_deriv_pos (convex_Ici a) (fun x hx => (all x hx).1.continuousWithinAt)
    (fun x hx => (all x (interior_subset hx)).2)⟩

private theorem positive_angle_pair {W V : ℝ → ℂ} {v : ℝ} (vp : 0<v)
    (p : MeasuredAngularRay W v) (q : MeasuredAngularRay V (-v)) :
    ∀ cutoff : ℝ, ∃ t≥cutoff, ∃ u≥cutoff, W t=V u := by
  obtain ⟨b,pb⟩ := p.phase
  obtain ⟨a,qa⟩ := q.phase
  let φ (t : ℝ) := -q.angle t
  have cφ : ∀ᶠ t in atTop, ContinuousAt φ t := q.regular.mono (fun _ h => h.2.1.neg)
  have dφ : Tendsto (deriv φ) atTop (𝓝 v) := by
    have lim := q.angular_speed.neg
    rw [neg_neg] at lim
    apply lim.congr
    intro t
    simp only [φ,deriv.fun_neg]
  have limθ : Tendsto p.angle atTop atTop := ((tendsto_id.const_mul_atTop vp).atTop_add pb).congr (fun t => by dsimp; ring)
  have limφ : Tendsto φ atTop atTop := ((tendsto_id.const_mul_atTop vp).atTop_add qa.neg).congr (fun t => by dsimp [φ]; ring)
  apply opposite_monotone_angles_intersect
    (strict_angle_of_positive_derivative vp (p.regular.mono fun _ h => h.2.1) p.angular_speed)
    (strict_angle_of_positive_derivative vp cφ dφ) limθ limφ p.escape q.escape
  filter_upwards [p.regular,q.regular,cφ] with t h k ct
  exact ⟨h.1,k.1,h.2.1,ct,h.2.2,by simpa only [φ,ofReal_neg,neg_neg] using k.2.2⟩

theorem opposite_measured_angular_rays_intersect {W V : ℝ → ℂ} {v : ℝ} (vn : v≠0)
    (p : MeasuredAngularRay W v) (q : MeasuredAngularRay V (-v)) :
    ∀ cutoff : ℝ, ∃ t≥cutoff, ∃ u≥cutoff, W t=V u := by
  rcases lt_or_gt_of_ne vn with neg|pos
  · intro cutoff
    have p' : MeasuredAngularRay W (- -v) := by simpa only [neg_neg] using p
    obtain ⟨u,hu,t,ht,eq⟩ := positive_angle_pair (neg_pos.mpr neg) q p' cutoff
    exact ⟨t,ht,u,hu,eq.symm⟩
  · exact positive_angle_pair pos p q

end TwoAxisHelicoid
