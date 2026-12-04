import TwoAxisHelicoid.PaperMixedHeightGaussJet

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric Complex

/-- Near a mixed derivative direction at a physical equatorial point, the
second holomorphic derivative of the actual logarithmic Gauss map must reach
a fixed multiple of the square of the height-track scale. Both the interval
and the constants are independent of the chosen surface and point. -/
theorem mixed_gauss_direction_forces_second_derivative (k : ℝ) (hk : k ≠ 0) :
    ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧ ∀ {U : Set ℂ} (X : ℂ → Fin 3 → ℝ) (G : ℂ → ℂ)
      (w : ℂ) (a : ℝ), a ≠ 0 → InjOn X U → (∀ z ∈ U, X z 2 = z.re) →
      MapsTo (associateHeightTrack w a) (Icc (-(2 * Real.pi)) (2 * Real.pi)) U →
      exp (G w) = 1 →
      (∀ z ∈ U, AnalyticAt ℂ G z ∧
        HasFDerivAt X (nullRealDerivative (weierstrassTriple (exp (G z)) 1)) z) →
      ‖(a⁻¹ • I) * deriv G w - ⟨k,1⟩‖ ≤ δ →
      ∃ t ∈ Icc (-(2 * Real.pi)) (2 * Real.pi),
        c * a^2 ≤ ‖deriv (deriv G) (associateHeightTrack w a t)‖ := by
  obtain ⟨η,hη,gap⟩ := actual_holomorphic_height_log_derivative_gap k hk
  let T := 2 * Real.pi
  let c := η / (2 * (T + 1))
  have hT : 0 < T := by dsimp [T]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨η/2,c,by positivity,hc,?_⟩
  intro U X G w a ha inj height maps phase data center
  by_contra! low
  obtain ⟨t,ht,mixed⟩ := gap X G w a ha inj height maps phase
    (fun z hz => ⟨(data z hz).1.differentiableAt,(data z hz).2⟩)
  let v : ℂ := a⁻¹ • I
  let γ := associateHeightTrack w a
  let F (s : ℝ) := v * deriv G (γ s)
  let D (s : ℝ) := v * (v * deriv (deriv G) (γ s))
  have dF (s : ℝ) (hs : s ∈ Icc (-T) T) : HasDerivAt F (D s) s := by
    have d := (data _ (maps hs)).1.deriv.differentiableAt.hasDerivAt.scomp s
      (associateHeightTrack_deriv w a s)
    exact d.const_mul v
  have bound (s : ℝ) (hs : s ∈ Icc (-T) T) : ‖D s‖ ≤ c := by
    have vnorm : ‖v‖ = |a|⁻¹ := by simp [v,Real.norm_eq_abs]
    have cap := (low s hs).le
    have coefficient : |a|⁻¹ * (|a|⁻¹ * (c*a^2)) = c := by
      rw [←sq_abs a]
      field_simp [abs_ne_zero.mpr ha]
    change ‖v * (v * _)‖ ≤ c
    rw [norm_mul,norm_mul,vnorm]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left cap (by positivity)) (by positivity)).trans coefficient.le
  have zero : (0 : ℝ) ∈ Icc (-T) T := ⟨by linarith,hT.le⟩
  have changeAt := (convex_Icc (-T) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (dF s hs).hasDerivWithinAt) bound zero ht
  have distance : ‖F t - F 0‖ ≤ c * T := by
    simpa only [sub_zero,Real.norm_eq_abs] using
      changeAt.trans (mul_le_mul_of_nonneg_left (show ‖t-0‖ ≤ T by
        simpa [Real.norm_eq_abs] using abs_le.mpr ht) hc.le)
  have initial : ‖F 0 - ⟨k,1⟩‖ ≤ η/2 := by simpa [F,γ,associateHeightTrack,v] using center
  have strict : c*T < η/2 := by
    calc
      c*T < c*(T+1) := mul_lt_mul_of_pos_left (lt_add_one _) hc
      _ = η/2 := by dsimp [c]; field_simp [show T+1 ≠ 0 by positivity]
  have triangle : ‖F t - ⟨k,1⟩‖ ≤ c*T + η/2 :=
    (norm_sub_le_norm_sub_add_norm_sub (F t) (F 0) (⟨k,1⟩ : ℂ)).trans (add_le_add distance initial)
  change η ≤ ‖F t - ⟨k,1⟩‖ at mixed
  linarith

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.mixed_gauss_direction_forces_second_derivative
