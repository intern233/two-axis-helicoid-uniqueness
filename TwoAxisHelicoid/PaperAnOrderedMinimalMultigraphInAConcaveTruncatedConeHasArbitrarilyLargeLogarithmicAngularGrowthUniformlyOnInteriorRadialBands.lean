import TwoAxisHelicoid.PaperFirstWallsOfTwoSidedOrderedMinimalGraphsInATruncatedConcaveConeAdvanceOnEveryProtectedRadialWindow
noncomputable section
namespace TwoAxisHelicoid
open Set Filter
/-- Uniform angular growth in fixed interior fractions of the logarithmic radius. For every prescribed coefficient the threshold is independent of the truncated graph. Only the inner separation, cone wall geometry, differential inequalities and genuine minimal graph equation enter as inputs. -/
theorem the_first_side_wall_of_an_ordered_minimal_graph_in_a_truncated_cone_requires_arbitrarily_many_times_log_radius_of_angular_travel
    {P Q H : ℝ} (pp : 0 < P) (qp : 0 < Q) (h0 : 0 ≤ H) (n : ℕ)
    {a b : ℝ} (ap : 0 < a) (ab : a ≤ b) (b1 : b < 1) :
    ∀ᶠ T : ℝ in atTop, ∀ (g : CMOrderedConicalWindow T P Q H) x,
      x ∈ Icc (a*T) (b*T) → (n:ℝ)*x ≤ g.width x := by
  induction n generalizing a b with
  | zero =>
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T tp
    intro g x hx
    have xt : x ∈ Ioo 0 T := ⟨(mul_pos ap tp).trans_le hx.1,hx.2.trans_lt (by simpa using (mul_lt_mul_of_pos_right b1 tp))⟩
    rcases g.wall x xt with far | ⟨_,hit,_⟩
    · simpa using (Real.exp_pos x).le.trans far
    · simpa using hit.endpoint
  | succ n ih =>
    let A : ℝ := n
    have a0 : 0 ≤ A := Nat.cast_nonneg _
    let κ := min (1/(4*(A+1))) ((1-b)/4)
    have kpos : 0 < κ := lt_min (by dsimp only [A];positivity) (by linarith)
    have kscaled : (A+1)*κ ≤ 1/4 := by
      have lim : κ ≤ 1/(4*(A+1)) := min_le_left _ _
      have p : 0 < 4*(A+1) := by positivity
      have bound := (le_div_iff₀ p).mp lim
      linarith
    have kfrac : κ ≤ (1-b)/4 := min_le_right _ _
    have khalf : κ ≤ 1/2 := by linarith only [kfrac,ap,ab]
    have old := ih (a:=a/2) (b:=(1+b)/2) (by linarith) (by linarith) (by linarith)
    obtain ⟨s,hs⟩ := eventually_atTop.1 (protection_from_the_previous_turns_in_a_radial_neighborhood_forces_an_extra_logarithmic_unit_of_true_angular_width pp qp h0 a0 kpos kscaled)
    filter_upwards [old,eventually_gt_atTop (0:ℝ),eventually_gt_atTop (s/a)] with T prev tp thresh
    intro g x hx
    have xp : 0 < x := (mul_pos ap tp).trans_le hx.1
    have xu : x < T := hx.2.trans_lt (by simpa using (mul_lt_mul_of_pos_right b1 tp))
    have sx : s ≤ x := ((div_lt_iff₀ ap).mp thresh).le.trans (by simpa only [mul_comm] using hx.1)
    have near : ∀ y:ℝ, |y-x|≤κ*x → y ∈ Ioo 0 T ∧ A*y ≤ g.width y := by
      intro y hy
      have dl := abs_le.mp hy
      have l : (a/2)*T ≤ y := by nlinarith only [dl.1,mul_le_mul_of_nonneg_right khalf xp.le,hx.1]
      have u : y ≤ ((1+b)/2)*T := by
        have v := mul_le_mul_of_nonneg_left xu.le kpos.le
        have v' := mul_le_mul_of_nonneg_right kfrac tp.le
        nlinarith only [dl.2,hx.2,v,v',mul_lt_mul_of_pos_right b1 tp]
      exact ⟨⟨(mul_pos (by linarith only [ap]) tp).trans_le l,u.trans_lt (by nlinarith only [mul_lt_mul_of_pos_right b1 tp])⟩,prev g y ⟨l,u⟩⟩
    have res := hs x sx g ⟨xp,xu⟩ near
    simpa only [Nat.cast_succ] using res.le
end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.the_first_side_wall_of_an_ordered_minimal_graph_in_a_truncated_cone_requires_arbitrarily_many_times_log_radius_of_angular_travel
