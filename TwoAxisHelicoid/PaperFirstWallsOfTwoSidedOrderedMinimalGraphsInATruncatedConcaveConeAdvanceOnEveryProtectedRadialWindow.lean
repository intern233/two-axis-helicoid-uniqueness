import TwoAxisHelicoid.PaperAnOrderedPairOfActualMinimalGraphsOnALogarithmicRectangleControlsConsecutiveSeparationUniformlyUpToItsOuterAngularCollar
import TwoAxisHelicoid.PaperAFirstConicalBoundaryContactAdvancesByAnEntireLogarithmicUnitOfAngleFromItsProtectedCentralSheets
noncomputable section
namespace TwoAxisHelicoid
open Set Filter Complex
open scoped Topology
/-- In coordinates x = log ρ, width is the angular distance to the first side of the cone encountered in either direction. A graph that does not reach a side may be truncated at angle exp x. The two chart choices represent the two possible orientations, with sign chosen to make the adjacent difference positive. -/
structure CMOrderedConicalWindow (T P Q H : ℝ) where
  width : ℝ → ℝ
  u : Bool → ℂ → ℝ
  v : Bool → ℂ → ℝ
  domain : Bool → Set ℂ
  minimalPair : ∀ d, CMLogSeparationPair (u d) (v d) (domain d)
  room : ∀ d z, z.re ∈ Ioo 0 T → |z.im|+P < width z.re → z ∈ domain d
  initial : ∀ d, v d ⟨0,0⟩-u d ⟨0,0⟩ ≤ H
  radialPositive : ∀ d x, x ∈ Icc 0 T → 0 < v d ⟨x,0⟩-u d ⟨x,0⟩
  radialDiff : ∀ d x, x ∈ Icc 0 T → DifferentiableAt ℝ (fun y => v d ⟨y,0⟩-u d ⟨y,0⟩) x
  radialRate : ∀ d x, x ∈ Icc 0 T → deriv (fun y => v d ⟨y,0⟩-u d ⟨y,0⟩) x ≤ (1/8)*(v d ⟨x,0⟩-u d ⟨x,0⟩)
  wall : ∀ x ∈ Ioo 0 T, Real.exp x ≤ width x ∨ ∃ d,
    CMFirstConicalContact (fun θ => v d ⟨x,θ⟩) P (width x) Q x ∧
    ∀ θ ∈ Icc 0 (width x-P), u d ⟨x,θ⟩ = v d ⟨x,θ+P⟩

/-- The original smallness of one separation at the inner radius and its genuine radial differential estimate are sufficient for the central line at every radius. -/
theorem CMOrderedConicalWindow.central {T P Q H : ℝ} (g : CMOrderedConicalWindow T P Q H)
    (H0 : 0 ≤ H) (d : Bool) {x : ℝ} (hx : x ∈ Icc 0 T) :
    g.v d ⟨x,0⟩-g.u d ⟨x,0⟩ ≤ H*Real.exp (x/4) := by
  let w := fun y : ℝ => g.v d ⟨y,0⟩-g.u d ⟨y,0⟩
  have sub : Icc 0 x ⊆ Icc 0 T := Icc_subset_Icc_right hx.2
  have base : ∀ θ ∈ Icc 0 x, θ ≤ 0 → w θ ≤ H := fun θ h h' => by rw [le_antisymm h' h.1];exact g.initial d
  have h := angular_separation_beyond_a_controlled_subarc (b:=x) le_rfl H0 (by norm_num : 0 ≤ (1/8:ℝ))
    (fun θ h => g.radialPositive d θ (sub h)) (fun θ h => g.radialDiff d θ (sub h)) (fun θ h => g.radialRate d θ (sub h)) base x ⟨hx.1,le_rfl⟩
  rw [sub_zero,max_eq_left hx.1] at h
  exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hx.1])) H0)

/-- One induction step from an established angular window on a neighborhood of the radial slice. The neighboring width may be zero in the initial step. -/
theorem protection_from_the_previous_turns_in_a_radial_neighborhood_forces_an_extra_logarithmic_unit_of_true_angular_width
    {P Q H A κ : ℝ} (pp : 0 < P) (qp : 0 < Q) (h0 : 0 ≤ H)
    (a0 : 0 ≤ A) (kp : 0 < κ) (small : (A+1)*κ ≤ 1/4) :
    ∀ᶠ x : ℝ in atTop, ∀ {T : ℝ} (g : CMOrderedConicalWindow T P Q H),
      x ∈ Ioo 0 T →
      (∀ y : ℝ, |y-x| ≤ κ*x → y ∈ Ioo 0 T ∧ A*y ≤ g.width y) →
      (A+1)*x < g.width x := by
  obtain ⟨m,hm⟩ := exists_nat_gt (2*(A+1)/κ)
  let C := minimalGraphSeparationHarnackConstant
  have c1 : 1 ≤ C := sector_harnack_constant_one_le
  have pow1 : 1 ≤ C^m := one_le_pow₀ c1
  let fromWall := at_large_physical_radius_a_first_conical_side_contact_lies_one_full_logarithmic_unit_past_the_previous_angular_width pp qp a0 (show 0 ≤ C^m*H from mul_nonneg (zero_le_one.trans pow1) h0)
  have expg : Tendsto (fun x : ℝ => Real.exp x / x) atTop atTop := by simpa using (Real.tendsto_exp_div_pow_atTop 1)
  filter_upwards [eventually_gt_atTop (4*P),eventually_gt_atTop (0:ℝ),expg.eventually_gt_atTop (A+1),fromWall] with x xa xp ex wall
  intro T g xt near
  rcases g.wall x xt with far | ⟨d,hit,transl⟩
  · exact ((lt_div_iff₀ xp).mp ex).trans_le far
  apply wall hit
  intro θ θb θK
  rw [←transl θ θb]
  have base := g.central h0 d ⟨xt.1.le,xt.2.le⟩
  by_cases core : (A-1)*x ≤ 0
  · rw [max_eq_left core] at θK
    rw [le_antisymm θK θb.1]
    exact base.trans (by rw [mul_assoc];exact le_mul_of_one_le_left (mul_nonneg h0 (Real.exp_pos _).le) pow1)
  rw [max_eq_right (le_of_not_ge core)] at θK
  let r := κ*x
  let B := (A-1)*x+r
  have rp : 0 < r := mul_pos kp xp
  have kp1 : κ ≤ 1/4 := by nlinarith only [small,mul_nonneg a0 kp.le]
  have ass : 2*B < (m:ℝ)*r := by
    have gt := (div_lt_iff₀ kp).mp hm
    dsimp only [B,r]
    nlinarith only [mul_lt_mul_of_pos_right gt xp,mul_le_mul_of_nonneg_right kp1 xp.le,xp]
  have box : ∀ z:ℂ, |z.re-x|≤r → |z.im|≤B → z ∈ g.domain d := by
    intro z zr zi
    obtain ⟨yt,low⟩ := near z.re zr
    apply g.room d z yt
    have hy := (abs_le.mp zr).1
    dsimp only [B,r] at zi hy
    have scaled := mul_le_mul_of_nonneg_right small xp.le
    have square := mul_le_mul_of_nonneg_left hy a0
    nlinarith only [low,zi,scaled,square,xa,xp]
  have θB : |θ| ≤ B-r := by rw [abs_of_nonneg θb.1];dsimp only [B];linarith
  have high := the_minimal_graph_equation_on_a_logarithmic_rectangle_controls_separation_uniformly_up_to_a_single_angular_collar (g.minimalPair d) rp ass box θB
  exact high.trans (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left base (zero_le_one.trans pow1))
end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.protection_from_the_previous_turns_in_a_radial_neighborhood_forces_an_extra_logarithmic_unit_of_true_angular_width
