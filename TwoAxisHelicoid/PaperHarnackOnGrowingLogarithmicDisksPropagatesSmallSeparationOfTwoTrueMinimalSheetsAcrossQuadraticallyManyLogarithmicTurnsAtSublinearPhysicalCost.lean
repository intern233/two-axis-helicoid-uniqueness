import TwoAxisHelicoid.SectorHarnackChain
noncomputable section
namespace TwoAxisHelicoid
open Set Function Filter Metric Topology Complex
open scoped Topology ContDiff
/-- At physical radius exp L, log-chart disks of radius κ L allow an ordered separation to be transferred over c L² of angular distance, at a cost of at most a universal constant times the fourth root of the physical radius. All estimates on the two functions are the genuine minimal graph equation and slope bounds. -/
theorem large_logarithmic_disks_propagate_the_separation_of_two_ordered_minimal_graphs_through_quadratic_logarithmic_width_with_only_fourth_root_physical_growth {κ:ℝ}(kp:0<κ):∃ c : ℝ, 0 < c ∧ ∀ {L:ℝ},0<L → ∀ {u₁ u₂ : ℂ → ℝ} {U : Set ℂ} (_openU : IsOpen U)
    (_smooth₁ : ∀ z ∈ U, ContDiffAt ℝ 2 u₁ z) (_smooth₂ : ∀ z ∈ U, ContDiffAt ℝ 2 u₂ z)
    (_minimal₁ : ∀ z ∈ U, SublinearSepLogMinimal u₁ z)
    (_minimal₂ : ∀ z ∈ U, SublinearSepLogMinimal u₂ z)
    (_gradient₁ : ∀ z ∈ U, fderiv ℝ u₁ z 1 ^ 2 + fderiv ℝ u₁ z I ^ 2  ≤  Real.exp (2 * z.re) / 4)
    (_gradient₂ : ∀ z ∈ U, fderiv ℝ u₂ z 1 ^ 2 + fderiv ℝ u₂ z I ^ 2  ≤  Real.exp (2 * z.re) / 4)
    {S:Set ℂ} (_conv:Convex ℝ S)
    (_window:∀p∈S,closedBall p (κ*L)⊆U)
    (_ord:∀p∈S,∀z∈ball p (κ*L),u₁ z<u₂ z)
    {z w:ℂ}(_zp:z∈S)(_wp:w∈S)(_length:‖w-z‖ ≤ c*L^2),
    u₂ z-u₁ z ≤ minimalGraphSeparationHarnackConstant^2*Real.exp (L/4)*(u₂ w-u₁ w):=by
  let C:=minimalGraphSeparationHarnackConstant
  have c1:1 ≤ C:=sector_harnack_constant_one_le
  have Cpos:0<C:=zero_lt_one.trans_le c1
  let h:=Real.log C+1
  have logNN:0 ≤ Real.log C:=Real.log_nonneg c1
  have hp:0<h:=by dsimp only [h];linarith
  let c:=κ/(16*h)
  refine ⟨c,div_pos kp (by positivity),?_⟩
  intro L lp u₁ u₂ U op sm₁ sm₂ min₁ min₂ grad₁ grad₂ S conv win ord z w zp wp len
  let d:=L/(4*h)
  have dp:0<d:=div_pos lp (by positivity)
  let m:ℕ:=⌈d⌉₊+1
  have lo:d<(m:ℝ):=by dsimp only [m];push_cast;linarith only [Nat.le_ceil d]
  have hi:(m:ℝ) ≤ d+2:=by dsimp only [m];push_cast;linarith only [Nat.ceil_lt_add_one dp.le]
  have eqc:16*h*c=κ:=by dsimp only [c];field_simp [hp.ne']
  have eqd:4*h*d=L:=by dsimp only [d];field_simp [hp.ne']
  have step:2*‖w-z‖<(m:ℝ)*(κ*L):=by
    have two:2*c*L^2=d*(κ*L)/2:=by dsimp only [c,d];field_simp [hp.ne'];ring
    nlinarith only [len,two,mul_lt_mul_of_pos_right lo (mul_pos kp lp),mul_pos dp (mul_pos kp lp)]
  have base:=sector_harnack_log_segment op sm₁ sm₂ min₁ min₂ grad₁ grad₂ conv (mul_pos kp lp) win ord zp wp step
  have power:C^m ≤ C^2*Real.exp (L/4):=by
    have ex:C^m=Real.exp ((m:ℝ)*Real.log C):=by rw [mul_comm,Real.exp_mul,Real.exp_log Cpos,Real.rpow_natCast]
    have ex2:C^2=Real.exp (2*Real.log C):=by rw [two_mul,Real.exp_add,Real.exp_log Cpos,pow_two]
    rw [ex,ex2,←Real.exp_add,Real.exp_le_exp]
    have hd:d*Real.log C ≤ L/4:=by dsimp only [h] at eqd;nlinarith only [eqd,dp]
    nlinarith only [mul_le_mul_of_nonneg_right hi logNN,hd]
  have ordered:0 ≤ u₂ w-u₁ w:=(sub_pos.mpr (ord w wp w (mem_ball_self (mul_pos kp lp)))).le
  exact base.trans (mul_le_mul_of_nonneg_right power ordered)
end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.large_logarithmic_disks_propagate_the_separation_of_two_ordered_minimal_graphs_through_quadratic_logarithmic_width_with_only_fourth_root_physical_growth
