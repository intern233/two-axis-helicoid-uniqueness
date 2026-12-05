import TwoAxisHelicoid.PaperAHeightMinusReciprocalCurvatureMaximizerOnEveryActualOneSidedWindowControlsAllMarkedOriginalMaterialOnOneFixedIntrinsicBallAtOnce
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology
/-- At any secondary scale, the vanishing Ekeland error remains small
on all intrinsic windows of fixed secondary radius. No bound on the
ratio of the secondary scale to the core curvature scale is required. -/
theorem an_upper_variational_curvature_law_on_a_fixed_ball_controls_all_competitors_in_every_finite_intrinsic_window_at_any_secondary_scale
    {M:Type*}{l:Filter ℕ}(d h κ:ℕ→M→ℝ)(z:ℕ→M){A:ℝ}(Ap:0<A){ε t:ℕ→ℝ}
    (ez:Tendsto ε l (𝓝 0))(tz:Tendsto t l (𝓝 0))
    (pos:∀ᶠ i in l,0≤ε i ∧ 0<t i ∧ 0<κ i (z i))
    (law:∀ᶠ i in l,∀u:M,d i u≤1/2 → 0<κ i u →
      h i u≤A/κ i u-A/κ i (z i)+ε i*d i u):
    ∀L>0,∀δ>0,∀ᶠ i in l,∀u:M,d i u≤L*t i → 0≤κ i u →
      (h i u+A/κ i (z i)-δ*t i)*κ i u≤A := by
  intro L lp δ dp
  have win:Tendsto (fun i=>L*t i) l (𝓝 0):=by simpa only [mul_zero] using tz.const_mul L
  have err:Tendsto (fun i=>ε i*L) l (𝓝 0):=by simpa only [zero_mul] using ez.mul_const L
  filter_upwards [law,pos,win.eventually_lt_const (by norm_num:0<(1/2:ℝ)),err.eventually_lt_const dp] with i comp good near small u du ku
  rcases ku.eq_or_lt with zero|up
  · rw [←zero,mul_zero];exact Ap.le
  have move:=comp u (du.trans near.le) up
  have toll:ε i*d i u≤δ*t i:=calc
    ε i*d i u≤ε i*(L*t i):=mul_le_mul_of_nonneg_left du good.1
    _ =(ε i*L)*t i:=by ring
    _ ≤δ*t i:=mul_le_mul_of_nonneg_right small.le good.2.1.le
  apply (le_div_iff₀ up).mp
  linarith only [move,toll]

/-- Marks at positive secondary height with a curvature exceeding the
threshold must escape intrinsically faster than that very secondary
scale, including when the curvature and the height each have a finite
nonzero secondary limit. -/
theorem every_strictly_supercritical_positive_mark_above_an_upper_variational_original_curvature_core_escapes_every_fixed_intrinsic_ball_at_its_own_secondary_scale
    {M:Type*}{l:Filter ℕ}(d h κ:ℕ→M→ℝ)(z v:ℕ→M){A:ℝ}(Ap:0<A){ε t:ℕ→ℝ}
    (ez:Tendsto ε l (𝓝 0))(tz:Tendsto t l (𝓝 0))
    (pos:∀ᶠ i in l,0≤ε i ∧ 0<t i ∧ 0<κ i (z i))
    (law:∀ᶠ i in l,∀u:M,d i u≤1/2 → 0<κ i u →
      h i u≤A/κ i u-A/κ i (z i)+ε i*d i u)
    {η H:ℝ}(ep:0<η)(hp:0<H)(above:A<η*H)
    (marked:∀ᶠ i in l,η*t i≤h i (v i) ∧ H≤t i*κ i (v i)):
    Tendsto (fun i=>d i (v i)/t i) l atTop := by
  let δ:=(η-A/H)/2
  have gap:A/H<η:=(div_lt_iff₀ hp).mpr above
  have dp:0<δ:=half_pos (sub_pos.mpr gap)
  have left:0<η-δ:=by dsimp only [δ];linarith only [ep,div_pos Ap hp]
  have beyond:A<(η-δ)*H:=by
    apply (div_lt_iff₀ hp).mp
    dsimp only [δ];linarith only [gap]
  apply Filter.tendsto_atTop.mpr
  intro L
  let W:=max L 1
  have wp:0<W:=zero_lt_one.trans_le (le_max_right _ _)
  have control:=an_upper_variational_curvature_law_on_a_fixed_ball_controls_all_competitors_in_every_finite_intrinsic_window_at_any_secondary_scale d h κ z Ap ez tz pos law W wp δ dp
  filter_upwards [pos,marked,control] with i good mv bounds
  apply (le_max_left L 1).trans
  apply le_of_not_gt
  intro fail
  have near:d i (v i)≤W*t i:=((div_lt_iff₀ good.2.1).mp fail).le
  have ku:0<κ i (v i):=pos_of_mul_pos_right (hp.trans_le mv.2) good.2.1.le
  have cap:=bounds _ near ku.le
  have low:(η-δ)*t i≤h i (v i)+A/κ i (z i)-δ*t i:=by
    rw [sub_mul];linarith only [mv.1,div_pos Ap good.2.2]
  have bad:(η-δ)*H≤A:=calc
    (η-δ)*H≤(η-δ)*(t i*κ i (v i)):=mul_le_mul_of_nonneg_left mv.2 left.le
    _ = ((η-δ)*t i)*κ i (v i):=by ring
    _ ≤ (h i (v i)+A/κ i (z i)-δ*t i)*κ i (v i):=mul_le_mul_of_nonneg_right low ku.le
    _ ≤ A:=cap
  exact beyond.not_ge bad
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_upper_variational_curvature_law_on_a_fixed_ball_controls_all_competitors_in_every_finite_intrinsic_window_at_any_secondary_scale
#print axioms TwoAxisHelicoid.Paper.every_strictly_supercritical_positive_mark_above_an_upper_variational_original_curvature_core_escapes_every_fixed_intrinsic_ball_at_its_own_secondary_scale
