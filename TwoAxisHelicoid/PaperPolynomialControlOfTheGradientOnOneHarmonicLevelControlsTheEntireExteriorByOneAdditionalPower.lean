import TwoAxisHelicoid.PaperOneInteriorObservationOfAPositiveHarmonicDiskBoundsItsCenter
import Mathlib.Analysis.Normed.Affine.AddTorsor

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology InnerProductSpace
open scoped Topology

private theorem positive_region_growth_from_nearby_boundary {u : ℂ → ℝ} {U : Set ℂ}
    (op : IsOpen U) (har : HarmonicOnNhd u (closure U)) (pos : ∀ p∈U, 0<u p)
    {A B L : ℝ} (a0 : 0≤A) (b0 : 0≤B)
    {a : ℂ} (p : ℂ) (boundary : ∀ q∈frontier U, dist q p≤dist p a → (u q=0 ∧ ‖scalarComplexCoefficient u q‖≤B) ∨ ‖q‖≤L)
    (cap : ∀ y∈U, ‖y‖≤L+1 → u y≤A) (out : a∉U) (inside : p∈U) :
    u p ≤ (1+2*dist p a)*(A+B) := by
  let R := infDist p Uᶜ
  have ne : Uᶜ.Nonempty := ⟨a,out⟩
  have rp : 0<R := (infDist_pos_iff_notMem_closure ne).mp (by rw [op.isClosed_compl.closure_eq]; exact not_not.mpr inside)
  obtain ⟨q,qout,qd⟩ := op.isClosed_compl.exists_infDist_eq_dist ne p
  have rad : dist q p=R := (dist_comm q p).trans qd.symm
  have bound : R ≤ dist p a := infDist_le_dist_of_mem out
  have cover : ball p R ⊆ U := ball_infDist_compl_subset
  have cb : closedBall p R ⊆ closure U := by rw [← closure_ball _ rp.ne']; exact closure_mono cover
  have cq : q∈closedBall p R := mem_closedBall.mpr rad.le
  have fr : q∈frontier U := by rw [frontier,op.interior_eq]; exact ⟨cb cq,qout⟩
  obtain ⟨ε,ep,sub⟩ := (isCompact_closedBall p R).exists_thickening_subset_open
    (isOpen_setOfPred_harmonicAt u) (fun w hw => har w (cb hw))
  rw [thickening_closedBall ep rp.le] at sub
  obtain ⟨F,ha,eq⟩ := HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq sub
  have incl : closedBall p R ⊆ ball p (ε+R) := closedBall_subset_ball (lt_add_of_pos_left R ep)
  have hq := incl cq
  have all := ball_subset_closedBall.trans incl
  have hol : DifferentiableOn ℂ F (ball p R) := fun z hz => (ha z (all hz)).differentiableWithinAt
  have positive (z : ℂ) (hz : z∈ball p R) : 0<(F z).re := (pos z (cover hz)).trans_eq (eq (all hz)).symm
  have normNear (z : ℂ) (close : dist z q≤1) (small : ‖q‖≤L) : ‖z‖≤L+1 := by
    have tri := dist_triangle z q 0
    simp only [dist_zero_right] at tri
    linarith
  rcases boundary q fr (rad.trans_le bound) with ⟨zero,bq⟩|core
  · have eqn : (fun w => (F w).re) =ᶠ[𝓝 q] u := by
      filter_upwards [isOpen_ball.mem_nhds hq] with w hw using eq hw
    have d := (ha q hq).differentiableAt
    have low := positive_disk_boundary_gradient rp rad hol positive ((eq hq).trans zero) d
    rw [show (F p).re=u p from eq (all (mem_ball_self rp)),holomorphic_derivative_from_real_germ d eqn] at low
    have bound1 := mul_le_mul_of_nonneg_left bq (by positivity : 0≤2*R)
    nlinarith [mul_le_mul_of_nonneg_right bound b0,mul_nonneg (dist_nonneg (x:=p) (y:=a)) a0]
  · by_cases short : R≤1
    · have upper := cap p inside (normNear p (by simpa only [←rad,dist_comm q p] using short) core)
      nlinarith [mul_nonneg (dist_nonneg (x:=p) (y:=a)) (add_nonneg a0 b0)]
    have R1 : 1<R := lt_of_not_ge short
    let y := AffineMap.lineMap q p R⁻¹
    have normCoef : 0≤1-R⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ R1.le)
    have dq : dist y q=1 := by
      rw [show y=AffineMap.lineMap q p R⁻¹ from rfl,dist_lineMap_left,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr rp),rad,inv_mul_cancel₀ rp.ne']
    have dy : dist y p=R-1 := by
      rw [show y=AffineMap.lineMap q p R⁻¹ from rfl,dist_lineMap_right,Real.norm_eq_abs,abs_of_nonneg normCoef,rad]
      field_simp
    have hy : y∈ball p R := mem_ball.mpr (dy.trans_lt (sub_lt_self _ zero_lt_one))
    have observed := cap y (cover hy) (normNear y dq.le core)
    have low := positive_holomorphic_real_part_disk_interior_observation rp hol positive hy
    rw [show (F p).re=u p from eq (all (mem_ball_self rp)),show (F y).re=u y from eq (all hy),dy] at low
    have e := mul_le_mul_of_nonneg_left observed (by linarith : 0≤R+(R-1))
    nlinarith [mul_le_mul_of_nonneg_right bound a0,mul_nonneg (dist_nonneg (x:=p) (y:=a)) b0]

private theorem one_polynomial_level_bounds_positive_part {u : ℂ → ℝ} {r R B : ℝ} (k:ℕ)
    (hr : r<R) (hR : 0<R) (bp : 0≤B)
    (har : ∀ z : ℂ, r<‖z‖ → HarmonicAt u z)
    (level : ∀ z : ℂ, R<‖z‖ → u z=0 → ‖scalarComplexCoefficient u z‖≤B*(1+‖z‖)^k) :
    ∃ C : ℝ, 0≤C ∧ ∀ z : ℂ, R<‖z‖ → u z ≤ (1+2*‖z‖)^(k+1)*C := by
  let U := {z : ℂ | R<‖z‖} ∩ u ⁻¹' Ioi 0
  have op : IsOpen U := ContinuousOn.isOpen_inter_preimage
    (fun z hz => (har z (hr.trans hz)).1.continuousAt.continuousWithinAt)
    (isOpen_lt continuous_const continuous_norm) isOpen_Ioi
  have extd (q : ℂ) (h : q∈closure U) : R≤‖q‖ :=
    closure_minimal (t := {z : ℂ | R≤‖z‖}) (fun z (h : z∈U) => (show R<‖z‖ from h.1).le)
      (isClosed_le continuous_const continuous_norm) h
  have hv : HarmonicOnNhd u (closure U) := fun z hz => har z (hr.trans_le (extd z hz))
  have border (q : ℂ) (bq : q∈frontier U) : (u q=0 ∧ ‖scalarComplexCoefficient u q‖≤B*(1+‖q‖)^k) ∨ ‖q‖≤R := by
    by_cases strict : R<‖q‖
    · left
      have zero : u q=0 := by
        apply le_antisymm
        · by_contra! high
          exact bq.2 (op.interior_eq.symm ▸ (show q∈U from ⟨strict,high⟩))
        · by_contra! low
          obtain ⟨p,hp,below⟩ := ((mem_closure_iff_frequently.mp bq.1).and_eventually
            ((har q (hr.trans strict)).1.continuousAt.tendsto.eventually (gt_mem_nhds low))).exists
          exact (not_lt_of_ge (show 0≤u p from hp.2.le)) below
      exact ⟨zero,level q strict zero⟩
    · exact Or.inr (le_of_not_gt strict)
  let K := closedBall (0:ℂ) (R+1) ∩ {z : ℂ | R≤‖z‖}
  have compact : IsCompact K := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  obtain ⟨A,cap⟩ := compact.exists_bound_of_continuousOn (f:=u)
    (fun z (hz : z∈K) => (har z (hr.trans_le hz.2)).1.continuousAt.continuousWithinAt)
  refine ⟨|A|+B,add_nonneg (abs_nonneg _) bp,?_⟩
  intro p hp
  by_cases pos : 0<u p
  · have out : (0:ℂ)∉U := fun h => (not_lt_of_ge hR.le) (by simpa using h.1)
    let H:=(1+2*‖p‖)^k
    have one:1≤1+2*‖p‖:=by linarith only [norm_nonneg p]
    have unit:1≤H:=one_le_pow₀ one
    have localBound(q:ℂ)(fr:q∈frontier U)(near:dist q p≤dist p 0):
        (u q=0 ∧ ‖scalarComplexCoefficient u q‖≤B*H) ∨ ‖q‖≤R:=by
      rcases border q fr with ⟨z,b⟩|core
      · left
        have tri:=dist_triangle q p 0
        simp only [dist_zero_right] at tri near
        have small:1+‖q‖≤1+2*‖p‖:=by linarith
        exact ⟨z,b.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) small k) bp)⟩
      · exact Or.inr core
    have e := positive_region_growth_from_nearby_boundary op hv (fun _ h => h.2) (abs_nonneg A) (mul_nonneg bp (zero_le_one.trans unit)) p localBound
      (fun z hz small => (le_abs_self _).trans ((show |u z|≤A from cap z ⟨mem_closedBall_zero_iff.mpr small,(show R<‖z‖ from hz.1).le⟩).trans (le_abs_self _))) out ⟨hp,pos⟩
    simp only [dist_zero_right] at e
    calc
      u p≤(1+2*‖p‖)*(|A|+B*H):=e
      _≤(1+2*‖p‖)*(|A| *H+B*H):=mul_le_mul_of_nonneg_left (add_le_add (le_mul_of_one_le_right (abs_nonneg _) unit) le_rfl) (zero_le_one.trans one)
      _=(1+2*‖p‖)^(k+1)*(|A|+B):=by dsimp only [H];rw [pow_succ];ring
  · exact (le_of_not_gt pos).trans (by positivity)


/-- A polynomial bound of degree k on the gradient along a single level gives
growth of degree at most k+1 throughout the exterior harmonic domain. -/
theorem a_polynomial_bound_on_the_gradient_on_one_level_controls_every_value_of_an_exterior_harmonic_function_by_one_additional_power
    {u : ℂ → ℝ} {r R B : ℝ} (k:ℕ) (hr : r<R) (hR : 0<R) (bp : 0≤B) (c : ℝ)
    (har : ∀ z : ℂ, r<‖z‖ → HarmonicAt u z)
    (level : ∀ z : ℂ, R<‖z‖ → u z=c → ‖scalarComplexCoefficient u z‖≤B*(1+‖z‖)^k) :
    ∃ C : ℝ, 0≤C ∧ ∀ z : ℂ, R<‖z‖ → |u z| ≤ (1+2*‖z‖)^(k+1)*C := by
  let v := fun z => u z-c
  have hv (z : ℂ) (hz : r<‖z‖) : HarmonicAt v z := (har z hz).sub (harmonicAt_const c)
  have slope (z : ℂ) (hz : R<‖z‖) (zero : v z=0) : ‖scalarComplexCoefficient v z‖≤B*(1+‖z‖)^k := by
    have d : fderiv ℝ v z=fderiv ℝ u z := ((har z (hr.trans hz)).1.differentiableAt two_ne_zero).hasFDerivAt.sub_const c |>.fderiv
    simpa only [scalarComplexCoefficient,d] using level z hz (sub_eq_zero.mp zero)
  obtain ⟨A,ap,plus⟩ := one_polynomial_level_bounds_positive_part k hr hR bp hv slope
  obtain ⟨D,dp,minus⟩ := one_polynomial_level_bounds_positive_part (u:=fun z => -v z) k hr hR bp
    (fun z hz => (hv z hz).neg) (by
      intro z hz zero
      have negD : fderiv ℝ (fun w => -v w) z= -(fderiv ℝ v z) := ((hv z (hr.trans hz)).1.differentiableAt two_ne_zero).hasFDerivAt.neg.fderiv
      have eq : scalarComplexCoefficient (fun w => -v w) z= -scalarComplexCoefficient v z := by
        simp only [scalarComplexCoefficient,negD,neg_apply,Complex.ofReal_neg]
        ring
      rw [eq,norm_neg]
      exact slope z hz (neg_eq_zero.mp zero))
  refine ⟨A+D+|c|,by positivity,?_⟩
  intro z hz
  have e := plus z hz
  have f := minus z hz
  dsimp only [v] at e f
  have unit:1≤(1+2*‖z‖)^(k+1):=one_le_pow₀ (by linarith only [norm_nonneg z])
  have t:=zero_le_one.trans unit
  apply abs_le.mpr
  constructor <;> nlinarith only [e,f,le_abs_self c,neg_le_abs c,mul_nonneg t ap,mul_nonneg t dp,le_mul_of_one_le_left (abs_nonneg c) unit]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_polynomial_bound_on_the_gradient_on_one_level_controls_every_value_of_an_exterior_harmonic_function_by_one_additional_power

