import TwoAxisHelicoid.PaperPhysicalLogHalfplane
import TwoAxisHelicoid.PaperClosedRoundHeightTail
import TwoAxisHelicoid.PaperActualGaussHalfplanePole

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology
open scoped Topology

/-- In a punctured finite disk, a genuine closed positive Gauss
half-plane forces arbitrarily high Gauss logarithm arbitrarily near the
puncture. Univalence over large real part follows from the other inverse
law; neither is supplied externally. -/
theorem bb_gauss_halfplane_puncture_data {ρ R kappa : ℝ} (_rp : 0<ρ) (small : ρ<R)
    {F : ℂ→ℂ} (af : AnalyticOnNhd ℂ F {z : ℂ | 0<‖z‖ ∧ ‖z‖<R})
    {W : BBClosedRoundTail 0 ρ→ℂ}
    (plus : BBNormLogInverse (BBClosedRoundTail 0 ρ) W (fun z=>F z.val-(kappa:ℂ))) :
    (∀ A : ℝ,∃ᶠ z in 𝓝[≠] (0:ℂ),A<(F z).re) ∧
      InjOn F {z : ℂ | 0<‖z‖ ∧ ‖z‖<ρ ∧ kappa<(F z).re} := by
  constructor
  · intro A
    by_contra no
    have ev : ∀ᶠ z in 𝓝[≠] (0:ℂ),(F z).re≤A := by simpa only [not_frequently,not_lt] using no
    obtain ⟨δ,dp,cut⟩ := Metric.mem_nhdsWithin_iff.mp ev
    let S := closedBall (0:ℂ) ρ ∩ {z : ℂ | δ/2≤‖z‖}
    have cs : IsCompact S := (isCompact_closedBall (0:ℂ) ρ).inter_right (isClosed_le continuous_const continuous_norm)
    have cont : ContinuousOn F S := by
      apply af.continuousOn.mono
      intro z hz
      exact ⟨(half_pos dp).trans_le hz.2,(by simpa [mem_closedBall,dist_zero_right] using hz.1 : ‖z‖≤ρ).trans_lt small⟩
    obtain ⟨D,bd⟩ := cs.exists_bound_of_continuousOn cont
    let t := max 0 (max A D-kappa)+1
    have tp : 0<t := by dsimp [t]; linarith [le_max_left 0 (max A D-kappa)]
    have big : max A D<t+kappa := by dsimp [t]; linarith [le_max_right 0 (max A D-kappa)]
    let x := plus.param (t:ℂ)
    have eq := plus.right (t:ℂ) (by simpa using tp.le)
    have re : (F x.val).re=t+kappa := by
      have real := congrArg Complex.re eq
      change (F x.val-(kappa:ℂ)).re=(t:ℂ).re at real
      simp only [sub_re,ofReal_re] at real
      linarith
    by_cases near : ‖x.val‖<δ
    · have h : (F x.val).re≤A := cut ⟨(by simpa [mem_ball,dist_zero_right] using near),norm_pos_iff.mp x.property.1⟩
      linarith [le_max_left A D]
    · have mem : x.val∈S := ⟨by simpa [mem_closedBall,dist_zero_right] using x.property.2,
        (show δ/2≤‖x.val‖ from by linarith [le_of_not_gt near])⟩
      linarith [le_max_right A D,bd x.val mem,Complex.re_le_norm (F x.val)]
  · intro x hx y hy eq
    let u : BBClosedRoundTail 0 ρ := ⟨x,hx.1,hx.2.1.le⟩
    let v : BBClosedRoundTail 0 ρ := ⟨y,hy.1,hy.2.1.le⟩
    have pu := plus.left u (by change 0≤(F x-(kappa:ℂ)).re; simp only [sub_re,ofReal_re]; linarith [hx.2.2])
    have pv := plus.left v (by change 0≤(F y-(kappa:ℂ)).re; simp only [sub_re,ofReal_re]; linarith [hy.2.2])
    have same : u=v := pu.symm.trans (by simpa only [show F u.val=F v.val from eq] using pv)
    exact congrArg Subtype.val same

theorem bb_actual_gauss_double_pole_of_log_halfplane {ρ R kappa : ℝ} (rp : 0<ρ) (small : ρ<R)
    {F : ℂ→ℂ} (af : AnalyticOnNhd ℂ F {z : ℂ | 0<‖z‖ ∧ ‖z‖<R})
    {W : BBClosedRoundTail 0 ρ→ℂ}
    (plus : BBNormLogInverse (BBClosedRoundTail 0 ρ) W (fun z=>F z.val-(kappa:ℂ)))
    (X : ℂ→Fin 3→ℝ) (matchF : ∀ z : ℂ,0<‖z‖ → ‖z‖<ρ → immersionGaussMap X z=exp (F z)) :
    MeromorphicAt (immersionGaussLogDerivative X) 0 ∧
      meromorphicOrderAt (immersionGaussLogDerivative X) 0=((-2:ℤ):WithTop ℤ) := by
  obtain ⟨high,inj⟩ := bb_gauss_halfplane_puncture_data rp small af plus
  apply immersion_gauss_double_pole_of_univalent_log_halfplane X F rp
    (fun z hz hs=>(af z ⟨hz,hs.trans small⟩).differentiableAt) matchF _ inj
  intro K
  let A := max K 0+1
  have large := high (Real.log A)
  have pos : 0<A := by dsimp [A]; positivity
  have all : ∀ᶠ z in 𝓝[≠] (0:ℂ), 0<‖z‖ ∧ ‖z‖<ρ := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) rp)] with z hn hz
    exact ⟨norm_pos_iff.mpr hn,mem_ball_zero_iff.mp hz⟩
  apply (large.and_eventually all).mono
  intro z hz
  rw [matchF z hz.2.1 hz.2.2,Complex.norm_exp]
  have e := Real.exp_lt_exp.mpr hz.1
  rw [Real.exp_log pos] at e
  dsimp [A] at e
  linarith [le_max_left K 0]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.bb_gauss_halfplane_puncture_data
#print axioms TwoAxisHelicoid.Paper.bb_actual_gauss_double_pole_of_log_halfplane
