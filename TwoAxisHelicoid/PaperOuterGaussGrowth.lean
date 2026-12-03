import TwoAxisHelicoid.PaperHarmonicExteriorGrowth
import TwoAxisHelicoid.PaperLocalGaussGradient
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Filter Set Metric Topology InnerProductSpace
open scoped Topology

/-- A bound on the spherical derivative on an exterior region bounds the
growth of log norm, even when the holomorphic Gauss map has nonzero winding. -/
theorem exterior_log_norm_growth_of_outer_levels {g : ℂ → ℂ} {r D T : ℝ} (hr : 0≤r) (dp : 0≤D)
    (hol : ∀ w : ℂ, r<‖w‖ → AnalyticAt ℂ g w ∧ g w≠0)
    (grad : ∀ w : ℂ, r<‖w‖ → T≤|Real.log ‖g w‖| → ‖logDeriv g w‖ ≤ D*
      (Real.exp (Real.log ‖g w‖)+Real.exp (-(Real.log ‖g w‖)))^2) :
    ∃ R c C : ℝ, r<R ∧ 0≤c ∧ 0≤C ∧ ∀ w : ℂ, R<‖w‖ → |Real.log ‖g w‖|≤c+2*‖w‖*C := by
  let u := fun w => Real.log ‖g w‖
  let R := r+1
  have rR : r<R := lt_add_one _
  have rp := hr.trans_lt rR
  have har (w : ℂ) (hw : r<‖w‖) : HarmonicAt u w := (hol w hw).1.harmonicAt_log_norm (hol w hw).2
  have cont : ContinuousOn u (sphere (0:ℂ) R) := by
    intro w hw
    have eq : ‖w‖=R := by simpa only [mem_sphere,dist_zero_right] using hw
    exact (har w (eq.symm ▸ rR)).1.continuousAt.continuousWithinAt
  obtain ⟨A,cap⟩ := (isCompact_sphere (0:ℂ) R).exists_bound_of_continuousOn cont
  let c := max |A| |T| + 1
  have cp : 0<c := by dsimp only [c]; linarith [le_max_left |A| |T|,abs_nonneg A]
  have tc : T≤c := by dsimp only [c]; linarith [le_max_right |A| |T|,le_abs_self T]
  let C := D*(Real.exp c+Real.exp (-c))^2
  have cc : 0≤C := mul_nonneg dp (sq_nonneg _)
  refine ⟨R,c,C,rR,cp.le,cc,exterior_harmonic_growth_from_two_levels rR rp cc cp.le har ?_ ?_⟩
  · intro w hw
    have v := cap w (by simpa only [mem_sphere,dist_zero_right] using hw)
    exact (show |u w|≤A from v).trans_lt ((le_abs_self A).trans_lt ((le_max_left |A| |T|).trans_lt (lt_add_one _)))
  · intro w hw eq
    obtain ⟨_,_,_,_,coeff⟩ := local_log_and_log_norm_gradient (hol w (rR.trans hw)).1 (hol w (rR.trans hw)).2
    have sg : u w=c ∨ u w= -c := by
      rcases le_total 0 (u w) with pos|neg
      · exact Or.inl ((abs_of_nonneg pos).symm.trans eq)
      · right
        rw [abs_of_nonpos neg] at eq
        linarith
    have v : Real.exp (u w)+Real.exp (-(u w))=Real.exp c+Real.exp (-c) := by
      rcases sg with h|h
      · rw [h]
      · rw [h,neg_neg,add_comm]
    rw [show scalarComplexCoefficient u w=logDeriv g w from coeff]
    have b := grad w (rR.trans hw) (by change T≤|u w|; rw [eq]; exact tc)
    change ‖logDeriv g w‖≤D*(Real.exp (u w)+Real.exp (-(u w)))^2 at b
    simpa only [C,v] using b

/-- In a conformal puncture, the natural weight from a height double pole
converts a spherical derivative bound into inverse-linear log-norm growth. -/
theorem puncture_log_norm_growth_of_outer_levels {g : ℂ → ℂ} {D T : ℝ} (dp : 0≤D)
    (data : ∀ᶠ z in 𝓝[≠] (0:ℂ), AnalyticAt ℂ g z ∧ g z≠0 ∧
      (T≤|Real.log ‖g z‖| → ‖z‖^2*‖logDeriv g z‖ ≤ D*(Real.exp (Real.log ‖g z‖)+Real.exp (-(Real.log ‖g z‖)))^2)) :
    ∃ s C : ℝ, 0<s ∧ 0<C ∧ ∀ z : ℂ, 0<‖z‖ → ‖z‖<s →
      AnalyticAt ℂ g z ∧ g z≠0 ∧ |Real.log ‖g z‖|≤C/‖z‖ := by
  obtain ⟨δ,hδ,inside⟩ := Metric.mem_nhdsWithin_iff.mp data
  let G := fun w : ℂ => g w⁻¹
  let r := δ⁻¹
  have rp : 0<r := inv_pos.mpr hδ
  have geo {w : ℂ} (hw : r<‖w‖) : w⁻¹ ∈ ball (0:ℂ) δ ∩ {0}ᶜ := by
    have wp := rp.trans hw
    refine ⟨mem_ball_zero_iff.mpr ?_,inv_ne_zero (norm_pos_iff.mp wp)⟩
    rw [norm_inv]
    simpa only [r,inv_inv] using (inv_lt_inv₀ wp rp).mpr hw
  have ag (w : ℂ) (hw : r<‖w‖) : AnalyticAt ℂ G w ∧ G w≠0 :=
    ⟨(inside (geo hw)).1.comp (analyticAt_id.inv (norm_pos_iff.mp (rp.trans hw))), (inside (geo hw)).2.1⟩
  have grad (w : ℂ) (hw : r<‖w‖) (high : T≤|Real.log ‖G w‖|) : ‖logDeriv G w‖ ≤
      D*(Real.exp (Real.log ‖G w‖)+Real.exp (-(Real.log ‖G w‖)))^2 := by
    have d : HasDerivAt G (deriv g w⁻¹ * (-(w^2)⁻¹)) w :=
      (inside (geo hw)).1.differentiableAt.hasDerivAt.comp w (hasDerivAt_inv (norm_pos_iff.mp (rp.trans hw)))
    have eq : logDeriv G w = logDeriv g w⁻¹ * (-(w^2)⁻¹) := by
      rw [logDeriv_apply,logDeriv_apply,d.deriv]
      dsimp only [G]
      ring
    rw [eq,norm_mul,norm_neg,norm_inv,norm_pow]
    simpa only [G,norm_inv,inv_pow,mul_comm] using (inside (geo hw)).2.2 high
  obtain ⟨R,c,C,rR,cp,cc,b⟩ := exterior_log_norm_growth_of_outer_levels rp.le dp ag grad
  have hp := rp.trans rR
  let s := min 1 R⁻¹
  have sp : 0<s := lt_min zero_lt_one (inv_pos.mpr hp)
  refine ⟨s,c+2*C+1,sp,by positivity,?_⟩
  intro z p low
  have outside : R<‖z⁻¹‖ := by
    rw [norm_inv]
    have h := low.trans_le (min_le_right 1 R⁻¹)
    simpa only [inv_inv] using (inv_lt_inv₀ (inv_pos.mpr hp) p).mpr h
  have hreg := inside (geo (rR.trans outside))
  simp only [inv_inv] at hreg
  refine ⟨hreg.1,hreg.2.1,?_⟩
  have e := b z⁻¹ outside
  simp only [G,inv_inv,norm_inv] at e
  apply (le_div_iff₀ p).mpr
  have z1 : ‖z‖≤1 := low.le.trans (min_le_left _ _)
  have h := mul_le_mul_of_nonneg_right e p.le
  rw [add_mul,show 2*‖z‖⁻¹*C*‖z‖=2*C by field_simp] at h
  linarith [mul_le_mul_of_nonneg_left z1 cp]

end TwoAxisHelicoid.Paper
