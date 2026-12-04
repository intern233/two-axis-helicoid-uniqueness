import Mathlib.Topology.TietzeExtension
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Topology

theorem complex_extension_off_disk {P : ℂ → ℂ} {R : ℝ}
    (cont : ContinuousOn P {w | R≤‖w‖}) :
    ∃ Q : ℂ → ℂ,Continuous Q ∧ ∀ w : ℂ,R≤‖w‖ → Q w=P w := by
  let U := {w : ℂ | R≤‖w‖}
  have cl : IsClosed U := isClosed_le continuous_const continuous_norm
  let u : C(U,ℝ) := ⟨fun z => (P z.val).re,continuous_re.comp cont.domRestrict⟩
  let v : C(U,ℝ) := ⟨fun z => (P z.val).im,continuous_im.comp cont.domRestrict⟩
  obtain ⟨f,hf⟩ := ContinuousMap.exists_restrict_eq cl u
  obtain ⟨g,hg⟩ := ContinuousMap.exists_restrict_eq cl v
  let Q := fun w : ℂ => (⟨f w,g w⟩ : ℂ)
  have cq : Continuous Q := by
    have e : Q=fun w => ((f w:ℝ):ℂ)+((g w:ℝ):ℂ)*I := by
      funext w
      exact (Complex.re_add_im (Q w)).symm
    rw [e]
    exact (continuous_ofReal.comp f.continuous).add ((continuous_ofReal.comp g.continuous).mul continuous_const)
  have eq (w : ℂ) (h : R≤‖w‖) : Q w=P w :=
    Complex.ext (DFunLike.congr_fun hf (⟨w,h⟩ : U)) (DFunLike.congr_fun hg (⟨w,h⟩ : U))
  exact ⟨Q,cq,eq⟩

/-- Extend the actual horizontal projection across the bounded hole in a
complex height coordinate. Two points displaced by a sufficiently large
purely imaginary amount still have distinct extended projections,
including when one of those points belongs to the filled-in disk. -/
theorem far_height_secant_ne_zero_after_filling {P : ℂ → ℂ} {R : ℝ} (rpos : 0≤R)
    (cont : ContinuousOn P {w | R≤‖w‖})
    (apart : ∀ z w : ℂ,R≤‖z‖ → R≤‖w‖ → z.re=w.re → z≠w → P z≠P w)
    (escape : ∀ A B : ℝ,∃ L : ℝ,∀ w : ℂ,L<‖w‖ → |w.re|≤A → B<‖P w‖) :
    ∃ Q : ℂ → ℂ,Continuous Q ∧ (∀ w : ℂ,R≤‖w‖ → Q w=P w) ∧
      ∃ T : ℝ,0<T ∧ ∀ t : ℝ,T≤t → ∀ w : ℂ,Q (w+(t:ℂ)*I)≠Q w := by
  obtain ⟨Q,cq,eq⟩ := complex_extension_off_disk cont
  obtain ⟨B,bound⟩ := (isCompact_closedBall (0:ℂ) R).exists_bound_of_continuousOn cq.continuousOn
  obtain ⟨L,far⟩ := escape R B
  let T := 1+R+max R L
  have tpos : 0<T := by dsimp only [T]; linarith [le_max_left R L]
  refine ⟨Q,cq,eq,T,tpos,?_⟩
  intro t ht w
  let z := w+(t:ℂ)*I
  have shift : 0<t := tpos.trans_le ht
  have zre : z.re=w.re := by simp [z]
  have span : t≤‖z‖+‖w‖ := by
    have rt : ‖z-w‖=t := by simp [z,Real.norm_eq_abs,abs_of_pos shift]
    exact rt ▸ norm_sub_le z w
  have major : R+max R L<t := by dsimp only [T] at ht; linarith
  have small {x : ℂ} (h : ‖x‖<R) : ‖Q x‖≤B := bound x (by simpa using h.le)
  change Q z≠Q w
  by_cases hw : R≤‖w‖
  · by_cases hz : R≤‖z‖
    · rw [eq z hz,eq w hw]
      apply apart z w hz hw zre
      intro e
      have zero : (t:ℂ)*I=0 := by simpa [z] using e
      exact (mul_ne_zero (ofReal_ne_zero.mpr shift.ne') I_ne_zero) zero
    · have short : ‖z‖<R := lt_of_not_ge hz
      have lw : L<‖w‖ := by linarith [le_max_right R L]
      have pw := far w lw (zre ▸ (abs_re_le_norm z).trans short.le)
      rw [eq w hw]
      exact fun e => pw.not_ge ((congrArg norm e) ▸ small short)
  · have short : ‖w‖<R := lt_of_not_ge hw
    have lz : max R L<‖z‖ := by linarith
    have pz := far z ((le_max_right R L).trans_lt lz) (zre.symm ▸ (abs_re_le_norm w).trans short.le)
    rw [eq z ((le_max_left R L).trans lz.le)]
    exact fun e => pz.not_ge ((congrArg norm e).symm ▸ small short)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.far_height_secant_ne_zero_after_filling
