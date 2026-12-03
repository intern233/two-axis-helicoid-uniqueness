module

public import TwoAxisHelicoid.SignedSquareBoundary
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

public section
namespace TwoAxisHelicoid
open Complex Topology

private theorem positive_interpolation (t : unitInterval) {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    0<(1-(t:ℝ))*a+(t:ℝ)*b := by
  rcases eq_or_lt_of_le t.2.1 with h|h
  · rw [←h]
    simpa using ha
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr t.2.2) ha.le) (mul_pos h hb)

private theorem negative_interpolation (t : unitInterval) {a b : ℝ} (ha : a<0) (hb : b<0) :
    (1-(t:ℝ))*a+(t:ℝ)*b<0 := by
  simpa only [mul_neg,←neg_add,neg_pos] using positive_interpolation t (neg_pos.mpr ha) (neg_pos.mpr hb)

/-- The boundary of a plane rectangle with curved sides winds once
around the origin whenever opposite sides lie in their respective open
coordinate half-planes. An explicit straight homotopy stays in those
half-planes along the entire boundary. -/
theorem graph_rectangle_peripheral_loop (A : C(unitInterval × unitInterval,ℂ))
    (bottom : ∀ u, (A (u,0)).re<0) (top : ∀ u, 0<(A (u,1)).re)
    (left : ∀ v, 0<(A (0,v)).im) (right : ∀ v, (A (1,v)).im<0) :
    ∃ (e : C(unitInterval,unitInterval × unitInterval)) (H : C(unitInterval × unitInterval,ℂ)),
      e 1=e 0 ∧ (∀ s, (e s).2=0 ∨ (e s).2=1 ∨ (e s).1=0 ∨ (e s).1=1) ∧
      (∀ q, H q≠0) ∧
      (∀ s : unitInterval, H (0,s)=exp ((2*(Real.pi:ℂ)*Complex.I)*((s:ℝ):ℂ))) ∧
      (∀ s, H (1,s)=A (e s)) ∧ ∀ r : unitInterval, H (r,1)=H (r,0) := by
  let κ : ℂ := 2*(Real.pi:ℂ)*Complex.I
  let z : C(unitInterval,ℂ) := ⟨fun s => exp (κ*((s:ℝ):ℂ)),
    continuous_exp.comp (continuous_const.mul (continuous_ofReal.comp continuous_subtype_val))⟩
  have closed : z 1=z 0 := by
    simp only [z,κ,ContinuousMap.coe_mk,show ((1:unitInterval):ℝ)=1 from rfl,show ((0:unitInterval):ℝ)=0 from rfl,ofReal_one,ofReal_zero,
      mul_one,mul_zero,exp_zero,exp_two_pi_mul_I]
  obtain ⟨e,cl,whereAt⟩ := signed_square_boundary_path z (fun s => exp_ne_zero _) closed
  let H : C(unitInterval × unitInterval,ℂ) := ⟨fun q =>
    ((1-(q.1:ℝ):ℝ):ℂ)*z q.2+((q.1:ℝ):ℂ)*A (e q.2),by fun_prop⟩
  refine ⟨e,H,cl,fun s => ?_,fun q hz => ?_,fun s => ?_,fun s => ?_,fun r => ?_⟩
  · rcases whereAt s with h|h|h|h
    · exact Or.inl h.1
    · exact Or.inr (Or.inl h.1)
    · exact Or.inr (Or.inr (Or.inl h.1))
    · exact Or.inr (Or.inr (Or.inr h.1))
  · have realEq := congrArg Complex.re hz
    have imagEq := congrArg Complex.im hz
    simp only [H,ContinuousMap.coe_mk,add_re,add_im,mul_re,mul_im,ofReal_re,ofReal_im,zero_mul,
      sub_zero,add_zero,zero_re,zero_im] at realEq imagEq
    rcases whereAt q.2 with ⟨s,neg⟩|⟨s,pos⟩|⟨s,pos⟩|⟨s,neg⟩
    · have tag : (A (e q.2)).re<0 := by simpa only [←s] using bottom (e q.2).1
      exact (negative_interpolation q.1 neg tag).ne realEq
    · have tag : 0<(A (e q.2)).re := by simpa only [←s] using top (e q.2).1
      exact (positive_interpolation q.1 pos tag).ne' realEq
    · have tag : 0<(A (e q.2)).im := by simpa only [←s] using left (e q.2).2
      exact (positive_interpolation q.1 pos tag).ne' imagEq
    · have tag : (A (e q.2)).im<0 := by simpa only [←s] using right (e q.2).2
      exact (negative_interpolation q.1 neg tag).ne imagEq
  · simp [H,z,κ]
  · simp [H]
  · simp only [H,ContinuousMap.coe_mk,closed,cl]

end TwoAxisHelicoid
