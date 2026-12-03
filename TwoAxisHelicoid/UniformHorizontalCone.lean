module

public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.Linarith

public section

namespace TwoAxisHelicoid
open Complex Set Filter Topology
open scoped RealInnerProductSpace Topology

private theorem grows_from_derivative {f d : ℝ → ℝ} {a : ℝ}
    (control : ∀ t≥a, HasDerivAt f (d t) t ∧ 1≤d t) {t : ℝ} (ht : a≤t) :
    t-a≤f t-f a := by
  rw [← one_mul (t-a)]
  exact (convex_Ici a).mul_sub_le_image_sub_of_le_deriv
    (fun t ht => (control t ht).1.continuousAt.continuousWithinAt)
    (fun t ht => (control t (interior_subset ht)).1.differentiableAt.differentiableWithinAt)
    (fun t ht => ((control t (interior_subset ht)).1.deriv.symm ▸ (control t (interior_subset ht)).2))
    a (le_refl a) t ht ht

/-- Integrating velocities in a forward cone on a compact family of
half-lines gives uniform spatial escape and strict radial transversality.
The initial position can vary arbitrarily and the speed can grow without
an upper bound. -/
theorem uniform_horizontal_cone_escape {X : Type*} [TopologicalSpace X] {K : Set X}
    (compact : IsCompact K) {W D : X → ℝ → ℂ}
    (initial : ∀ᶠ t : ℝ in atTop, ContinuousOn (fun x => W x t) K)
    (velocity : ∀ᶠ t : ℝ in atTop, ∀ x∈K, HasDerivAt (W x) (D x t) t ∧
      1≤(D x t).re+(D x t).im ∧ 1≤(D x t).re-(D x t).im) :
    ∀ L : ℝ, ∀ᶠ t : ℝ in atTop, ∀ x∈K, L<‖W x t‖ ∧ 0 < inner ℝ (W x t) (D x t) := by
  obtain ⟨a,fromA⟩ := eventually_atTop.mp (initial.and velocity)
  obtain ⟨B,bounds⟩ := compact.exists_bound_of_continuousOn (fromA a le_rfl).1
  intro L
  filter_upwards [eventually_ge_atTop a,eventually_gt_atTop (a+2*B+max L 0)] with t ht far
  intro x hx
  have re (s : ℝ) (hs : a≤s) : HasDerivAt (fun u => (W x u).re) (D x s).re s :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt s ((fromA s hs).2 x hx).1
  have im (s : ℝ) (hs : a≤s) : HasDerivAt (fun u => (W x u).im) (D x s).im s :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt s ((fromA s hs).2 x hx).1
  have plus := grows_from_derivative (f:=fun u => (W x u).re+(W x u).im)
    (fun s hs => ⟨(re s hs).add (im s hs),((fromA s hs).2 x hx).2.1⟩) ht
  have minus := grows_from_derivative (f:=fun u => (W x u).re-(W x u).im)
    (fun s hs => ⟨(re s hs).sub (im s hs),((fromA s hs).2 x hx).2.2⟩) ht
  have hr := abs_le.mp ((abs_re_le_norm (W x a)).trans (bounds x hx))
  have hi := abs_le.mp ((abs_im_le_norm (W x a)).trans (bounds x hx))
  have lp : max L 0<(W x t).re+(W x t).im := by linarith [hr.1,hi.1]
  have lm : max L 0<(W x t).re-(W x t).im := by linarith [hr.1,hi.2]
  have p := ((fromA t ht).2 x hx).2
  have pos1 := mul_pos ((le_max_right L 0).trans_lt lp) (zero_lt_one.trans_le p.1)
  have pos2 := mul_pos ((le_max_right L 0).trans_lt lm) (zero_lt_one.trans_le p.2)
  refine ⟨?_,?_⟩
  · exact (show L<(W x t).re by linarith [le_max_left L 0]).trans_le (re_le_norm _)
  · simp only [Complex.inner,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    nlinarith only [pos1,pos2]

end TwoAxisHelicoid
