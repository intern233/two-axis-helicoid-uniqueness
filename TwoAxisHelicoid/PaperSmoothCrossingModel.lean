import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-! An explicit smooth regular oriented resolution of two transverse planar axes. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology
open scoped ContDiff Topology

/-- Smooth positive part: zero before 0 and exactly the identity after 1. -/
def crossingArm (s : ℝ) := s * Real.smoothTransition s

theorem crossingArm_smooth : ContDiff ℝ ∞ crossingArm := contDiff_id.mul Real.smoothTransition.contDiff

theorem crossingArm_of_nonpos {s : ℝ} (hs : s≤0) : crossingArm s=0 := by
  simp [crossingArm,Real.smoothTransition.zero_of_nonpos hs]

theorem crossingArm_of_one_le {s : ℝ} (hs : 1≤s) : crossingArm s=s := by
  simp [crossingArm,Real.smoothTransition.one_of_one_le hs]

theorem crossingArm_pos {s : ℝ} (hs : 0<s) : 0<crossingArm s :=
  mul_pos hs (Real.smoothTransition.pos_of_pos hs)

theorem crossingArm_nonneg (s : ℝ) : 0≤crossingArm s := by
  by_cases hs : 0<s
  · exact (crossingArm_pos hs).le
  · rw [crossingArm_of_nonpos (le_of_not_gt hs)]

theorem crossingArm_hasDeriv (s : ℝ) :
    HasDerivAt crossingArm (Real.smoothTransition s+s*deriv Real.smoothTransition s) s := by
  have h := (hasDerivAt_id s).mul
    ((Real.smoothTransition.contDiff (n:=(⊤ : ℕ∞))).differentiable (by simp) s).hasDerivAt
  change HasDerivAt crossingArm (1*Real.smoothTransition s+s*deriv Real.smoothTransition s) s at h
  simpa only [one_mul] using h

theorem crossingArm_deriv_pos {s : ℝ} (hs : 0<s) : 0<deriv crossingArm s := by
  rw [(crossingArm_hasDeriv s).deriv]
  exact add_pos_of_pos_of_nonneg (Real.smoothTransition.pos_of_pos hs)
    (mul_nonneg hs.le (Real.smoothTransition.monotone.deriv_nonneg))

theorem crossingArm_deriv_nonneg (s : ℝ) : 0≤deriv crossingArm s := by
  rcases lt_trichotomy s 0 with h|rfl|h
  · have ev : crossingArm =ᶠ[𝓝 s] (fun _ => (0:ℝ)) := by
      filter_upwards [gt_mem_nhds h] with t ht using crossingArm_of_nonpos ht.le
    rw [ev.deriv_eq]
    simp
  · simp [(crossingArm_hasDeriv 0).deriv]
  · exact (crossingArm_deriv_pos h).le

/-- The northwest rounded arc. The second resolution arc is its central reflection
with parameter reversed. Both horizontal and vertical rays remain exactly straight. -/
def crossingRoundFirst (s : ℝ) : ℂ := -(crossingArm (1-s):ℂ)+(crossingArm s:ℂ)*Complex.I
def crossingRoundSecond (s : ℝ) : ℂ := -crossingRoundFirst (1-s)

theorem crossingRoundFirst_smooth : ContDiff ℝ ∞ crossingRoundFirst := by
  unfold crossingRoundFirst
  apply ContDiff.add
  · exact ((Complex.ofRealCLM.contDiff.comp (crossingArm_smooth.comp (contDiff_const.sub contDiff_id))).neg)
  · exact (Complex.ofRealCLM.contDiff.comp crossingArm_smooth).mul contDiff_const

theorem crossingRoundSecond_smooth : ContDiff ℝ ∞ crossingRoundSecond :=
  (crossingRoundFirst_smooth.comp (contDiff_const.sub contDiff_id)).neg

theorem crossingRoundFirst_left {s : ℝ} (h : s≤0) : crossingRoundFirst s=((s-1:ℝ):ℂ) := by
  simp [crossingRoundFirst,crossingArm_of_nonpos h,crossingArm_of_one_le (show 1≤1-s by linarith)]
theorem crossingRoundFirst_right {s : ℝ} (h : 1≤s) : crossingRoundFirst s=(s:ℂ)*Complex.I := by
  simp [crossingRoundFirst,crossingArm_of_one_le h,crossingArm_of_nonpos (show 1-s≤0 by linarith)]
theorem crossingRoundSecond_left {s : ℝ} (h : s≤0) : crossingRoundSecond s=((s-1:ℝ):ℂ)*Complex.I := by
  rw [crossingRoundSecond,crossingRoundFirst_right (show 1≤1-s by linarith)]
  push_cast; ring
theorem crossingRoundSecond_right {s : ℝ} (h : 1≤s) : crossingRoundSecond s=(s:ℂ) := by
  rw [crossingRoundSecond,crossingRoundFirst_left (show 1-s≤0 by linarith)]
  push_cast; ring

theorem crossingRoundFirst_hasDeriv (s : ℝ) :
    HasDerivAt crossingRoundFirst (((deriv crossingArm (1-s):ℝ):ℂ)+((deriv crossingArm s:ℝ):ℂ)*Complex.I) s := by
  have ha (t : ℝ) := (crossingArm_smooth.differentiable (by simp) t).hasDerivAt
  have hb := (ha (1-s)).comp s ((hasDerivAt_id s).const_sub 1)
  have hc := hb.ofReal_comp.neg.add ((ha s).ofReal_comp.mul_const Complex.I)
  change HasDerivAt crossingRoundFirst (-((deriv crossingArm (1-s) * -1 : ℝ):ℂ) + ((deriv crossingArm s:ℝ):ℂ)*Complex.I) s at hc
  simpa only [mul_neg_one,Complex.ofReal_neg,neg_neg] using hc
theorem crossingRoundSecond_deriv (s : ℝ) :
    deriv crossingRoundSecond s=deriv crossingRoundFirst (1-s) := by
  have hc := (((crossingRoundFirst_smooth.differentiable (by simp) (1-s)).hasDerivAt).scomp s ((hasDerivAt_id s).const_sub 1)).neg
  change HasDerivAt crossingRoundSecond (-((-1:ℝ) • deriv crossingRoundFirst (1-s))) s at hc
  simpa only [neg_one_smul,neg_neg] using hc.deriv

/-- The actual velocities of BOTH resolution arcs remain in the same open half-plane
`z.re+z.im>0` as the positive horizontal and vertical original axes. -/
theorem crossingRoundFirst_deriv_cone (s : ℝ) :
    0<(deriv crossingRoundFirst s).re+(deriv crossingRoundFirst s).im := by
  rw [(crossingRoundFirst_hasDeriv s).deriv]
  simp only [Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,mul_zero,sub_zero,mul_one,
    add_zero,zero_add]
  by_cases h : 0<s
  · exact add_pos_of_nonneg_of_pos (crossingArm_deriv_nonneg _) (crossingArm_deriv_pos h)
  · exact add_pos_of_pos_of_nonneg (crossingArm_deriv_pos (by linarith)) (crossingArm_deriv_nonneg _)

theorem crossingRoundSecond_deriv_cone (s : ℝ) :
    0<(deriv crossingRoundSecond s).re+(deriv crossingRoundSecond s).im := by
  rw [crossingRoundSecond_deriv]
  exact crossingRoundFirst_deriv_cone _

theorem crossingRoundFirst_regular (s : ℝ) : deriv crossingRoundFirst s ≠ 0 := by
  intro h
  have ht := crossingRoundFirst_deriv_cone s
  simp [h] at ht

theorem crossingRoundSecond_regular (s : ℝ) : deriv crossingRoundSecond s ≠ 0 := by
  rw [crossingRoundSecond_deriv]
  exact crossingRoundFirst_regular _

private theorem first_coordinates (s : ℝ) :
    (crossingRoundFirst s).re = -crossingArm (1-s) ∧
    (crossingRoundFirst s).im = crossingArm s := by
  simp [crossingRoundFirst]

theorem crossingRoundFirst_injective : Function.Injective crossingRoundFirst := by
  let height := fun z : ℂ => z.re+z.im
  have formula : height ∘ crossingRoundFirst = fun s => -crossingArm (1-s)+crossingArm s := by
    funext s; exact congrArg₂ (·+·) (first_coordinates s).1 (first_coordinates s).2
  have strict : StrictMono (height ∘ crossingRoundFirst) := by
    apply strictMono_of_deriv_pos
    intro s; rw [formula]
    have ha (t : ℝ) := (crossingArm_smooth.differentiable (by simp) t).hasDerivAt
    have hd := (((ha (1-s)).comp s ((hasDerivAt_id s).const_sub 1)).neg.add (ha s)).deriv
    change deriv (fun s => -crossingArm (1-s)+crossingArm s) s = _ at hd
    rw [hd]
    simp only [mul_neg,mul_one,neg_neg]
    by_cases h : 0<s
    · exact add_pos_of_nonneg_of_pos (crossingArm_deriv_nonneg _) (crossingArm_deriv_pos h)
    · exact add_pos_of_pos_of_nonneg (crossingArm_deriv_pos (by linarith)) (crossingArm_deriv_nonneg _)
  exact fun _ _ h => strict.injective (congrArg height h)

theorem crossingRoundSecond_injective : Function.Injective crossingRoundSecond := by
  intro s t h
  have t' := crossingRoundFirst_injective (neg_inj.mp (show -crossingRoundFirst (1-s) = -crossingRoundFirst (1-t) from h))
  linarith

theorem crossingRound_disjoint : Disjoint (range crossingRoundFirst) (range crossingRoundSecond) := by
  rw [Set.disjoint_left]
  rintro z ⟨s,rfl⟩ ⟨t,h⟩
  have hR := congrArg Complex.re h
  have hI := congrArg Complex.im h
  simp only [crossingRoundSecond,Complex.neg_re,Complex.neg_im,(first_coordinates _).1,
    (first_coordinates _).2,neg_neg] at hR hI
  by_cases hs : 0<s
  · linarith [crossingArm_pos hs,crossingArm_nonneg (1-t)]
  · linarith [crossingArm_pos (show 0<1-s by linarith),crossingArm_nonneg (1-(1-t))]

end TwoAxisHelicoid.Paper
