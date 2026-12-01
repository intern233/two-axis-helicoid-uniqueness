import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Normed.Group.Indicator

/-!
Smooth functions that are flat to infinite order on a closed set, and their
restrictions by relatively clopen indicators.

If `F` is `C^∞`, all iterated derivatives of `F` vanish on a set `Z`,
and `A` is open, disjoint from `Z`, with `Zᶜ \ A` open, then `A.indicator F`
is `C^∞`: near points of `A` it is `F`, near points of `Zᶜ \ A` it is `0`, and
at points of `Z` it is squeezed by `F`. The derivative of the indicator is the
indicator of the derivative, and flatness passes to the derivative.

Flatness is produced by vanishing on an open set (up to closure), by
composition with a one-variable function flat at the value, and by products.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Filter Topology Asymptotics
open scoped Topology ContDiff

/-- Flatness at a point: all iterated derivatives vanish. -/
def TubeFlatAt {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
    [NormedSpace ℝ G] (F : E → G) (x : E) : Prop :=
  ∀ n : ℕ,iteratedFDeriv ℝ n F x=0

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem tubeFlatAt_value {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {F : E → G} {x : E}
    (h : TubeFlatAt F x) : F x=0 := by
  have := congrArg norm (h 0)
  rw [norm_iteratedFDeriv_zero,norm_zero] at this
  exact norm_eq_zero.mp this

theorem tubeFlatAt_fderiv {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {F : E → G} {x : E}
    (h : TubeFlatAt F x) : TubeFlatAt (fderiv ℝ F) x := fun n => by
  have := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := F) (x := x) (n := n)
  rw [h (n+1),norm_zero] at this
  exact norm_eq_zero.mp this

theorem tubeFlatAt_of_eventually {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {F : E → G}
    {x : E} (h : F=ᶠ[𝓝 x] fun _ => 0) : TubeFlatAt F x := fun n => by
  rw [(h.iteratedFDeriv (𝕜 := ℝ) n).self_of_nhds]
  rcases n with _|n
  · ext m
    simp
  · rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n)]
    rfl

/-- Flatness at points of the closure of an open set on which the function vanishes. -/
theorem tubeFlatAt_of_closure {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {F : E → G}
    (hF : ContDiff ℝ ∞ F) {U : Set E} (hU : IsOpen U) (zero : ∀ y∈U,F y=0) {x : E}
    (hx : x∈closure U) : TubeFlatAt F x := fun n => by
  have cont : Continuous (iteratedFDeriv ℝ n F) :=
    hF.continuous_iteratedFDeriv (by exact_mod_cast le_top)
  have closed : IsClosed {y | iteratedFDeriv ℝ n F y=0} := isClosed_eq cont continuous_const
  refine closed.closure_subset_iff.mpr (fun y hy => ?_) hx
  have ev : F=ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [hU.mem_nhds hy] with z hz
    exact zero z hz
  exact tubeFlatAt_of_eventually ev n

/-- A one-variable function vanishing on `(-∞, 0]` is flat there. -/
theorem tubeFlatAt_of_nonpos {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (zero : ∀ s≤0,φ s=0) {s : ℝ}
    (hs : s≤0) : TubeFlatAt φ s := by
  apply tubeFlatAt_of_closure hφ isOpen_Iio (fun y hy => zero y (le_of_lt hy))
  rw [closure_Iio]
  exact hs

/-- Composition with a one-variable function flat at the value. -/
theorem tubeFlatAt_comp {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {g : E → ℝ} (hg : ContDiff ℝ ∞ g)
    {x : E} (flat : TubeFlatAt φ (g x)) : TubeFlatAt (fun y => φ (g y)) x := fun n => by
  have bound := norm_iteratedFDeriv_comp_le (𝕜 := ℝ) (n := n) hφ hg (by exact_mod_cast le_top) x
    (C := 0) (D := ∑ i ∈ Finset.range (n+1),‖iteratedFDeriv ℝ i g x‖+1)
    (fun i _ => by rw [flat i,norm_zero])
    (fun i hi1 hin => by
      have hD : 1≤∑ i ∈ Finset.range (n+1),‖iteratedFDeriv ℝ i g x‖+1 :=
        le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      have term : ‖iteratedFDeriv ℝ i g x‖≤∑ i ∈ Finset.range (n+1),‖iteratedFDeriv ℝ i g x‖+1 :=
        le_add_of_le_of_nonneg (Finset.single_le_sum (f := fun i => ‖iteratedFDeriv ℝ i g x‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hin))) zero_le_one
      exact term.trans (le_self_pow₀ hD (by omega)))
  rw [mul_zero,zero_mul] at bound
  exact norm_eq_zero.mp (le_antisymm bound (norm_nonneg _))

/-- Products with a flat factor are flat. -/
theorem tubeFlatAt_mul_left {f g : E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) {x : E}
    (flat : TubeFlatAt f x) : TubeFlatAt (fun y => f y*g y) x := fun n => by
  have bound := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) hf hg x (n := n) (by exact_mod_cast le_top)
  simp only [flat _,norm_zero,mul_zero,zero_mul,Finset.sum_const_zero] at bound
  exact norm_eq_zero.mp (le_antisymm bound (norm_nonneg _))

theorem tubeFlatAt_mul_right {f g : E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) {x : E}
    (flat : TubeFlatAt g x) : TubeFlatAt (fun y => f y*g y) x := by
  have := tubeFlatAt_mul_left hg hf flat
  simpa only [mul_comm] using this

theorem tubeFlatAt_add {f g : E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) {x : E}
    (h1 : TubeFlatAt f x) (h2 : TubeFlatAt g x) : TubeFlatAt (fun y => f y+g y) x := fun n => by
  have := iteratedFDeriv_add_apply (𝕜 := ℝ) (i := n) (x := x) (hf.contDiffAt.of_le (by exact_mod_cast le_top))
    (hg.contDiffAt.of_le (by exact_mod_cast le_top))
  change iteratedFDeriv ℝ n (f+g) x=0
  rw [this,h1 n,h2 n,add_zero]

/-- The relatively clopen indicator of a function flat on the complementary closed set. -/
theorem tube_contDiff_indicator {Z A : Set E} (hAZ : Disjoint A Z) (hA : IsOpen A)
    (hA' : IsOpen (Zᶜ \ A)) :
    ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {F : E → G},ContDiff ℝ ∞ F →
      (∀ z∈Z,TubeFlatAt F z) → ContDiff ℝ ∞ (A.indicator F) := by
  have base : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {F : E → G},
      ContDiff ℝ ∞ F → (∀ z∈Z,TubeFlatAt F z) →
        Differentiable ℝ (A.indicator F) ∧ fderiv ℝ (A.indicator F)=A.indicator (fderiv ℝ F) := by
    intro G _ _ F hF flat
    have dF : Differentiable ℝ F := hF.differentiable (by simp)
    have atA : ∀ x∈A,A.indicator F=ᶠ[𝓝 x] F := fun x hx => by
      filter_upwards [hA.mem_nhds hx] with y hy
      exact indicator_of_mem hy F
    have atB : ∀ x∈Zᶜ \ A,A.indicator F=ᶠ[𝓝 x] fun _ => 0 := fun x hx => by
      filter_upwards [hA'.mem_nhds hx] with y hy
      exact indicator_of_notMem hy.2 F
    have atZ : ∀ z∈Z,HasFDerivAt (A.indicator F) (0 : E →L[ℝ] G) z := fun z hz => by
      have v0 := tubeFlatAt_value (flat z hz)
      have d0 : fderiv ℝ F z=0 := tubeFlatAt_value (tubeFlatAt_fderiv (flat z hz))
      have hFz : HasFDerivAt F (0 : E →L[ℝ] G) z := by
        rw [← d0]
        exact (dF z).hasFDerivAt
      have zA : z∉A := fun h => Set.disjoint_left.mp hAZ h hz
      rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hFz ⊢
      rw [isLittleO_iff] at hFz ⊢
      intro c hc
      filter_upwards [hFz hc] with h hh
      simp only [indicator_of_notMem zA,v0,sub_zero,zero_apply] at hh ⊢
      exact (norm_indicator_le_norm_self F (z+h)).trans hh
    have diff : Differentiable ℝ (A.indicator F) := fun x => by
      by_cases hx : x∈A
      · exact ((dF x).hasFDerivAt.congr_of_eventuallyEq (atA x hx)).differentiableAt
      by_cases hz : x∈Z
      · exact (atZ x hz).differentiableAt
      · exact ((hasFDerivAt_const (0:G) x).congr_of_eventuallyEq (atB x ⟨hz,hx⟩)).differentiableAt
    refine ⟨diff,funext fun x => ?_⟩
    by_cases hx : x∈A
    · rw [(atA x hx).fderiv_eq,indicator_of_mem hx]
    by_cases hz : x∈Z
    · rw [(atZ x hz).fderiv,indicator_of_notMem hx]
    · rw [(atB x ⟨hz,hx⟩).fderiv_eq,fderiv_const_apply,indicator_of_notMem hx]
  have step : ∀ n : ℕ,∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {F : E → G},
      ContDiff ℝ ∞ F → (∀ z∈Z,TubeFlatAt F z) → ContDiff ℝ n (A.indicator F) := by
    intro n
    induction n with
    | zero =>
      intro G _ _ F hF flat
      exact contDiff_zero.mpr (base hF flat).1.continuous
    | succ n ih =>
      intro G _ _ F hF flat
      obtain ⟨diff,eq⟩ := base hF flat
      rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
      refine ⟨diff,fun h => absurd h (by simp),?_⟩
      rw [eq]
      exact ih ((contDiff_infty_iff_fderiv.mp hF).2) (fun z hz => tubeFlatAt_fderiv (flat z hz))
  intro G _ _ F hF flat
  exact contDiff_infty.mpr fun n => step n hF flat

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.tube_contDiff_indicator
#print axioms TwoAxisHelicoid.tubeFlatAt_comp
#print axioms TwoAxisHelicoid.tubeFlatAt_mul_left
