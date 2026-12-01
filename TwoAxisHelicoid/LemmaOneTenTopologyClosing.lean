import TwoAxisHelicoid.TubeLiftContinuation
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Sequences

/-!
# CM II Lemma 1.10, topology T3–T4: the lifted level circle closes up after one turn

CM II, proof of Lemma 1.10 (`external-search/colding-minicozzi-multivalued-graphs.txt`, p. 4):
"Since `B_{8s}` is embedded, `Π⁻¹(∂D_{2s}) ∩ B_{8s}` consists of disjoint embedded circles which
are graphs over `∂D_{2s}`; this is the only use of embeddedness."

Let `Γ : ℝ → L` be a lift of `t ↦ r e^{it}` through `f` into a compact set `L` on which `f` is
locally injective.

* T3 (recurrence): lifts are unique (`lemma110_top_lift_eq`, `lemma110_top_lift_shift`), and the
  values `Γ(2πn)` lie in the compact `L` over the single point `r`; a convergent subsequence and
  local injectivity of `f` at its limit make two of them coincide, so `Γ` is `2πk`-periodic for
  some `k ≥ 1`.
* T4 (`lemma110_top_lift_periodic`): if points of `L` with the same projection and the same height
  coincide (embeddedness, `lemma110_top_eq_of_projection_height`), then `Γ` is `2π`-periodic:
  otherwise the height difference `h(Γ(t + 2π)) - h(Γ t)` never vanishes, so it has a fixed sign
  and the heights strictly increase (or decrease) along `Γ(0), Γ(2π), …, Γ(2πk) = Γ(0)`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Filter Topology Metric

/-- **Unique continuation of lifts.** Two continuous lifts `ℝ → ℂ` of the same path through `φ`,
with `φ` locally injective at the values of the first, agree everywhere once they agree at one
time. -/
theorem lemma110_top_lift_eq {φ : ℂ → ℂ} {L : Set ℂ}
    (injective : ∀ z ∈ L, LocallyInjectiveAt φ z) {Γ₁ Γ₂ : ℝ → ℂ} (continuous₁ : Continuous Γ₁)
    (continuous₂ : Continuous Γ₂) (inL : ∀ t, Γ₁ t ∈ L) (same : ∀ t, φ (Γ₁ t) = φ (Γ₂ t))
    {t₀ : ℝ} (agree : Γ₁ t₀ = Γ₂ t₀) : Γ₁ = Γ₂ := by
  let T : Set ℝ := {t | Γ₁ t = Γ₂ t}
  have closed : IsClosed T := isClosed_eq continuous₁ continuous₂
  have opened : IsOpen T := by
    rw [isOpen_iff_mem_nhds]
    intro u hu
    obtain ⟨O, hO, inj⟩ := injective _ (inL u)
    have near₁ : ∀ᶠ w in 𝓝 u, Γ₁ w ∈ O := continuous₁.continuousAt.eventually_mem hO
    have hO' : O ∈ 𝓝 (Γ₂ u) := by
      have equal : Γ₁ u = Γ₂ u := hu
      rw [← equal]
      exact hO
    have near₂ : ∀ᶠ w in 𝓝 u, Γ₂ w ∈ O := continuous₂.continuousAt.eventually_mem hO'
    filter_upwards [near₁, near₂] with w h₁ h₂
    exact inj h₁ h₂ (same w)
  have whole : T = univ := IsClopen.eq_univ ⟨closed, opened⟩ ⟨t₀, agree⟩
  funext t
  have member : t ∈ T := by
    rw [whole]
    trivial
  exact member

/-- Unique continuation of lifts, shifted by a period `T` of the base path. -/
theorem lemma110_top_lift_shift {φ : ℂ → ℂ} {L : Set ℂ}
    (injective : ∀ z ∈ L, LocallyInjectiveAt φ z) {Γ : ℝ → ℂ} (continuousΓ : Continuous Γ)
    (inL : ∀ t, Γ t ∈ L) {c : ℝ → ℂ} (lift : ∀ t, φ (Γ t) = c t) {T : ℝ}
    (period : ∀ t, c (t + T) = c t) {t₀ : ℝ} (agree : Γ (t₀ + T) = Γ t₀) (t : ℝ) :
    Γ (t + T) = Γ t := by
  have eq := lemma110_top_lift_eq injective (Γ₁ := fun u => Γ (u + T)) (Γ₂ := Γ)
    (continuousΓ.comp (continuous_id.add continuous_const)) continuousΓ (fun u => inL _)
    (fun u => by simp only [lift, period]) agree
  exact congrFun eq t

/-- **The lifted level circle closes up after one turn.** -/
theorem lemma110_top_lift_periodic {φ : ℂ → ℂ} {L : Set ℂ} (compact : IsCompact L)
    (injective : ∀ z ∈ L, LocallyInjectiveAt φ z) {height : ℂ → ℝ}
    (continuousHeight : ContinuousOn height L)
    (separate : ∀ z ∈ L, ∀ w ∈ L, φ z = φ w → height z = height w → z = w)
    {Γ : ℝ → ℂ} (continuousΓ : Continuous Γ) (inL : ∀ t, Γ t ∈ L) {r : ℝ}
    (lift : ∀ t, φ (Γ t) = circleMap 0 r t) : Periodic Γ (2 * Real.pi) := by
  have circleNat : ∀ (n : ℕ) (t : ℝ), circleMap 0 r (t + n * (2 * Real.pi)) = circleMap 0 r t :=
    fun n t => (periodic_circleMap 0 r).nat_mul n t
  -- T3: two of the values `Γ (2π n)` coincide
  obtain ⟨m, n, lt, eq⟩ : ∃ m n : ℕ, m < n ∧ Γ (n * (2 * Real.pi)) = Γ (m * (2 * Real.pi)) := by
    obtain ⟨z, hz, σ, mono, lim⟩ := compact.tendsto_subseq
      (x := fun n : ℕ => Γ (n * (2 * Real.pi))) (fun n => inL _)
    obtain ⟨O, hO, inj⟩ := injective z hz
    obtain ⟨N, hN⟩ := eventually_atTop.mp (lim.eventually hO)
    have e₁ := hN N le_rfl
    have e₂ := hN (N + 1) (Nat.le_succ N)
    have same : φ (Γ (σ (N + 1) * (2 * Real.pi))) = φ (Γ (σ N * (2 * Real.pi))) := by
      have h₁ := circleNat (σ (N + 1)) 0
      have h₂ := circleNat (σ N) 0
      rw [zero_add] at h₁ h₂
      rw [lift, lift, h₁, h₂]
    exact ⟨σ N, σ (N + 1), mono (Nat.lt_succ_self N), inj e₂ e₁ same⟩
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = m + (j + 1) := ⟨n - m - 1, by omega⟩
  have periodK : ∀ t, Γ (t + ((j + 1 : ℕ) : ℝ) * (2 * Real.pi)) = Γ t := by
    intro t
    refine lemma110_top_lift_shift injective continuousΓ inL lift (circleNat (j + 1))
      (t₀ := m * (2 * Real.pi)) ?_ t
    have e : (m : ℝ) * (2 * Real.pi) + ((j + 1 : ℕ) : ℝ) * (2 * Real.pi) = ((m + (j + 1) : ℕ) : ℝ) * (2 * Real.pi) := by
      push_cast
      ring
    rw [e]
    exact eq
  -- T4: the lift closes up after one turn
  have closes : Γ (0 + 2 * Real.pi) = Γ 0 := by
    by_contra hne
    have never : ∀ t, Γ (t + 2 * Real.pi) ≠ Γ t := fun t ht =>
      hne (lemma110_top_lift_shift injective continuousΓ inL lift (periodic_circleMap 0 r) ht 0)
    have hHΓ : Continuous (fun t => height (Γ t)) :=
      continuousHeight.comp_continuous continuousΓ inL
    have continuousD : Continuous (fun t => height (Γ (t + 2 * Real.pi)) - height (Γ t)) :=
      (hHΓ.comp (continuous_id.add continuous_const)).sub hHΓ
    have nonzero : ∀ t, height (Γ (t + 2 * Real.pi)) - height (Γ t) ≠ 0 := by
      intro t ht
      apply never t
      apply separate _ (inL _) _ (inL _)
      · rw [lift, lift, periodic_circleMap 0 r t]
      · exact sub_eq_zero.mp ht
    have sign : (∀ t, height (Γ t) < height (Γ (t + 2 * Real.pi))) ∨
        (∀ t, height (Γ (t + 2 * Real.pi)) < height (Γ t)) := by
      by_contra hs
      rw [not_or] at hs
      obtain ⟨hs₁, hs₂⟩ := hs
      simp only [not_forall, not_lt] at hs₁ hs₂
      obtain ⟨a, ha⟩ := hs₁
      obtain ⟨b, hb⟩ := hs₂
      have ha' : height (Γ (a + 2 * Real.pi)) - height (Γ a) < 0 :=
        lt_of_le_of_ne (by linarith) (nonzero a)
      have hb' : 0 < height (Γ (b + 2 * Real.pi)) - height (Γ b) :=
        lt_of_le_of_ne (by linarith) (nonzero b).symm
      obtain ⟨t, ht⟩ := intermediate_value_univ a b continuousD ⟨ha'.le, hb'.le⟩
      exact nonzero t ht
    have telescope : ∀ g : ℝ → ℝ, (∀ t, g t < g (t + 2 * Real.pi)) →
        ∀ i : ℕ, g 0 < g (((i + 1 : ℕ) : ℝ) * (2 * Real.pi)) := by
      intro g hg i
      induction i with
      | zero => simpa using hg 0
      | succ i ih =>
        have step := hg (((i + 1 : ℕ) : ℝ) * (2 * Real.pi))
        have e : ((i + 1 : ℕ) : ℝ) * (2 * Real.pi) + 2 * Real.pi = ((i + 1 + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
          push_cast
          ring
        rw [e] at step
        exact ih.trans step
    have back : Γ (((j + 1 : ℕ) : ℝ) * (2 * Real.pi)) = Γ 0 := by
      have h₀ := periodK 0
      rw [zero_add] at h₀
      exact h₀
    rcases sign with pos | neg
    · have h₁ := telescope (fun t => height (Γ t)) pos j
      simp only [back] at h₁
      exact lt_irrefl _ h₁
    · have h₁ := telescope (fun t => -height (Γ t)) (fun t => neg_lt_neg (neg t)) j
      simp only [back] at h₁
      exact lt_irrefl _ h₁
  intro t
  exact lemma110_top_lift_shift injective continuousΓ inL lift (periodic_circleMap 0 r) closes t

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.lemma110_top_lift_periodic
