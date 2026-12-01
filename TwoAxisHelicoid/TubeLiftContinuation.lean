import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Continuation of lifts over convex sets (R1′, step S4, topological part)

A *lift* over `S` through `π : N → E` is a map `φ : E → N`, continuous on `S`, with
`π (φ u) = u` on `S`. In R1′, `N` is the regular locus of the F6 disk, `π` is the horizontal
projection of its immersion, and a lift is a sheet that is a graph over `S`.

* `lift_eqOn_of_isPreconnected`: two lifts over a preconnected set that agree at one point
  agree everywhere, if `π` is locally injective at the values of one of them. This is unique
  continuation; for an immersion local injectivity comes from the tilt
  (`projection_locally_injective_of_chart_tilt`).
* `convex_lift_extension`: a lift over a convex set `A`, with a local section of radius `r`
  through each of its values, extends to the open `r`-neighbourhood of `A`. The extension is
  locally one of the sections, so no monodromy arises.
* `convex_exhaustion_lift`: starting from one good point, a lift over a bounded convex set
  `K` exists if every extension over the `r`-neighbourhood of `Aₙ = K ∩ B̄(k₀, n s)` is good on
  `Aₙ₊₁` (`upgrade`, supplied in R1′ by steps S2 and S3). This replaces the exhaustion by
  compact sets `Q_t` and the limits of lifts in study §4.12(A): the induction has finitely
  many steps and no limit is taken.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Filter Function Topology Metric
open scoped Topology

/-- `π` is injective on a neighbourhood of `x`. -/
def LocallyInjectiveAt {N E : Type*} [TopologicalSpace N] (π : N → E) (x : N) : Prop :=
  ∃ O ∈ 𝓝 x, InjOn π O

/-- **Unique continuation of lifts.** -/
theorem lift_eqOn_of_isPreconnected {N E : Type*} [TopologicalSpace N] [T2Space N]
    [TopologicalSpace E] {π : N → E} {S : Set E} (connected : IsPreconnected S)
    {φ₁ φ₂ : E → N} (continuous₁ : ContinuousOn φ₁ S) (continuous₂ : ContinuousOn φ₂ S)
    (same : ∀ u ∈ S, π (φ₁ u) = π (φ₂ u))
    (injective : ∀ u ∈ S, LocallyInjectiveAt π (φ₁ u)) {u₀ : E} (h₀ : u₀ ∈ S)
    (agree : φ₁ u₀ = φ₂ u₀) : EqOn φ₁ φ₂ S := by
  have _ : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp connected
  let f₁ : S → N := fun u => φ₁ u
  let f₂ : S → N := fun u => φ₂ u
  have c₁ : Continuous f₁ := continuousOn_iff_continuous_domRestrict.mp continuous₁
  have c₂ : Continuous f₂ := continuousOn_iff_continuous_domRestrict.mp continuous₂
  let T : Set S := {u | f₁ u = f₂ u}
  have closed : IsClosed T := isClosed_eq c₁ c₂
  have opened : IsOpen T := by
    rw [isOpen_iff_mem_nhds]
    intro u hu
    obtain ⟨O, hO, inj⟩ := injective u u.2
    have near₁ : ∀ᶠ w in 𝓝 u, f₁ w ∈ O := c₁.continuousAt.eventually_mem hO
    have hO' : O ∈ 𝓝 (f₂ u) := by
      have equal : f₁ u = f₂ u := hu
      rw [← equal]
      exact hO
    have near₂ : ∀ᶠ w in 𝓝 u, f₂ w ∈ O := c₂.continuousAt.eventually_mem hO'
    filter_upwards [near₁, near₂] with w h₁ h₂
    exact inj h₁ h₂ (same w w.2)
  have whole : T = univ := IsClopen.eq_univ ⟨closed, opened⟩ ⟨⟨u₀, h₀⟩, agree⟩
  intro u hu
  have member : (⟨u, hu⟩ : S) ∈ T := by
    rw [whole]
    trivial
  exact member

/-- **Extension of a lift over a convex set by local sections of a uniform radius.** -/
theorem convex_lift_extension {N E : Type*} [TopologicalSpace N] [T2Space N]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {π : N → E} {A : Set E} (convex : Convex ℝ A)
    {φ : E → N} (continuous : ContinuousOn φ A) (lift : ∀ u ∈ A, π (φ u) = u)
    {r : ℝ} (positive : 0 < r) (σ : E → E → N)
    (center : ∀ u ∈ A, σ u u = φ u)
    (continuousσ : ∀ u ∈ A, ContinuousOn (σ u) (ball u r))
    (liftσ : ∀ u ∈ A, ∀ w ∈ ball u r, π (σ u w) = w)
    (injectiveσ : ∀ u ∈ A, ∀ w ∈ ball u r, LocallyInjectiveAt π (σ u w)) :
    ∃ ψ : E → N, (∀ u ∈ A, ∀ w ∈ ball u r, ψ w = σ u w) ∧ (∀ u ∈ A, ψ u = φ u) ∧
      ContinuousOn ψ (thickening r A) ∧ ∀ w ∈ thickening r A, π (ψ w) = w := by
  classical
  have restrict : ∀ u ∈ A, ∀ w ∈ A ∩ ball u r, σ u w = φ w := by
    intro u hu
    have connected : IsPreconnected (A ∩ ball u r) :=
      (convex.inter (convex_ball u r)).isPreconnected
    exact lift_eqOn_of_isPreconnected connected ((continuousσ u hu).mono inter_subset_right)
      (continuous.mono inter_subset_left)
      (fun w hw => by rw [liftσ u hu w hw.2, lift w hw.1])
      (fun w hw => injectiveσ u hu w hw.2) ⟨hu, mem_ball_self positive⟩ (center u hu)
  have overlap : ∀ u₁ ∈ A, ∀ u₂ ∈ A, ∀ w ∈ ball u₁ r ∩ ball u₂ r, σ u₁ w = σ u₂ w := by
    intro u₁ h₁ u₂ h₂ w hw
    let m : E := (1 / 2 : ℝ) • u₁ + (1 / 2 : ℝ) • u₂
    have mA : m ∈ A := convex h₁ h₂ (by norm_num) (by norm_num) (by norm_num)
    have separation : ‖u₂ - u₁‖ < 2 * r := by
      have d₁ : ‖w - u₁‖ < r := by rw [← dist_eq_norm]; exact hw.1
      have d₂ : ‖w - u₂‖ < r := by rw [← dist_eq_norm]; exact hw.2
      have triangle : ‖u₂ - u₁‖ ≤ ‖w - u₂‖ + ‖w - u₁‖ := by
        have split : u₂ - u₁ = (w - u₁) - (w - u₂) := by abel
        rw [split]
        exact (norm_sub_le _ _).trans (by linarith)
      linarith
    have m₁ : m ∈ ball u₁ r := by
      rw [mem_ball, dist_eq_norm]
      have shape : m - u₁ = (1 / 2 : ℝ) • (u₂ - u₁) := by
        simp only [m, smul_sub]
        module
      rw [shape, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith
    have m₂ : m ∈ ball u₂ r := by
      rw [mem_ball, dist_eq_norm]
      have shape : m - u₂ = (1 / 2 : ℝ) • (u₁ - u₂) := by
        simp only [m, smul_sub]
        module
      rw [shape, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        norm_sub_rev]
      linarith
    have atM : σ u₁ m = σ u₂ m :=
      (restrict u₁ h₁ m ⟨mA, m₁⟩).trans (restrict u₂ h₂ m ⟨mA, m₂⟩).symm
    have connected : IsPreconnected (ball u₁ r ∩ ball u₂ r) :=
      ((convex_ball u₁ r).inter (convex_ball u₂ r)).isPreconnected
    exact lift_eqOn_of_isPreconnected connected ((continuousσ u₁ h₁).mono inter_subset_left)
      ((continuousσ u₂ h₂).mono inter_subset_right)
      (fun w hw => by rw [liftσ u₁ h₁ w hw.1, liftσ u₂ h₂ w hw.2])
      (fun w hw => injectiveσ u₁ h₁ w hw.1) ⟨m₁, m₂⟩ atM hw
  have chooser : ∀ w : E, ∃ u : E, (∃ u ∈ A, w ∈ ball u r) → u ∈ A ∧ w ∈ ball u r := by
    intro w
    by_cases h : ∃ u ∈ A, w ∈ ball u r
    · obtain ⟨u, hu, hw⟩ := h
      exact ⟨u, fun _ => ⟨hu, hw⟩⟩
    · exact ⟨w, fun h' => absurd h' h⟩
  choose c hc using chooser
  let ψ : E → N := fun w => σ (c w) w
  have localψ : ∀ u ∈ A, ∀ w ∈ ball u r, ψ w = σ u w := by
    intro u hu w hw
    obtain ⟨cA, cw⟩ := hc w ⟨u, hu, hw⟩
    exact overlap (c w) cA u hu w ⟨cw, hw⟩
  refine ⟨ψ, localψ, fun u hu => (localψ u hu u (mem_ball_self positive)).trans (center u hu),
    ?_, ?_⟩
  · intro w hw
    obtain ⟨u, hu, hd⟩ := mem_thickening_iff.mp hw
    have inside : w ∈ ball u r := hd
    have near : σ u =ᶠ[𝓝 w] ψ := by
      filter_upwards [isOpen_ball.mem_nhds inside] with w' hw'
      exact (localψ u hu w' hw').symm
    exact (((continuousσ u hu).continuousAt (isOpen_ball.mem_nhds inside)).congr
      near).continuousWithinAt
  · intro w hw
    obtain ⟨u, hu, hd⟩ := mem_thickening_iff.mp hw
    rw [localψ u hu w hd]
    exact liftσ u hu w hd

/-- The next ball of the exhaustion lies in the `r`-neighbourhood of the previous one. -/
theorem convex_ball_step_subset_thickening {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (convex : Convex ℝ K) {k₀ : E} (hk₀ : k₀ ∈ K) {r s ρ : ℝ} (nonnegative : 0 ≤ ρ)
    (positive : 0 < r) (step : s < r) :
    K ∩ closedBall k₀ (ρ + s) ⊆ thickening r (K ∩ closedBall k₀ ρ) := by
  intro w hw
  by_cases near : dist w k₀ ≤ ρ
  · exact self_subset_thickening positive _ ⟨hw.1, near⟩
  · push Not at near
    have positiveD : 0 < dist w k₀ := lt_of_le_of_lt nonnegative near
    set t : ℝ := ρ / dist w k₀ with ht
    have t₀ : 0 ≤ t := div_nonneg nonnegative positiveD.le
    have t₁ : t ≤ 1 := (div_le_one positiveD).mpr near.le
    have member : k₀ + t • (w - k₀) ∈ K := convex.add_smul_sub_mem hk₀ hw.1 ⟨t₀, t₁⟩
    have scaled : t * dist w k₀ = ρ := by
      rw [ht]
      field_simp
    have radius : dist (k₀ + t • (w - k₀)) k₀ = ρ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg t₀,
        ← dist_eq_norm, scaled]
    have gap : dist w (k₀ + t • (w - k₀)) = dist w k₀ - ρ := by
      rw [dist_eq_norm, dist_eq_norm]
      have shape : w - (k₀ + t • (w - k₀)) = (1 - t) • (w - k₀) := by module
      rw [shape, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      have expand : (1 - t) * ‖w - k₀‖ = ‖w - k₀‖ - t * ‖w - k₀‖ := by ring
      rw [expand, ← dist_eq_norm, scaled]
    refine mem_thickening_iff.mpr ⟨k₀ + t • (w - k₀), ⟨member, ?_⟩, ?_⟩
    · rw [mem_closedBall, radius]
    · rw [gap]
      have bound := hw.2
      rw [mem_closedBall] at bound
      linarith

/-- **Continuation of a lift over a bounded convex set** by finitely many extensions. -/
theorem convex_exhaustion_lift {N E : Type*} [TopologicalSpace N] [T2Space N]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {π : N → E} {K : Set E} (convex : Convex ℝ K)
    (bounded : Bornology.IsBounded K) {k₀ : E} (hk₀ : k₀ ∈ K) {x₀ : N} (start : π x₀ = k₀)
    {r s : ℝ} (positiveS : 0 < s) (step : s < r) (Good : N → Prop) (good₀ : Good x₀)
    (σ : N → E → N)
    (centerσ : ∀ x, Good x → σ x (π x) = x)
    (continuousσ : ∀ x, Good x → ContinuousOn (σ x) (ball (π x) r))
    (liftσ : ∀ x, Good x → ∀ w ∈ ball (π x) r, π (σ x w) = w)
    (injectiveσ : ∀ x, Good x → ∀ w ∈ ball (π x) r, LocallyInjectiveAt π (σ x w))
    (upgrade : ∀ n : ℕ, ∀ ψ : E → N,
      ContinuousOn ψ (thickening r (K ∩ closedBall k₀ (n * s))) →
      (∀ w ∈ thickening r (K ∩ closedBall k₀ (n * s)), π (ψ w) = w) →
      (∀ u ∈ K ∩ closedBall k₀ (n * s), Good (ψ u)) → ψ k₀ = x₀ →
      (∀ w ∈ thickening r (K ∩ closedBall k₀ (n * s)), ∃ u ∈ K ∩ closedBall k₀ (n * s),
        dist w u < r ∧ ψ =ᶠ[𝓝 w] σ (ψ u)) →
      ∀ u ∈ K ∩ closedBall k₀ (n * s + s), Good (ψ u)) :
    ∃ φ : E → N, ContinuousOn φ K ∧ (∀ u ∈ K, π (φ u) = u ∧ Good (φ u)) ∧ φ k₀ = x₀ := by
  have positiveR : 0 < r := positiveS.trans step
  have invariant : ∀ n : ℕ, ∃ φ : E → N, ContinuousOn φ (K ∩ closedBall k₀ (n * s)) ∧
      (∀ u ∈ K ∩ closedBall k₀ (n * s), π (φ u) = u ∧ Good (φ u)) ∧ φ k₀ = x₀ := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun _ => x₀, continuousOn_const, ?_, rfl⟩
      intro u hu
      have equal : u = k₀ := by
        have bound := hu.2
        rw [Nat.cast_zero, zero_mul, mem_closedBall, dist_le_zero] at bound
        exact bound
      rw [equal]
      exact ⟨start, good₀⟩
    | succ n ih =>
      obtain ⟨φ, continuousφ, hφ, φ₀⟩ := ih
      have convexA : Convex ℝ (K ∩ closedBall k₀ (n * s)) := convex.inter (convex_closedBall k₀ _)
      have nonnegative : (0 : ℝ) ≤ n * s := mul_nonneg (Nat.cast_nonneg n) positiveS.le
      obtain ⟨ψ, localψ, agree, continuousψ, liftψ⟩ := convex_lift_extension convexA continuousφ
        (fun u hu => (hφ u hu).1) positiveR (fun u => σ (φ u))
        (fun u hu => by
          have center := centerσ (φ u) (hφ u hu).2
          rwa [(hφ u hu).1] at center)
        (fun u hu => by
          have continuousAt := continuousσ (φ u) (hφ u hu).2
          rwa [(hφ u hu).1] at continuousAt)
        (fun u hu w hw => liftσ (φ u) (hφ u hu).2 w (by rwa [(hφ u hu).1]))
        (fun u hu w hw => injectiveσ (φ u) (hφ u hu).2 w (by rwa [(hφ u hu).1]))
      have k₀A : k₀ ∈ K ∩ closedBall k₀ (n * s) := ⟨hk₀, mem_closedBall_self nonnegative⟩
      have ψ₀ : ψ k₀ = x₀ := (agree k₀ k₀A).trans φ₀
      have goodA : ∀ u ∈ K ∩ closedBall k₀ (n * s), Good (ψ u) := fun u hu => by
        rw [agree u hu]
        exact (hφ u hu).2
      have germ : ∀ w ∈ thickening r (K ∩ closedBall k₀ (n * s)),
          ∃ u ∈ K ∩ closedBall k₀ (n * s), dist w u < r ∧ ψ =ᶠ[𝓝 w] σ (ψ u) := by
        intro w hw
        obtain ⟨u, hu, hd⟩ := mem_thickening_iff.mp hw
        refine ⟨u, hu, hd, ?_⟩
        rw [agree u hu]
        filter_upwards [isOpen_ball.mem_nhds (mem_ball.mpr hd)] with w' hw'
        exact localψ u hu w' hw'
      have goodNext := upgrade n ψ continuousψ liftψ goodA ψ₀ germ
      have cover := convex_ball_step_subset_thickening convex hk₀ nonnegative positiveR step
      have castN : ((n + 1 : ℕ) : ℝ) * s = n * s + s := by
        push_cast
        ring
      rw [castN]
      exact ⟨ψ, continuousψ.mono cover, fun u hu => ⟨liftψ u (cover hu), goodNext u hu⟩, ψ₀⟩
  obtain ⟨R, hR⟩ := bounded.subset_closedBall k₀
  obtain ⟨n, hn⟩ := exists_nat_ge (R / s)
  have large : R ≤ n * s := (div_le_iff₀ positiveS).mp hn
  have whole : K ∩ closedBall k₀ (n * s) = K :=
    inter_eq_left.mpr (hR.trans (closedBall_subset_closedBall large))
  obtain ⟨φ, continuousφ, hφ, φ₀⟩ := invariant n
  rw [whole] at continuousφ hφ
  exact ⟨φ, continuousφ, hφ, φ₀⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.lift_eqOn_of_isPreconnected
#print axioms TwoAxisHelicoid.convex_lift_extension
#print axioms TwoAxisHelicoid.convex_ball_step_subset_thickening
#print axioms TwoAxisHelicoid.convex_exhaustion_lift
