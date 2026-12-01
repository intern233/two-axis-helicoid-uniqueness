import TwoAxisHelicoid.TubeSheetStaysBetween

/-!
# R1′ with presence in R1's own form, and chains of convex pieces (review fix P4)

The review of the spacer route (audit/independent-annals-20261127/spacer-route-review-20261128.md,
fix P4 and "Lean changes") asks for a variant of `f6_sheet_stays_between_walls` that
* starts from an initial lift over a convex set `A₀ = K ∩ B̄(k₀, ρ₀)` rather than from one point;
* takes one presence witness per side anywhere in `A₀`, i.e. a point of `Σ` in the trapped
  region between the lower wall and the initial sheet, and one between the sheet and the upper
  wall;
* exports R1's own presence (`TrappedPresence`) at every point of `K` at distance `≥ r₁` from
  its edge.

Past the first iteration of CM I Thm II.0.21, R1 (`f6_walls_pinch_free`) only supplies
`TrappedPresence` near midpoints, at different points for the two sides, so this is the form
that can be propagated.

Contents:
* `trapped_pair_on_extension`: R1 for one pair over `N_r(A)`, with constant scale `r₁` and the
  presence witness anywhere in `A`.
* `sheet_pair_presence_on_extension`: the two-sided S2 on an extension, returning betweenness and
  both presences.
* `convex_exhaustion_lift_from`: `convex_exhaustion_lift` started from a lift over `A₀`.
* `regular_extension_facts`: an F6 sheet extended by S1 sections is a smooth minimal graph with
  Lipschitz height inside `Γ°`.
* `f6_sheet_stays_between_walls_from`: the R1′ variant.
* `f6_sheet_chain`: R1′ for a multivalued sheet over a chain of convex pieces.
  * Each piece has its own wall branches, initial lift and presence. As P4 says, presence comes
    sector by sector from radial gluing; nothing is handed across a branch switch of a
    3/2-valued wall.
  * Consecutive lifts agree on the (convex) overlaps by unique continuation, once the initial
    lifts agree at one point of the overlap.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Function Manifold Bundle MeasureTheory Topology InnerProductSpace Metric Filter
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open scoped Topology ContDiff Manifold TwoAxisHelicoid.PlateauOperators RealInnerProductSpace

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

local instance tubeSheetPresenceLocallyCompact (N : TopologicalSpace.Opens ℂ) :
    LocallyCompactSpace N :=
  N.isOpen.locallyCompactSpace
local instance tubeSheetPresenceSigmaCompact (N : TopologicalSpace.Opens ℂ) :
    SigmaCompactSpace N := by
  infer_instance

/-- **R1 for one pair on an extension, with the presence witness anywhere in `A`.** -/
theorem trapped_pair_on_extension {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ} (continuousY : Continuous Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {O : Set (Fin 3 → ℝ)} (proper : ∀ K, IsCompact K → K ⊆ O → IsCompact (Y ⁻¹' K))
    {F : ℂ → Fin 3 → ℝ} (avoid : ∀ q, ∀ a ∈ ball (0 : ℂ) 1, F a ≠ Y q)
    {A : Set ℂ} (convexA : Convex ℝ A) {r r₁ : ℝ} (positive₁ : 0 < r₁) (margin : 8 * r₁ < r)
    {a b : ℂ → ℝ} {δ' : ℝ} (small : δ' ≤ 1 / 1600)
    (continuousA : ContinuousOn a (thickening r A))
    (continuousB : ContinuousOn b (thickening r A))
    (lipschitzAB : ∀ x ρ, closedBall x ρ ⊆ thickening r A → ∀ z ∈ closedBall x ρ,
      |a z - a x| ≤ δ' * ‖z - x‖ ∧ |b z - b x| ≤ δ' * ‖z - x‖)
    (graphA : ∀ z ∈ thickening r A, ∃ c ∈ ball (0 : ℂ) 1, F c = wallGraphPoint a z)
    (graphB : ∀ z ∈ thickening r A, ∃ c ∈ ball (0 : ℂ) 1, F c = wallGraphPoint b z)
    (thinAB : ∀ x ∈ thickening (r - 8 * r₁) A, |b x - a x| ≤ r₁ / 100)
    (roomAB : ∀ x ∈ thickening (r - 8 * r₁) A, ∀ P,
      ‖coordinateToEuclidean (P - wallMidpoint a b x)‖ ≤ 8 * r₁ → P ∈ O)
    (orderedA : ∀ u ∈ A, a u < b u) (present : ∃ y, Y y ∈ trappedRegion A a b) :
    ∀ x ∈ thickening (r - 8 * r₁) A,
      a x < b x ∧ TrappedPresence Y (thickening r A) a b x r₁ := by
  have openW : IsOpen (thickening r A) := isOpen_thickening
  have positiveV : 0 < r - 8 * r₁ := by linarith
  have connected : IsPreconnected (thickening (r - 8 * r₁) A) :=
    (convexA.thickening _).isPreconnected
  have walls : TrappedWalls Y (thickening r A) a b δ' :=
    TrappedWalls.of_disk_walls continuousY regular minimal openW continuousA continuousB small
      lipschitzAB graphA graphB avoid
  have marginV : ∀ x ∈ thickening (r - 8 * r₁) A, closedBall x (8 * r₁) ⊆ thickening r A := by
    intro x hx y hy
    obtain ⟨u, hu, hd⟩ := mem_thickening_iff.mp hx
    apply mem_thickening_iff.mpr
    refine ⟨u, hu, ?_⟩
    have triangle := dist_triangle y x u
    have hy' : dist y x ≤ 8 * r₁ := hy
    linarith
  have scale : TrappedScale Y (thickening r A) a b (thickening (r - 8 * r₁) A) (fun _ => r₁) :=
    ⟨continuousOn_const, fun _ _ => positive₁, marginV, thinAB,
      trappedScale_proper_of_proper proper (fun x hx P hP => roomAB x hx P hP)⟩
  obtain ⟨y, inA, low, high⟩ := present
  set p := spatialGraphProjection 0 1 (Y y) with hp
  have pV : p ∈ thickening (r - 8 * r₁) A := self_subset_thickening positiveV A inA
  have pW : p ∈ thickening r A := self_subset_thickening (by linarith) A inA
  have wide : b p - a p < 2 * r₁ := by
    have bound := thinAB p pV
    rw [abs_le] at bound
    linarith
  have presence : TrappedPresence Y (thickening r A) a b p r₁ :=
    trapped_presence_of_vertical pW hp.symm low high wide
  exact f6_walls_pinch_free walls scale connected pV (orderedA p inA) presence

/-- **S2 on an extension, two-sided, with both presences returned.** -/
theorem sheet_pair_presence_on_extension {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ} (continuousY : Continuous Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {O : Set (Fin 3 → ℝ)} (proper : ∀ K, IsCompact K → K ⊆ O → IsCompact (Y ⁻¹' K))
    {F : ℂ → Fin 3 → ℝ} (avoid : ∀ q, ∀ a ∈ ball (0 : ℂ) 1, F a ≠ Y q)
    {Ω : Set ℂ} {u₁ u₃ : ℂ → ℝ} (continuous₁ : ContinuousOn u₁ Ω)
    (continuous₃ : ContinuousOn u₃ Ω) {δ : ℝ} (nonnegativeδ : 0 ≤ δ)
    (lipschitz : ∀ x ρ, closedBall x ρ ⊆ Ω → ∀ z ∈ closedBall x ρ,
      |u₁ z - u₁ x| ≤ δ * ‖z - x‖ ∧ |u₃ z - u₃ x| ≤ δ * ‖z - x‖)
    (lower : ∀ z ∈ Ω, ∃ a ∈ ball (0 : ℂ) 1, F a = wallGraphPoint u₁ z)
    (upper : ∀ z ∈ Ω, ∃ a ∈ ball (0 : ℂ) 1, F a = wallGraphPoint u₃ z)
    {w₀ : ℝ} (gap : ∀ z ∈ Ω, u₃ z - u₁ z ≤ w₀) {r₁ : ℝ}
    (room : ∀ z ∈ Ω, ∀ P, ‖coordinateToEuclidean (P - wallMidpoint u₁ u₃ z)‖ ≤ 9 * r₁ → P ∈ O)
    {A : Set ℂ} (convexA : Convex ℝ A) {r : ℝ} (inside : thickening r A ⊆ Ω)
    {v : ℂ → ℝ} {s₁ : ℝ} (nonnegativeS : 0 ≤ s₁) (continuousV : ContinuousOn v (thickening r A))
    (lipschitzV : ∀ x ∈ thickening r A, ∀ z ∈ thickening r A, |v z - v x| ≤ s₁ * ‖z - x‖)
    (sheet : ∀ z ∈ thickening r A, ∃ a ∈ ball (0 : ℂ) 1, F a = wallGraphPoint v z)
    (betweenA : ∀ u ∈ A, u₁ u < v u ∧ v u < u₃ u)
    (presentBelow : ∃ y, Y y ∈ trappedRegion A u₁ v)
    (presentAbove : ∃ y, Y y ∈ trappedRegion A v u₃)
    (positive₁ : 0 < r₁) (margin : 8 * r₁ < r) (small : δ ≤ 1 / 1600)
    (smallV : s₁ ≤ 1 / 1600) (thin : w₀ + (s₁ + δ) * r ≤ r₁ / 100) :
    ∀ x ∈ thickening (r - 8 * r₁) A, (u₁ x < v x ∧ v x < u₃ x) ∧
      TrappedPresence Y (thickening r A) u₁ v x r₁ ∧
      TrappedPresence Y (thickening r A) v u₃ x r₁ := by
  have positiveR : 0 < r := by linarith
  set δ' := max δ s₁ with hδ'
  have small' : δ' ≤ 1 / 1600 := max_le small smallV
  have δle : δ ≤ δ' := le_max_left _ _
  have sle : s₁ ≤ δ' := le_max_right _ _
  have lipPair : ∀ x ρ, closedBall x ρ ⊆ thickening r A → ∀ z ∈ closedBall x ρ,
      (|u₁ z - u₁ x| ≤ δ' * ‖z - x‖ ∧ |v z - v x| ≤ δ' * ‖z - x‖) ∧
      (|v z - v x| ≤ δ' * ‖z - x‖ ∧ |u₃ z - u₃ x| ≤ δ' * ‖z - x‖) := by
    intro x ρ hball z hz
    have hxρ : x ∈ closedBall x ρ := mem_closedBall_self (le_trans dist_nonneg hz)
    have walls := lipschitz x ρ (hball.trans inside) z hz
    have sheetBound := lipschitzV x (hball hxρ) z (hball hz)
    have norm := norm_nonneg (z - x)
    have w₁ : δ * ‖z - x‖ ≤ δ' * ‖z - x‖ := mul_le_mul_of_nonneg_right δle norm
    have w₂ : s₁ * ‖z - x‖ ≤ δ' * ‖z - x‖ := mul_le_mul_of_nonneg_right sle norm
    exact ⟨⟨walls.1.trans w₁, sheetBound.trans w₂⟩, ⟨sheetBound.trans w₂, walls.2.trans w₁⟩⟩
  have thinV : ∀ x ∈ thickening (r - 8 * r₁) A,
      |v x - u₁ x| ≤ r₁ / 100 ∧ |u₃ x - v x| ≤ r₁ / 100 := by
    intro x hx
    obtain ⟨u, hu, hd⟩ := mem_thickening_iff.mp hx
    have near : ‖x - u‖ < r := by
      rw [← dist_eq_norm]
      linarith
    have uW : u ∈ thickening r A := self_subset_thickening positiveR A hu
    have xW : x ∈ thickening r A := mem_thickening_iff.mpr ⟨u, hu, by linarith⟩
    have ballΩ : closedBall u ‖x - u‖ ⊆ Ω := by
      intro y hy
      apply inside
      apply mem_thickening_iff.mpr
      refine ⟨u, hu, ?_⟩
      have close : dist y u ≤ ‖x - u‖ := hy
      linarith
    have xmem : x ∈ closedBall u ‖x - u‖ := by
      rw [mem_closedBall, dist_eq_norm]
    obtain ⟨l₁, l₃⟩ := lipschitz u ‖x - u‖ ballΩ x xmem
    have sheetBound := lipschitzV u uW x xW
    obtain ⟨b₁, b₂⟩ := betweenA u hu
    have gapU := gap u (inside uW)
    have growth : (s₁ + δ) * ‖x - u‖ ≤ (s₁ + δ) * r :=
      mul_le_mul_of_nonneg_left near.le (by linarith)
    rw [abs_le] at l₁ l₃ sheetBound
    constructor
    · rw [abs_le]
      constructor <;> nlinarith
    · rw [abs_le]
      constructor <;> nlinarith
  have inΩ : ∀ x ∈ thickening (r - 8 * r₁) A, x ∈ Ω := fun x hx =>
    inside (thickening_mono (by linarith) A hx)
  have lowerRoom : ∀ x ∈ thickening (r - 8 * r₁) A, ∀ P,
      ‖coordinateToEuclidean (P - wallMidpoint u₁ v x)‖ ≤ 8 * r₁ → P ∈ O := by
    intro x hx P hP
    apply room x (inΩ x hx)
    have split : P - wallMidpoint u₁ u₃ x =
        (P - wallMidpoint u₁ v x) + (wallMidpoint u₁ v x - wallMidpoint u₁ u₃ x) := by abel
    rw [split, map_add]
    have offset := wallMidpoint_sub_norm u₁ v u₃ x
    have thin' := (thinV x hx).2
    rw [abs_sub_comm] at thin'
    calc ‖coordinateToEuclidean (P - wallMidpoint u₁ v x) +
          coordinateToEuclidean (wallMidpoint u₁ v x - wallMidpoint u₁ u₃ x)‖
        ≤ ‖coordinateToEuclidean (P - wallMidpoint u₁ v x)‖ +
          ‖coordinateToEuclidean (wallMidpoint u₁ v x - wallMidpoint u₁ u₃ x)‖ := norm_add_le _ _
      _ ≤ 8 * r₁ + |v x - u₃ x| / 2 := add_le_add hP offset
      _ ≤ 9 * r₁ := by linarith
  have upperRoom : ∀ x ∈ thickening (r - 8 * r₁) A, ∀ P,
      ‖coordinateToEuclidean (P - wallMidpoint v u₃ x)‖ ≤ 8 * r₁ → P ∈ O := by
    intro x hx P hP
    apply room x (inΩ x hx)
    have split : P - wallMidpoint u₁ u₃ x =
        (P - wallMidpoint v u₃ x) + (wallMidpoint v u₃ x - wallMidpoint u₁ u₃ x) := by abel
    rw [split, map_add]
    have offset := wallMidpoint_sub_norm' u₁ v u₃ x
    have thin' := (thinV x hx).1
    calc ‖coordinateToEuclidean (P - wallMidpoint v u₃ x) +
          coordinateToEuclidean (wallMidpoint v u₃ x - wallMidpoint u₁ u₃ x)‖
        ≤ ‖coordinateToEuclidean (P - wallMidpoint v u₃ x)‖ +
          ‖coordinateToEuclidean (wallMidpoint v u₃ x - wallMidpoint u₁ u₃ x)‖ := norm_add_le _ _
      _ ≤ 8 * r₁ + |v x - u₁ x| / 2 := add_le_add hP offset
      _ ≤ 9 * r₁ := by linarith
  have lowerPair := trapped_pair_on_extension continuousY regular minimal proper avoid convexA
    positive₁ margin small' (continuous₁.mono inside) continuousV
    (fun x ρ hb z hz => (lipPair x ρ hb z hz).1) (fun z hz => lower z (inside hz)) sheet
    (fun x hx => (thinV x hx).1) lowerRoom (fun u hu => (betweenA u hu).1) presentBelow
  have upperPair := trapped_pair_on_extension continuousY regular minimal proper avoid convexA
    positive₁ margin small' continuousV (continuous₃.mono inside)
    (fun x ρ hb z hz => (lipPair x ρ hb z hz).2) sheet (fun z hz => upper z (inside hz))
    (fun x hx => (thinV x hx).2) upperRoom (fun u hu => (betweenA u hu).2) presentAbove
  intro x hx
  exact ⟨⟨(lowerPair x hx).1, (upperPair x hx).1⟩, (lowerPair x hx).2, (upperPair x hx).2⟩

/-- **Continuation of a lift over a bounded convex set, from an initial lift over `A₀`.** -/
theorem convex_exhaustion_lift_from {N E : Type*} [TopologicalSpace N] [T2Space N]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {pr : N → E} {K : Set E} (convex : Convex ℝ K)
    (bounded : Bornology.IsBounded K) {k₀ : E} (hk₀ : k₀ ∈ K) {ρ₀ : ℝ} (nonnegativeρ : 0 ≤ ρ₀)
    {r s : ℝ} (positiveS : 0 < s) (step : s < r) (Good : N → Prop) {φ₀ : E → N}
    (continuous₀ : ContinuousOn φ₀ (K ∩ closedBall k₀ ρ₀))
    (initial : ∀ u ∈ K ∩ closedBall k₀ ρ₀, pr (φ₀ u) = u ∧ Good (φ₀ u))
    (σ : N → E → N)
    (centerσ : ∀ x, Good x → σ x (pr x) = x)
    (continuousσ : ∀ x, Good x → ContinuousOn (σ x) (ball (pr x) r))
    (liftσ : ∀ x, Good x → ∀ w ∈ ball (pr x) r, pr (σ x w) = w)
    (injectiveσ : ∀ x, Good x → ∀ w ∈ ball (pr x) r, LocallyInjectiveAt pr (σ x w))
    (upgrade : ∀ n : ℕ, ∀ ψ : E → N,
      ContinuousOn ψ (thickening r (K ∩ closedBall k₀ (ρ₀ + n * s))) →
      (∀ w ∈ thickening r (K ∩ closedBall k₀ (ρ₀ + n * s)), pr (ψ w) = w) →
      (∀ u ∈ K ∩ closedBall k₀ (ρ₀ + n * s), Good (ψ u)) →
      EqOn ψ φ₀ (K ∩ closedBall k₀ ρ₀) →
      (∀ w ∈ thickening r (K ∩ closedBall k₀ (ρ₀ + n * s)),
        ∃ u ∈ K ∩ closedBall k₀ (ρ₀ + n * s), dist w u < r ∧ ψ =ᶠ[𝓝 w] σ (ψ u)) →
      ∀ u ∈ K ∩ closedBall k₀ (ρ₀ + n * s + s), Good (ψ u)) :
    ∃ φ : E → N, ContinuousOn φ K ∧ (∀ u ∈ K, pr (φ u) = u ∧ Good (φ u)) ∧
      EqOn φ φ₀ (K ∩ closedBall k₀ ρ₀) := by
  have positiveR : 0 < r := positiveS.trans step
  have invariant : ∀ n : ℕ, ∃ φ : E → N,
      ContinuousOn φ (K ∩ closedBall k₀ (ρ₀ + n * s)) ∧
      (∀ u ∈ K ∩ closedBall k₀ (ρ₀ + n * s), pr (φ u) = u ∧ Good (φ u)) ∧
      EqOn φ φ₀ (K ∩ closedBall k₀ ρ₀) := by
    intro n
    induction n with
    | zero =>
      have base : ρ₀ + ((0 : ℕ) : ℝ) * s = ρ₀ := by
        rw [Nat.cast_zero, zero_mul, add_zero]
      rw [base]
      exact ⟨φ₀, continuous₀, initial, fun _ _ => rfl⟩
    | succ n ih =>
      obtain ⟨φ, continuousφ, hφ, φ₀eq⟩ := ih
      have convexA : Convex ℝ (K ∩ closedBall k₀ (ρ₀ + n * s)) :=
        convex.inter (convex_closedBall k₀ _)
      have nonnegative : (0 : ℝ) ≤ ρ₀ + n * s :=
        add_nonneg nonnegativeρ (mul_nonneg (Nat.cast_nonneg n) positiveS.le)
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
      have initialInside : K ∩ closedBall k₀ ρ₀ ⊆ K ∩ closedBall k₀ (ρ₀ + n * s) :=
        inter_subset_inter_right _ (closedBall_subset_closedBall
          (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) positiveS.le]))
      have ψ₀ : EqOn ψ φ₀ (K ∩ closedBall k₀ ρ₀) := fun u hu =>
        (agree u (initialInside hu)).trans (φ₀eq hu)
      have goodA : ∀ u ∈ K ∩ closedBall k₀ (ρ₀ + n * s), Good (ψ u) := fun u hu => by
        rw [agree u hu]
        exact (hφ u hu).2
      have germ : ∀ w ∈ thickening r (K ∩ closedBall k₀ (ρ₀ + n * s)),
          ∃ u ∈ K ∩ closedBall k₀ (ρ₀ + n * s), dist w u < r ∧ ψ =ᶠ[𝓝 w] σ (ψ u) := by
        intro w hw
        obtain ⟨u, hu, hd⟩ := mem_thickening_iff.mp hw
        refine ⟨u, hu, hd, ?_⟩
        rw [agree u hu]
        filter_upwards [isOpen_ball.mem_nhds (mem_ball.mpr hd)] with w' hw'
        exact localψ u hu w' hw'
      have goodNext := upgrade n ψ continuousψ liftψ goodA ψ₀ germ
      have cover := convex_ball_step_subset_thickening convex hk₀ nonnegative positiveR step
      have castN : ρ₀ + ((n + 1 : ℕ) : ℝ) * s = ρ₀ + n * s + s := by
        push_cast
        ring
      rw [castN]
      exact ⟨ψ, continuousψ.mono cover, fun u hu => ⟨liftψ u (cover hu), goodNext u hu⟩, ψ₀⟩
  obtain ⟨R, hR⟩ := bounded.subset_closedBall k₀
  obtain ⟨n, hn⟩ := exists_nat_ge (R / s)
  have large : R ≤ ρ₀ + n * s := by
    have scaled : R ≤ n * s := (div_le_iff₀ positiveS).mp hn
    linarith
  have whole : K ∩ closedBall k₀ (ρ₀ + n * s) = K :=
    inter_eq_left.mpr (hR.trans (closedBall_subset_closedBall large))
  obtain ⟨φ, continuousφ, hφ, φ₀eq⟩ := invariant n
  rw [whole] at continuousφ hφ
  exact ⟨φ, continuousφ, hφ, φ₀eq⟩

/-- An F6 sheet extended by S1 sections is a smooth minimal graph inside `Γ°` with
`s₁`-Lipschitz height. -/
theorem regular_extension_facts {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    {Q : ℂ → U}
    (regularX : ∀ x : barrierRegularLocus Q,
      RegularImmersionChart (regularLocusCartesian Q) (chartAt ℂ x))
    (minimalX : ∀ x : barrierRegularLocus Q,
      coordinateMeanCurvature (regularLocusCartesian Q ∘ (chartAt ℂ x).symm) ((chartAt ℂ x) x) = 0)
    {A : Set ℂ} (convexA : Convex ℝ A) {r s₁ : ℝ} (nonnegativeS : 0 ≤ s₁)
    {ψ : ℂ → barrierRegularLocus Q}
    (localFacts : ∀ w ∈ thickening r A, ContinuousAt ψ w ∧
      ContDiffAt ℝ ∞ (fun z => regularLocusCartesian Q (ψ z)) w ∧
      ∀ d, |fderiv ℝ (fun z => regularLocusCartesian Q (ψ z) 2) w d| ≤ s₁ * ‖d‖)
    (liftψ : ∀ w ∈ thickening r A,
      spatialGraphProjection 0 1 (regularLocusCartesian Q (ψ w)) = w) :
    (∀ w ∈ thickening r A, ContDiffAt ℝ ∞ (fun z => regularLocusCartesian Q (ψ z) 2) w ∧
      MinimalGraphEquation (fun z => regularLocusCartesian Q (ψ z) 2) w ∧
      ∀ d, |fderiv ℝ (fun z => regularLocusCartesian Q (ψ z) 2) w d| ≤ s₁ * ‖d‖) ∧
    ContinuousOn (fun z => regularLocusCartesian Q (ψ z) 2) (thickening r A) ∧
    (∀ x ∈ thickening r A, ∀ z ∈ thickening r A,
      |regularLocusCartesian Q (ψ z) 2 - regularLocusCartesian Q (ψ x) 2| ≤ s₁ * ‖z - x‖) ∧
    ∀ z ∈ thickening r A, ∃ a ∈ ball (0 : ℂ) 1,
      surfaceCartesianEquiv (Q a : EuclideanSpace ℝ (Fin 3)) =
        wallGraphPoint (fun z => regularLocusCartesian Q (ψ z) 2) z := by
  have graphFacts := section_height_minimal_graph regularX minimalX isOpen_thickening
    (fun w hw => (localFacts w hw).1) (fun w hw => (localFacts w hw).2.1) liftψ
  have smoothV : ∀ w ∈ thickening r A,
      ContDiffAt ℝ ∞ (fun z => regularLocusCartesian Q (ψ z) 2) w :=
    fun w hw => (graphFacts w hw).2.1
  refine ⟨fun w hw => ⟨smoothV w hw, (graphFacts w hw).2.2, (localFacts w hw).2.2⟩,
    fun w hw => (smoothV w hw).continuousAt.continuousWithinAt,
    lipschitz_of_slope_on_convex (convexA.thickening r)
      (fun w hw => (smoothV w hw).differentiableAt (by simp)) nonnegativeS
      (fun w hw => (localFacts w hw).2.2), ?_⟩
  intro z hz
  exact ⟨(ψ z : ℂ), barrierRegularLocus_inside Q (ψ z).2, (graphFacts z hz).1⟩

section Domain

variable {δ : EuclideanSpace ℝ (Fin 3) → ℝ}
  (hδ : ContMDiff 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ,ℝ) ∞ δ)
  (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))) (hU : ∀ x,x∈U ↔ 0<δ x)

/-- Internal parametric core of `f6_sheet_stays_between_walls_from` allowing an extra predicate `P`
to be threaded into `swept` (e.g. `True` or `1`-Lipschitz height). -/
private theorem f6_sheet_stays_between_walls_from_gen
    (flat : ∃ C ρ : ℝ,0<ρ ∧ ∀ x : EuclideanSpace ℝ (Fin 3),δ x=1 →
      ∀ w : EuclideanSpace ℝ (Fin 3),‖w‖≤ρ → 1-C*‖w‖^4≤δ (x+w))
    {γU : freeLoop U} (hγ : IsSmoothEmbeddedLoop (E := EuclideanSpace ℝ (Fin 3)) γU)
    {q : C(closedDisk,U)}
    (hq : IsMorreyDisk (canonicalPositiveDomainMetric
      (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) hδ U hU) γU q)
    {Q : ℂ → U} (hQ : SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) q Q)
    (core : ∀ z∈closedBall (0:ℂ) 1,δ (Q z)=1)
    (harmonic : ∀ z∈ball (0:ℂ) 1,HarmonicAt (fun w => (Q w : EuclideanSpace ℝ (Fin 3))) z)
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ}
    (continuousY : Continuous Y) (regularY : ∀ y, RegularImmersionChart Y (chartAt ℂ y))
    (minimalY : ∀ y, coordinateMeanCurvature (Y ∘ (chartAt ℂ y).symm) ((chartAt ℂ y) y) = 0)
    {O : Set (Fin 3 → ℝ)} (properY : ∀ K, IsCompact K → K ⊆ O → IsCompact (Y ⁻¹' K))
    (avoid : ∀ y, ∀ a ∈ ball (0 : ℂ) 1,
      surfaceCartesianEquiv (Q a : EuclideanSpace ℝ (Fin 3)) ≠ Y y)
    {Ω : Set ℂ} {u₁ u₃ : ℂ → ℝ} (continuous₁ : ContinuousOn u₁ Ω)
    (continuous₃ : ContinuousOn u₃ Ω) {δw : ℝ} (nonnegativeδ : 0 ≤ δw)
    (lipschitz : ∀ x ρ, closedBall x ρ ⊆ Ω → ∀ z ∈ closedBall x ρ,
      |u₁ z - u₁ x| ≤ δw * ‖z - x‖ ∧ |u₃ z - u₃ x| ≤ δw * ‖z - x‖)
    (lower : ∀ z ∈ Ω, ∃ a ∈ ball (0 : ℂ) 1,
      surfaceCartesianEquiv (Q a : EuclideanSpace ℝ (Fin 3)) = wallGraphPoint u₁ z)
    (upper : ∀ z ∈ Ω, ∃ a ∈ ball (0 : ℂ) 1,
      surfaceCartesianEquiv (Q a : EuclideanSpace ℝ (Fin 3)) = wallGraphPoint u₃ z)
    {w₀ : ℝ} (gap : ∀ z ∈ Ω, u₃ z - u₁ z ≤ w₀) {r₁ : ℝ}
    (room : ∀ z ∈ Ω, ∀ P, ‖coordinateToEuclidean (P - wallMidpoint u₁ u₃ z)‖ ≤ 9 * r₁ → P ∈ O)
    {K : Set ℂ} (convexK : Convex ℝ K) (boundedK : Bornology.IsBounded K)
    {R ρ κ s t ρH : ℝ} (positiveR : 0 < R) (positiveρ : 0 < ρ) (insideρ : ρ ≤ 1 / 4096)
    (nonnegativeκ : 0 ≤ κ)
    (smallS1 : 2 * (κ * (1 + 6 ^ 2) + 2 * ((2 * 6 + 1) * (2 * 6 / (1 / 4096) * ρ))) ≤ 1 / 1600)
    (marginK : thickening (R / universalStableCurvatureConstant * (ρ / 16)) K ⊆ Ω)
    (positiveS : 0 < s) (positiveT : 0 < t) (positiveH : 0 < ρH) (positive₁ : 0 < r₁)
    (fit : s + t + ρH < R / universalStableCurvatureConstant * (ρ / 16) - 8 * r₁)
    (small : δw ≤ 1 / 1600)
    (thin : w₀ + (2 * (κ * (1 + 6 ^ 2) + 2 * ((2 * 6 + 1) * (2 * 6 / (1 / 4096) * ρ))) + δw) *
      (R / universalStableCurvatureConstant * (ρ / 16)) ≤ r₁ / 100)
    (slope : w₀ / t + 2 * δw + 7 * (3072 / ρH) * t ≤ κ)
    {k₀ : ℂ} (hk₀ : k₀ ∈ K) {ρ₀ : ℝ} (nonnegativeρ₀ : 0 ≤ ρ₀) (φ₀ : ℂ → barrierRegularLocus Q)
    (continuous₀ : ContinuousOn φ₀ (K ∩ closedBall k₀ ρ₀))
    (initial : ∀ u ∈ K ∩ closedBall k₀ ρ₀,
      spatialGraphProjection 0 1 (regularLocusCartesian Q (φ₀ u)) = u ∧
      (u₁ u < regularLocusCartesian Q (φ₀ u) 2 ∧ regularLocusCartesian Q (φ₀ u) 2 < u₃ u) ∧
      ChartTilt (regularLocusCartesian Q) verticalUnit κ (φ₀ u))
    (presentBelow : ∃ y, Y y ∈ trappedRegion (K ∩ closedBall k₀ ρ₀) u₁
      (fun z => regularLocusCartesian Q (φ₀ z) 2))
    (presentAbove : ∃ y, Y y ∈ trappedRegion (K ∩ closedBall k₀ ρ₀)
      (fun z => regularLocusCartesian Q (φ₀ z) 2) u₃)
    {P : Set ℂ → (ℂ → barrierRegularLocus Q) → Prop}
    (hP₀ : P (K ∩ closedBall k₀ ρ₀) φ₀)
    (hPstep : ∀ (S : Set ℂ) (ψ : ℂ → barrierRegularLocus Q),
      (∀ x ∈ S, ∀ z ∈ S, |regularLocusCartesian Q (ψ z) 2 - regularLocusCartesian Q (ψ x) 2| ≤ ‖z - x‖) →
      P S ψ)
    (swept : ∀ (S : Set ℂ) (φ : ℂ → barrierRegularLocus Q), Convex ℝ S → S ⊆ K →
      K ∩ closedBall k₀ ρ₀ ⊆ S → ContinuousOn φ S → EqOn φ φ₀ (K ∩ closedBall k₀ ρ₀) →
      (∀ u ∈ S, spatialGraphProjection 0 1 (regularLocusCartesian Q (φ u)) = u ∧
        u₁ u < regularLocusCartesian Q (φ u) 2 ∧ regularLocusCartesian Q (φ u) 2 < u₃ u) →
      P S φ →
      ∀ u ∈ S, IsCompact {x | riemannianEDistOf (barrierRegularMetric hQ) (φ u) x ≤
        ENNReal.ofReal (2 * R)}) :
    ∃ φ : ℂ → barrierRegularLocus Q, ContinuousOn φ K ∧ EqOn φ φ₀ (K ∩ closedBall k₀ ρ₀) ∧
      (∀ u ∈ K, spatialGraphProjection 0 1 (regularLocusCartesian Q (φ u)) = u ∧
        u₁ u < regularLocusCartesian Q (φ u) 2 ∧ regularLocusCartesian Q (φ u) 2 < u₃ u ∧
        ChartTilt (regularLocusCartesian Q) verticalUnit κ (φ u)) ∧
      ∀ x, closedBall x r₁ ⊆ K →
        TrappedPresence Y K u₁ (fun z => regularLocusCartesian Q (φ z) 2) x r₁ ∧
        TrappedPresence Y K (fun z => regularLocusCartesian Q (φ z) 2) u₃ x r₁ := by
  let N := barrierRegularLocus Q
  let g := barrierRegularMetric hQ
  let X : N → Fin 3 → ℝ := regularLocusCartesian Q
  let F : ℂ → Fin 3 → ℝ := fun a => surfaceCartesianEquiv (Q a : EuclideanSpace ℝ (Fin 3))
  let pr : N → ℂ := fun y => spatialGraphProjection 0 1 (X y)
  set r := R / universalStableCurvatureConstant * (ρ / 16) with hr
  set s₁ := 2 * (κ * (1 + 6 ^ 2) + 2 * ((2 * 6 + 1) * (2 * 6 / (1 / 4096) * ρ))) with hs₁
  set A₀ := K ∩ closedBall k₀ ρ₀ with hA₀
  have nonnegativeS₁ : 0 ≤ s₁ := by positivity
  have tiltS1 : κ * (1 + 6 ^ 2) + 2 * ((2 * 6 + 1) * (2 * 6 / (1 / 4096) * ρ)) ≤ 1 / 2 := by
    linarith
  have transverse : s₁ < 1 := by linarith
  have margin : 8 * r₁ < r := by linarith
  have step : s < r := by linarith
  have positiveR' : 0 < r := by linarith
  obtain ⟨_, _, regX, minimalX, _, _⟩ :=
    canonical_domain_regular_stable_immersion hδ U hU flat hq hQ core harmonic N
      (barrierRegularLocus_inside Q) (barrierRegularLocus_regular Q)
  have regularX : ∀ x : N, RegularImmersionChart X (chartAt ℂ x) := regX
  have minimalX' : ∀ x : N,
      coordinateMeanCurvature (X ∘ (chartAt ℂ x).symm) ((chartAt ℂ x) x) = 0 := minimalX
  let Good : N → Prop := fun x =>
    (u₁ (pr x) < X x 2 ∧ X x 2 < u₃ (pr x)) ∧ ChartTilt X verticalUnit κ x ∧
      IsCompact {y | riemannianEDistOf g x y ≤ ENNReal.ofReal (2 * R)}
  have unfoldGood : ∀ x, Good x → (u₁ (pr x) < X x 2 ∧ X x 2 < u₃ (pr x)) ∧
      ChartTilt X verticalUnit κ x ∧
      IsCompact {y | riemannianEDistOf g x y ≤ ENNReal.ofReal (2 * R)} := fun _ hx => hx
  have foldGood : ∀ x, ((u₁ (pr x) < X x 2 ∧ X x 2 < u₃ (pr x)) ∧
      ChartTilt X verticalUnit κ x ∧
      IsCompact {y | riemannianEDistOf g x y ≤ ENNReal.ofReal (2 * R)}) → Good x :=
    fun _ hx => hx
  have convexA₀ : Convex ℝ A₀ := convexK.inter (convex_closedBall k₀ _)
  have initialGood : ∀ u ∈ A₀, pr (φ₀ u) = u ∧ Good (φ₀ u) := by
    have compact := swept A₀ φ₀ convexA₀ inter_subset_left subset_rfl continuous₀
      (fun _ _ => rfl) (fun u hu => ⟨(initial u hu).1, (initial u hu).2.1⟩) hP₀
    intro u hu
    obtain ⟨projection, between, tiltU⟩ := initial u hu
    refine ⟨projection, foldGood _ ?_⟩
    have position : pr (φ₀ u) = u := projection
    rw [position]
    exact ⟨between, tiltU, compact u hu⟩
  have sectionExists : ∀ x : N, ∃ f : ℂ → N, Good x → (f (pr x) = x ∧
      ∀ z ∈ ball (pr x) r,
        riemannianEDistOf g x (f z) ≤ ENNReal.ofReal R ∧ pr (f z) = z ∧ ContinuousAt f z ∧
        ContDiffAt ℝ ∞ (fun w => X (f w)) z ∧
        (∀ v, |fderiv ℝ (fun w => X (f w) 2) z v| ≤ s₁ * ‖v‖) ∧
        ChartTilt X verticalUnit s₁ (f z) ∧ LocallyInjectiveAt pr (f z)) := by
    intro x
    by_cases hx : Good x
    · obtain ⟨-, tiltX, compactX⟩ := unfoldGood x hx
      obtain ⟨f, center, graph⟩ := barrier_regular_locus_horizontal_tilted_sheet hδ U hU flat hγ
        hq hQ core harmonic x positiveR compactX nonnegativeκ tiltX positiveρ insideρ tiltS1
        transverse
      exact ⟨f, fun _ => ⟨center, graph⟩⟩
    · exact ⟨fun _ => x, fun h => absurd h hx⟩
  choose σ hσ using sectionExists
  have extend : ∀ (A : Set ℂ) (ψ : ℂ → N), Convex ℝ A → A ⊆ K →
      ContinuousOn ψ (thickening r A) → (∀ w ∈ thickening r A, pr (ψ w) = w) →
      (∀ u ∈ A, Good (ψ u)) →
      (∀ w ∈ thickening r A, ∃ u ∈ A, dist w u < r ∧ ψ =ᶠ[𝓝 w] σ (ψ u)) →
      (∀ w ∈ thickening r A, ContDiffAt ℝ ∞ (fun z => X (ψ z) 2) w ∧
        MinimalGraphEquation (fun z => X (ψ z) 2) w ∧
        ∀ d, |fderiv ℝ (fun z => X (ψ z) 2) w d| ≤ s₁ * ‖d‖) ∧
      ContinuousOn (fun z => X (ψ z) 2) (thickening r A) ∧
      (∀ x ∈ thickening r A, ∀ z ∈ thickening r A,
        |X (ψ z) 2 - X (ψ x) 2| ≤ s₁ * ‖z - x‖) ∧
      (∀ z ∈ thickening r A, ∃ a ∈ ball (0 : ℂ) 1, F a = wallGraphPoint (fun z => X (ψ z) 2) z) ∧
      (∀ w ∈ thickening r A, ContinuousAt ψ w ∧ ContDiffAt ℝ ∞ (fun z => X (ψ z)) w) := by
    intro A ψ convexA _ continuousψ liftψ goodA germ
    have localFacts : ∀ w ∈ thickening r A, ContinuousAt ψ w ∧
        ContDiffAt ℝ ∞ (fun z => X (ψ z)) w ∧
        ∀ v, |fderiv ℝ (fun z => X (ψ z) 2) w v| ≤ s₁ * ‖v‖ := by
      intro w hw
      obtain ⟨u, hu, hd, near⟩ := germ w hw
      have center : pr (ψ u) = u := liftψ u (self_subset_thickening positiveR' A hu)
      have inBall : w ∈ ball (pr (ψ u)) r := by
        rw [center]
        exact hd
      obtain ⟨-, -, -, smoothσ, slopeσ, -, -⟩ := (hσ (ψ u) (goodA u hu)).2 w inBall
      have smoothψ : ContDiffAt ℝ ∞ (fun z => X (ψ z)) w :=
        smoothσ.congr_of_eventuallyEq (near.fun_comp X)
      refine ⟨continuousψ.continuousAt (isOpen_thickening.mem_nhds hw), smoothψ, ?_⟩
      intro v
      have equal : fderiv ℝ (fun z => X (ψ z) 2) w = fderiv ℝ (fun z => X (σ (ψ u) z) 2) w :=
        (near.fun_comp (fun y => X y 2)).fderiv_eq
      rw [equal]
      exact slopeσ v
    obtain ⟨facts, continuousV, lipschitzV, sheet⟩ :=
      regular_extension_facts regularX minimalX' convexA nonnegativeS₁ localFacts liftψ
    exact ⟨facts, continuousV, lipschitzV, sheet, fun w hw => ⟨(localFacts w hw).1,
      (localFacts w hw).2.1⟩⟩
  have presenceTransfer : ∀ (A : Set ℂ) (ψ : ℂ → N), A₀ ⊆ A → EqOn ψ φ₀ A₀ →
      (∃ y, Y y ∈ trappedRegion A u₁ (fun z => X (ψ z) 2)) ∧
      (∃ y, Y y ∈ trappedRegion A (fun z => X (ψ z) 2) u₃) := by
    intro A ψ sub agree
    obtain ⟨y₁, in₁, low₁, high₁⟩ := presentBelow
    obtain ⟨y₃, in₃, low₃, high₃⟩ := presentAbove
    refine ⟨⟨y₁, sub in₁, low₁, ?_⟩, ⟨y₃, sub in₃, ?_, high₃⟩⟩
    · change Y y₁ 2 < X (ψ (spatialGraphProjection 0 1 (Y y₁))) 2
      rw [agree in₁]
      exact high₁
    · change X (ψ (spatialGraphProjection 0 1 (Y y₃))) 2 < Y y₃ 2
      rw [agree in₃]
      exact low₃
  have upgrade : ∀ n : ℕ, ∀ ψ : ℂ → N,
      ContinuousOn ψ (thickening r (K ∩ closedBall k₀ (ρ₀ + n * s))) →
      (∀ w ∈ thickening r (K ∩ closedBall k₀ (ρ₀ + n * s)), pr (ψ w) = w) →
      (∀ u ∈ K ∩ closedBall k₀ (ρ₀ + n * s), Good (ψ u)) → EqOn ψ φ₀ A₀ →
      (∀ w ∈ thickening r (K ∩ closedBall k₀ (ρ₀ + n * s)),
        ∃ u ∈ K ∩ closedBall k₀ (ρ₀ + n * s), dist w u < r ∧ ψ =ᶠ[𝓝 w] σ (ψ u)) →
      ∀ u ∈ K ∩ closedBall k₀ (ρ₀ + n * s + s), Good (ψ u) := by
    intro n ψ continuousψ liftψ goodA ψ₀ germ
    set A := K ∩ closedBall k₀ (ρ₀ + n * s) with hA
    set W := thickening r A with hW
    have convexA : Convex ℝ A := convexK.inter (convex_closedBall k₀ _)
    have nonnegativeN : (0 : ℝ) ≤ ρ₀ + n * s :=
      add_nonneg nonnegativeρ₀ (mul_nonneg (Nat.cast_nonneg n) positiveS.le)
    have A₀A : A₀ ⊆ A := inter_subset_inter_right _ (closedBall_subset_closedBall
      (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) positiveS.le]))
    have openW : IsOpen W := isOpen_thickening
    have insideW : W ⊆ Ω := (thickening_subset_of_subset r inter_subset_left).trans marginK
    obtain ⟨facts, continuousV, lipschitzV, sheet, localψ⟩ :=
      extend A ψ convexA inter_subset_left continuousψ liftψ goodA germ
    have betweenA : ∀ u ∈ A, u₁ u < X (ψ u) 2 ∧ X (ψ u) 2 < u₃ u := by
      intro u hu
      have center : pr (ψ u) = u := liftψ u (self_subset_thickening positiveR' A hu)
      have between := (unfoldGood _ (goodA u hu)).1
      rw [center] at between
      exact between
    obtain ⟨below, above⟩ := presenceTransfer A ψ A₀A ψ₀
    have betweenV := sheet_pair_presence_on_extension continuousY regularY minimalY properY
      (F := F) avoid continuous₁ continuous₃ nonnegativeδ lipschitz lower upper gap room convexA
      insideW nonnegativeS₁ continuousV lipschitzV sheet betweenA below above positive₁
      margin small (by linarith) thin
    have r₃positive : 0 < r - 8 * r₁ - t - ρH := by linarith
    have cover := convex_ball_step_subset_thickening convexK hk₀ nonnegativeN r₃positive
      (by linarith : s < r - 8 * r₁ - t - ρH)
    have nextW : K ∩ closedBall k₀ (ρ₀ + n * s + s) ⊆ W :=
      cover.trans (thickening_mono (by linarith) _)
    have betweenNext : ∀ u ∈ K ∩ closedBall k₀ (ρ₀ + n * s + s), pr (ψ u) = u ∧
        u₁ u < X (ψ u) 2 ∧ X (ψ u) 2 < u₃ u := by
      intro u hu
      have inV : u ∈ thickening (r - 8 * r₁) A := thickening_mono (by linarith) _ (cover hu)
      exact ⟨liftψ u (nextW hu), (betweenV u inV).1⟩
    have A₀next : A₀ ⊆ K ∩ closedBall k₀ (ρ₀ + n * s + s) :=
      A₀A.trans (inter_subset_inter_right _ (closedBall_subset_closedBall (by linarith)))
    have compactNext := swept (K ∩ closedBall k₀ (ρ₀ + n * s + s)) ψ
      (convexK.inter (convex_closedBall k₀ _)) inter_subset_left A₀next
      (continuousψ.mono nextW) ψ₀ betweenNext
      (hPstep _ ψ fun x hx z hz =>
        (lipschitzV x (nextW hx) z (nextW hz)).trans
          (mul_le_of_le_one_left (norm_nonneg _) transverse.le))
    intro u hu
    obtain ⟨u', hu', hd'⟩ := mem_thickening_iff.mp (cover hu)
    have uW := nextW hu
    have balls : ∀ y ∈ closedBall u t, ball y ρH ⊆ W := by
      intro y hy z hz
      apply mem_thickening_iff.mpr
      refine ⟨u', hu', ?_⟩
      have t₁ := dist_triangle z y u'
      have t₂ := dist_triangle y u u'
      have hy' : dist y u ≤ t := hy
      have hz' : dist z y < ρH := hz
      linarith
    have betweenBall : ∀ y ∈ closedBall u t,
        u₁ y ≤ X (ψ y) 2 ∧ X (ψ y) 2 ≤ u₃ y := by
      intro y hy
      have inV : y ∈ thickening (r - 8 * r₁) A := by
        apply mem_thickening_iff.mpr
        refine ⟨u', hu', ?_⟩
        have t₂ := dist_triangle y u u'
        have hy' : dist y u ≤ t := hy
        linarith
      exact ⟨(betweenV y inV).1.1.le, (betweenV y inV).1.2.le⟩
    have wallsBall : closedBall u t ⊆ Ω := by
      intro y hy
      apply insideW
      apply mem_thickening_iff.mpr
      refine ⟨u', hu', ?_⟩
      have t₂ := dist_triangle y u u'
      have hy' : dist y u ≤ t := hy
      linarith
    have slopeU := sheet_slope_from_walls positiveT positiveH (fun w hw => (facts w hw).1)
      (fun w hw => (facts w hw).2.1) (fun w hw => (facts w hw).2.2) (by linarith) balls
      betweenBall lipschitz wallsBall (gap u (insideW uW)) slope
    have near : ∀ᶠ w in 𝓝 u, spatialGraphProjection 0 1 (X (ψ w)) = w := by
      filter_upwards [openW.mem_nhds uW] with w hw
      exact liftψ w hw
    have tiltU := chart_tilt_of_horizontal_section regularX (localψ u uW).1
      (localψ u uW).2 near nonnegativeκ slopeU
    apply foldGood
    have between := betweenNext u hu
    rw [between.1]
    exact ⟨between.2, tiltU, compactNext u hu⟩
  obtain ⟨φ, continuousφ, hφ, φ₀eq⟩ := convex_exhaustion_lift_from (pr := pr) convexK boundedK
    hk₀ nonnegativeρ₀ positiveS step Good continuous₀ initialGood σ (fun x hx => (hσ x hx).1)
    (fun x hx z hz => ((hσ x hx).2 z hz).2.2.1.continuousWithinAt)
    (fun x hx z hz => ((hσ x hx).2 z hz).2.1)
    (fun x hx z hz => ((hσ x hx).2 z hz).2.2.2.2.2.2) upgrade
  -- Export: extend once more over `N_r(K)` and apply R1 there.
  obtain ⟨ψ, localψ, agree, continuousψ, liftψ⟩ := convex_lift_extension convexK continuousφ
    (fun u hu => (hφ u hu).1) positiveR' (fun u => σ (φ u))
    (fun u hu => by
      have center := (hσ (φ u) (hφ u hu).2).1
      rwa [(hφ u hu).1] at center)
    (fun u hu z hz => by
      have position := (hφ u hu).1
      have inBall : z ∈ ball (pr (φ u)) r := by rwa [position]
      exact ((hσ (φ u) (hφ u hu).2).2 z inBall).2.2.1.continuousWithinAt)
    (fun u hu w hw => ((hσ (φ u) (hφ u hu).2).2 w (by rwa [(hφ u hu).1])).2.1)
    (fun u hu w hw => ((hσ (φ u) (hφ u hu).2).2 w (by rwa [(hφ u hu).1])).2.2.2.2.2.2)
  have goodK : ∀ u ∈ K, Good (ψ u) := fun u hu => by
    rw [agree u hu]
    exact (hφ u hu).2
  have germK : ∀ w ∈ thickening r K, ∃ u ∈ K, dist w u < r ∧ ψ =ᶠ[𝓝 w] σ (ψ u) := by
    intro w hw
    obtain ⟨u, hu, hd⟩ := mem_thickening_iff.mp hw
    refine ⟨u, hu, hd, ?_⟩
    rw [agree u hu]
    filter_upwards [isOpen_ball.mem_nhds (mem_ball.mpr hd)] with w' hw'
    exact localψ u hu w' hw'
  obtain ⟨-, continuousVK, lipschitzVK, sheetK, -⟩ :=
    extend K ψ convexK subset_rfl continuousψ liftψ goodK germK
  have betweenK : ∀ u ∈ K, u₁ u < X (ψ u) 2 ∧ X (ψ u) 2 < u₃ u := by
    intro u hu
    have center : pr (ψ u) = u := liftψ u (self_subset_thickening positiveR' K hu)
    have between := (unfoldGood _ (goodK u hu)).1
    rw [center] at between
    exact between
  have ψφ₀ : EqOn ψ φ₀ A₀ := fun u hu => (agree u (inter_subset_left hu)).trans (φ₀eq hu)
  obtain ⟨belowK, aboveK⟩ := presenceTransfer K ψ inter_subset_left ψφ₀
  have exported := sheet_pair_presence_on_extension continuousY regularY minimalY properY
    (F := F) avoid continuous₁ continuous₃ nonnegativeδ lipschitz lower upper gap room convexK
    marginK nonnegativeS₁ continuousVK lipschitzVK sheetK betweenK belowK aboveK positive₁
    margin small (by linarith) thin
  have midpointCongr : ∀ (f h : ℂ → ℝ) (x : ℂ), f x = h x →
      wallMidpoint u₁ f x = wallMidpoint u₁ h x := by
    intro f h x hfx
    unfold wallMidpoint
    rw [hfx]
  have midpointCongr' : ∀ (f h : ℂ → ℝ) (x : ℂ), f x = h x →
      wallMidpoint f u₃ x = wallMidpoint h u₃ x := by
    intro f h x hfx
    unfold wallMidpoint
    rw [hfx]
  refine ⟨φ, continuousφ, φ₀eq, ?_, ?_⟩
  · intro u hu
    obtain ⟨projection, goodU⟩ := hφ u hu
    obtain ⟨between, tiltφ, -⟩ := unfoldGood _ goodU
    rw [projection] at between
    exact ⟨projection, between.1, between.2, tiltφ⟩
  · intro x hx
    have xK : x ∈ K := hx (mem_closedBall_self positive₁.le)
    have xV : x ∈ thickening (r - 8 * r₁) K := self_subset_thickening (by linarith) K xK
    obtain ⟨-, ⟨y₁, ⟨-, low₁, high₁⟩, close₁⟩, ⟨y₃, ⟨-, low₃, high₃⟩, close₃⟩⟩ := exported x xV
    have nearPoint : ∀ (f h : ℂ → ℝ) (y : M),
        ‖coordinateToEuclidean (Y y - wallMidpoint f h x)‖ < r₁ →
        spatialGraphProjection 0 1 (Y y) ∈ K := by
      intro f h y hy
      apply hx
      rw [mem_closedBall, dist_eq_norm]
      have bound := horizontal_complex_projection_norm_le (Y y - wallMidpoint f h x)
      rw [spatialGraphProjection_sub_wallMidpoint] at bound
      linarith
    have value : X (ψ x) 2 = X (φ x) 2 := by rw [agree x xK]
    refine ⟨⟨y₁, ⟨nearPoint _ _ y₁ close₁, low₁, ?_⟩, ?_⟩, ⟨y₃, ⟨nearPoint _ _ y₃ close₃, ?_, high₃⟩, ?_⟩⟩
    · have pK := nearPoint _ _ y₁ close₁
      change Y y₁ 2 < X (φ (spatialGraphProjection 0 1 (Y y₁))) 2
      rw [← agree _ pK]
      exact high₁
    · rw [← midpointCongr (fun z => X (ψ z) 2) (fun z => X (φ z) 2) x value]
      exact close₁
    · have pK := nearPoint _ _ y₃ close₃
      change X (φ (spatialGraphProjection 0 1 (Y y₃))) 2 < Y y₃ 2
      rw [← agree _ pK]
      exact low₃
    · rw [← midpointCongr' (fun z => X (ψ z) 2) (fun z => X (φ z) 2) x value]
      exact close₃

/-- **R1′ from an initial lift over `A₀`, with presence per side and presence exported.** -/
theorem f6_sheet_stays_between_walls_from
    (flat : ∃ C ρ : ℝ,0<ρ ∧ ∀ x : EuclideanSpace ℝ (Fin 3),δ x=1 →
      ∀ w : EuclideanSpace ℝ (Fin 3),‖w‖≤ρ → 1-C*‖w‖^4≤δ (x+w))
    {γU : freeLoop U} (hγ : IsSmoothEmbeddedLoop (E := EuclideanSpace ℝ (Fin 3)) γU)
    {q : C(closedDisk,U)}
    (hq : IsMorreyDisk (canonicalPositiveDomainMetric
      (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) hδ U hU) γU q)
    {Q : ℂ → U} (hQ : SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) q Q)
    (core : ∀ z∈closedBall (0:ℂ) 1,δ (Q z)=1)
    (harmonic : ∀ z∈ball (0:ℂ) 1,HarmonicAt (fun w => (Q w : EuclideanSpace ℝ (Fin 3))) z)
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ}
    (continuousY : Continuous Y) (regularY : ∀ y, RegularImmersionChart Y (chartAt ℂ y))
    (minimalY : ∀ y, coordinateMeanCurvature (Y ∘ (chartAt ℂ y).symm) ((chartAt ℂ y) y) = 0)
    {O : Set (Fin 3 → ℝ)} (properY : ∀ K, IsCompact K → K ⊆ O → IsCompact (Y ⁻¹' K))
    (avoid : ∀ y, ∀ a ∈ ball (0 : ℂ) 1,
      surfaceCartesianEquiv (Q a : EuclideanSpace ℝ (Fin 3)) ≠ Y y)
    {Ω : Set ℂ} {u₁ u₃ : ℂ → ℝ} (continuous₁ : ContinuousOn u₁ Ω)
    (continuous₃ : ContinuousOn u₃ Ω) {δw : ℝ} (nonnegativeδ : 0 ≤ δw)
    (lipschitz : ∀ x ρ, closedBall x ρ ⊆ Ω → ∀ z ∈ closedBall x ρ,
      |u₁ z - u₁ x| ≤ δw * ‖z - x‖ ∧ |u₃ z - u₃ x| ≤ δw * ‖z - x‖)
    (lower : ∀ z ∈ Ω, ∃ a ∈ ball (0 : ℂ) 1,
      surfaceCartesianEquiv (Q a : EuclideanSpace ℝ (Fin 3)) = wallGraphPoint u₁ z)
    (upper : ∀ z ∈ Ω, ∃ a ∈ ball (0 : ℂ) 1,
      surfaceCartesianEquiv (Q a : EuclideanSpace ℝ (Fin 3)) = wallGraphPoint u₃ z)
    {w₀ : ℝ} (gap : ∀ z ∈ Ω, u₃ z - u₁ z ≤ w₀) {r₁ : ℝ}
    (room : ∀ z ∈ Ω, ∀ P, ‖coordinateToEuclidean (P - wallMidpoint u₁ u₃ z)‖ ≤ 9 * r₁ → P ∈ O)
    {K : Set ℂ} (convexK : Convex ℝ K) (boundedK : Bornology.IsBounded K)
    {R ρ κ s t ρH : ℝ} (positiveR : 0 < R) (positiveρ : 0 < ρ) (insideρ : ρ ≤ 1 / 4096)
    (nonnegativeκ : 0 ≤ κ)
    (smallS1 : 2 * (κ * (1 + 6 ^ 2) + 2 * ((2 * 6 + 1) * (2 * 6 / (1 / 4096) * ρ))) ≤ 1 / 1600)
    (marginK : thickening (R / universalStableCurvatureConstant * (ρ / 16)) K ⊆ Ω)
    (positiveS : 0 < s) (positiveT : 0 < t) (positiveH : 0 < ρH) (positive₁ : 0 < r₁)
    (fit : s + t + ρH < R / universalStableCurvatureConstant * (ρ / 16) - 8 * r₁)
    (small : δw ≤ 1 / 1600)
    (thin : w₀ + (2 * (κ * (1 + 6 ^ 2) + 2 * ((2 * 6 + 1) * (2 * 6 / (1 / 4096) * ρ))) + δw) *
      (R / universalStableCurvatureConstant * (ρ / 16)) ≤ r₁ / 100)
    (slope : w₀ / t + 2 * δw + 7 * (3072 / ρH) * t ≤ κ)
    {k₀ : ℂ} (hk₀ : k₀ ∈ K) {ρ₀ : ℝ} (nonnegativeρ₀ : 0 ≤ ρ₀) (φ₀ : ℂ → barrierRegularLocus Q)
    (continuous₀ : ContinuousOn φ₀ (K ∩ closedBall k₀ ρ₀))
    (initial : ∀ u ∈ K ∩ closedBall k₀ ρ₀,
      spatialGraphProjection 0 1 (regularLocusCartesian Q (φ₀ u)) = u ∧
      (u₁ u < regularLocusCartesian Q (φ₀ u) 2 ∧ regularLocusCartesian Q (φ₀ u) 2 < u₃ u) ∧
      ChartTilt (regularLocusCartesian Q) verticalUnit κ (φ₀ u))
    (presentBelow : ∃ y, Y y ∈ trappedRegion (K ∩ closedBall k₀ ρ₀) u₁
      (fun z => regularLocusCartesian Q (φ₀ z) 2))
    (presentAbove : ∃ y, Y y ∈ trappedRegion (K ∩ closedBall k₀ ρ₀)
      (fun z => regularLocusCartesian Q (φ₀ z) 2) u₃)
    (swept : ∀ (S : Set ℂ) (φ : ℂ → barrierRegularLocus Q), Convex ℝ S → S ⊆ K →
      K ∩ closedBall k₀ ρ₀ ⊆ S → ContinuousOn φ S → EqOn φ φ₀ (K ∩ closedBall k₀ ρ₀) →
      (∀ u ∈ S, spatialGraphProjection 0 1 (regularLocusCartesian Q (φ u)) = u ∧
        u₁ u < regularLocusCartesian Q (φ u) 2 ∧ regularLocusCartesian Q (φ u) 2 < u₃ u) →
      ∀ u ∈ S, IsCompact {x | riemannianEDistOf (barrierRegularMetric hQ) (φ u) x ≤
        ENNReal.ofReal (2 * R)}) :
    ∃ φ : ℂ → barrierRegularLocus Q, ContinuousOn φ K ∧ EqOn φ φ₀ (K ∩ closedBall k₀ ρ₀) ∧
      (∀ u ∈ K, spatialGraphProjection 0 1 (regularLocusCartesian Q (φ u)) = u ∧
        u₁ u < regularLocusCartesian Q (φ u) 2 ∧ regularLocusCartesian Q (φ u) 2 < u₃ u ∧
        ChartTilt (regularLocusCartesian Q) verticalUnit κ (φ u)) ∧
      ∀ x, closedBall x r₁ ⊆ K →
        TrappedPresence Y K u₁ (fun z => regularLocusCartesian Q (φ z) 2) x r₁ ∧
        TrappedPresence Y K (fun z => regularLocusCartesian Q (φ z) 2) u₃ x r₁ :=
  f6_sheet_stays_between_walls_from_gen hδ U hU flat hγ hq hQ core harmonic continuousY regularY
    minimalY properY avoid continuous₁ continuous₃ nonnegativeδ lipschitz lower upper gap room
    convexK boundedK positiveR positiveρ insideρ nonnegativeκ smallS1 marginK positiveS positiveT
    positiveH positive₁ fit small thin slope hk₀ nonnegativeρ₀ φ₀ continuous₀ initial presentBelow
    presentAbove (P := fun _ _ => True) trivial (fun _ _ _ => trivial)
    (fun S φ h1 h2 h3 h4 h5 h6 _ => swept S φ h1 h2 h3 h4 h5 h6)

/-- **Lipschitz-swept variant of `f6_sheet_stays_between_walls_from`**: passes the `1`-Lipschitz
height bound of `φ` on `S` (available on `A₀` via `initialLip` and on every induction step via
`lipschitzV`) into `swept` so callers can bound Euclidean variation along straight segments in `S`. -/
theorem f6_sheet_stays_between_walls_from_lip
    (flat : ∃ C ρ : ℝ,0<ρ ∧ ∀ x : EuclideanSpace ℝ (Fin 3),δ x=1 →
      ∀ w : EuclideanSpace ℝ (Fin 3),‖w‖≤ρ → 1-C*‖w‖^4≤δ (x+w))
    {γU : freeLoop U} (hγ : IsSmoothEmbeddedLoop (E := EuclideanSpace ℝ (Fin 3)) γU)
    {q : C(closedDisk,U)}
    (hq : IsMorreyDisk (canonicalPositiveDomainMetric
      (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) hδ U hU) γU q)
    {Q : ℂ → U} (hQ : SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) q Q)
    (core : ∀ z∈closedBall (0:ℂ) 1,δ (Q z)=1)
    (harmonic : ∀ z∈ball (0:ℂ) 1,HarmonicAt (fun w => (Q w : EuclideanSpace ℝ (Fin 3))) z)
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ}
    (continuousY : Continuous Y) (regularY : ∀ y, RegularImmersionChart Y (chartAt ℂ y))
    (minimalY : ∀ y, coordinateMeanCurvature (Y ∘ (chartAt ℂ y).symm) ((chartAt ℂ y) y) = 0)
    {O : Set (Fin 3 → ℝ)} (properY : ∀ K, IsCompact K → K ⊆ O → IsCompact (Y ⁻¹' K))
    (avoid : ∀ y, ∀ a ∈ ball (0 : ℂ) 1,
      surfaceCartesianEquiv (Q a : EuclideanSpace ℝ (Fin 3)) ≠ Y y)
    {Ω : Set ℂ} {u₁ u₃ : ℂ → ℝ} (continuous₁ : ContinuousOn u₁ Ω)
    (continuous₃ : ContinuousOn u₃ Ω) {δw : ℝ} (nonnegativeδ : 0 ≤ δw)
    (lipschitz : ∀ x ρ, closedBall x ρ ⊆ Ω → ∀ z ∈ closedBall x ρ,
      |u₁ z - u₁ x| ≤ δw * ‖z - x‖ ∧ |u₃ z - u₃ x| ≤ δw * ‖z - x‖)
    (lower : ∀ z ∈ Ω, ∃ a ∈ ball (0 : ℂ) 1,
      surfaceCartesianEquiv (Q a : EuclideanSpace ℝ (Fin 3)) = wallGraphPoint u₁ z)
    (upper : ∀ z ∈ Ω, ∃ a ∈ ball (0 : ℂ) 1,
      surfaceCartesianEquiv (Q a : EuclideanSpace ℝ (Fin 3)) = wallGraphPoint u₃ z)
    {w₀ : ℝ} (gap : ∀ z ∈ Ω, u₃ z - u₁ z ≤ w₀) {r₁ : ℝ}
    (room : ∀ z ∈ Ω, ∀ P, ‖coordinateToEuclidean (P - wallMidpoint u₁ u₃ z)‖ ≤ 9 * r₁ → P ∈ O)
    {K : Set ℂ} (convexK : Convex ℝ K) (boundedK : Bornology.IsBounded K)
    {R ρ κ s t ρH : ℝ} (positiveR : 0 < R) (positiveρ : 0 < ρ) (insideρ : ρ ≤ 1 / 4096)
    (nonnegativeκ : 0 ≤ κ)
    (smallS1 : 2 * (κ * (1 + 6 ^ 2) + 2 * ((2 * 6 + 1) * (2 * 6 / (1 / 4096) * ρ))) ≤ 1 / 1600)
    (marginK : thickening (R / universalStableCurvatureConstant * (ρ / 16)) K ⊆ Ω)
    (positiveS : 0 < s) (positiveT : 0 < t) (positiveH : 0 < ρH) (positive₁ : 0 < r₁)
    (fit : s + t + ρH < R / universalStableCurvatureConstant * (ρ / 16) - 8 * r₁)
    (small : δw ≤ 1 / 1600)
    (thin : w₀ + (2 * (κ * (1 + 6 ^ 2) + 2 * ((2 * 6 + 1) * (2 * 6 / (1 / 4096) * ρ))) + δw) *
      (R / universalStableCurvatureConstant * (ρ / 16)) ≤ r₁ / 100)
    (slope : w₀ / t + 2 * δw + 7 * (3072 / ρH) * t ≤ κ)
    {k₀ : ℂ} (hk₀ : k₀ ∈ K) {ρ₀ : ℝ} (nonnegativeρ₀ : 0 ≤ ρ₀) (φ₀ : ℂ → barrierRegularLocus Q)
    (continuous₀ : ContinuousOn φ₀ (K ∩ closedBall k₀ ρ₀))
    (initial : ∀ u ∈ K ∩ closedBall k₀ ρ₀,
      spatialGraphProjection 0 1 (regularLocusCartesian Q (φ₀ u)) = u ∧
      (u₁ u < regularLocusCartesian Q (φ₀ u) 2 ∧ regularLocusCartesian Q (φ₀ u) 2 < u₃ u) ∧
      ChartTilt (regularLocusCartesian Q) verticalUnit κ (φ₀ u))
    (initialLip : ∀ x ∈ K ∩ closedBall k₀ ρ₀, ∀ z ∈ K ∩ closedBall k₀ ρ₀,
      |regularLocusCartesian Q (φ₀ z) 2 - regularLocusCartesian Q (φ₀ x) 2| ≤ ‖z - x‖)
    (presentBelow : ∃ y, Y y ∈ trappedRegion (K ∩ closedBall k₀ ρ₀) u₁
      (fun z => regularLocusCartesian Q (φ₀ z) 2))
    (presentAbove : ∃ y, Y y ∈ trappedRegion (K ∩ closedBall k₀ ρ₀)
      (fun z => regularLocusCartesian Q (φ₀ z) 2) u₃)
    (swept : ∀ (S : Set ℂ) (φ : ℂ → barrierRegularLocus Q), Convex ℝ S → S ⊆ K →
      K ∩ closedBall k₀ ρ₀ ⊆ S → ContinuousOn φ S → EqOn φ φ₀ (K ∩ closedBall k₀ ρ₀) →
      (∀ u ∈ S, spatialGraphProjection 0 1 (regularLocusCartesian Q (φ u)) = u ∧
        u₁ u < regularLocusCartesian Q (φ u) 2 ∧ regularLocusCartesian Q (φ u) 2 < u₃ u) →
      (∀ x ∈ S, ∀ z ∈ S, |regularLocusCartesian Q (φ z) 2 - regularLocusCartesian Q (φ x) 2| ≤ ‖z - x‖) →
      ∀ u ∈ S, IsCompact {x | riemannianEDistOf (barrierRegularMetric hQ) (φ u) x ≤
        ENNReal.ofReal (2 * R)}) :
    ∃ φ : ℂ → barrierRegularLocus Q, ContinuousOn φ K ∧ EqOn φ φ₀ (K ∩ closedBall k₀ ρ₀) ∧
      (∀ u ∈ K, spatialGraphProjection 0 1 (regularLocusCartesian Q (φ u)) = u ∧
        u₁ u < regularLocusCartesian Q (φ u) 2 ∧ regularLocusCartesian Q (φ u) 2 < u₃ u ∧
        ChartTilt (regularLocusCartesian Q) verticalUnit κ (φ u)) ∧
      ∀ x, closedBall x r₁ ⊆ K →
        TrappedPresence Y K u₁ (fun z => regularLocusCartesian Q (φ z) 2) x r₁ ∧
        TrappedPresence Y K (fun z => regularLocusCartesian Q (φ z) 2) u₃ x r₁ :=
  f6_sheet_stays_between_walls_from_gen hδ U hU flat hγ hq hQ core harmonic continuousY regularY
    minimalY properY avoid continuous₁ continuous₃ nonnegativeδ lipschitz lower upper gap room
    convexK boundedK positiveR positiveρ insideρ nonnegativeκ smallS1 marginK positiveS positiveT
    positiveH positive₁ fit small thin slope hk₀ nonnegativeρ₀ φ₀ continuous₀ initial presentBelow
    presentAbove (P := fun S ψ => ∀ x ∈ S, ∀ z ∈ S,
      |regularLocusCartesian Q (ψ z) 2 - regularLocusCartesian Q (ψ x) 2| ≤ ‖z - x‖)
    initialLip (fun _ _ h => h) swept

/-- **R1′ for a multivalued sheet over a chain of convex pieces.** Piece `k` has its own wall
branches `u₁ k`, `u₃ k`, its own initial lift `φ₀ k` over `A₀ k = K k ∩ B̄(c k, ρ₀)` (in CM's use,
the known sheet next to the E-trap annulus) and its own presence, obtained by radial gluing as in
fix P4. No presence is handed across pieces, so the walls may switch branches between pieces.
If consecutive initial lifts agree at one point of their overlap, the continued lifts agree on
the whole overlap `K k ∩ K (k+1)` by unique continuation. -/
theorem f6_sheet_chain
    (flat : ∃ C ρ : ℝ,0<ρ ∧ ∀ x : EuclideanSpace ℝ (Fin 3),δ x=1 →
      ∀ w : EuclideanSpace ℝ (Fin 3),‖w‖≤ρ → 1-C*‖w‖^4≤δ (x+w))
    {γU : freeLoop U} (hγ : IsSmoothEmbeddedLoop (E := EuclideanSpace ℝ (Fin 3)) γU)
    {q : C(closedDisk,U)}
    (hq : IsMorreyDisk (canonicalPositiveDomainMetric
      (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) hδ U hU) γU q)
    {Q : ℂ → U} (hQ : SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) q Q)
    (core : ∀ z∈closedBall (0:ℂ) 1,δ (Q z)=1)
    (harmonic : ∀ z∈ball (0:ℂ) 1,HarmonicAt (fun w => (Q w : EuclideanSpace ℝ (Fin 3))) z)
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ}
    (continuousY : Continuous Y) (regularY : ∀ y, RegularImmersionChart Y (chartAt ℂ y))
    (minimalY : ∀ y, coordinateMeanCurvature (Y ∘ (chartAt ℂ y).symm) ((chartAt ℂ y) y) = 0)
    {O : Set (Fin 3 → ℝ)} (properY : ∀ K, IsCompact K → K ⊆ O → IsCompact (Y ⁻¹' K))
    (avoid : ∀ y, ∀ a ∈ ball (0 : ℂ) 1,
      surfaceCartesianEquiv (Q a : EuclideanSpace ℝ (Fin 3)) ≠ Y y)
    {Ω : ℕ → Set ℂ} {u₁ u₃ : ℕ → ℂ → ℝ} (continuous₁ : ∀ k, ContinuousOn (u₁ k) (Ω k))
    (continuous₃ : ∀ k, ContinuousOn (u₃ k) (Ω k)) {δw : ℝ} (nonnegativeδ : 0 ≤ δw)
    (lipschitz : ∀ k x ρ, closedBall x ρ ⊆ Ω k → ∀ z ∈ closedBall x ρ,
      |u₁ k z - u₁ k x| ≤ δw * ‖z - x‖ ∧ |u₃ k z - u₃ k x| ≤ δw * ‖z - x‖)
    (lower : ∀ k, ∀ z ∈ Ω k, ∃ a ∈ ball (0 : ℂ) 1,
      surfaceCartesianEquiv (Q a : EuclideanSpace ℝ (Fin 3)) = wallGraphPoint (u₁ k) z)
    (upper : ∀ k, ∀ z ∈ Ω k, ∃ a ∈ ball (0 : ℂ) 1,
      surfaceCartesianEquiv (Q a : EuclideanSpace ℝ (Fin 3)) = wallGraphPoint (u₃ k) z)
    {w₀ : ℝ} (gap : ∀ k, ∀ z ∈ Ω k, u₃ k z - u₁ k z ≤ w₀) {r₁ : ℝ}
    (room : ∀ k, ∀ z ∈ Ω k, ∀ P,
      ‖coordinateToEuclidean (P - wallMidpoint (u₁ k) (u₃ k) z)‖ ≤ 9 * r₁ → P ∈ O)
    {K : ℕ → Set ℂ} (convexK : ∀ k, Convex ℝ (K k))
    (boundedK : ∀ k, Bornology.IsBounded (K k))
    {R ρ κ s t ρH : ℝ} (positiveR : 0 < R) (positiveρ : 0 < ρ) (insideρ : ρ ≤ 1 / 4096)
    (nonnegativeκ : 0 ≤ κ)
    (smallS1 : 2 * (κ * (1 + 6 ^ 2) + 2 * ((2 * 6 + 1) * (2 * 6 / (1 / 4096) * ρ))) ≤ 1 / 1600)
    (marginK : ∀ k, thickening (R / universalStableCurvatureConstant * (ρ / 16)) (K k) ⊆ Ω k)
    (positiveS : 0 < s) (positiveT : 0 < t) (positiveH : 0 < ρH) (positive₁ : 0 < r₁)
    (fit : s + t + ρH < R / universalStableCurvatureConstant * (ρ / 16) - 8 * r₁)
    (small : δw ≤ 1 / 1600)
    (thin : w₀ + (2 * (κ * (1 + 6 ^ 2) + 2 * ((2 * 6 + 1) * (2 * 6 / (1 / 4096) * ρ))) + δw) *
      (R / universalStableCurvatureConstant * (ρ / 16)) ≤ r₁ / 100)
    (slope : w₀ / t + 2 * δw + 7 * (3072 / ρH) * t ≤ κ)
    {c : ℕ → ℂ} (hc : ∀ k, c k ∈ K k) {ρ₀ : ℝ} (nonnegativeρ₀ : 0 ≤ ρ₀)
    (φ₀ : ℕ → ℂ → barrierRegularLocus Q)
    (continuous₀ : ∀ k, ContinuousOn (φ₀ k) (K k ∩ closedBall (c k) ρ₀))
    (initial : ∀ k, ∀ u ∈ K k ∩ closedBall (c k) ρ₀,
      spatialGraphProjection 0 1 (regularLocusCartesian Q (φ₀ k u)) = u ∧
      (u₁ k u < regularLocusCartesian Q (φ₀ k u) 2 ∧ regularLocusCartesian Q (φ₀ k u) 2 < u₃ k u) ∧
      ChartTilt (regularLocusCartesian Q) verticalUnit κ (φ₀ k u))
    (presentBelow : ∀ k, ∃ y, Y y ∈ trappedRegion (K k ∩ closedBall (c k) ρ₀) (u₁ k)
      (fun z => regularLocusCartesian Q (φ₀ k z) 2))
    (presentAbove : ∀ k, ∃ y, Y y ∈ trappedRegion (K k ∩ closedBall (c k) ρ₀)
      (fun z => regularLocusCartesian Q (φ₀ k z) 2) (u₃ k))
    (swept : ∀ k, ∀ (S : Set ℂ) (φ : ℂ → barrierRegularLocus Q), Convex ℝ S → S ⊆ K k →
      K k ∩ closedBall (c k) ρ₀ ⊆ S → ContinuousOn φ S →
      EqOn φ (φ₀ k) (K k ∩ closedBall (c k) ρ₀) →
      (∀ u ∈ S, spatialGraphProjection 0 1 (regularLocusCartesian Q (φ u)) = u ∧
        u₁ k u < regularLocusCartesian Q (φ u) 2 ∧ regularLocusCartesian Q (φ u) 2 < u₃ k u) →
      ∀ u ∈ S, IsCompact {x | riemannianEDistOf (barrierRegularMetric hQ) (φ u) x ≤
        ENNReal.ofReal (2 * R)})
    (overlap : ∀ k, ∃ p ∈ (K k ∩ closedBall (c k) ρ₀) ∩ (K (k + 1) ∩ closedBall (c (k + 1)) ρ₀),
      φ₀ k p = φ₀ (k + 1) p) :
    ∃ Φ : ℕ → ℂ → barrierRegularLocus Q, ∀ k,
      ContinuousOn (Φ k) (K k) ∧ EqOn (Φ k) (φ₀ k) (K k ∩ closedBall (c k) ρ₀) ∧
      (∀ u ∈ K k, spatialGraphProjection 0 1 (regularLocusCartesian Q (Φ k u)) = u ∧
        u₁ k u < regularLocusCartesian Q (Φ k u) 2 ∧ regularLocusCartesian Q (Φ k u) 2 < u₃ k u ∧
        ChartTilt (regularLocusCartesian Q) verticalUnit κ (Φ k u)) ∧
      (∀ x, closedBall x r₁ ⊆ K k →
        TrappedPresence Y (K k) (u₁ k) (fun z => regularLocusCartesian Q (Φ k z) 2) x r₁ ∧
        TrappedPresence Y (K k) (fun z => regularLocusCartesian Q (Φ k z) 2) (u₃ k) x r₁) ∧
      EqOn (Φ k) (Φ (k + 1)) (K k ∩ K (k + 1)) := by
  have each : ∀ k, ∃ φ : ℂ → barrierRegularLocus Q, ContinuousOn φ (K k) ∧
      EqOn φ (φ₀ k) (K k ∩ closedBall (c k) ρ₀) ∧
      (∀ u ∈ K k, spatialGraphProjection 0 1 (regularLocusCartesian Q (φ u)) = u ∧
        u₁ k u < regularLocusCartesian Q (φ u) 2 ∧ regularLocusCartesian Q (φ u) 2 < u₃ k u ∧
        ChartTilt (regularLocusCartesian Q) verticalUnit κ (φ u)) ∧
      (∀ x, closedBall x r₁ ⊆ K k →
        TrappedPresence Y (K k) (u₁ k) (fun z => regularLocusCartesian Q (φ z) 2) x r₁ ∧
        TrappedPresence Y (K k) (fun z => regularLocusCartesian Q (φ z) 2) (u₃ k) x r₁) :=
    fun k => f6_sheet_stays_between_walls_from hδ U hU flat hγ hq hQ core harmonic continuousY
      regularY minimalY properY avoid (continuous₁ k) (continuous₃ k) nonnegativeδ (lipschitz k)
      (lower k) (upper k) (gap k) (room k) (convexK k) (boundedK k) positiveR positiveρ insideρ
      nonnegativeκ smallS1 (marginK k) positiveS positiveT positiveH positive₁ fit small thin slope
      (hc k) nonnegativeρ₀ (φ₀ k) (continuous₀ k) (initial k) (presentBelow k) (presentAbove k)
      (swept k)
  choose Φ hΦ using each
  obtain ⟨_, _, regX, _, _, _⟩ :=
    canonical_domain_regular_stable_immersion hδ U hU flat hq hQ core harmonic
      (barrierRegularLocus Q) (barrierRegularLocus_inside Q) (barrierRegularLocus_regular Q)
  have regularX : ∀ x : barrierRegularLocus Q,
      RegularImmersionChart (regularLocusCartesian Q) (chartAt ℂ x) := regX
  have κlt : κ < 1 := by nlinarith
  refine ⟨Φ, fun k => ⟨(hΦ k).1, (hΦ k).2.1, (hΦ k).2.2.1, (hΦ k).2.2.2, ?_⟩⟩
  obtain ⟨p, ⟨hp₁, hp₂⟩, agreeP⟩ := overlap k
  have atP : Φ k p = Φ (k + 1) p :=
    ((hΦ k).2.1 hp₁).trans (agreeP.trans ((hΦ (k + 1)).2.1 hp₂).symm)
  exact @lift_eqOn_of_isPreconnected (barrierRegularLocus Q) ℂ _ _ _
    (fun y => spatialGraphProjection 0 1 (regularLocusCartesian Q y)) (K k ∩ K (k + 1))
    ((convexK k).inter (convexK (k + 1))).isPreconnected (Φ k) (Φ (k + 1))
    ((hΦ k).1.mono inter_subset_left) ((hΦ (k + 1)).1.mono inter_subset_right)
    (fun u hu => ((hΦ k).2.2.1 u hu.1).1.trans ((hΦ (k + 1)).2.2.1 u hu.2).1.symm)
    (fun u hu => horizontal_locally_injective_of_chart_tilt regularX κlt
      ((hΦ k).2.2.1 u hu.1).2.2.2) p ⟨hp₁.1, hp₂.1⟩ atP

end Domain

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.trapped_pair_on_extension
#print axioms TwoAxisHelicoid.sheet_pair_presence_on_extension
#print axioms TwoAxisHelicoid.convex_exhaustion_lift_from
#print axioms TwoAxisHelicoid.regular_extension_facts
#print axioms TwoAxisHelicoid.f6_sheet_stays_between_walls_from
#print axioms TwoAxisHelicoid.f6_sheet_stays_between_walls_from_lip
#print axioms TwoAxisHelicoid.f6_sheet_chain
