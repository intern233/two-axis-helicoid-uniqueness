import TwoAxisHelicoid.TubeTrappedThinness
import TwoAxisHelicoid.CatenoidSublevelInnerReach

/-!
# The catenoid step and the pinch lemma for a trapped surface

`trapped_catenoid_step` is Colding–Minicozzi I, Corollary A.9, localized to a
surface trapped between two walls: a point of the trapped part within `2r` of the
midpoint over `x` yields one within `r`. Only the part of the surface over the
disk of radius `8r` is used; there the walls make it thin
(`trapped_region_local_thin`), the relevant catenoid sublevel component stays
inside the trapped part (the trap hypothesis), and its closure is compact.

`trapped_pinch_free` (R1a, audit study §4.11(D)): where the walls touch, the
trapped surface cannot come within `2ρ` of the touching point. Iterating the step
at the scales `ρ / 2 ^ k` would produce a limit point on the walls, which the trap
hypothesis excludes.

Reuses `minimal_catenoid_sublevel_patch_reaches_inner` (CatenoidSublevelInnerReach),
`thin_slab_catenoid_sublevel_spatial_bound`, `catenoidLeafScale_le_physical_norm`,
and the trapped-region lemmas of TubeTrappedThinness.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Filter Topology Metric
open scoped Topology

/-- **Localized catenoid step** (CM I, Corollary A.9, for a trapped surface). -/
theorem trapped_catenoid_step {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (continuousY : Continuous Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {U : Set ℂ} (openU : IsOpen U) {u₁ u₃ : ℂ → ℝ}
    (continuous₁ : ContinuousOn u₁ U) (continuous₃ : ContinuousOn u₃ U)
    (trap : closure (Y ⁻¹' trappedRegion U u₁ u₃) ∩ Y ⁻¹' (spatialGraphProjection 0 1 ⁻¹' U) ⊆
      Y ⁻¹' trappedRegion U u₁ u₃)
    {x : ℂ} {r : ℝ} (positive : 0 < r) (margin : closedBall x (8 * r) ⊆ U)
    (deviation : ∀ z ∈ closedBall x (8 * r), |u₁ z - u₁ x| ≤ r / 200 ∧ |u₃ z - u₃ x| ≤ r / 200)
    (gap : |u₃ x - u₁ x| ≤ r / 100)
    (proper : IsCompact (Y ⁻¹' {P | ‖coordinateToEuclidean (P - wallMidpoint u₁ u₃ x)‖ ≤ 8 * r}))
    {q₀ : M} (inside : Y q₀ ∈ trappedRegion U u₁ u₃)
    (start : ‖coordinateToEuclidean (Y q₀ - wallMidpoint u₁ u₃ x)‖ < 2 * r) :
    ∃ q, Y q ∈ trappedRegion U u₁ u₃ ∧
      ‖coordinateToEuclidean (Y q - wallMidpoint u₁ u₃ x)‖ < r := by
  let _ : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace ℂ M
  let c := wallMidpoint u₁ u₃ x
  let T := trappedRegion U u₁ u₃
  let f : M → ℝ := fun q => truncatedCatenoidLevel r (Y q - c)
  let Z : Set M := Y ⁻¹' T ∩ {q | ‖spatialGraphProjection 0 1 (Y q) - x‖ < 8 * r}
  let A : Set M := Z ∩ f ⁻¹' Iio (2 * r)
  let S : Set M := connectedComponentIn A q₀
  have double : r < 2 * r := by linarith
  have distance : Continuous fun q => ‖coordinateToEuclidean (Y q - c)‖ :=
    (coordinateToEuclidean.continuous.comp (continuousY.sub continuous_const)).norm
  have horizontal : ∀ q, ‖spatialGraphProjection 0 1 (Y q) - x‖ ≤
      ‖coordinateToEuclidean (Y q - c)‖ := by
    intro q
    rw [← spatialGraphProjection_sub_wallMidpoint u₁ u₃ x (Y q)]
    exact catenoidSpatialRadius_le_physical_norm (Y q - c)
  have openZ : IsOpen Z :=
    ((trappedRegion_isOpen openU continuous₁ continuous₃).preimage continuousY).inter
      (isOpen_lt (((spatialGraphProjection 0 1).continuous.comp continuousY).sub
        continuous_const).norm continuous_const)
  have thinZ : ∀ q ∈ Z, |(Y q - c) 2| ≤ r / 100 := fun q hq =>
    trapped_region_local_thin deviation gap hq.1 (le_of_lt hq.2)
  have continuousZ : ∀ q ∈ Z, ContinuousAt f q := fun q hq =>
    truncated_level_continuousAt_of_thin continuousY.continuousAt positive (thinZ q hq)
  have openA : IsOpen A :=
    ContinuousOn.isOpen_inter_preimage (fun q hq => (continuousZ q hq).continuousWithinAt)
      openZ isOpen_Iio
  have levelA : ∀ q ∈ A, f q < 2 * r := fun q hq => hq.2
  have startA : q₀ ∈ A := by
    refine ⟨⟨inside, lt_of_le_of_lt (horizontal q₀) (by linarith)⟩, ?_⟩
    show max r (catenoidLeafScale (Y q₀ - c)) < 2 * r
    exact max_lt double (lt_of_le_of_lt (catenoidLeafScale_le_physical_norm _) start)
  have subsetA : S ⊆ A := connectedComponentIn_subset A q₀
  have openS : IsOpen S := openA.connectedComponentIn
  have spatialA : ∀ q ∈ A, ‖coordinateToEuclidean (Y q - c)‖ < 8 * r := by
    intro q hq
    have level : catenoidLeafScale (Y q - c) ≤ 2 * r :=
      le_trans (le_max_right r _) (le_of_lt (levelA q hq))
    have bound := thin_slab_catenoid_sublevel_spatial_bound positive double (thinZ q hq.1) level
    linarith
  have closureBall : closure S ⊆ {q | ‖coordinateToEuclidean (Y q - c)‖ ≤ 8 * r} :=
    closure_minimal (fun q hq => le_of_lt (spatialA q (subsetA hq)))
      (isClosed_le distance continuous_const)
  have closureThin : ∀ q ∈ closure S, |(Y q - c) 2| ≤ r / 100 := by
    have closed : IsClosed {q : M | |(Y q - c) 2| ≤ r / 100} :=
      isClosed_le ((continuous_apply 2).comp (continuousY.sub continuous_const)).abs
        continuous_const
    exact fun q hq => closure_minimal (fun q' hq' => thinZ q' (subsetA hq').1) closed hq
  have closureZ : ∀ q ∈ closure S, q ∈ Z ∧ f q ≤ 2 * r := by
    intro q hq
    have nearBall : ‖spatialGraphProjection 0 1 (Y q) - x‖ ≤ 8 * r :=
      le_trans (horizontal q) (closureBall hq)
    have inU : spatialGraphProjection 0 1 (Y q) ∈ U :=
      margin (by rw [mem_closedBall, dist_eq_norm]; exact nearBall)
    have inT : Y q ∈ T :=
      trap ⟨closure_mono (fun q' hq' => (subsetA hq').1.1) hq, inU⟩
    have continuousQ : ContinuousAt f q :=
      truncated_level_continuousAt_of_thin continuousY.continuousAt positive (closureThin q hq)
    have bounded : f q ≤ 2 * r := by
      by_contra above
      push Not at above
      have eventually : ∀ᶠ q' in 𝓝 q, 2 * r < f q' :=
        continuousAt_const.eventually_lt continuousQ above
      obtain ⟨q', higher, member⟩ := mem_closure_iff_nhds.mp hq _ eventually
      exact lt_asymm (levelA q' (subsetA member)) higher
    have level : catenoidLeafScale (Y q - c) ≤ 2 * r := le_trans (le_max_right r _) bounded
    have spatial :=
      thin_slab_catenoid_sublevel_spatial_bound positive double (closureThin q hq) level
    exact ⟨⟨inT, lt_of_le_of_lt (horizontal q) (by linarith)⟩, bounded⟩
  have edge : ∀ q ∈ frontier S, catenoidLeafScale (Y q - c) = 2 * r := by
    intro q hq
    have closureQ : q ∈ closure S := frontier_subset_closure hq
    obtain ⟨inZ, bounded⟩ := closureZ q closureQ
    have outside : q ∉ S := fun member => hq.2 (openS.interior_eq.symm ▸ member)
    have value : f q = 2 * r := by
      apply le_antisymm bounded
      by_contra below
      push Not at below
      have memberA : q ∈ A := ⟨inZ, below⟩
      have memberW : q ∈ connectedComponentIn A q := mem_connectedComponentIn memberA
      obtain ⟨w, inW, inS⟩ :=
        mem_closure_iff.mp closureQ _ openA.connectedComponentIn memberW
      have same : S = connectedComponentIn A q :=
        (connectedComponentIn_eq inS).trans (connectedComponentIn_eq inW).symm
      exact outside (same ▸ memberW)
    change max r (catenoidLeafScale (Y q - c)) = 2 * r at value
    by_cases greater : r ≤ catenoidLeafScale (Y q - c)
    · simpa only [max_eq_right greater] using value
    · rw [max_eq_left (le_of_not_ge greater)] at value
      exact absurd value (ne_of_lt double)
  have compactClosure : IsCompact (closure S) :=
    proper.of_isClosed_subset isClosed_closure closureBall
  have sublevel : ∀ q ∈ S, catenoidLeafScale (Y q - c) < 2 * r := fun q hq =>
    lt_of_le_of_lt (le_max_right r _) (levelA q (subsetA hq))
  obtain ⟨q, memberS, close⟩ := minimal_catenoid_sublevel_patch_reaches_inner (S := S) (c := c)
    (B := 2 * r) continuousY regular minimal ⟨q₀, mem_connectedComponentIn startA⟩
    compactClosure positive closureThin sublevel edge
  exact ⟨q, (subsetA memberS).1.1, close⟩

/-- **Pinch lemma** (R1a). Where two walls touch, a surface trapped between them,
which never touches them, stays at distance at least `2ρ` from the touching point. -/
theorem trapped_pinch_free {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (continuousY : Continuous Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {U : Set ℂ} (openU : IsOpen U) {u₁ u₃ : ℂ → ℝ}
    (continuous₁ : ContinuousOn u₁ U) (continuous₃ : ContinuousOn u₃ U)
    (trap : closure (Y ⁻¹' trappedRegion U u₁ u₃) ∩ Y ⁻¹' (spatialGraphProjection 0 1 ⁻¹' U) ⊆
      Y ⁻¹' trappedRegion U u₁ u₃)
    {δ : ℝ} (small : δ ≤ 1 / 1600) {y : ℂ} {ρ : ℝ} (positive : 0 < ρ)
    (margin : closedBall y (8 * ρ) ⊆ U)
    (lipschitz : ∀ z ∈ closedBall y (8 * ρ),
      |u₁ z - u₁ y| ≤ δ * ‖z - y‖ ∧ |u₃ z - u₃ y| ≤ δ * ‖z - y‖)
    (touch : u₁ y = u₃ y)
    (proper : IsCompact (Y ⁻¹' {P | ‖coordinateToEuclidean (P - wallMidpoint u₁ u₃ y)‖ ≤ 8 * ρ})) :
    ¬ ∃ q, Y q ∈ trappedRegion U u₁ u₃ ∧
      ‖coordinateToEuclidean (Y q - wallMidpoint u₁ u₃ y)‖ < 2 * ρ := by
  rintro ⟨q₀, inside₀, close₀⟩
  let c := wallMidpoint u₁ u₃ y
  let T := trappedRegion U u₁ u₃
  have distance : Continuous fun q => ‖coordinateToEuclidean (Y q - c)‖ :=
    (coordinateToEuclidean.continuous.comp (continuousY.sub continuous_const)).norm
  have scale : ∀ k : ℕ, 0 < ρ / 2 ^ k := fun k => by positivity
  have halve : ∀ k : ℕ, ρ / 2 ^ (k + 1) = ρ / 2 ^ k / 2 := fun k => by
    rw [pow_succ, div_div]
  have scale_le : ∀ k : ℕ, ρ / 2 ^ k ≤ ρ := fun k =>
    div_le_self (le_of_lt positive) (one_le_pow₀ (by norm_num))
  have iterate : ∀ k : ℕ, ∃ q, Y q ∈ T ∧ ‖coordinateToEuclidean (Y q - c)‖ < 2 * (ρ / 2 ^ k) := by
    intro k
    induction k with
    | zero => exact ⟨q₀, inside₀, by simpa using close₀⟩
    | succ k previous =>
      obtain ⟨q, inside, close⟩ := previous
      have smaller : closedBall y (8 * (ρ / 2 ^ k)) ⊆ closedBall y (8 * ρ) :=
        closedBall_subset_closedBall (by linarith [scale_le k])
      have deviation : ∀ z ∈ closedBall y (8 * (ρ / 2 ^ k)),
          |u₁ z - u₁ y| ≤ ρ / 2 ^ k / 200 ∧ |u₃ z - u₃ y| ≤ ρ / 2 ^ k / 200 := by
        intro z hz
        have near : ‖z - y‖ ≤ 8 * (ρ / 2 ^ k) := by
          rw [← dist_eq_norm]
          exact hz
        have scaled : δ * ‖z - y‖ ≤ 1 / 1600 * ‖z - y‖ :=
          mul_le_mul_of_nonneg_right small (norm_nonneg _)
        obtain ⟨l₁, l₃⟩ := lipschitz z (smaller hz)
        constructor <;> linarith
      have gap : |u₃ y - u₁ y| ≤ ρ / 2 ^ k / 100 := by
        rw [touch, sub_self, abs_zero]
        exact le_of_lt (div_pos (scale k) (by norm_num))
      have properK : IsCompact (Y ⁻¹' {P | ‖coordinateToEuclidean (P - c)‖ ≤ 8 * (ρ / 2 ^ k)}) := by
        refine proper.of_isClosed_subset (isClosed_le distance continuous_const) ?_
        intro q hq
        have bound : ‖coordinateToEuclidean (Y q - c)‖ ≤ 8 * (ρ / 2 ^ k) := hq
        show ‖coordinateToEuclidean (Y q - c)‖ ≤ 8 * ρ
        linarith [scale_le k]
      obtain ⟨q', inside', close'⟩ := trapped_catenoid_step continuousY regular minimal openU
        continuous₁ continuous₃ trap (scale k) (smaller.trans margin) deviation gap properK
        inside (by linarith)
      refine ⟨q', inside', ?_⟩
      rw [halve k]
      linarith
  let t : ℕ → Set M := fun k =>
    {q | ‖coordinateToEuclidean (Y q - c)‖ ≤ 2 * (ρ / 2 ^ k)} ∩ closure (Y ⁻¹' T)
  have nested : ∀ k, t (k + 1) ⊆ t k := by
    intro k q hq
    have bound : ‖coordinateToEuclidean (Y q - c)‖ ≤ 2 * (ρ / 2 ^ (k + 1)) := hq.1
    rw [halve k] at bound
    have smaller : ‖coordinateToEuclidean (Y q - c)‖ ≤ 2 * (ρ / 2 ^ k) := by
      linarith [scale k]
    exact ⟨smaller, hq.2⟩
  have nonempty : ∀ k, (t k).Nonempty := by
    intro k
    obtain ⟨q, inside, close⟩ := iterate k
    exact ⟨q, le_of_lt close, subset_closure inside⟩
  have closed : ∀ k, IsClosed (t k) := fun k =>
    (isClosed_le distance continuous_const).inter isClosed_closure
  have compact₀ : IsCompact (t 0) := by
    refine proper.of_isClosed_subset (closed 0) ?_
    intro q hq
    have bound : ‖coordinateToEuclidean (Y q - c)‖ ≤ 2 * (ρ / 2 ^ 0) := hq.1
    rw [pow_zero, div_one] at bound
    show ‖coordinateToEuclidean (Y q - c)‖ ≤ 8 * ρ
    linarith
  obtain ⟨q, member⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t
    nested nonempty compact₀ closed
  rw [mem_iInter] at member
  have limit : Tendsto (fun k : ℕ => 2 * (ρ / 2 ^ k)) atTop (𝓝 0) := by
    have quotient : Tendsto (fun k : ℕ => ρ / 2 ^ k) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
    simpa using quotient.const_mul 2
  have zero : ‖coordinateToEuclidean (Y q - c)‖ ≤ 0 :=
    ge_of_tendsto' limit (fun k => (member k).1)
  have horizontalZero : spatialGraphProjection 0 1 (Y q) = y := by
    have bound := le_trans (catenoidSpatialRadius_le_physical_norm (Y q - c)) zero
    have vanish : spatialGraphProjection 0 1 (Y q - c) = 0 := norm_le_zero_iff.mp bound
    rw [spatialGraphProjection_sub_wallMidpoint] at vanish
    exact sub_eq_zero.mp vanish
  have heightZero : Y q 2 = (u₁ y + u₃ y) / 2 := by
    have bound := le_trans (abs_height_le_physical_norm (Y q - c)) zero
    have vanish : (Y q - c) 2 = 0 := abs_nonpos_iff.mp bound
    have middle : c 2 = (u₁ y + u₃ y) / 2 := wallMidpoint_height u₁ u₃ y
    rw [Pi.sub_apply, middle] at vanish
    exact sub_eq_zero.mp vanish
  have inU : spatialGraphProjection 0 1 (Y q) ∈ U := by
    rw [horizontalZero]
    exact margin (mem_closedBall_self (by linarith))
  obtain ⟨-, lower, -⟩ := trap ⟨(member 0).2, inU⟩
  rw [horizontalZero, heightZero, touch] at lower
  linarith

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.trapped_catenoid_step
#print axioms TwoAxisHelicoid.trapped_pinch_free
