import TwoAxisHelicoid.OtherHalfPlanarLoop

/-!
# Minimal Ball Chains, 4-Region Cyclic Ball Chains, and General-Position Vertices

Builds the planar topology backbone for Theorem 1.4 (`cm3-case-i-and-ii13b.md` §1.4 step 3)
completely rigorously in `ℂ`:

* `otherHalf_minimal_ball_chain`: in any open set `O ⊆ ℂ`, two points in the same connected
  component of `O` are joined by a minimal finite chain of admissible open balls `B_0, …, B_n ⊆ O`
  with non-adjacent balls pairwise disjoint (`i + 2 ≤ j → Disjoint B_i B_j`).
* `OtherHalfCyclicBallChain` & `otherHalf_four_region_cyclic_ball_chain`: given four open sets
  `W₁, U_in, W₂, U_out ⊆ ℂ` with `Disjoint (closure W₁) (closure W₂)` and
  `Disjoint (closure U_in) (closure U_out)`, produces a cyclic ball chain `C_0, …, C_{k-1}`
  (`k ≥ 8`) whose non-adjacent balls (modulo `k`) are pairwise disjoint and whose four contiguous
  blocks lie in `W₁`, `U_in`, `W₂`, `U_out` respectively.
* `otherHalf_cyclic_ball_chain_vertices`: selects vertices `v_i ∈ C_i ∩ C_{i+1}` in general
  position (`otherHalfCross (v a) (v b) (v c) ≠ 0` for all distinct `a, b, c : Fin k`), using
  `otherHalf_exists_avoid_lines` (`OtherHalfPlanarLoop`).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Function Topology Metric
open scoped Topology

/-! ### 1. Minimal admissible ball chains in open sets of `ℂ` -/

/-- A finite chain of `n + 1` admissible open balls from `a` to `b`. -/
def OtherHalfBallChainSpec (P : ℂ → ℝ → Prop) (a b : ℂ) (n : ℕ)
    (c : Fin (n + 1) → ℂ) (r : Fin (n + 1) → ℝ) : Prop :=
  (∀ i, 0 < r i ∧ P (c i) (r i)) ∧
  a ∈ ball (c 0) (r 0) ∧
  b ∈ ball (c (Fin.last n)) (r (Fin.last n)) ∧
  ∀ i : Fin n, (ball (c i.castSucc) (r i.castSucc) ∩ ball (c i.succ) (r i.succ)).Nonempty

/-- Minimal-length admissible ball chain between two points in the same connected component of an
open set `O ⊆ ℂ`: non-adjacent balls (`i + 2 ≤ j`) are automatically pairwise disjoint! -/
theorem otherHalf_minimal_ball_chain {O : Set ℂ} {P : ℂ → ℝ → Prop}
    (hP_ex : ∀ z ∈ O, ∃ r > 0, P z r)
    (hP_sub : ∀ z r, P z r → ball z r ⊆ O)
    {a b : ℂ} (ha : a ∈ O) (hb : b ∈ connectedComponentIn O a) :
    ∃ (n : ℕ) (c : Fin (n + 1) → ℂ) (r : Fin (n + 1) → ℝ),
      OtherHalfBallChainSpec P a b n c r ∧
      ∀ i j : Fin (n + 1), i.1 + 2 ≤ j.1 → Disjoint (ball (c i) (r i)) (ball (c j) (r j)) := by
  classical
  let Reach : Set ℂ := {x ∈ O | ∃ n c r, OtherHalfBallChainSpec P a x n c r}
  have ha_reach : a ∈ Reach := by
    obtain ⟨r₀, hr₀, hPr₀⟩ := hP_ex a ha
    refine ⟨ha, 0, fun _ => a, fun _ => r₀,
      ⟨fun _ => ⟨hr₀, hPr₀⟩, mem_ball_self hr₀, mem_ball_self hr₀, fun i => Fin.elim0 i⟩⟩
  have hReach_open : IsOpen Reach := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨_, n, c, r, hP, ha0, hxn, hadj⟩
    refine Filter.mem_of_superset (isOpen_ball.mem_nhds hxn) fun y hy => ?_
    exact ⟨hP_sub (c (Fin.last n)) (r (Fin.last n)) (hP (Fin.last n)).2 hy, n, c, r, hP, ha0, hy, hadj⟩
  have hCompl_open : IsOpen (O \ Reach) := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨hxO, hxnot⟩
    obtain ⟨rx, hrx, hPrx⟩ := hP_ex x hxO
    refine Filter.mem_of_superset (isOpen_ball.mem_nhds (mem_ball_self hrx)) fun y hy => ?_
    refine ⟨hP_sub x rx hPrx hy, fun ⟨_, n, c, r, hP, ha0, hyn, hadj⟩ => hxnot ⟨hxO, ?_⟩⟩
    let c' : Fin (n + 2) → ℂ := Fin.snoc c x
    let r' : Fin (n + 2) → ℝ := Fin.snoc r rx
    refine ⟨n + 1, c', r', ?_, ?_, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [c', r', Fin.snoc_last]; exact ⟨hrx, hPrx⟩
      · simp only [c', r', Fin.snoc_castSucc]; exact hP j
    · have h0 : (0 : Fin (n + 2)) = Fin.castSucc 0 := rfl
      rw [h0]; simp only [c', r', Fin.snoc_castSucc]; exact ha0
    · simp only [c', r', Fin.snoc_last]; exact mem_ball_self hrx
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · refine ⟨y, ?_, ?_⟩
        · have hl1 : (Fin.last n).castSucc = Fin.castSucc (Fin.last n) := rfl
          have hl2 : (Fin.last n).castSucc.castSucc = (Fin.last n).castSucc.castSucc := rfl
          change y ∈ ball (c' (Fin.castSucc (Fin.last n))) (r' (Fin.castSucc (Fin.last n)))
          simp only [c', r', Fin.snoc_castSucc]; exact hyn
        · change y ∈ ball (c' (Fin.last (n + 1))) (r' (Fin.last (n + 1)))
          simp only [c', r', Fin.snoc_last]; exact hy
      · have h2 : j.castSucc.succ = (j.succ : Fin (n + 1)).castSucc := rfl
        simp only [c', r', h2, Fin.snoc_castSucc]
        exact hadj j
  have hConn_sub : connectedComponentIn O a ⊆ Reach :=
    isPreconnected_connectedComponentIn.subset_left_of_subset_union hReach_open hCompl_open
      (Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1)
      (fun x hx => by
        by_cases h : x ∈ Reach
        · exact Or.inl h
        · exact Or.inr ⟨connectedComponentIn_subset O a hx, h⟩)
      ⟨a, mem_connectedComponentIn ha, ha_reach⟩
  have hex : ∃ n : ℕ, ∃ c r, OtherHalfBallChainSpec P a b n c r := (hConn_sub hb).2
  let n : ℕ := Nat.find hex
  obtain ⟨c, r, hspec⟩ := Nat.find_spec hex
  refine ⟨n, c, r, hspec, fun i j hij => ?_⟩
  rw [Set.disjoint_left]
  intro w hwi hwj
  let d : ℕ := j.1 - i.1 - 1
  have hd_pos : 0 < d := by omega
  let m : ℕ := n - d
  have hm_lt : m < n := by omega
  let idx : Fin (m + 1) → Fin (n + 1) := fun k =>
    if h : k.1 ≤ i.1 then ⟨k.1, by omega⟩ else ⟨k.1 + d, by omega⟩
  have hshort : OtherHalfBallChainSpec P a b m (c ∘ idx) (r ∘ idx) := by
    refine ⟨fun k => hspec.1 (idx k), ?_, ?_, fun k => ?_⟩
    · have h0 : idx 0 = 0 := Fin.ext (by simp [idx])
      simp only [Function.comp_apply, h0]; exact hspec.2.1
    · have hlast : idx (Fin.last m) = Fin.last n := Fin.ext (by
        dsimp [idx, Fin.last]; split_ifs <;> dsimp <;> omega)
      simp only [Function.comp_apply, hlast]; exact hspec.2.2.1
    · by_cases hk : k.1 < i.1
      · have h1 : idx k.castSucc = (⟨k.1, by omega⟩ : Fin n).castSucc :=
          Fin.ext (by dsimp [idx]; split_ifs; dsimp; omega)
        have h2 : idx k.succ = (⟨k.1, by omega⟩ : Fin n).succ :=
          Fin.ext (by dsimp [idx]; split_ifs; dsimp; omega)
        simp only [Function.comp_apply, h1, h2]
        exact hspec.2.2.2 ⟨k.1, by omega⟩
      · by_cases hkeq : k.1 = i.1
        · have h1 : idx k.castSucc = i := Fin.ext (by dsimp [idx]; split_ifs <;> dsimp <;> omega)
          have h2 : idx k.succ = j := Fin.ext (by dsimp [idx]; split_ifs <;> dsimp <;> omega)
          simp only [Function.comp_apply, h1, h2]
          exact ⟨w, hwi, hwj⟩
        · have h1 : idx k.castSucc = (⟨k.1 + d, by omega⟩ : Fin n).castSucc :=
            Fin.ext (by
              have hnot : ¬ (k.castSucc : Fin (m + 1)).1 ≤ i.1 := by dsimp; omega
              simp only [idx, hnot, ↓reduceDIte]; rfl)
          have h2 : idx k.succ = (⟨k.1 + d, by omega⟩ : Fin n).succ :=
            Fin.ext (by dsimp [idx]; split_ifs <;> dsimp <;> omega)
          simp only [Function.comp_apply, h1, h2]
          exact hspec.2.2.2 ⟨k.1 + d, by omega⟩
  exact Nat.find_min hex hm_lt ⟨c ∘ idx, r ∘ idx, hshort⟩

/-! ### 2. Trimming a minimal ball chain between two disjoint open targets -/

/-- Given a minimal ball chain `B_0, …, B_n` where no ball meets BOTH `A` and `B`, `B_0` meets `A`,
and `B_n` meets `B`, extract a contiguous sub-chain `B_{i₁}, …, B_{i₂}` (`i₁ < i₂`) such that:
* `B_{i₁}` meets `A` and misses `B`;
* `B_{i₂}` meets `B` and misses `A`;
* every `B_i` with `i > i₁` misses `A`, and every `B_i` with `i < i₂` misses `B`;
* non-adjacent balls remain pairwise disjoint. -/
private lemma otherHalf_trim_ball_chain {n : ℕ} {c : Fin (n + 1) → ℂ} {r : Fin (n + 1) → ℝ}
    {A B : Set ℂ}
    (hno_both : ∀ i, ¬ ((ball (c i) (r i) ∩ A).Nonempty ∧ (ball (c i) (r i) ∩ B).Nonempty))
    (h0A : (ball (c 0) (r 0) ∩ A).Nonempty)
    (hnB : (ball (c (Fin.last n)) (r (Fin.last n)) ∩ B).Nonempty)
    (hadj : ∀ i : Fin n, (ball (c i.castSucc) (r i.castSucc) ∩ ball (c i.succ) (r i.succ)).Nonempty)
    (hdisj : ∀ i j : Fin (n + 1), i.1 + 2 ≤ j.1 → Disjoint (ball (c i) (r i)) (ball (c j) (r j))) :
    ∃ (m : ℕ) (hm : 2 ≤ m) (c' : Fin m → ℂ) (r' : Fin m → ℝ),
      (∀ i : Fin m, ∃ idx : Fin (n + 1), c' i = c idx ∧ r' i = r idx) ∧
      (ball (c' ⟨0, by omega⟩) (r' ⟨0, by omega⟩) ∩ A).Nonempty ∧
      (ball (c' ⟨m - 1, by omega⟩) (r' ⟨m - 1, by omega⟩) ∩ B).Nonempty ∧
      (∀ i : Fin m, 0 < i.1 → Disjoint (ball (c' i) (r' i)) A) ∧
      (∀ i : Fin m, i.1 < m - 1 → Disjoint (ball (c' i) (r' i)) B) ∧
      (∀ i : Fin m, (hi : i.1 + 1 < m) →
        (ball (c' i) (r' i) ∩ ball (c' ⟨i.1 + 1, hi⟩) (r' ⟨i.1 + 1, hi⟩)).Nonempty) ∧
      (∀ i j : Fin m, i.1 + 2 ≤ j.1 → Disjoint (ball (c' i) (r' i)) (ball (c' j) (r' j))) := by
  classical
  let SA : Finset (Fin (n + 1)) := Finset.univ.filter fun i => (ball (c i) (r i) ∩ A).Nonempty
  have hSA_ne : SA.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0A⟩⟩
  let i₁ : Fin (n + 1) := SA.max' hSA_ne
  have hi₁A : (ball (c i₁) (r i₁) ∩ A).Nonempty := (Finset.mem_filter.mp (Finset.max'_mem SA hSA_ne)).2
  have hi₁_lt_n : i₁.1 < n := by
    by_contra hge
    have heq : i₁ = Fin.last n := Fin.ext (by dsimp [Fin.last]; omega)
    rw [heq] at hi₁A
    exact hno_both (Fin.last n) ⟨hi₁A, hnB⟩
  let SB : Finset (Fin (n + 1)) := Finset.univ.filter fun i =>
    i₁.1 < i.1 ∧ (ball (c i) (r i) ∩ B).Nonempty
  have hSB_ne : SB.Nonempty := ⟨Fin.last n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₁_lt_n, hnB⟩⟩
  let i₂ : Fin (n + 1) := SB.min' hSB_ne
  have hi₂_spec := (Finset.mem_filter.mp (Finset.min'_mem SB hSB_ne)).2
  have hi₁₂ : i₁.1 < i₂.1 := hi₂_spec.1
  have hi₂B : (ball (c i₂) (r i₂) ∩ B).Nonempty := hi₂_spec.2
  let m : ℕ := i₂.1 - i₁.1 + 1
  have hm2 : 2 ≤ m := by omega
  let lift : Fin m → Fin (n + 1) := fun k => ⟨i₁.1 + k.1, by omega⟩
  refine ⟨m, hm2, fun k => c (lift k), fun k => r (lift k),
    fun k => ⟨lift k, rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only
    have : lift ⟨0, by omega⟩ = i₁ := Fin.ext (by simp [lift])
    rw [this]; exact hi₁A
  · dsimp only
    have : lift ⟨m - 1, by omega⟩ = i₂ := Fin.ext (by dsimp [lift, m]; omega)
    rw [this]; exact hi₂B
  · intro k hk
    rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
    intro hne
    have hmem : lift k ∈ SA := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    have hle : (lift k).1 ≤ i₁.1 := Finset.le_max' SA (lift k) hmem
    dsimp [lift] at hle; omega
  · intro k hk
    rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
    intro hne
    dsimp only at hne
    by_cases hk0 : k.1 = 0
    · have : lift k = i₁ := Fin.ext (by dsimp [lift]; omega)
      rw [this] at hne; exact hno_both i₁ ⟨hi₁A, hne⟩
    · have hmem : lift k ∈ SB := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [lift]; omega, hne⟩
      have hle : i₂.1 ≤ (lift k).1 := Finset.min'_le SB (lift k) hmem
      dsimp [lift, m] at hle hk; omega
  · intro k hk
    dsimp only
    have hlt_n : (lift k).1 < n := by dsimp [lift, m] at hk ⊢; omega
    have h1 : lift k = (⟨(lift k).1, hlt_n⟩ : Fin n).castSucc := Fin.ext rfl
    have h2 : lift ⟨k.1 + 1, hk⟩ = (⟨(lift k).1, hlt_n⟩ : Fin n).succ := Fin.ext (by dsimp [lift]; omega)
    rw [h1, h2]; exact hadj ⟨(lift k).1, hlt_n⟩
  · intro k₁ k₂ h12
    exact hdisj (lift k₁) (lift k₂) (by dsimp [lift]; omega)

/-! ### 3. Four-region cyclic ball chain -/

/-- A cyclic chain of `k ≥ 4` open balls in `ℂ` with adjacent balls meeting and non-adjacent balls
(modulo `k`) pairwise disjoint. -/
structure OtherHalfCyclicBallChain (k : ℕ) (c : Fin k → ℂ) (r : Fin k → ℝ) : Prop where
  hk : 4 ≤ k
  rad_pos : ∀ i : Fin k, 0 < r i
  adj_meet : ∀ i : Fin k,
    (ball (c i) (r i) ∩ ball (c ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩)
      (r ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩)).Nonempty
  nonadj_disj : ∀ i j : Fin k,
    i.1 ≠ j.1 → j.1 ≠ (i.1 + 1) % k → i.1 ≠ (j.1 + 1) % k →
    Disjoint (ball (c i) (r i)) (ball (c j) (r j))

private lemma otherHalf_ex_ball_avoiding_pair {O A B : Set ℂ} (hO : IsOpen O)
    (hAB : Disjoint (closure A) (closure B)) :
    ∀ z ∈ O, ∃ r > 0, ball z r ⊆ O ∧ ¬ ((ball z r ∩ A).Nonempty ∧ (ball z r ∩ B).Nonempty) := by
  intro z hz
  obtain ⟨r₁, hr₁, hB₁⟩ := Metric.isOpen_iff.mp hO z hz
  have hnotboth : z ∉ closure A ∨ z ∉ closure B := by
    by_contra h; push Not at h
    exact Set.disjoint_left.mp hAB h.1 h.2
  rcases hnotboth with hnotA | hnotB
  · obtain ⟨r₂, hr₂, hB₂⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl z hnotA
    refine ⟨min r₁ r₂, lt_min hr₁ hr₂, (ball_subset_ball (min_le_left _ _)).trans hB₁, fun ⟨⟨w, hw, hwA⟩, _⟩ => ?_⟩
    exact hB₂ (ball_subset_ball (min_le_right _ _) hw) (subset_closure hwA)
  · obtain ⟨r₂, hr₂, hB₂⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl z hnotB
    refine ⟨min r₁ r₂, lt_min hr₁ hr₂, (ball_subset_ball (min_le_left _ _)).trans hB₁, fun ⟨_, ⟨w, hw, hwB⟩⟩ => ?_⟩
    exact hB₂ (ball_subset_ball (min_le_right _ _) hw) (subset_closure hwB)

/-- **Four-region cyclic ball chain theorem:**
Given four open sets `W₁, U_in, W₂, U_out ⊆ ℂ` with `Disjoint (closure W₁) (closure W₂)` and
`Disjoint (closure U_in) (closure U_out)`, connected `W₁, W₂`, and connection witnesses in `U_in`
and `U_out`, constructs a cyclic chain of `k ≥ 8` open balls partitioned into four contiguous blocks
contained in `W₁`, `U_in`, `W₂`, `U_out` respectively, with ALL non-adjacent balls (modulo `k`)
pairwise disjoint. -/
theorem otherHalf_four_region_cyclic_ball_chain
    {W₁ U_in W₂ U_out : Set ℂ}
    (hW₁_open : IsOpen W₁) (hUin_open : IsOpen U_in)
    (hW₂_open : IsOpen W₂) (hUout_open : IsOpen U_out)
    (hW_disj : Disjoint (closure W₁) (closure W₂))
    (hU_disj : Disjoint (closure U_in) (closure U_out))
    (hW₁_conn : IsPreconnected W₁) (hW₂_conn : IsPreconnected W₂)
    {b₁ b₂ a₁ a₂ : ℂ}
    (hb₁ : b₁ ∈ W₁ ∩ U_in) (hb₂ : b₂ ∈ W₂ ∩ U_in)
    (hconn_in : b₂ ∈ connectedComponentIn U_in b₁)
    (ha₁ : a₁ ∈ W₁ ∩ U_out) (ha₂ : a₂ ∈ W₂ ∩ U_out)
    (hconn_out : a₁ ∈ connectedComponentIn U_out a₂) :
    ∃ (k n₁ n₂ n₃ : ℕ) (c : Fin k → ℂ) (r : Fin k → ℝ),
      2 ≤ n₁ ∧ n₁ + 2 ≤ n₂ ∧ n₂ + 2 ≤ n₃ ∧ n₃ + 2 ≤ k ∧
      OtherHalfCyclicBallChain k c r ∧
      (∀ i : Fin k, i.1 < n₁ → ball (c i) (r i) ⊆ W₁) ∧
      (∀ i : Fin k, n₁ ≤ i.1 → i.1 < n₂ → ball (c i) (r i) ⊆ U_in) ∧
      (∀ i : Fin k, n₂ ≤ i.1 → i.1 < n₃ → ball (c i) (r i) ⊆ W₂) ∧
      (∀ i : Fin k, n₃ ≤ i.1 → ball (c i) (r i) ⊆ U_out) := by
  have hW_disj' : Disjoint W₁ W₂ :=
    hW_disj.mono subset_closure subset_closure
  have hU_disj' : Disjoint U_in U_out :=
    hU_disj.mono subset_closure subset_closure
  -- 1. Minimal trimmed chain `B` in `U_in` from `W₁` to `W₂`.
  let P_in : ℂ → ℝ → Prop := fun z r => ball z r ⊆ U_in ∧ ¬ ((ball z r ∩ W₁).Nonempty ∧ (ball z r ∩ W₂).Nonempty)
  obtain ⟨nB0, cB0, rB0, hB0_spec, hB0_disj⟩ := otherHalf_minimal_ball_chain (P := P_in)
    (otherHalf_ex_ball_avoiding_pair hUin_open hW_disj) (fun _ _ h => h.1) hb₁.2 hconn_in
  obtain ⟨mB, hmB2, cB, rB, hB_from, hB_firstW1, hB_lastW2, hB_missW1, hB_missW2, hB_adj, hB_disj⟩ :=
    otherHalf_trim_ball_chain (A := W₁) (B := W₂) (fun i => (hB0_spec.1 i).2.2)
      ⟨b₁, hB0_spec.2.1, hb₁.1⟩ ⟨b₂, hB0_spec.2.2.1, hb₂.1⟩ hB0_spec.2.2.2 hB0_disj
  have hB_pos : ∀ i, 0 < rB i := fun i => let ⟨idx, _, hr⟩ := hB_from i; hr ▸ (hB0_spec.1 idx).1
  have hB_sub : ∀ i, ball (cB i) (rB i) ⊆ U_in := fun i =>
    let ⟨idx, hc, hr⟩ := hB_from i; hc ▸ hr ▸ (hB0_spec.1 idx).2.1
  -- 2. Minimal trimmed chain `D` in `U_out` from `W₂` to `W₁`.
  let P_out : ℂ → ℝ → Prop := fun z r => ball z r ⊆ U_out ∧ ¬ ((ball z r ∩ W₂).Nonempty ∧ (ball z r ∩ W₁).Nonempty)
  obtain ⟨nD0, cD0, rD0, hD0_spec, hD0_disj⟩ := otherHalf_minimal_ball_chain (P := P_out)
    (otherHalf_ex_ball_avoiding_pair hUout_open hW_disj.symm) (fun _ _ h => h.1) ha₂.2 hconn_out
  obtain ⟨mD, hmD2, cD, rD, hD_from, hD_firstW2, hD_lastW1, hD_missW2, hD_missW1, hD_adj, hD_disj⟩ :=
    otherHalf_trim_ball_chain (A := W₂) (B := W₁) (fun i => (hD0_spec.1 i).2.2)
      ⟨a₂, hD0_spec.2.1, ha₂.1⟩ ⟨a₁, hD0_spec.2.2.1, ha₁.1⟩ hD0_spec.2.2.2 hD0_disj
  have hD_pos : ∀ i, 0 < rD i := fun i => let ⟨idx, _, hr⟩ := hD_from i; hr ▸ (hD0_spec.1 idx).1
  have hD_sub : ∀ i, ball (cD i) (rD i) ⊆ U_out := fun i =>
    let ⟨idx, hc, hr⟩ := hD_from i; hc ▸ hr ▸ (hD0_spec.1 idx).2.1
  -- 3. Minimal trimmed chain `E` in `W₁` from `D_last ∩ W₁` to `B_first ∩ W₁`.
  obtain ⟨p_out1, hp_out1_D, hp_out1_W1⟩ := hD_lastW1
  obtain ⟨p_in1, hp_in1_B, hp_in1_W1⟩ := hB_firstW1
  let P_1 : ℂ → ℝ → Prop := fun z r => ball z r ⊆ W₁ ∧ ¬ ((ball z r ∩ U_out).Nonempty ∧ (ball z r ∩ U_in).Nonempty)
  have hconn_W1 : p_in1 ∈ connectedComponentIn W₁ p_out1 :=
    hW₁_conn.subset_connectedComponentIn hp_out1_W1 Subset.rfl hp_in1_W1
  obtain ⟨nE0, cE0, rE0, hE0_spec, hE0_disj⟩ := otherHalf_minimal_ball_chain (P := P_1)
    (otherHalf_ex_ball_avoiding_pair hW₁_open hU_disj.symm) (fun _ _ h => h.1) hp_out1_W1 hconn_W1
  let Dlast : Set ℂ := ball (cD ⟨mD - 1, by omega⟩) (rD ⟨mD - 1, by omega⟩)
  let Bfirst : Set ℂ := ball (cB ⟨0, by omega⟩) (rB ⟨0, by omega⟩)
  have hE0_no_both : ∀ i, ¬ ((ball (cE0 i) (rE0 i) ∩ Dlast).Nonempty ∧ (ball (cE0 i) (rE0 i) ∩ Bfirst).Nonempty) :=
    fun i ⟨⟨x, hx1, hxD⟩, ⟨y, hy1, hyB⟩⟩ =>
      (hE0_spec.1 i).2.2 ⟨⟨x, hx1, hD_sub _ hxD⟩, ⟨y, hy1, hB_sub _ hyB⟩⟩
  obtain ⟨mE, hmE2, cE, rE, hE_from, hE_firstD, hE_lastB, hE_missD, hE_missB, hE_adj, hE_disj⟩ :=
    otherHalf_trim_ball_chain (A := Dlast) (B := Bfirst) hE0_no_both
      ⟨p_out1, hE0_spec.2.1, hp_out1_D⟩ ⟨p_in1, hE0_spec.2.2.1, hp_in1_B⟩ hE0_spec.2.2.2 hE0_disj
  have hE_pos : ∀ i, 0 < rE i := fun i => let ⟨idx, _, hr⟩ := hE_from i; hr ▸ (hE0_spec.1 idx).1
  have hE_sub : ∀ i, ball (cE i) (rE i) ⊆ W₁ := fun i =>
    let ⟨idx, hc, hr⟩ := hE_from i; hc ▸ hr ▸ (hE0_spec.1 idx).2.1
  -- 4. Minimal trimmed chain `F` in `W₂` from `B_last ∩ W₂` to `D_first ∩ W₂`.
  obtain ⟨p_in2, hp_in2_B, hp_in2_W2⟩ := hB_lastW2
  obtain ⟨p_out2, hp_out2_D, hp_out2_W2⟩ := hD_firstW2
  let P_2 : ℂ → ℝ → Prop := fun z r => ball z r ⊆ W₂ ∧ ¬ ((ball z r ∩ U_in).Nonempty ∧ (ball z r ∩ U_out).Nonempty)
  have hconn_W2 : p_out2 ∈ connectedComponentIn W₂ p_in2 :=
    hW₂_conn.subset_connectedComponentIn hp_in2_W2 Subset.rfl hp_out2_W2
  obtain ⟨nF0, cF0, rF0, hF0_spec, hF0_disj⟩ := otherHalf_minimal_ball_chain (P := P_2)
    (otherHalf_ex_ball_avoiding_pair hW₂_open hU_disj) (fun _ _ h => h.1) hp_in2_W2 hconn_W2
  let Blast : Set ℂ := ball (cB ⟨mB - 1, by omega⟩) (rB ⟨mB - 1, by omega⟩)
  let Dfirst : Set ℂ := ball (cD ⟨0, by omega⟩) (rD ⟨0, by omega⟩)
  have hF0_no_both : ∀ i, ¬ ((ball (cF0 i) (rF0 i) ∩ Blast).Nonempty ∧ (ball (cF0 i) (rF0 i) ∩ Dfirst).Nonempty) :=
    fun i ⟨⟨x, hx1, hxB⟩, ⟨y, hy1, hyD⟩⟩ =>
      (hF0_spec.1 i).2.2 ⟨⟨x, hx1, hB_sub _ hxB⟩, ⟨y, hy1, hD_sub _ hyD⟩⟩
  obtain ⟨mF, hmF2, cF, rF, hF_from, hF_firstB, hF_lastD, hF_missB, hF_missD, hF_adj, hF_disj⟩ :=
    otherHalf_trim_ball_chain (A := Blast) (B := Dfirst) hF0_no_both
      ⟨p_in2, hF0_spec.2.1, hp_in2_B⟩ ⟨p_out2, hF0_spec.2.2.1, hp_out2_D⟩ hF0_spec.2.2.2 hF0_disj
  have hF_pos : ∀ i, 0 < rF i := fun i => let ⟨idx, _, hr⟩ := hF_from i; hr ▸ (hF0_spec.1 idx).1
  have hF_sub : ∀ i, ball (cF i) (rF i) ⊆ W₂ := fun i =>
    let ⟨idx, hc, hr⟩ := hF_from i; hc ▸ hr ▸ (hF0_spec.1 idx).2.1
  -- 5. Concatenate `E ++ B ++ F ++ D` into a single cyclic ball chain of length `k = mE + mB + mF + mD ≥ 8`.
  let n₁ : ℕ := mE
  let n₂ : ℕ := mE + mB
  let n₃ : ℕ := mE + mB + mF
  let k : ℕ := mE + mB + mF + mD
  let c : Fin k → ℂ := fun i =>
    if h1 : i.1 < n₁ then cE ⟨i.1, h1⟩
    else if h2 : i.1 < n₂ then cB ⟨i.1 - n₁, by omega⟩
    else if h3 : i.1 < n₃ then cF ⟨i.1 - n₂, by omega⟩
    else cD ⟨i.1 - n₃, by omega⟩
  let r : Fin k → ℝ := fun i =>
    if h1 : i.1 < n₁ then rE ⟨i.1, h1⟩
    else if h2 : i.1 < n₂ then rB ⟨i.1 - n₁, by omega⟩
    else if h3 : i.1 < n₃ then rF ⟨i.1 - n₂, by omega⟩
    else rD ⟨i.1 - n₃, by omega⟩
  have hcE_eq : ∀ (i : Fin k) (h : i.1 < n₁), ball (c i) (r i) = ball (cE ⟨i.1, h⟩) (rE ⟨i.1, h⟩) := by
    intro i h; dsimp only [c, r]; split_ifs; rfl
  have hcB_eq : ∀ (i : Fin k) (h1 : ¬ i.1 < n₁) (h2 : i.1 < n₂),
      ball (c i) (r i) = ball (cB ⟨i.1 - n₁, by omega⟩) (rB ⟨i.1 - n₁, by omega⟩) := by
    intro i h1 h2; dsimp only [c, r]; split_ifs; rfl
  have hcF_eq : ∀ (i : Fin k) (h1 : ¬ i.1 < n₁) (h2 : ¬ i.1 < n₂) (h3 : i.1 < n₃),
      ball (c i) (r i) = ball (cF ⟨i.1 - n₂, by omega⟩) (rF ⟨i.1 - n₂, by omega⟩) := by
    intro i h1 h2 h3; dsimp only [c, r]; split_ifs; rfl
  have hcD_eq : ∀ (i : Fin k) (h1 : ¬ i.1 < n₁) (h2 : ¬ i.1 < n₂) (h3 : ¬ i.1 < n₃),
      ball (c i) (r i) = ball (cD ⟨i.1 - n₃, by omega⟩) (rD ⟨i.1 - n₃, by omega⟩) := by
    intro i h1 h2 h3; dsimp only [c, r]; split_ifs; rfl
  refine ⟨k, n₁, n₂, n₃, c, r, hmE2, by omega, by omega, by omega, ⟨by omega, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro i; dsimp only [r]; split_ifs
    · exact hE_pos _
    · exact hB_pos _
    · exact hF_pos _
    · exact hD_pos _
  · intro i
    let j : Fin k := ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩
    by_cases hE1 : i.1 + 1 < n₁
    · have hj : j.1 = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hcE_eq i (by omega), hcE_eq j (by omega)]
      have hfin : (⟨j.1, by omega⟩ : Fin mE) = ⟨i.1 + 1, hE1⟩ := Fin.ext hj
      rw [hfin]; exact hE_adj ⟨i.1, by omega⟩ hE1
    · by_cases hEend : i.1 + 1 = n₁
      · have hj : j.1 = n₁ := by dsimp [j]; rw [hEend, Nat.mod_eq_of_lt (by omega)]
        rw [hcE_eq i (by omega), hcB_eq j (by omega) (by omega)]
        have h1 : (⟨i.1, by omega⟩ : Fin mE) = ⟨mE - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        have h2 : (⟨j.1 - n₁, by omega⟩ : Fin mB) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [h1, h2]; exact hE_lastB
      · by_cases hB1 : i.1 + 1 < n₂
        · have hj : j.1 = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
          rw [hcB_eq i (by omega) (by omega), hcB_eq j (by omega) (by omega)]
          have hfin : (⟨j.1 - n₁, by omega⟩ : Fin mB) = ⟨(i.1 - n₁) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hfin]; exact hB_adj ⟨i.1 - n₁, by omega⟩ (by dsimp; omega)
        · by_cases hBend : i.1 + 1 = n₂
          · have hj : j.1 = n₂ := by dsimp [j]; rw [hBend, Nat.mod_eq_of_lt (by omega)]
            rw [hcB_eq i (by omega) (by omega), hcF_eq j (by omega) (by omega) (by omega)]
            have h1 : (⟨i.1 - n₁, by omega⟩ : Fin mB) = ⟨mB - 1, by omega⟩ := Fin.ext (by dsimp; omega)
            have h2 : (⟨j.1 - n₂, by omega⟩ : Fin mF) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [h1, h2, Set.inter_comm]; exact hF_firstB
          · by_cases hF1 : i.1 + 1 < n₃
            · have hj : j.1 = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
              rw [hcF_eq i (by omega) (by omega) (by omega), hcF_eq j (by omega) (by omega) (by omega)]
              have hfin : (⟨j.1 - n₂, by omega⟩ : Fin mF) = ⟨(i.1 - n₂) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hfin]; exact hF_adj ⟨i.1 - n₂, by omega⟩ (by dsimp; omega)
            · by_cases hFend : i.1 + 1 = n₃
              · have hj : j.1 = n₃ := by dsimp [j]; rw [hFend, Nat.mod_eq_of_lt (by omega)]
                rw [hcF_eq i (by omega) (by omega) (by omega), hcD_eq j (by omega) (by omega) (by omega)]
                have h1 : (⟨i.1 - n₂, by omega⟩ : Fin mF) = ⟨mF - 1, by omega⟩ := Fin.ext (by dsimp; omega)
                have h2 : (⟨j.1 - n₃, by omega⟩ : Fin mD) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
                rw [h1, h2]; exact hF_lastD
              · by_cases hD1 : i.1 + 1 < k
                · have hj : j.1 = i.1 + 1 := Nat.mod_eq_of_lt hD1
                  rw [hcD_eq i (by omega) (by omega) (by omega), hcD_eq j (by omega) (by omega) (by omega)]
                  have hfin : (⟨j.1 - n₃, by omega⟩ : Fin mD) = ⟨(i.1 - n₃) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
                  rw [hfin]; exact hD_adj ⟨i.1 - n₃, by omega⟩ (by dsimp; omega)
                · have hi_last : i.1 + 1 = k := by omega
                  have hj : j.1 = 0 := by dsimp [j]; rw [hi_last, Nat.mod_self]
                  rw [hcD_eq i (by omega) (by omega) (by omega), hcE_eq j (by omega)]
                  have h1 : (⟨i.1 - n₃, by omega⟩ : Fin mD) = ⟨mD - 1, by omega⟩ := Fin.ext (by dsimp; omega)
                  have h2 : (⟨j.1, by omega⟩ : Fin mE) = ⟨0, by omega⟩ := Fin.ext hj
                  rw [h1, h2, Set.inter_comm]; exact hE_firstD
  · -- Pairwise disjointness for all non-adjacent `i, j : Fin k` (WLOG `i.1 < j.1`).
    have hlt_disj : ∀ i j : Fin k, i.1 < j.1 → j.1 ≠ (i.1 + 1) % k → i.1 ≠ (j.1 + 1) % k →
        Disjoint (ball (c i) (r i)) (ball (c j) (r j)) := by
      intro i j hij hni hnj
      have hgap : i.1 + 2 ≤ j.1 := by
        have hmod : (i.1 + 1) % k = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
        omega
      have hnot_wrap : ¬ (i.1 = 0 ∧ j.1 = k - 1) := by
        intro ⟨h0, hk1⟩
        have hmod : (j.1 + 1) % k = 0 := by rw [show j.1 + 1 = k by omega, Nat.mod_self]
        omega
      by_cases hiE : i.1 < n₁
      · rw [hcE_eq i hiE]
        by_cases hjE : j.1 < n₁
        · rw [hcE_eq j hjE]; exact hE_disj _ _ hgap
        · by_cases hjB : j.1 < n₂
          · rw [hcB_eq j hjE hjB]
            by_cases hj0 : j.1 = n₁
            · have h2 : (⟨j.1 - n₁, by omega⟩ : Fin mB) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [h2]; exact hE_missB ⟨i.1, hiE⟩ (by dsimp; omega)
            · exact (hB_missW1 ⟨j.1 - n₁, by omega⟩ (by dsimp; omega)).symm.mono_left (hE_sub _)
          · by_cases hjF : j.1 < n₃
            · rw [hcF_eq j hjE hjB hjF]; exact hW_disj'.mono (hE_sub _) (hF_sub _)
            · rw [hcD_eq j hjE hjB hjF]
              by_cases hjlast : j.1 = k - 1
              · have h2 : (⟨j.1 - n₃, by omega⟩ : Fin mD) = ⟨mD - 1, by omega⟩ := Fin.ext (by dsimp; omega)
                rw [h2]; exact hE_missD ⟨i.1, hiE⟩ (by dsimp; omega)
              · exact (hD_missW1 ⟨j.1 - n₃, by omega⟩ (by dsimp; omega)).symm.mono_left (hE_sub _)
      · by_cases hiB : i.1 < n₂
        · rw [hcB_eq i hiE hiB]
          by_cases hjB : j.1 < n₂
          · rw [hcB_eq j (by omega) hjB]; exact hB_disj _ _ (by dsimp; omega)
          · by_cases hjF : j.1 < n₃
            · rw [hcF_eq j (by omega) hjB hjF]
              by_cases hi_last : i.1 = n₂ - 1
              · have h1 : (⟨i.1 - n₁, by omega⟩ : Fin mB) = ⟨mB - 1, by omega⟩ := Fin.ext (by dsimp; omega)
                rw [h1]; exact (hF_missB ⟨j.1 - n₂, by omega⟩ (by dsimp; omega)).symm
              · exact (hB_missW2 ⟨i.1 - n₁, by omega⟩ (by dsimp; omega)).mono_right (hF_sub _)
            · rw [hcD_eq j (by omega) hjB hjF]; exact hU_disj'.mono (hB_sub _) (hD_sub _)
        · by_cases hiF : i.1 < n₃
          · rw [hcF_eq i hiE hiB hiF]
            by_cases hjF : j.1 < n₃
            · rw [hcF_eq j (by omega) (by omega) hjF]; exact hF_disj _ _ (by dsimp; omega)
            · rw [hcD_eq j (by omega) (by omega) hjF]
              by_cases hj0 : j.1 = n₃
              · have h2 : (⟨j.1 - n₃, by omega⟩ : Fin mD) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
                rw [h2]; exact hF_missD ⟨i.1 - n₂, by omega⟩ (by dsimp; omega)
              · exact (hD_missW2 ⟨j.1 - n₃, by omega⟩ (by dsimp; omega)).symm.mono_left (hF_sub _)
          · rw [hcD_eq i hiE hiB hiF, hcD_eq j (by omega) (by omega) (by omega)]
            exact hD_disj _ _ (by dsimp; omega)
    intro i j hne hni hnj
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hlt_disj i j hlt hni hnj
    · exact (hlt_disj j i hgt hnj hni).symm
  · intro i hi; rw [hcE_eq i hi]; exact hE_sub _
  · intro i h1 h2; rw [hcB_eq i (by omega) h2]; exact hB_sub _
  · intro i h1 h2; rw [hcF_eq i (by omega) (by omega) h2]; exact hF_sub _
  · intro i h1; rw [hcD_eq i (by omega) (by omega) (by omega)]; exact hD_sub _

/-! ### 4. General-position vertex selection in `C_i ∩ C_{i+1}` -/

theorem otherHalfCross_symm_swap12 (a b c : ℂ) :
    otherHalfCross b a c = -otherHalfCross a b c := by
  unfold otherHalfCross; simp only [Complex.sub_re, Complex.sub_im]; ring

theorem otherHalfCross_symm_swap23 (a b c : ℂ) :
    otherHalfCross a c b = -otherHalfCross a b c := by
  unfold otherHalfCross; simp only [Complex.sub_re, Complex.sub_im]; ring

/-- Given a cyclic ball chain `C_0, …, C_{k-1}`, picks `k` vertices `v_i ∈ C_i ∩ C_{i+1}` in
general position: pairwise distinct and `otherHalfCross (v a) (v b) (v c) ≠ 0` for all distinct
`a, b, c : Fin k`. -/
theorem otherHalf_cyclic_ball_chain_vertices {k : ℕ} {c : Fin k → ℂ} {r : Fin k → ℝ}
    (hC : OtherHalfCyclicBallChain k c r) :
    ∃ v : Fin k → ℂ,
      (∀ i : Fin k, v i ∈ ball (c i) (r i) ∩
        ball (c ⟨(i.1 + 1) % k, Nat.mod_lt _ (by have := hC.hk; omega)⟩)
          (r ⟨(i.1 + 1) % k, Nat.mod_lt _ (by have := hC.hk; omega)⟩)) ∧
      (∀ i j : Fin k, i ≠ j → v i ≠ v j) ∧
      (∀ a b d : Fin k, a ≠ b → b ≠ d → a ≠ d → otherHalfCross (v a) (v b) (v d) ≠ 0) := by
  classical
  have hk_pos : 0 < k := by have := hC.hk; omega
  have hstep : ∀ (m : ℕ) (hm : m ≤ k),
      ∃ v : Fin m → ℂ,
        (∀ i : Fin m, v i ∈ ball (c ⟨i.1, by omega⟩) (r ⟨i.1, by omega⟩) ∩
          ball (c ⟨(i.1 + 1) % k, Nat.mod_lt _ hk_pos⟩) (r ⟨(i.1 + 1) % k, Nat.mod_lt _ hk_pos⟩)) ∧
        (∀ i j : Fin m, i ≠ j → v i ≠ v j) ∧
        (∀ a b d : Fin m, a ≠ b → b ≠ d → a ≠ d → otherHalfCross (v a) (v b) (v d) ≠ 0) := by
    intro m
    induction m with
    | zero => intro _; exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    | succ m ih =>
      intro hm
      obtain ⟨v, hv_in, hv_inj, hv_gp⟩ := ih (by omega)
      let i_m : Fin k := ⟨m, by omega⟩
      obtain ⟨z₀, hz₀⟩ := hC.adj_meet i_m
      obtain ⟨ρ, hρ, hball_sub⟩ := Metric.isOpen_iff.mp (isOpen_ball.inter isOpen_ball) z₀ hz₀
      let S : Finset ℂ := Finset.univ.image v
      obtain ⟨w, hw_ball, hw_notS, hw_gp⟩ := otherHalf_exists_avoid_lines z₀ hρ S
      let v' : Fin (m + 1) → ℂ := Fin.snoc v w
      refine ⟨v', ?_, ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [v', Fin.snoc_last]; exact hball_sub hw_ball
        · simp only [v', Fin.snoc_castSucc]; exact hv_in j
      · intro i j
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · refine Fin.lastCases (fun h => absurd rfl h) (fun j' _ => ?_) j
          simp only [v', Fin.snoc_last, Fin.snoc_castSucc]
          exact fun heq => hw_notS (Finset.mem_image.mpr ⟨j', Finset.mem_univ _, heq.symm⟩)
        · refine Fin.lastCases (fun _ => ?_) (fun j' hij' => ?_) j
          · simp only [v', Fin.snoc_last, Fin.snoc_castSucc]
            exact fun heq => hw_notS (Finset.mem_image.mpr ⟨i', Finset.mem_univ _, heq⟩)
          · simp only [v', Fin.snoc_castSucc]
            exact hv_inj i' j' (fun h => hij' (congrArg Fin.castSucc h))
      · intro a b d
        have hlast_case : ∀ x y : Fin m, x ≠ y → otherHalfCross (v x) (v y) w ≠ 0 := fun x y hxy =>
          hw_gp (v x) (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩)
            (v y) (Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩) (hv_inj x y hxy)
        refine Fin.lastCases ?_ (fun a' => ?_) a
        · refine Fin.lastCases (fun h _ _ => absurd rfl h) (fun b' => ?_) b
          refine Fin.lastCases (fun _ _ h => absurd rfl h) (fun d' _ hbd' _ => ?_) d
          simp only [v', Fin.snoc_last, Fin.snoc_castSucc]
          rw [otherHalfCross_symm_swap12, otherHalfCross_symm_swap23, neg_neg]
          exact hlast_case b' d' (fun h => hbd' (congrArg Fin.castSucc h))
        · refine Fin.lastCases ?_ (fun b' => ?_) b
          · refine Fin.lastCases (fun _ h _ => absurd rfl h) (fun d' _ _ had' => ?_) d
            simp only [v', Fin.snoc_last, Fin.snoc_castSucc]
            rw [otherHalfCross_symm_swap23, neg_ne_zero]
            exact hlast_case a' d' (fun h => had' (congrArg Fin.castSucc h))
          · refine Fin.lastCases (fun hab' _ _ => ?_) (fun d' hab' hbd' had' => ?_) d
            · simp only [v', Fin.snoc_last, Fin.snoc_castSucc]
              exact hlast_case a' b' (fun h => hab' (congrArg Fin.castSucc h))
            · simp only [v', Fin.snoc_castSucc]
              exact hv_gp a' b' d'
                (fun h => hab' (congrArg Fin.castSucc h))
                (fun h => hbd' (congrArg Fin.castSucc h))
                (fun h => had' (congrArg Fin.castSucc h))
  exact hstep k le_rfl

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.otherHalf_minimal_ball_chain
#print axioms TwoAxisHelicoid.otherHalf_four_region_cyclic_ball_chain
#print axioms TwoAxisHelicoid.otherHalf_cyclic_ball_chain_vertices
