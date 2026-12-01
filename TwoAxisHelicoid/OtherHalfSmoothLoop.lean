import TwoAxisHelicoid.OtherHalfBallChain

/-!
# Smooth `C^∞` Embedded Loop Assembly from a Cyclic Ball Chain

Turns any `OtherHalfCyclicBallChain k c r` (`OtherHalfBallChain`) into a globally `C^∞`,
`1`-periodic, injective, immersed loop `γ : ℝ → ℂ` staying inside `⋃ i, ball (c i) (r i)`
with exact per-ball localization `∀ i : Fin k, ∀ t ∈ [i / k, (i + 1) / k], γ t ∈ ball (c i) (r i)`,
and specializes this directly to the 4-region Theorem 1.4 loop (`otherHalf_four_region_smooth_loop`).

Key geometric trick (zero segment-distance casework!):
* On each length-`3/2` window `[m + 1/4, m + 7/4]` (edge `m`, corner `v_m`, edge `m + 1`),
  `s ↦ ⟪Γ s, e m + e (m + 1)⟫` has strictly positive derivative, giving instant injectivity!
* Any two points NOT sharing a length-`3/2` window either lie in disjoint corner balls
  `closedBall (v a) (4 δ)` vs `closedBall (v b) (4 δ)` (`a ≠ b`), or in non-adjacent chain balls
  `C_a` vs `C_b` (disjoint by `OtherHalfCyclicBallChain.nonadj_disj`).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Function Topology Metric
open scoped Topology ContDiff RealInnerProductSpace

/-! ### 1. Periodic `C^∞` loop `Γ : ℝ → ℂ` of period `k` from a cyclic ball chain -/

/-- Index `i % k : Fin k` for any `i : ℤ` (`0 < k`). -/
private def modFin {k : ℕ} (hk : 0 < k) (i : ℤ) : Fin k :=
  ⟨Int.toNat (i % (k : ℤ)), by
    have hnn : 0 ≤ i % (k : ℤ) := Int.emod_nonneg i (by exact_mod_cast hk.ne')
    have hlt : i % (k : ℤ) < (k : ℤ) := Int.emod_lt_of_pos i (by exact_mod_cast hk)
    omega⟩

private lemma modFin_add_nat {k : ℕ} (hk : 0 < k) (i : ℤ) :
    modFin hk (i + (k : ℤ)) = modFin hk i := by
  apply Fin.ext; dsimp [modFin]; rw [Int.add_emod_right]

private lemma modFin_ofNat {k : ℕ} (hk : 0 < k) (n : ℕ) (hn : n < k) :
    modFin hk (n : ℤ) = ⟨n, hn⟩ := by
  apply Fin.ext; dsimp [modFin]
  rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast hn)]
  simp

private lemma modFin_succ {k : ℕ} (hk : 0 < k) (i : ℤ) :
    (modFin hk (i + 1)).1 = ((modFin hk i).1 + 1) % k := by
  dsimp [modFin]
  have h1 : 0 ≤ i % (k : ℤ) := Int.emod_nonneg i (by exact_mod_cast hk.ne')
  have h2 : 0 ≤ (i + 1) % (k : ℤ) := Int.emod_nonneg (i + 1) (by exact_mod_cast hk.ne')
  have h3 : (i + 1) % (k : ℤ) = (i % (k : ℤ) + 1) % (k : ℤ) := by
    rw [Int.add_emod, Int.add_emod (i % (k : ℤ)) 1, Int.emod_emod]
  have hcast : ((Int.toNat (i % (k : ℤ)) + 1 : ℕ) : ℤ) = i % (k : ℤ) + 1 := by
    push_cast; rw [Int.toNat_of_nonneg h1]
  have hmod : (((Int.toNat (i % (k : ℤ)) + 1) % k : ℕ) : ℤ) = (i % (k : ℤ) + 1) % (k : ℤ) := by
    rw [Int.natCast_emod, hcast]
  have h4 : (Int.toNat ((i + 1) % (k : ℤ)) : ℤ) = ((Int.toNat (i % (k : ℤ)) + 1) % k : ℕ) := by
    rw [Int.toNat_of_nonneg h2, h3, hmod]
  exact_mod_cast h4

/-- Smooth `k`-periodic piecewise corner-and-edge curve `Γ : ℝ → ℂ` built from general-position
vertices `v : Fin k → ℂ` at corner scale `δ > 0`. -/
private def otherHalfPolyLoopRaw {k : ℕ} (hk : 0 < k) (v : Fin k → ℂ) (δ : ℝ) (s : ℝ) : ℂ :=
  let m : ℤ := ⌊s⌋
  let u : ℝ := s - (m : ℝ)
  let i : Fin k := modFin hk m
  let pPrev : ℂ := v (modFin hk (m - 1))
  let pNext : ℂ := v i
  let pPrev2 : ℂ := v (modFin hk (m - 2))
  let pNext2 : ℂ := v (modFin hk (m + 1))
  let ePrev : ℂ := (pPrev - pPrev2) / (‖pPrev - pPrev2‖ : ℂ)
  let eCur : ℂ := (pNext - pPrev) / (‖pNext - pPrev‖ : ℂ)
  let eNext : ℂ := (pNext2 - pNext) / (‖pNext2 - pNext‖ : ℂ)
  let Lrem : ℝ := ‖pNext - pPrev‖ - δ * (otherHalfCornerCB + otherHalfCornerCA)
  if u < 1 / 4 then
    otherHalfCornerCurve pPrev ePrev eCur δ (4 * u)
  else if u ≤ 3 / 4 then
    (pPrev + (δ * otherHalfCornerCB) • eCur) +
      (otherHalfEdgeReparam (2 * δ) Lrem (2 * u - 1 / 2)) • eCur
  else
    otherHalfCornerCurve pNext eCur eNext δ (4 * (u - 1))

private lemma otherHalfPolyLoopRaw_periodic {k : ℕ} (hk : 0 < k) (v : Fin k → ℂ) (δ s : ℝ) :
    otherHalfPolyLoopRaw hk v δ (s + (k : ℝ)) = otherHalfPolyLoopRaw hk v δ s := by
  unfold otherHalfPolyLoopRaw
  have hfl : ⌊s + (k : ℝ)⌋ = ⌊s⌋ + (k : ℤ) := by
    have : (k : ℝ) = ((k : ℤ) : ℝ) := by norm_cast
    rw [this, Int.floor_add_intCast]
  have hu : s + (k : ℝ) - ((⌊s⌋ + (k : ℤ) : ℤ) : ℝ) = s - (⌊s⌋ : ℝ) := by push_cast; ring
  have hm0 : modFin hk (⌊s⌋ + (k : ℤ)) = modFin hk ⌊s⌋ := modFin_add_nat hk ⌊s⌋
  have hm1 : modFin hk (⌊s⌋ + (k : ℤ) - 1) = modFin hk (⌊s⌋ - 1) := by
    rw [show ⌊s⌋ + (k : ℤ) - 1 = (⌊s⌋ - 1) + (k : ℤ) by ring, modFin_add_nat]
  have hm2 : modFin hk (⌊s⌋ + (k : ℤ) - 2) = modFin hk (⌊s⌋ - 2) := by
    rw [show ⌊s⌋ + (k : ℤ) - 2 = (⌊s⌋ - 2) + (k : ℤ) by ring, modFin_add_nat]
  have hmp1 : modFin hk (⌊s⌋ + (k : ℤ) + 1) = modFin hk (⌊s⌋ + 1) := by
    rw [show ⌊s⌋ + (k : ℤ) + 1 = (⌊s⌋ + 1) + (k : ℤ) by ring, modFin_add_nat]
  simp only [hfl, hu, hm0, hm1, hm2, hmp1]

/-- Explicit local formula on the open corner window `(m - 3/8, m + 3/8)` around integer `m : ℤ`. -/
private lemma otherHalfPolyLoopRaw_eq_corner {k : ℕ} (hk : 0 < k) (v : Fin k → ℂ) {δ : ℝ}
    {m : ℤ} {s : ℝ} (hlo : (m : ℝ) - 3 / 8 < s) (hhi : s < (m : ℝ) + 3 / 8)
    (hdist : v (modFin hk (m - 1)) ≠ v (modFin hk (m - 2))) :
    let q := v (modFin hk (m - 1))
    let e₁ := (v (modFin hk (m - 1)) - v (modFin hk (m - 2))) /
      (‖v (modFin hk (m - 1)) - v (modFin hk (m - 2))‖ : ℂ)
    let e₂ := (v (modFin hk m) - v (modFin hk (m - 1))) /
      (‖v (modFin hk m) - v (modFin hk (m - 1))‖ : ℂ)
    otherHalfPolyLoopRaw hk v δ s = otherHalfCornerCurve q e₁ e₂ δ (4 * (s - (m : ℝ))) := by
  intro q e₁ e₂
  by_cases hsm : (m : ℝ) ≤ s
  · have hfl : ⌊s⌋ = m := Int.floor_eq_iff.mpr ⟨hsm, by linarith⟩
    unfold otherHalfPolyLoopRaw
    simp only [hfl]
    split_ifs with h1 h2
    · rfl
    · have htau : 2 * (s - (m : ℝ)) - 1 / 2 ≤ 1 / 4 := by linarith
      rw [otherHalfEdgeReparam_left htau]
      have hge1 : 1 ≤ 4 * (s - (m : ℝ)) := by linarith
      unfold otherHalfCornerCurve
      rw [otherHalfCornerA_right hge1, otherHalfCornerB_right hge1, mul_zero, zero_smul, add_zero]
      have hrew : (δ * otherHalfCornerCB) • e₂ + (2 * δ * (2 * (s - (m : ℝ)) - 1 / 2)) • e₂ =
          (δ * (otherHalfCornerCB + (4 * (s - (m : ℝ)) - 1))) • e₂ := by
        rw [← add_smul]; congr 1; ring
      rw [add_assoc, hrew]
    · linarith
  · push Not at hsm
    have hfl : ⌊s⌋ = m - 1 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    unfold otherHalfPolyLoopRaw
    simp only [hfl]
    have h1eq : m - 1 - 1 = m - 2 := by ring
    have h2eq : m - 1 + 1 = m := by ring
    have hu_eq : s - ((m - 1 : ℤ) : ℝ) - 1 = s - (m : ℝ) := by push_cast; ring
    have hu_gt : 5 / 8 < s - ((m - 1 : ℤ) : ℝ) := by push_cast; linarith
    simp only [h1eq, h2eq, hu_eq]
    split_ifs with h1 h2
    · linarith
    · have htau : 3 / 4 ≤ 2 * (s - ((m - 1 : ℤ) : ℝ)) - 1 / 2 := by linarith
      rw [otherHalfEdgeReparam_right htau]
      have hle_m1 : 4 * (s - (m : ℝ)) ≤ -1 := by push_cast at h2; linarith
      unfold otherHalfCornerCurve
      rw [otherHalfCornerA_left hle_m1, otherHalfCornerB_left hle_m1, mul_zero, zero_smul, add_zero]
      have hne_n : ‖v (modFin hk (m - 1)) - v (modFin hk (m - 2))‖ ≠ 0 :=
        norm_ne_zero_iff.mpr (sub_ne_zero.mpr hdist)
      have hvec : v (modFin hk (m - 2)) +
          (‖v (modFin hk (m - 1)) - v (modFin hk (m - 2))‖ : ℝ) • e₁ = q := by
        dsimp only [e₁, q]
        rw [Complex.real_smul, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hne_n)]
        ring
      have hrew : (δ * otherHalfCornerCB) • e₁ +
          ((‖v (modFin hk (m - 1)) - v (modFin hk (m - 2))‖ -
            δ * (otherHalfCornerCB + otherHalfCornerCA)) +
            2 * δ * (2 * (s - ((m - 1 : ℤ) : ℝ)) - 1 / 2 - 1)) • e₁ =
          (‖v (modFin hk (m - 1)) - v (modFin hk (m - 2))‖ : ℝ) • e₁ +
          (δ * (4 * (s - (m : ℝ)) + 1 - otherHalfCornerCA)) • e₁ := by
        rw [← add_smul, ← add_smul]; congr 1; push_cast; ring
      rw [add_assoc, hrew, ← add_assoc, hvec]
    · rfl

/-- Explicit local formula on the open edge window `(m + 1/4, m + 3/4)` inside unit block `[m, m + 1]`. -/
private lemma otherHalfPolyLoopRaw_eq_edge {k : ℕ} (hk : 0 < k) (v : Fin k → ℂ) {δ : ℝ}
    {m : ℤ} {s : ℝ} (hlo : (m : ℝ) + 1 / 4 < s) (hhi : s < (m : ℝ) + 3 / 4) :
    let pPrev := v (modFin hk (m - 1))
    let pNext := v (modFin hk m)
    let eCur := (pNext - pPrev) / (‖pNext - pPrev‖ : ℂ)
    let Lrem := ‖pNext - pPrev‖ - δ * (otherHalfCornerCB + otherHalfCornerCA)
    otherHalfPolyLoopRaw hk v δ s =
      (pPrev + (δ * otherHalfCornerCB) • eCur) +
        (otherHalfEdgeReparam (2 * δ) Lrem (2 * (s - (m : ℝ)) - 1 / 2)) • eCur := by
  intro pPrev pNext eCur Lrem
  have hfl : ⌊s⌋ = m := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  unfold otherHalfPolyLoopRaw
  simp only [hfl]
  split_ifs with h1 h2
  · linarith
  · rfl
  · linarith

/-- Factored injectivity lemma for `Γ` from bisector monotonicity + corner-ball & block localization. -/
private lemma otherHalfPolyLoop_inj {k : ℕ} (hk : 0 < k) {c : Fin k → ℂ} {r : Fin k → ℝ}
    (hC : OtherHalfCyclicBallChain k c r) {v : Fin k → ℂ} {δ : ℝ} (hδ_pos : 0 < δ)
    (hδ_dist : ∀ a b : Fin k, a ≠ b → 16 * δ ≤ dist (v a) (v b))
    (hδ_ball : ∀ i : Fin k, closedBall (v i) (4 * δ) ⊆
      ball (c i) (r i) ∩ ball (c ⟨(i.1 + 1) % k, Nat.mod_lt _ hk⟩)
        (r ⟨(i.1 + 1) % k, Nat.mod_lt _ hk⟩))
    (hmod_ne1 : ∀ m : ℤ, modFin hk m ≠ modFin hk (m - 1))
    (hmod_succ_fin : ∀ m : ℤ,
      (⟨((modFin hk (m - 1)).1 + 1) % k, Nat.mod_lt _ hk⟩ : Fin k) = modFin hk m)
    {Γ : ℝ → ℂ} (hper : ∀ s : ℝ, Γ (s + (k : ℝ)) = Γ s)
    {eDir : ℤ → ℂ}
    (hΓ_strictMono : ∀ m : ℤ,
      StrictMonoOn (fun s => inner ℝ (Γ s) (eDir (m - 1) + eDir m))
        (Icc ((m : ℝ) - 3 / 4) ((m : ℝ) + 3 / 4)))
    (hΓ_corner_ball : ∀ (m : ℤ) (s : ℝ), s ∈ Icc ((m : ℝ) - 1 / 4) ((m : ℝ) + 1 / 4) →
      Γ s ∈ closedBall (v (modFin hk (m - 1))) (4 * δ))
    (hΓ_in_block : ∀ (m : ℤ) (s : ℝ), s ∈ Icc (m : ℝ) ((m : ℝ) + 1) →
      Γ s ∈ ball (c (modFin hk m)) (r (modFin hk m))) :
    InjOn Γ (Ico (0:ℝ) (k : ℝ)) := by
  have hk4 : 4 ≤ k := hC.hk
  have hmod_nonadj2 : ∀ m : ℤ,
      Disjoint (ball (c (modFin hk m)) (r (modFin hk m)))
        (ball (c (modFin hk (m + 2))) (r (modFin hk (m + 2)))) := fun m => by
    let a := modFin hk m
    let b := modFin hk (m + 2)
    have hb_val : b.1 = (a.1 + 2) % k := by
      have h1 := modFin_succ hk (m + 1); rw [show m + 1 + 1 = m + 2 by ring] at h1
      have h2 := modFin_succ hk m
      dsimp only [a, b]; rw [h1, h2, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have ha_lt := a.2; have hb_lt := b.2
    have hne : a.1 ≠ b.1 := by
      rw [hb_val]
      by_cases hlt : a.1 + 2 < k
      · rw [Nat.mod_eq_of_lt hlt]; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    have hni : b.1 ≠ (a.1 + 1) % k := by
      rw [hb_val]
      by_cases hlt : a.1 + 2 < k
      · rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        by_cases hlt1 : a.1 + 1 < k
        · rw [Nat.mod_eq_of_lt hlt1]; omega
        · rw [show a.1 + 1 = k by omega, Nat.mod_self]; omega
    have hnj : a.1 ≠ (b.1 + 1) % k := by
      rw [hb_val, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show a.1 + 2 + 1 = a.1 + 3 by ring]
      by_cases hlt : a.1 + 3 < k
      · rw [Nat.mod_eq_of_lt hlt]; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    exact hC.nonadj_disj a b hne hni hnj
  have hΓ_same_block : ∀ a b : ℝ, a < b → ⌊a⌋ = ⌊b⌋ → Γ a ≠ Γ b := by
    intro a b hab hfl heq
    let m : ℤ := ⌊a⌋
    have ha_lo : (m : ℝ) ≤ a := Int.floor_le a
    have hb_hi : b < (m : ℝ) + 1 := by dsimp only [m]; rw [hfl]; exact Int.lt_floor_add_one b
    by_cases h1 : b ≤ (m : ℝ) + 3 / 4
    · have hlt := hΓ_strictMono m ⟨by linarith only [ha_lo], by linarith only [hab, h1]⟩
        ⟨by linarith only [ha_lo, hab], h1⟩ hab
      dsimp only at hlt; rw [heq] at hlt; exact lt_irrefl _ hlt
    · by_cases h2 : (m : ℝ) + 1 / 4 ≤ a
      · have hlt := hΓ_strictMono (m + 1)
          ⟨by push_cast; linarith only [h2], by push_cast; linarith only [hab, hb_hi]⟩
          ⟨by push_cast; linarith only [h2, hab], by push_cast; linarith only [hb_hi]⟩ hab
        dsimp only at hlt; rw [heq] at hlt; exact lt_irrefl _ hlt
      · have hc1 := hΓ_corner_ball m a ⟨by linarith only [ha_lo], by linarith only [h2]⟩
        have hc2 := hΓ_corner_ball (m + 1) b ⟨by push_cast; linarith only [h1], by push_cast; linarith only [hb_hi]⟩
        rw [show m + 1 - 1 = m by ring, ← heq] at hc2
        have htri : dist (v (modFin hk (m - 1))) (v (modFin hk m)) ≤ 8 * δ := by
          have := dist_triangle (v (modFin hk (m - 1))) (Γ a) (v (modFin hk m))
          rw [mem_closedBall] at hc1 hc2; rw [dist_comm (v (modFin hk (m - 1))) (Γ a)] at this
          linarith only [this, hc1, hc2]
        have hsep := hδ_dist (modFin hk (m - 1)) (modFin hk m) (hmod_ne1 m).symm
        linarith only [htri, hsep, hδ_pos]
  have hΓ_adj_block : ∀ a b : ℝ, a < b → ⌊b⌋ = ⌊a⌋ + 1 → Γ a ≠ Γ b := by
    intro a b hab hfl heq
    let m : ℤ := ⌊a⌋
    have ha_lo : (m : ℝ) ≤ a := Int.floor_le a
    have ha_hi : a < (m : ℝ) + 1 := Int.lt_floor_add_one a
    have hb_lo : (m : ℝ) + 1 ≤ b := by
      have := Int.floor_le b; rw [hfl] at this; push_cast at this; exact this
    have hb_hi : b < (m : ℝ) + 2 := by
      have := Int.lt_floor_add_one b; rw [hfl] at this; push_cast at this; linarith only [this]
    by_cases h1 : a < (m : ℝ) + 1 / 4
    · have ha_ball : Γ a ∈ ball (c (modFin hk (m - 1))) (r (modFin hk (m - 1))) :=
        (hδ_ball (modFin hk (m - 1)) (hΓ_corner_ball m a ⟨by linarith only [ha_lo], by linarith only [h1]⟩)).1
      have hb_ball : Γ b ∈ ball (c (modFin hk (m + 1))) (r (modFin hk (m + 1))) :=
        hΓ_in_block (m + 1) b ⟨by push_cast; linarith only [hb_lo], by push_cast; linarith only [hb_hi]⟩
      have hdisj := hmod_nonadj2 (m - 1)
      rw [show m - 1 + 2 = m + 1 by ring] at hdisj
      exact Set.disjoint_left.mp hdisj ha_ball (heq ▸ hb_ball)
    · by_cases h2 : (m : ℝ) + 7 / 4 < b
      · have ha_ball : Γ a ∈ ball (c (modFin hk m)) (r (modFin hk m)) :=
          hΓ_in_block m a ⟨ha_lo, ha_hi.le⟩
        have hb_cb := hΓ_corner_ball (m + 2) b
          ⟨by push_cast; linarith only [h2], by push_cast; linarith only [hb_hi]⟩
        rw [show m + 2 - 1 = m + 1 by ring] at hb_cb
        have hb_ball : Γ b ∈ ball (c (modFin hk (m + 2))) (r (modFin hk (m + 2))) := by
          have h := (hδ_ball (modFin hk (m + 1)) hb_cb).2
          have hfin := hmod_succ_fin (m + 2); rw [show m + 2 - 1 = m + 1 by ring] at hfin
          rwa [hfin] at h
        exact Set.disjoint_left.mp (hmod_nonadj2 m) ha_ball (heq ▸ hb_ball)
      · have hlt := hΓ_strictMono (m + 1)
          ⟨by push_cast; linarith only [h1], by push_cast; linarith only [ha_hi]⟩
          ⟨by push_cast; linarith only [hb_lo], by push_cast; linarith only [h2]⟩ hab
        dsimp only at hlt; rw [heq] at hlt; exact lt_irrefl _ hlt
  have hlt_ne : ∀ s₁ s₂ : ℝ, s₁ ∈ Ico (0:ℝ) (k : ℝ) → s₂ ∈ Ico (0:ℝ) (k : ℝ) → s₁ < s₂ → Γ s₁ ≠ Γ s₂ := by
    intro s₁ s₂ hs₁ hs₂ hlt heq
    let m₁ : ℤ := ⌊s₁⌋
    let m₂ : ℤ := ⌊s₂⌋
    have hm₁0 : 0 ≤ m₁ := Int.floor_nonneg.mpr hs₁.1
    have hm₂_lt : m₂ < (k : ℤ) := Int.floor_lt.mpr (by exact_mod_cast hs₂.2)
    have hm_le : m₁ ≤ m₂ := Int.floor_mono hlt.le
    by_cases hsame : m₁ = m₂
    · exact hΓ_same_block s₁ s₂ hlt hsame heq
    · by_cases hadj : m₂ = m₁ + 1
      · exact hΓ_adj_block s₁ s₂ hlt hadj heq
      · by_cases hwrap : m₁ = 0 ∧ m₂ = (k : ℤ) - 1
        · have hfl' : ⌊s₁ + (k : ℝ)⌋ = ⌊s₂⌋ + 1 := by
            rw [show (k : ℝ) = ((k : ℤ) : ℝ) by norm_cast, Int.floor_add_intCast]
            change m₁ + (k : ℤ) = m₂ + 1; omega
          have hlt' : s₂ < s₁ + (k : ℝ) := by linarith only [hs₁.1, hs₂.2]
          exact hΓ_adj_block s₂ (s₁ + (k : ℝ)) hlt' hfl' (heq.symm.trans (hper s₁).symm)
        · let i₁ : Fin k := ⟨Int.toNat m₁, by omega⟩
          let i₂ : Fin k := ⟨Int.toNat m₂, by omega⟩
          have hi₁ : modFin hk m₁ = i₁ := by
            have hm1_eq : m₁ = ((Int.toNat m₁ : ℕ) : ℤ) := (Int.toNat_of_nonneg hm₁0).symm
            rw [hm1_eq, modFin_ofNat hk _ (by omega)]
          have hi₂ : modFin hk m₂ = i₂ := by
            have hm2_eq : m₂ = ((Int.toNat m₂ : ℕ) : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
            rw [hm2_eq, modFin_ofNat hk _ (by omega)]
          have hb₁ : Γ s₁ ∈ ball (c i₁) (r i₁) := by
            rw [← hi₁]; exact hΓ_in_block m₁ s₁ ⟨Int.floor_le s₁, (Int.lt_floor_add_one s₁).le⟩
          have hb₂ : Γ s₂ ∈ ball (c i₂) (r i₂) := by
            rw [← hi₂]; exact hΓ_in_block m₂ s₂ ⟨Int.floor_le s₂, (Int.lt_floor_add_one s₂).le⟩
          have hne : i₁.1 ≠ i₂.1 := by dsimp [i₁, i₂]; omega
          have hni : i₂.1 ≠ (i₁.1 + 1) % k := by
            dsimp [i₁, i₂]; rw [Nat.mod_eq_of_lt (by omega)]; omega
          have hnj : i₁.1 ≠ (i₂.1 + 1) % k := by
            dsimp [i₁, i₂]
            by_cases hlast : Int.toNat m₂ + 1 < k
            · rw [Nat.mod_eq_of_lt hlast]; omega
            · rw [show Int.toNat m₂ + 1 = k by omega, Nat.mod_self]; omega
          exact Set.disjoint_left.mp (hC.nonadj_disj i₁ i₂ hne hni hnj) hb₁ (heq ▸ hb₂)
  intro s₁ hs₁ s₂ hs₂ heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hlt_ne s₁ s₂ hs₁ hs₂ hlt heq
  · exact hlt_ne s₂ s₁ hs₂ hs₁ hgt heq.symm

/-- **Main smooth polygonal loop theorem from a cyclic ball chain:**
Given `OtherHalfCyclicBallChain k c r` (`k ≥ 4`), builds a `C^∞`, `1`-periodic, injective, immersed
loop `γ : ℝ → ℂ` such that for every `i : Fin k` and every `t ∈ [i / k, (i + 1) / k]`,
`γ t ∈ ball (c i) (r i)`. -/
theorem otherHalf_smooth_loop_of_ball_chain {k : ℕ} {c : Fin k → ℂ} {r : Fin k → ℝ}
    (hC : OtherHalfCyclicBallChain k c r) :
    ∃ γ : ℝ → ℂ,
      ContDiff ℝ ∞ γ ∧
      (∀ t : ℝ, γ (t + 1) = γ t) ∧
      InjOn γ (Ico (0:ℝ) 1) ∧
      (∀ t : ℝ, deriv γ t ≠ 0) ∧
      (∀ i : Fin k, ∀ t ∈ Icc ((i.1 : ℝ) / (k : ℝ)) (((i.1 : ℝ) + 1) / (k : ℝ)),
        γ t ∈ ball (c i) (r i)) := by
  classical
  have hk4 : 4 ≤ k := hC.hk
  have hk : 0 < k := by omega
  have hk_pos : 0 < k := hk
  have hkR_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  obtain ⟨v, hv_in, hv_inj, hv_gp⟩ := otherHalf_cyclic_ball_chain_vertices hC
  -- Choose uniform corner scale `δ > 0` small enough for edge lengths, vertex separation, and ball margins.
  have hmargin : ∀ i : Fin k, ∃ ρ > 0, closedBall (v i) ρ ⊆
      ball (c i) (r i) ∩ ball (c ⟨(i.1 + 1) % k, Nat.mod_lt _ hk_pos⟩)
        (r ⟨(i.1 + 1) % k, Nat.mod_lt _ hk_pos⟩) := fun i => by
    obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.mp (isOpen_ball.inter isOpen_ball) (v i) (hv_in i)
    exact ⟨ρ / 2, half_pos hρ, (closedBall_subset_ball (half_lt_self hρ)).trans hsub⟩
  choose ρm hρm_pos hρm_sub using hmargin
  let distPairs : Finset (Fin k × Fin k) := (Finset.univ ×ˢ Finset.univ).filter fun ij => ij.1 ≠ ij.2
  have hdp_ne : distPairs.Nonempty := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩),
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
      by intro h; exact absurd (congrArg Fin.val h) (by norm_num)⟩⟩
  let dMin : ℝ := distPairs.inf' hdp_ne fun ij => dist (v ij.1) (v ij.2)
  have hdMin_pos : 0 < dMin := by
    rw [Finset.lt_inf'_iff]
    intro ⟨i, j⟩ hij
    exact dist_pos.mpr (hv_inj i j (Finset.mem_filter.mp hij).2)
  have huniv_ne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk_pos⟩, Finset.mem_univ _⟩
  let ρMin : ℝ := Finset.univ.inf' huniv_ne ρm
  have hρMin_pos : 0 < ρMin := (Finset.lt_inf'_iff _).mpr fun i _ => hρm_pos i
  let δ : ℝ := min (dMin / 16) (ρMin / 8)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_dist : ∀ a b : Fin k, a ≠ b → 16 * δ ≤ dist (v a) (v b) := fun a b hab => by
    have h1 : dMin ≤ dist (v a) (v b) :=
      Finset.inf'_le (s := distPairs) (b := (a, b)) (fun ij : Fin k × Fin k => dist (v ij.1) (v ij.2))
        (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ a, Finset.mem_univ b⟩, hab⟩)
    have h2 : δ ≤ dMin / 16 := min_le_left _ _
    linarith
  have hδ_ball : ∀ i : Fin k, closedBall (v i) (4 * δ) ⊆
      ball (c i) (r i) ∩ ball (c ⟨(i.1 + 1) % k, Nat.mod_lt _ hk_pos⟩)
        (r ⟨(i.1 + 1) % k, Nat.mod_lt _ hk_pos⟩) := fun i => by
    have h1 : ρMin ≤ ρm i := Finset.inf'_le (f := ρm) (Finset.mem_univ i)
    have h2 : δ ≤ ρMin / 8 := min_le_right _ _
    exact (closedBall_subset_closedBall (by linarith)).trans (hρm_sub i)
  -- Helper: adjacent `modFin` indices are distinct (`k ≥ 4`).
  have hmod_ne1 : ∀ m : ℤ, modFin hk m ≠ modFin hk (m - 1) := fun m h => by
    have h1 := modFin_succ hk (m - 1)
    rw [sub_add_cancel] at h1
    have h2 : (modFin hk (m - 1)).1 = ((modFin hk (m - 1)).1 + 1) % k := (congrArg Fin.val h).symm.trans h1
    have hlt := (modFin hk (m - 1)).2
    by_cases hlast : (modFin hk (m - 1)).1 + 1 < k
    · rw [Nat.mod_eq_of_lt hlast] at h2; omega
    · rw [show (modFin hk (m - 1)).1 + 1 = k by omega, Nat.mod_self] at h2; omega
  have hmod_ne2 : ∀ m : ℤ, modFin hk m ≠ modFin hk (m - 2) := fun m h => by
    have h1 := modFin_succ hk (m - 1); rw [sub_add_cancel] at h1
    have h2 := modFin_succ hk (m - 2); rw [show m - 2 + 1 = m - 1 by ring] at h2
    have h3 : (modFin hk (m - 2)).1 = (((modFin hk (m - 2)).1 + 1) % k + 1) % k :=
      (congrArg Fin.val h).symm.trans (h1.trans (by rw [h2]))
    have hlt := (modFin hk (m - 2)).2
    have hmod2 : (((modFin hk (m - 2)).1 + 1) % k + 1) % k = ((modFin hk (m - 2)).1 + 2) % k := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hmod2] at h3
    by_cases hlt2 : (modFin hk (m - 2)).1 + 2 < k
    · rw [Nat.mod_eq_of_lt hlt2] at h3; omega
    · have : ((modFin hk (m - 2)).1 + 2) % k = (modFin hk (m - 2)).1 + 2 - k := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [this] at h3; omega
  have hLrem_ge : ∀ m : ℤ, 2 * δ ≤ ‖v (modFin hk m) - v (modFin hk (m - 1))‖ -
      δ * (otherHalfCornerCB + otherHalfCornerCA) := fun m => by
    have h1 : 16 * δ ≤ ‖v (modFin hk m) - v (modFin hk (m - 1))‖ := by
      rw [← dist_eq_norm]; exact hδ_dist _ _ (hmod_ne1 m)
    obtain ⟨hCA, hCB⟩ := otherHalfCornerC_bounds
    have hsum : δ * (otherHalfCornerCB + otherHalfCornerCA) ≤ 4 * δ := by
      have := mul_le_mul_of_nonneg_left (show otherHalfCornerCB + otherHalfCornerCA ≤ 4 by linarith [hCA.2, hCB.2]) hδ_pos.le
      linarith
    linarith
  let Γ : ℝ → ℂ := otherHalfPolyLoopRaw hk v δ
  let eDir : ℤ → ℂ := fun m =>
    (v (modFin hk m) - v (modFin hk (m - 1))) / (‖v (modFin hk m) - v (modFin hk (m - 1))‖ : ℂ)
  have heDir_norm : ∀ m : ℤ, ‖eDir m‖ = 1 := fun m => by
    dsimp only [eDir]
    have hne : ‖v (modFin hk m) - v (modFin hk (m - 1))‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hv_inj _ _ (hmod_ne1 m)))
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self hne]
  have hmod_ne12 : ∀ m : ℤ, modFin hk (m - 1) ≠ modFin hk (m - 2) := fun m => by
    rw [show m - 2 = m - 1 - 1 by ring]; exact hmod_ne1 (m - 1)
  have heDir_not_anti : ∀ m : ℤ, eDir (m - 1) + eDir m ≠ 0 := fun m => by
    have hgp := hv_gp (modFin hk (m - 2)) (modFin hk (m - 1)) (modFin hk m)
      (hmod_ne12 m).symm (hmod_ne1 m).symm (hmod_ne2 m).symm
    have h3 := (otherHalfCross_ne_zero_implies_not_antiparallel hgp).2.2
    have hrew : m - 1 - 1 = m - 2 := by ring
    dsimp only [eDir]; rwa [hrew]
  -- Smoothness and nonvanishing derivative of `Γ` everywhere on `ℝ`!
  have hΓ_smooth : ContDiff ℝ ∞ Γ := by
    rw [contDiff_iff_contDiffAt]
    intro s
    let m : ℤ := ⌊s⌋
    have hm_le : (m : ℝ) ≤ s := Int.floor_le s
    have hm_lt : s < (m : ℝ) + 1 := Int.lt_floor_add_one s
    by_cases h1 : s < (m : ℝ) + 5 / 16
    · have hne : v (modFin hk (m - 1)) ≠ v (modFin hk (m - 2)) := hv_inj _ _ (hmod_ne12 m)
      have hev : Γ =ᶠ[𝓝 s] fun x =>
          otherHalfCornerCurve (v (modFin hk (m - 1))) (eDir (m - 1)) (eDir m) δ (4 * (x - (m : ℝ))) := by
        filter_upwards [Ioo_mem_nhds (by linarith : (m : ℝ) - 3 / 8 < s) (by linarith : s < (m : ℝ) + 3 / 8)] with x hx
        have hrew : m - 1 - 1 = m - 2 := by ring
        dsimp only [Γ, eDir]; rw [hrew]
        exact otherHalfPolyLoopRaw_eq_corner hk v hx.1 hx.2 hne
      exact ((otherHalfCornerCurve_contDiff _ _ _ _).comp
        (contDiff_const.mul (contDiff_id.sub contDiff_const))).contDiffAt.congr_of_eventuallyEq hev
    · by_cases h2 : s < (m : ℝ) + 11 / 16
      · have hev : Γ =ᶠ[𝓝 s] fun x =>
            (v (modFin hk (m - 1)) + (δ * otherHalfCornerCB) • eDir m) +
              (otherHalfEdgeReparam (2 * δ)
                (‖v (modFin hk m) - v (modFin hk (m - 1))‖ - δ * (otherHalfCornerCB + otherHalfCornerCA))
                (2 * (x - (m : ℝ)) - 1 / 2)) • eDir m := by
          filter_upwards [Ioo_mem_nhds (by linarith : (m : ℝ) + 1 / 4 < s) (by linarith : s < (m : ℝ) + 3 / 4)] with x hx
          exact otherHalfPolyLoopRaw_eq_edge hk v hx.1 hx.2
        exact (contDiff_const.add
          (((otherHalfEdgeReparam_contDiff _ _).comp
            ((contDiff_const.mul (contDiff_id.sub contDiff_const)).sub contDiff_const)).smul contDiff_const)).contDiffAt.congr_of_eventuallyEq hev
      · have hne : v (modFin hk m) ≠ v (modFin hk (m - 1)) := hv_inj _ _ (hmod_ne1 m)
        have hev : Γ =ᶠ[𝓝 s] fun x =>
            otherHalfCornerCurve (v (modFin hk m)) (eDir m) (eDir (m + 1)) δ (4 * (x - ((m + 1 : ℤ) : ℝ))) := by
          filter_upwards [Ioo_mem_nhds (by push_cast; linarith : ((m + 1 : ℤ) : ℝ) - 3 / 8 < s)
            (by push_cast; linarith : s < ((m + 1 : ℤ) : ℝ) + 3 / 8)] with x hx
          have h1' : m + 1 - 1 = m := by ring
          have h2' : m + 1 - 2 = m - 1 := by ring
          have h := otherHalfPolyLoopRaw_eq_corner hk v (δ := δ) (m := m + 1) hx.1 hx.2 (by rw [h1', h2']; exact hne)
          dsimp only [Γ, eDir]; simp only [h1', h2'] at h ⊢
          exact h
        exact ((otherHalfCornerCurve_contDiff _ _ _ _).comp
          (contDiff_const.mul (contDiff_id.sub contDiff_const))).contDiffAt.congr_of_eventuallyEq hev
  -- Positive bisector derivative on EVERY open length-`3/2` window `(m - 3/4, m + 3/4)` around `m : ℤ`!
  have hΓ_bisector_deriv : ∀ (m : ℤ) (s : ℝ), s ∈ Ioo ((m : ℝ) - 3 / 4) ((m : ℝ) + 3 / 4) →
      0 < inner ℝ (deriv Γ s) (eDir (m - 1) + eDir m) := by
    intro m s hs
    have hpos_ip : 0 < 1 + inner ℝ (eDir (m - 1)) (eDir m) := by
      have hsq : 0 < ‖eDir (m - 1) + eDir m‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (heDir_not_anti m))
      rw [norm_add_sq_real, heDir_norm (m - 1), heDir_norm m] at hsq; linarith
    have hip1 : inner ℝ (eDir (m - 1)) (eDir (m - 1) + eDir m) = 1 + inner ℝ (eDir (m - 1)) (eDir m) := by
      rw [inner_add_right, real_inner_self_eq_norm_sq, heDir_norm (m - 1)]; ring
    have hip2 : inner ℝ (eDir m) (eDir (m - 1) + eDir m) = 1 + inner ℝ (eDir (m - 1)) (eDir m) := by
      rw [inner_add_right, real_inner_self_eq_norm_sq, heDir_norm m, real_inner_comm]; ring
    by_cases hmid : (m : ℝ) - 5 / 16 < s ∧ s < (m : ℝ) + 5 / 16
    · have hne : v (modFin hk (m - 1)) ≠ v (modFin hk (m - 2)) := hv_inj _ _ (hmod_ne12 m)
      have hev : Γ =ᶠ[𝓝 s] fun x =>
          otherHalfCornerCurve (v (modFin hk (m - 1))) (eDir (m - 1)) (eDir m) δ (4 * (x - (m : ℝ))) := by
        filter_upwards [Ioo_mem_nhds (by linarith : (m : ℝ) - 3 / 8 < s) (by linarith : s < (m : ℝ) + 3 / 8)] with x hx
        have hrew : m - 1 - 1 = m - 2 := by ring
        dsimp only [Γ, eDir]; rw [hrew]
        exact otherHalfPolyLoopRaw_eq_corner hk v hx.1 hx.2 hne
      have hd1 : HasDerivAt (fun x => otherHalfCornerCurve (v (modFin hk (m - 1))) (eDir (m - 1)) (eDir m) δ (4 * (x - (m : ℝ))))
          ((4 : ℝ) • deriv (otherHalfCornerCurve (v (modFin hk (m - 1))) (eDir (m - 1)) (eDir m) δ) (4 * (s - (m : ℝ)))) s := by
        have ha : HasDerivAt (fun x : ℝ => 4 * (x - (m : ℝ))) 4 s := by
          simpa using ((hasDerivAt_id s).sub_const (m : ℝ)).const_mul 4
        have hc := otherHalfCornerCurve_hasDerivAt (v (modFin hk (m - 1))) (eDir (m - 1)) (eDir m) δ (4 * (s - (m : ℝ)))
        rw [← hc.deriv] at hc
        exact hc.scomp s ha
      rw [hev.deriv_eq, hd1.deriv, real_inner_smul_left]
      exact mul_pos (by norm_num)
        (otherHalfCornerCurve_bisector_deriv hδ_pos (heDir_norm (m - 1)) (heDir_norm m) (heDir_not_anti m) _)
    · by_cases hleft : s ≤ (m : ℝ) - 5 / 16
      · set Lprev : ℝ := ‖v (modFin hk (m - 1)) - v (modFin hk (m - 2))‖ -
            δ * (otherHalfCornerCB + otherHalfCornerCA)
        have hrew : m - 1 - 1 = m - 2 := by ring
        have hev : Γ =ᶠ[𝓝 s] fun x =>
            (v (modFin hk (m - 2)) + (δ * otherHalfCornerCB) • eDir (m - 1)) +
              (otherHalfEdgeReparam (2 * δ) Lprev (2 * (x - ((m - 1 : ℤ) : ℝ)) - 1 / 2)) • eDir (m - 1) := by
          filter_upwards [Ioo_mem_nhds (by push_cast; linarith [hs.1] : ((m - 1 : ℤ) : ℝ) + 1 / 4 < s)
            (by push_cast; linarith : s < ((m - 1 : ℤ) : ℝ) + 3 / 4)] with x hx
          have h := otherHalfPolyLoopRaw_eq_edge hk v (δ := δ) (m := m - 1) hx.1 hx.2
          dsimp only [Γ, eDir, Lprev] at h ⊢
          simp only [hrew] at h ⊢
          exact h
        have ha : HasDerivAt (fun x : ℝ => 2 * (x - ((m - 1 : ℤ) : ℝ)) - 1 / 2) 2 s := by
          simpa using (((hasDerivAt_id s).sub_const ((m - 1 : ℤ) : ℝ)).const_mul 2).sub_const (1 / 2 : ℝ)
        have hr := otherHalfEdgeReparam_hasDerivAt (2 * δ) Lprev (2 * (s - ((m - 1 : ℤ) : ℝ)) - 1 / 2)
        rw [← hr.deriv] at hr
        have hd1 : HasDerivAt (fun x =>
            (v (modFin hk (m - 2)) + (δ * otherHalfCornerCB) • eDir (m - 1)) +
              (otherHalfEdgeReparam (2 * δ) Lprev (2 * (x - ((m - 1 : ℤ) : ℝ)) - 1 / 2)) • eDir (m - 1))
            ((deriv (otherHalfEdgeReparam (2 * δ) Lprev) (2 * (s - ((m - 1 : ℤ) : ℝ)) - 1 / 2) * 2) • eDir (m - 1)) s :=
          ((hr.comp s ha).smul_const (eDir (m - 1))).const_add _
        have hLge : 2 * δ ≤ Lprev := by
          have h1 := hLrem_ge (m - 1)
          rwa [hrew] at h1
        have hsp_pos : 0 < deriv (otherHalfEdgeReparam (2 * δ) Lprev) (2 * (s - ((m - 1 : ℤ) : ℝ)) - 1 / 2) * 2 := by
          have := otherHalfEdgeReparam_deriv_ge hLge (2 * (s - ((m - 1 : ℤ) : ℝ)) - 1 / 2)
          linarith
        rw [hev.deriv_eq, hd1.deriv, real_inner_smul_left, hip1]
        exact mul_pos hsp_pos hpos_ip
      · have hright : (m : ℝ) + 5 / 16 ≤ s := by
          push Not at hmid hleft
          exact hmid hleft
        set Lcur : ℝ := ‖v (modFin hk m) - v (modFin hk (m - 1))‖ -
            δ * (otherHalfCornerCB + otherHalfCornerCA)
        have hev : Γ =ᶠ[𝓝 s] fun x =>
            (v (modFin hk (m - 1)) + (δ * otherHalfCornerCB) • eDir m) +
              (otherHalfEdgeReparam (2 * δ) Lcur (2 * (x - (m : ℝ)) - 1 / 2)) • eDir m := by
          filter_upwards [Ioo_mem_nhds (by linarith : (m : ℝ) + 1 / 4 < s)
            (by linarith [hs.2] : s < (m : ℝ) + 3 / 4)] with x hx
          exact otherHalfPolyLoopRaw_eq_edge hk v hx.1 hx.2
        have ha : HasDerivAt (fun x : ℝ => 2 * (x - (m : ℝ)) - 1 / 2) 2 s := by
          simpa using (((hasDerivAt_id s).sub_const (m : ℝ)).const_mul 2).sub_const (1 / 2 : ℝ)
        have hr := otherHalfEdgeReparam_hasDerivAt (2 * δ) Lcur (2 * (s - (m : ℝ)) - 1 / 2)
        rw [← hr.deriv] at hr
        have hd1 : HasDerivAt (fun x =>
            (v (modFin hk (m - 1)) + (δ * otherHalfCornerCB) • eDir m) +
              (otherHalfEdgeReparam (2 * δ) Lcur (2 * (x - (m : ℝ)) - 1 / 2)) • eDir m)
            ((deriv (otherHalfEdgeReparam (2 * δ) Lcur) (2 * (s - (m : ℝ)) - 1 / 2) * 2) • eDir m) s :=
          ((hr.comp s ha).smul_const (eDir m)).const_add _
        have hsp_pos : 0 < deriv (otherHalfEdgeReparam (2 * δ) Lcur) (2 * (s - (m : ℝ)) - 1 / 2) * 2 := by
          have := otherHalfEdgeReparam_deriv_ge (hLrem_ge m) (2 * (s - (m : ℝ)) - 1 / 2)
          linarith
        rw [hev.deriv_eq, hd1.deriv, real_inner_smul_left, hip2]
        exact mul_pos hsp_pos hpos_ip
  -- Strict monotonicity of the bisector projection on every closed length-`3/2` window `[m - 3/4, m + 3/4]`.
  have hΓ_strictMono : ∀ m : ℤ,
      StrictMonoOn (fun s => inner ℝ (Γ s) (eDir (m - 1) + eDir m))
        (Icc ((m : ℝ) - 3 / 4) ((m : ℝ) + 3 / 4)) := fun m => by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (hΓ_smooth.continuous.inner continuous_const).continuousOn ?_
    intro x hx
    rw [interior_Icc] at hx
    have hdiff : HasDerivAt Γ (deriv Γ x) x := (hΓ_smooth.differentiable (by simp) x).hasDerivAt
    have hd : HasDerivAt (fun s => inner ℝ (Γ s) (eDir (m - 1) + eDir m))
        (inner ℝ (deriv Γ x) (eDir (m - 1) + eDir m)) x := by
      have h1 := (innerSL ℝ (eDir (m - 1) + eDir m)).hasFDerivAt.comp_hasDerivAt x hdiff
      simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm] using h1
    rw [hd.deriv]
    exact hΓ_bisector_deriv m x hx
  -- Nonvanishing velocity everywhere on `ℝ`.
  have hΓ_deriv_ne : ∀ s : ℝ, deriv Γ s ≠ 0 := fun s h0 => by
    let m : ℤ := ⌊s⌋
    have hm_le : (m : ℝ) ≤ s := Int.floor_le s
    have hm_lt : s < (m : ℝ) + 1 := Int.lt_floor_add_one s
    by_cases hlt : s < (m : ℝ) + 3 / 4
    · have hpos := hΓ_bisector_deriv m s ⟨by linarith, hlt⟩
      rw [h0, inner_zero_left] at hpos; exact lt_irrefl 0 hpos
    · have hpos := hΓ_bisector_deriv (m + 1) s ⟨by push_cast; linarith, by push_cast; linarith⟩
      rw [h0, inner_zero_left] at hpos; exact lt_irrefl 0 hpos
  -- Corner-ball localization on `[m - 1/4, m + 1/4]` and per-ball containment on `[m, m + 1]`.
  have hΓ_corner_ball : ∀ (m : ℤ) (s : ℝ), s ∈ Icc ((m : ℝ) - 1 / 4) ((m : ℝ) + 1 / 4) →
      Γ s ∈ closedBall (v (modFin hk (m - 1))) (4 * δ) := by
    intro m s hs
    have hne : v (modFin hk (m - 1)) ≠ v (modFin hk (m - 2)) := hv_inj _ _ (hmod_ne12 m)
    have heq := otherHalfPolyLoopRaw_eq_corner hk v (δ := δ) (m := m) (s := s)
      (by linarith [hs.1]) (by linarith [hs.2]) hne
    have hrew : m - 1 - 1 = m - 2 := by ring
    change otherHalfPolyLoopRaw hk v δ s ∈ _
    rw [heq, mem_closedBall, dist_eq_norm]
    have hnorm1 : ‖(v (modFin hk (m - 1)) - v (modFin hk (m - 2))) /
        (‖v (modFin hk (m - 1)) - v (modFin hk (m - 2))‖ : ℂ)‖ = 1 := by
      have := heDir_norm (m - 1); dsimp only [eDir] at this; rwa [hrew] at this
    exact otherHalfCornerCurve_dist_le hδ_pos.le hnorm1 (heDir_norm m) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hmod_succ_fin : ∀ m : ℤ,
      (⟨((modFin hk (m - 1)).1 + 1) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) = modFin hk m := fun m => by
    apply Fin.ext
    have h := modFin_succ hk (m - 1); rw [sub_add_cancel] at h
    exact h.symm
  have hΓ_in_block : ∀ (m : ℤ) (s : ℝ), s ∈ Icc (m : ℝ) ((m : ℝ) + 1) →
      Γ s ∈ ball (c (modFin hk m)) (r (modFin hk m)) := by
    intro m s hs
    by_cases h1 : s ≤ (m : ℝ) + 1 / 4
    · have hc := hδ_ball (modFin hk (m - 1)) (hΓ_corner_ball m s ⟨by linarith [hs.1], h1⟩)
      have hsub := hc.2
      rwa [hmod_succ_fin m] at hsub
    · by_cases h2 : s ≤ (m : ℝ) + 3 / 4
      · -- Edge segment `[m + 1/4, m + 3/4]` is a convex combination of `v (modFin (m - 1))` and `v (modFin m)`!
        have hfl : ⌊s⌋ = m := Int.floor_eq_iff.mpr ⟨hs.1, by linarith⟩
        set pPrev := v (modFin hk (m - 1))
        set pNext := v (modFin hk m)
        set eCur := eDir m
        set Lrem := ‖pNext - pPrev‖ - δ * (otherHalfCornerCB + otherHalfCornerCA)
        set τ : ℝ := 2 * (s - (m : ℝ)) - 1 / 2
        have hτ01 : τ ∈ Icc (0:ℝ) 1 := ⟨by dsimp [τ]; linarith, by dsimp [τ]; linarith⟩
        have hΓ_eq : Γ s = (pPrev + (δ * otherHalfCornerCB) • eCur) +
            (otherHalfEdgeReparam (2 * δ) Lrem τ) • eCur := by
          dsimp only [Γ]; unfold otherHalfPolyLoopRaw; simp only [hfl]
          split_ifs with ha hb
          · linarith
          · rfl
          · linarith
        have hmono : Monotone (otherHalfEdgeReparam (2 * δ) Lrem) :=
          (strictMono_of_deriv_pos fun x => by
            have := otherHalfEdgeReparam_deriv_ge (hLrem_ge m) x; linarith).monotone
        have hrep_lo : 0 ≤ otherHalfEdgeReparam (2 * δ) Lrem τ := by
          have h0 : otherHalfEdgeReparam (2 * δ) Lrem 0 = 0 := by
            rw [otherHalfEdgeReparam_left (by norm_num)]; ring
          rw [← h0]; exact hmono hτ01.1
        have hrep_hi : otherHalfEdgeReparam (2 * δ) Lrem τ ≤ Lrem := calc
          otherHalfEdgeReparam (2 * δ) Lrem τ ≤ otherHalfEdgeReparam (2 * δ) Lrem 1 := hmono hτ01.2
          _ = Lrem := by rw [otherHalfEdgeReparam_right (by norm_num)]; ring
        have hlen_pos : 0 < ‖pNext - pPrev‖ :=
          norm_pos_iff.mpr (sub_ne_zero.mpr (hv_inj _ _ (hmod_ne1 m)))
        obtain ⟨hCA, hCB⟩ := otherHalfCornerC_bounds
        set t_cvx : ℝ := (δ * otherHalfCornerCB + otherHalfEdgeReparam (2 * δ) Lrem τ) / ‖pNext - pPrev‖
        have ht0 : 0 ≤ t_cvx := div_nonneg (by nlinarith [hCB.1]) hlen_pos.le
        have ht1 : t_cvx ≤ 1 := (div_le_one hlen_pos).mpr (by dsimp [Lrem] at hrep_hi; nlinarith [hCA.1])
        have hcomb : Γ s = (1 - t_cvx) • pPrev + t_cvx • pNext := by
          rw [hΓ_eq]
          have hveq : (‖pNext - pPrev‖ : ℝ) • eCur = pNext - pPrev := by
            dsimp only [eCur, eDir, pPrev, pNext]
            rw [Complex.real_smul, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hlen_pos.ne')]
          have hmul : δ * otherHalfCornerCB + otherHalfEdgeReparam (2 * δ) Lrem τ =
              t_cvx * ‖pNext - pPrev‖ := by
            dsimp only [t_cvx]; field_simp [hlen_pos.ne']
          rw [add_assoc, ← add_smul, hmul, mul_smul, hveq]
          rw [sub_smul, one_smul, smul_sub]
          abel
        have hpPrev_in : pPrev ∈ ball (c (modFin hk m)) (r (modFin hk m)) := by
          have h := (hv_in (modFin hk (m - 1))).2
          rwa [hmod_succ_fin m] at h
        have hpNext_in : pNext ∈ ball (c (modFin hk m)) (r (modFin hk m)) := (hv_in (modFin hk m)).1
        rw [hcomb]
        exact (convex_ball (c (modFin hk m)) (r (modFin hk m))) hpPrev_in hpNext_in (by linarith) ht0 (by ring)
      · have hcb := hΓ_corner_ball (m + 1) s ⟨by push_cast; linarith, by push_cast; linarith [hs.2]⟩
        rw [show m + 1 - 1 = m by ring] at hcb
        exact (hδ_ball (modFin hk m) hcb).1
  -- Global injectivity of `Γ` on `[0, k)`.
  have hΓ_inj : InjOn Γ (Ico (0:ℝ) (k : ℝ)) :=
    otherHalfPolyLoop_inj hk hC hδ_pos hδ_dist hδ_ball hmod_ne1 hmod_succ_fin
      (otherHalfPolyLoopRaw_periodic hk v δ) hΓ_strictMono hΓ_corner_ball hΓ_in_block
  -- Rescale `γ t := Γ (k * t)` to period `1`!
  let γ : ℝ → ℂ := fun t => Γ ((k : ℝ) * t)
  refine ⟨γ, ?_, ?_, ?_, ?_, ?_⟩
  · exact hΓ_smooth.comp (contDiff_const.mul contDiff_id)
  · intro t; dsimp only [γ]
    rw [mul_add, mul_one]; exact otherHalfPolyLoopRaw_periodic hk v δ ((k : ℝ) * t)
  · intro t₁ ht₁ t₂ ht₂ heq
    have hs₁ : (k : ℝ) * t₁ ∈ Ico (0:ℝ) (k : ℝ) := ⟨mul_nonneg hkR_pos.le ht₁.1, by nlinarith [ht₁.2]⟩
    have hs₂ : (k : ℝ) * t₂ ∈ Ico (0:ℝ) (k : ℝ) := ⟨mul_nonneg hkR_pos.le ht₂.1, by nlinarith [ht₂.2]⟩
    exact mul_left_cancel₀ hkR_pos.ne' (hΓ_inj hs₁ hs₂ heq)
  · intro t
    have ha : HasDerivAt (fun x : ℝ => (k : ℝ) * x) (k : ℝ) t := by
      simpa using (hasDerivAt_id t).const_mul (k : ℝ)
    have hd : HasDerivAt γ ((k : ℝ) • deriv Γ ((k : ℝ) * t)) t :=
      ((hΓ_smooth.differentiable (by simp) ((k : ℝ) * t)).hasDerivAt).scomp t ha
    rw [hd.deriv]
    exact smul_ne_zero hkR_pos.ne' (hΓ_deriv_ne _)
  · intro i t ht
    have hmul : (k : ℝ) * t ∈ Icc (i.1 : ℝ) ((i.1 : ℝ) + 1) := by
      have h1 : (i.1 : ℝ) ≤ (k : ℝ) * t := by
        have := (div_le_iff₀ hkR_pos).mp ht.1; linarith
      have h2 : (k : ℝ) * t ≤ (i.1 : ℝ) + 1 := by
        have := (le_div_iff₀ hkR_pos).mp ht.2; linarith
      exact ⟨h1, h2⟩
    have h := hΓ_in_block (i.1 : ℤ) ((k : ℝ) * t) (by exact_mod_cast hmul)
    rwa [modFin_ofNat hk i.1 i.2] at h

/-! ### 2. 4-Region Smooth Embedded Loop Theorem (for Theorem 1.4 / Lemma B) -/

/-- **Main 4-region smooth loop theorem (`cm3-case-i-and-ii13b.md` §1.4 step 3):**
Given four open sets `W₁, W₂, U_in, U_out ⊆ ℂ` with `Disjoint (closure W₁) (closure W₂)`,
`Disjoint (closure U_in) (closure U_out)`, `W₁, W₂` preconnected, and paths inside `U_in` (from
`W₁ ∩ U_in` to `W₂ ∩ U_in`) and `U_out` (from `W₂ ∩ U_out` to `W₁ ∩ U_out`), constructs a
`C^∞`, `1`-periodic, injective, immersed loop `γ : ℝ → ℂ` and `0 < t₁ < t₂ < t₃ < 1` mapping:
* `[0, t₁]` into `W₁`,
* `[t₁, t₂]` into `U_in`,
* `[t₂, t₃]` into `W₂`,
* `[t₃, 1]` into `U_out`,
hence `γ t ∈ W₁ ∪ U_in ∪ W₂ ∪ U_out` for EVERY `t ∈ ℝ`! -/
theorem otherHalf_four_region_smooth_loop
    {W₁ W₂ U_in U_out : Set ℂ}
    (hW₁_open : IsOpen W₁) (hW₂_open : IsOpen W₂)
    (hUin_open : IsOpen U_in) (hUout_open : IsOpen U_out)
    (hW₁_conn : IsPreconnected W₁) (hW₂_conn : IsPreconnected W₂)
    (hW_disj : Disjoint (closure W₁) (closure W₂))
    (hU_disj : Disjoint (closure U_in) (closure U_out))
    {b₁ b₂ a₁ a₂ : ℂ}
    (hb₁ : b₁ ∈ W₁ ∩ U_in) (hb₂ : b₂ ∈ W₂ ∩ U_in)
    (hconn_in : b₂ ∈ connectedComponentIn U_in b₁)
    (ha₁ : a₁ ∈ W₁ ∩ U_out) (ha₂ : a₂ ∈ W₂ ∩ U_out)
    (hconn_out : a₁ ∈ connectedComponentIn U_out a₂) :
    ∃ (γ : ℝ → ℂ) (t₁ t₂ t₃ : ℝ),
      0 < t₁ ∧ t₁ < t₂ ∧ t₂ < t₃ ∧ t₃ < 1 ∧
      ContDiff ℝ ∞ γ ∧
      (∀ t : ℝ, γ (t + 1) = γ t) ∧
      InjOn γ (Ico (0:ℝ) 1) ∧
      (∀ t : ℝ, deriv γ t ≠ 0) ∧
      (∀ t ∈ Icc (0:ℝ) t₁, γ t ∈ W₁) ∧
      (∀ t ∈ Icc t₁ t₂, γ t ∈ U_in) ∧
      (∀ t ∈ Icc t₂ t₃, γ t ∈ W₂) ∧
      (∀ t ∈ Icc t₃ 1, γ t ∈ U_out) ∧
      (∀ t : ℝ, γ t ∈ W₁ ∪ U_in ∪ W₂ ∪ U_out) := by
  obtain ⟨k, n₁, n₂, n₃, c, r, hn₁, hn₂, hn₃, hk, hC, hsub1, hsub2, hsub3, hsub4⟩ :=
    otherHalf_four_region_cyclic_ball_chain hW₁_open hUin_open hW₂_open hUout_open
      hW_disj hU_disj hW₁_conn hW₂_conn hb₁ hb₂ hconn_in ha₁ ha₂ hconn_out
  obtain ⟨γ, hγ_sm, hγ_per, hγ_inj, hγ_imm, hγ_ball⟩ := otherHalf_smooth_loop_of_ball_chain hC
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  let t₁ : ℝ := (n₁ : ℝ) / (k : ℝ)
  let t₂ : ℝ := (n₂ : ℝ) / (k : ℝ)
  let t₃ : ℝ := (n₃ : ℝ) / (k : ℝ)
  have hblock : ∀ (lo hi : ℕ), lo < hi → hi ≤ k →
      ∀ t ∈ Icc ((lo : ℝ) / (k : ℝ)) ((hi : ℝ) / (k : ℝ)),
      ∃ i : Fin k, lo ≤ i.1 ∧ i.1 < hi ∧ γ t ∈ ball (c i) (r i) := by
    intro lo hi hlohi hhik t ht
    have hlo_le : (lo : ℝ) ≤ (k : ℝ) * t := by
      have := (div_le_iff₀ hk_pos).mp ht.1; linarith
    have hhi_ge : (k : ℝ) * t ≤ (hi : ℝ) := by
      have := (le_div_iff₀ hk_pos).mp ht.2; linarith
    let idx : ℕ := min (hi - 1) ⌊(k : ℝ) * t⌋₊
    have hidx_lo : lo ≤ idx := le_min (by omega) (Nat.le_floor hlo_le)
    have hidx_lt : idx < hi := lt_of_le_of_lt (min_le_left _ _) (by omega)
    let i : Fin k := ⟨idx, by omega⟩
    refine ⟨i, hidx_lo, hidx_lt, hγ_ball i t ⟨?_, ?_⟩⟩
    · rw [div_le_iff₀ hk_pos]
      have h1 : (idx : ℝ) ≤ (⌊(k : ℝ) * t⌋₊ : ℝ) := by exact_mod_cast min_le_right (hi - 1) _
      have hkt_nn : 0 ≤ (k : ℝ) * t :=
        mul_nonneg hk_pos.le ((div_nonneg (Nat.cast_nonneg lo) hk_pos.le).trans ht.1)
      have h2 : (⌊(k : ℝ) * t⌋₊ : ℝ) ≤ (k : ℝ) * t := Nat.floor_le hkt_nn
      linarith
    · rw [le_div_iff₀ hk_pos]
      by_cases hcap : ⌊(k : ℝ) * t⌋₊ ≤ hi - 1
      · have hidx_eq : idx = ⌊(k : ℝ) * t⌋₊ := min_eq_right hcap
        have hlt : (k : ℝ) * t < (⌊(k : ℝ) * t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
        change t * (k : ℝ) ≤ (idx : ℝ) + 1
        rw [hidx_eq]; linarith
      · have hidx_eq : idx = hi - 1 := min_eq_left (by omega)
        have h1 : (idx : ℝ) + 1 = (hi : ℝ) := by rw [hidx_eq]; exact_mod_cast Nat.sub_add_cancel (by omega)
        change t * (k : ℝ) ≤ (idx : ℝ) + 1
        rw [h1]; linarith
  have hW1 : ∀ t ∈ Icc (0:ℝ) t₁, γ t ∈ W₁ := fun t ht => by
    have ht' : t ∈ Icc ((0 : ℕ) / (k : ℝ)) ((n₁ : ℝ) / (k : ℝ)) := by simpa [t₁] using ht
    obtain ⟨i, -, hi, hball⟩ := hblock 0 n₁ (by omega) (by omega) t ht'
    exact hsub1 i hi hball
  have hUin : ∀ t ∈ Icc t₁ t₂, γ t ∈ U_in := fun t ht => by
    obtain ⟨i, h1, h2, hball⟩ := hblock n₁ n₂ (by omega) (by omega) t ht
    exact hsub2 i h1 h2 hball
  have hW2 : ∀ t ∈ Icc t₂ t₃, γ t ∈ W₂ := fun t ht => by
    obtain ⟨i, h1, h2, hball⟩ := hblock n₂ n₃ (by omega) (by omega) t ht
    exact hsub3 i h1 h2 hball
  have hUout : ∀ t ∈ Icc t₃ 1, γ t ∈ U_out := fun t ht => by
    have ht' : t ∈ Icc ((n₃ : ℝ) / (k : ℝ)) ((k : ℝ) / (k : ℝ)) := by
      simpa [t₃, div_self hk_pos.ne'] using ht
    obtain ⟨i, h1, -, hball⟩ := hblock n₃ k (by omega) le_rfl t ht'
    exact hsub4 i h1 hball
  have hall : ∀ t : ℝ, γ t ∈ W₁ ∪ U_in ∪ W₂ ∪ U_out := fun t => by
    have hperN : ∀ n : ℕ, ∀ x : ℝ, γ (x + (n : ℝ)) = γ x := fun n => by
      induction n with
      | zero => intro x; simp
      | succ n ih => intro x; push_cast; rw [show x + ((n : ℝ) + 1) = (x + (n : ℝ)) + 1 by ring, hγ_per, ih]
    have hperZ : ∀ n : ℤ, ∀ x : ℝ, γ (x + (n : ℝ)) = γ x := fun n x => by
      rcases n with m | m
      · simpa using hperN m x
      · have h1 := hperN (m + 1) (x + (Int.negSucc m : ℝ))
        have hsum : x + (Int.negSucc m : ℝ) + ((m + 1 : ℕ) : ℝ) = x := by
          rw [Int.cast_negSucc]; push_cast; ring
        rw [hsum] at h1; exact h1.symm
    let f : ℝ := Int.fract t
    have hf_eq : γ t = γ f := by
      have h := hperZ ⌊t⌋ f
      rwa [Int.fract_add_floor t] at h
    rw [hf_eq]
    have hf0 : 0 ≤ f := Int.fract_nonneg t
    have hf1 : f ≤ 1 := (Int.fract_lt_one t).le
    by_cases h1 : f ≤ t₁
    · exact Or.inl (Or.inl (Or.inl (hW1 f ⟨hf0, h1⟩)))
    · by_cases h2 : f ≤ t₂
      · exact Or.inl (Or.inl (Or.inr (hUin f ⟨by linarith, h2⟩)))
      · by_cases h3 : f ≤ t₃
        · exact Or.inl (Or.inr (hW2 f ⟨by linarith, h3⟩))
        · exact Or.inr (hUout f ⟨by linarith, hf1⟩)
  refine ⟨γ, t₁, t₂, t₃,
    div_pos (by exact_mod_cast (show 0 < n₁ by omega)) hk_pos,
    div_lt_div_of_pos_right (by exact_mod_cast (show n₁ < n₂ by omega)) hk_pos,
    div_lt_div_of_pos_right (by exact_mod_cast (show n₂ < n₃ by omega)) hk_pos,
    (div_lt_one hk_pos).mpr (by exact_mod_cast (show n₃ < k by omega)),
    hγ_sm, hγ_per, hγ_inj, hγ_imm, hW1, hUin, hW2, hUout, hall⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.otherHalf_smooth_loop_of_ball_chain
#print axioms TwoAxisHelicoid.otherHalf_four_region_smooth_loop
