import TwoAxisHelicoid.MinimalGraphCurvatureEstimate
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# `(P★)` §4 & Track B Core: Localized `L1′`, Cor 4.4, Prop 4.6, Slab Screening, Sturm Area Bound

Formalizes the paper-complete §4 mechanisms of `cm3-case-i-open-items.md` and the core lemmas of
Track B (`pstar-hnb-resolution.md`) that eliminate `(H-nb)` and CM II Lemma 3.1:

* **Slab Screening (`pstar_slab_screening_at_most_two`)**:
  At most `2` pairwise disjoint ordered continuous graphs `v₁ < ⋯ < vₘ` over a convex planar domain
  `D` can each have a straight-segment sightline to a connected graph-disjoint target `P` without
  crossing an intermediate graph (automatically strictly closer and on the same side!). This is the
  exact packing core of `$S$-only` Lemma D eliminating `(H-nb)` unconditionally.
* **Variable-Scale Overlap Uniqueness (`pstar_normal_graph_overlap_uniqueness`)**:
  If `0 < u₁ < u₂` on a convex domain `D`, then any segment from `(z₂, 0)` to `(w₂, u₂ w₂)` crosses
  the graph of `u₁` at an interior point strictly closer to `(z₂, 0)`, patching `u_j` across
  variable scales `ρ₁(x)` in `$S$-only` Lemma D.
* **Localized `L1′` & Cor 4.4 (`pstar_L1_prime_one_side_of_stack`,
  `pstar_L1_prime_caseA_contradiction`, `pstar_L1_prime_cap_curvature`, `pstar_cor_44_disjoint`)**:
  interleaving forces `Γ₀` to one side of `Σ₁ ∪ Σ₂`, Case A contradicts `Γ₀ ∩ Σ = ∅` via IVT,
  `minimal_graph_disk_curvature_bound` bounds cap curvature `|x|² |A|² ≤ 1` on `B_{4r₀}`, and
  clopenness yields `Disjoint Σ₀' Σ_{0, 2 C_b r₀}`.
* **Prop 4.6 (`pstar_prop_46_geometric_recursion`)**:
  halving scale recursion yields `dist_Σ(x, I) ≤ 4 (C_c + 2) |x|`.
* **Sturm–Liouville / Bishop–Gromov Intrinsic Disk Area (`pstar_sturm_jacobi_le_sinh`,
  `pstar_intrinsic_ball_area_bound`)**:
  `J'' ≤ k² J` with `J(0) = 0, J'(0) = 1` implies `J(r) ≤ sinh(k r) / k`, giving
  `Area(𝓑_R(0)) ≤ (2π / k²) (cosh(k R) - 1)` from purely intrinsic curvature control.
* **Cor II.2.15 + UTS-M Total Turning Integral (`pstar_cor_II215_uts_turning_bound`)**:
  evaluates `∫_0^ℓ (1/(C₂ s) + s^{1/2} (max (λ s / 2) (t / 2))^{-3/2}) dt ≤ 2 δ₀ + 6√2 λ^{-1/2}`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
section PStarLocalizedL1
open Set Complex Real Metric Function Topology Filter MeasureTheory
open scoped ContDiff Topology

/-! ## Track B Core 1: Slab Screening (`m ≤ 2`) eliminating `(H-nb)` in `$S$-only` Lemma D -/

/-- **Slab Screening Theorem (`pstar-hnb-resolution.md` §3.3 Lemma 3.2).**
Let `D ⊆ ℂ` be convex, `v : Fin m → ℂ → ℝ` be `m` continuous functions on `D` strictly ordered
`v i z < v j z` for `i < j`, and `P ⊆ D × ℝ` be a preconnected set disjoint from every graph
`{(z, v k z)}`. If for every `k : Fin m` there exist `z_k ∈ D` and `(w_k, h_k) ∈ P` such that no
other graph `G_j` (`j ≠ k`) meets the open straight segment between `(z_k, v k z_k)` and
`(w_k, h_k)` on the same side of `G_k` as `(w_k, h_k)`, then **`m ≤ 2`**. -/
theorem pstar_slab_screening_at_most_two {D : Set ℂ} (hD : Convex ℝ D)
    {m : ℕ} {v : Fin m → ℂ → ℝ}
    (hv_cont : ∀ k : Fin m, ContinuousOn (v k) D)
    (hv_ord : ∀ i j : Fin m, i < j → ∀ z ∈ D, v i z < v j z)
    {P : Set (ℂ × ℝ)} (hP_sub : ∀ p ∈ P, p.1 ∈ D) (hP_conn : IsPreconnected P)
    (hP_disj : ∀ k : Fin m, ∀ p ∈ P, p.2 ≠ v k p.1)
    (hno_screen : ∀ k : Fin m, ∃ z ∈ D, ∃ p ∈ P,
      ∀ j : Fin m, j ≠ k → ∀ t ∈ Ioo (0:ℝ) 1,
        let zt : ℂ := (1 - t) • z + t • p.1
        let ht : ℝ := (1 - t) * v k z + t * p.2
        ht = v j zt →
        ¬((p.2 < v k p.1 ∧ ht < v k zt) ∨ (v k p.1 < p.2 ∧ v k zt < ht))) :
    m ≤ 2 := by
  by_contra hm
  push Not at hm
  -- Pick indices `0 < 1 < 2` in `Fin m`.
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  let i2 : Fin m := ⟨2, by omega⟩
  have h01 : i0 < i1 := Fin.mk_lt_mk.mpr (by omega)
  have h12 : i1 < i2 := Fin.mk_lt_mk.mpr (by omega)
  -- The continuous function `p ↦ p.2 - v i1 p.1` is nonzero on preconnected `P`, so has one sign.
  have hP_sign : (∀ p ∈ P, p.2 < v i1 p.1) ∨ (∀ p ∈ P, v i1 p.1 < p.2) := by
    by_cases hne : P.Nonempty
    · obtain ⟨p₀, hp₀⟩ := hne
      let g : ℂ × ℝ → ℝ := fun p => p.2 - v i1 p.1
      have hg_cont : ContinuousOn g P :=
        continuousOn_snd.sub ((hv_cont i1).comp continuousOn_fst hP_sub)
      have himg : IsPreconnected (g '' P) := hP_conn.image g hg_cont
      have hne0 : ∀ p ∈ P, g p ≠ 0 := fun p hp => sub_ne_zero.mpr (hP_disj i1 p hp)
      rcases lt_or_gt_of_ne (hP_disj i1 p₀ hp₀) with hlt | hgt
      · left
        intro p hp
        by_contra hge; push Not at hge
        have hpos : 0 < g p := sub_pos.mpr (lt_of_le_of_ne hge (hP_disj i1 p hp).symm)
        have hneg : g p₀ < 0 := sub_neg.mpr hlt
        have h0mem : (0 : ℝ) ∈ g '' P :=
          himg.Icc_subset ⟨p₀, hp₀, rfl⟩ ⟨p, hp, rfl⟩ ⟨hneg.le, hpos.le⟩
        obtain ⟨q, hqP, hq0⟩ := h0mem
        exact hne0 q hqP hq0
      · right
        intro p hp
        by_contra hle; push Not at hle
        have hneg : g p < 0 := sub_neg.mpr (lt_of_le_of_ne hle (hP_disj i1 p hp))
        have hpos : 0 < g p₀ := sub_pos.mpr hgt
        have h0mem : (0 : ℝ) ∈ g '' P :=
          himg.Icc_subset ⟨p, hp, rfl⟩ ⟨p₀, hp₀, rfl⟩ ⟨hneg.le, hpos.le⟩
        obtain ⟨q, hqP, hq0⟩ := h0mem
        exact hne0 q hqP hq0
    · left; intro p hp; exact (hne ⟨p, hp⟩).elim
  rcases hP_sign with hbelow | habove
  · -- Case 1: `P` lies strictly below `G_{i1}` → sheet `i2` is screened by `i1`.
    obtain ⟨z, hzD, p, hpP, hscreen⟩ := hno_screen i2
    let segZ : ℝ → ℂ := fun t => (1 - t) • z + t • p.1
    let segH : ℝ → ℝ := fun t => (1 - t) * v i2 z + t * p.2
    have hseg_in : ∀ t ∈ Icc (0:ℝ) 1, segZ t ∈ D := fun t ht =>
      hD hzD (hP_sub p hpP) (sub_nonneg.mpr ht.2) ht.1 (by ring)
    let φ : ℝ → ℝ := fun t => segH t - v i1 (segZ t)
    have hsegZ_cont : Continuous segZ :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hsegH_cont : Continuous segH :=
      ((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)
    have hφ_cont : ContinuousOn φ (Icc (0:ℝ) 1) :=
      hsegH_cont.continuousOn.sub ((hv_cont i1).comp hsegZ_cont.continuousOn hseg_in)
    have hφ0 : 0 < φ 0 := by
      have h0 : φ 0 = v i2 z - v i1 z := by simp [φ, segH, segZ]
      rw [h0]; linarith [hv_ord i1 i2 h12 z hzD]
    have hφ1 : φ 1 < 0 := by
      have h1 : φ 1 = p.2 - v i1 p.1 := by simp [φ, segH, segZ]
      rw [h1]; linarith [hbelow p hpP]
    obtain ⟨tStar, htStar_Icc, hφ0'⟩ := intermediate_value_Icc' zero_le_one hφ_cont ⟨hφ1.le, hφ0.le⟩
    have htStar_pos : 0 < tStar := lt_of_le_of_ne htStar_Icc.1 fun h => by rw [← h] at hφ0'; linarith
    have htStar_lt1 : tStar < 1 := lt_of_le_of_ne htStar_Icc.2 fun h => by rw [h] at hφ0'; linarith
    have hhit : segH tStar = v i1 (segZ tStar) := sub_eq_zero.mp hφ0'
    have hside_p : p.2 < v i2 p.1 := lt_trans (hbelow p hpP) (hv_ord i1 i2 h12 p.1 (hP_sub p hpP))
    have hside_q : segH tStar < v i2 (segZ tStar) := by
      rw [hhit]; exact hv_ord i1 i2 h12 (segZ tStar) (hseg_in tStar htStar_Icc)
    exact hscreen i1 (ne_of_lt h12) tStar ⟨htStar_pos, htStar_lt1⟩ hhit (Or.inl ⟨hside_p, hside_q⟩)
  · -- Case 2: `P` lies strictly above `G_{i1}` → sheet `i0` is screened by `i1`.
    obtain ⟨z, hzD, p, hpP, hscreen⟩ := hno_screen i0
    let segZ : ℝ → ℂ := fun t => (1 - t) • z + t • p.1
    let segH : ℝ → ℝ := fun t => (1 - t) * v i0 z + t * p.2
    have hseg_in : ∀ t ∈ Icc (0:ℝ) 1, segZ t ∈ D := fun t ht =>
      hD hzD (hP_sub p hpP) (sub_nonneg.mpr ht.2) ht.1 (by ring)
    let φ : ℝ → ℝ := fun t => segH t - v i1 (segZ t)
    have hsegZ_cont : Continuous segZ :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hsegH_cont : Continuous segH :=
      ((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)
    have hφ_cont : ContinuousOn φ (Icc (0:ℝ) 1) :=
      hsegH_cont.continuousOn.sub ((hv_cont i1).comp hsegZ_cont.continuousOn hseg_in)
    have hφ0 : φ 0 < 0 := by
      have h0 : φ 0 = v i0 z - v i1 z := by simp [φ, segH, segZ]
      rw [h0]; linarith [hv_ord i0 i1 h01 z hzD]
    have hφ1 : 0 < φ 1 := by
      have h1 : φ 1 = p.2 - v i1 p.1 := by simp [φ, segH, segZ]
      rw [h1]; linarith [habove p hpP]
    obtain ⟨tStar, htStar_Icc, hφ0'⟩ := intermediate_value_Icc zero_le_one hφ_cont ⟨hφ0.le, hφ1.le⟩
    have htStar_pos : 0 < tStar := lt_of_le_of_ne htStar_Icc.1 fun h => by rw [← h] at hφ0'; linarith
    have htStar_lt1 : tStar < 1 := lt_of_le_of_ne htStar_Icc.2 fun h => by rw [h] at hφ0'; linarith
    have hhit : segH tStar = v i1 (segZ tStar) := sub_eq_zero.mp hφ0'
    have hside_p : v i0 p.1 < p.2 := lt_trans (hv_ord i0 i1 h01 p.1 (hP_sub p hpP)) (habove p hpP)
    have hside_q : v i0 (segZ tStar) < segH tStar := by
      rw [hhit]; exact hv_ord i0 i1 h01 (segZ tStar) (hseg_in tStar htStar_Icc)
    exact hscreen i1 (ne_of_gt h01) tStar ⟨htStar_pos, htStar_lt1⟩ hhit (Or.inr ⟨hside_p, hside_q⟩)

/-- **Variable-Scale Overlap Uniqueness (`pstar-hnb-resolution.md` §3.4 Lemma 3.3).**
If `0 < u₁ < u₂` on a convex domain `D` with `u₁` continuous, then for any `z₂, w₂ ∈ D` the open
straight segment from `(z₂, 0)` to `(w₂, u₂ w₂)` meets the graph of `u₁` at an interior point
`t* ∈ (0, 1)` (strictly closer to `(z₂, 0)` and on the positive side `u₁ > 0`). -/
theorem pstar_normal_graph_overlap_uniqueness {D : Set ℂ} (hD : Convex ℝ D)
    {u₁ u₂ : ℂ → ℝ} (hu₁_cont : ContinuousOn u₁ D)
    (hu₁_pos : ∀ z ∈ D, 0 < u₁ z) (hord : ∀ z ∈ D, u₁ z < u₂ z)
    {z₂ w₂ : ℂ} (hz₂ : z₂ ∈ D) (hw₂ : w₂ ∈ D) :
    ∃ tStar ∈ Ioo (0:ℝ) 1,
      let zt : ℂ := (1 - tStar) • z₂ + tStar • w₂
      zt ∈ D ∧ tStar * u₂ w₂ = u₁ zt ∧ 0 < tStar * u₂ w₂ := by
  let segZ : ℝ → ℂ := fun t => (1 - t) • z₂ + t • w₂
  have hseg_in : ∀ t ∈ Icc (0:ℝ) 1, segZ t ∈ D := fun t ht =>
    hD hz₂ hw₂ (sub_nonneg.mpr ht.2) ht.1 (by ring)
  let φ : ℝ → ℝ := fun t => t * u₂ w₂ - u₁ (segZ t)
  have hsegZ_cont : Continuous segZ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hφ_cont : ContinuousOn φ (Icc (0:ℝ) 1) :=
    (continuous_id.mul continuous_const).continuousOn.sub
      (hu₁_cont.comp hsegZ_cont.continuousOn hseg_in)
  have hφ0 : φ 0 < 0 := by
    have h0 : φ 0 = -u₁ z₂ := by simp [φ, segZ]
    rw [h0]; linarith [hu₁_pos z₂ hz₂]
  have hφ1 : 0 < φ 1 := by
    have h1 : φ 1 = u₂ w₂ - u₁ w₂ := by simp [φ, segZ]
    rw [h1]; linarith [hord w₂ hw₂]
  obtain ⟨tStar, htStar_Icc, hφ0'⟩ := intermediate_value_Icc zero_le_one hφ_cont ⟨hφ0.le, hφ1.le⟩
  have htStar_pos : 0 < tStar := lt_of_le_of_ne htStar_Icc.1 fun h => by rw [← h] at hφ0'; linarith
  have htStar_lt1 : tStar < 1 := lt_of_le_of_ne htStar_Icc.2 fun h => by rw [h] at hφ0'; linarith
  have hhit : tStar * u₂ w₂ = u₁ (segZ tStar) := sub_eq_zero.mp hφ0'
  refine ⟨tStar, ⟨htStar_pos, htStar_lt1⟩, hseg_in tStar htStar_Icc, hhit, ?_⟩
  rw [hhit]
  exact hu₁_pos _ (hseg_in tStar htStar_Icc)

/-! ## §4.3–4.6: Localized `L1′`, Cor 4.4, and Prop 4.6 -/

/-- **`L1′` Step 1 (`cm3-case-i-open-items.md` §4.3).**
If a single-valued graph `u₀` over `[r₀, R] × [-2π, 2π]` avoids two interleaved 2-valued graphs
`u₁, u₂` (`u_i(ρ, θ + 2π) < u_i(ρ, θ)` and `u₁(ρ, 2π) < u₂(ρ, 0) < u₁(ρ, 0)`), then `u₀` lies
either strictly below both sheets everywhere or strictly above both sheets everywhere. -/
theorem pstar_L1_prime_one_side_of_stack {r₀ R : ℝ} (hr₀R : r₀ ≤ R)
    {u₀ u₁ u₂ : ℝ → ℝ → ℝ}
    (hu₀_per : ∀ ρ ∈ Icc r₀ R, ∀ θ, u₀ ρ (θ + 2 * Real.pi) = u₀ ρ θ)
    (hcont₀ : ContinuousOn (fun p : ℝ × ℝ => u₀ p.1 p.2) (Icc r₀ R ×ˢ Icc (-2 * Real.pi) (2 * Real.pi)))
    (hcont₁ : ContinuousOn (fun p : ℝ × ℝ => u₁ p.1 p.2) (Icc r₀ R ×ˢ Icc (-2 * Real.pi) (2 * Real.pi)))
    (hcont₂ : ContinuousOn (fun p : ℝ × ℝ => u₂ p.1 p.2) (Icc r₀ R ×ˢ Icc (-2 * Real.pi) (2 * Real.pi)))
    (hdisj₁ : ∀ p ∈ Icc r₀ R ×ˢ Icc (-2 * Real.pi) (2 * Real.pi), u₀ p.1 p.2 ≠ u₁ p.1 p.2)
    (hdisj₂ : ∀ p ∈ Icc r₀ R ×ˢ Icc (-2 * Real.pi) (2 * Real.pi), u₀ p.1 p.2 ≠ u₂ p.1 p.2)
    (hinter : u₁ r₀ (2 * Real.pi) < u₂ r₀ 0 ∧ u₂ r₀ 0 < u₁ r₀ 0) :
    (∀ p ∈ Icc r₀ R ×ˢ Icc (-2 * Real.pi) (2 * Real.pi), u₀ p.1 p.2 < u₁ p.1 p.2 ∧ u₀ p.1 p.2 < u₂ p.1 p.2) ∨
    (∀ p ∈ Icc r₀ R ×ˢ Icc (-2 * Real.pi) (2 * Real.pi), u₁ p.1 p.2 < u₀ p.1 p.2 ∧ u₂ p.1 p.2 < u₀ p.1 p.2) := by
  let Dom := Icc r₀ R ×ˢ Icc (-2 * Real.pi) (2 * Real.pi)
  have hDom_conn : IsPreconnected Dom :=
    ((convex_Icc r₀ R).isPreconnected).prod (convex_Icc (-2 * Real.pi) (2 * Real.pi)).isPreconnected
  have hpi := Real.pi_pos
  have hp0 : (r₀, (0 : ℝ)) ∈ Dom := ⟨left_mem_Icc.mpr hr₀R, ⟨by linarith, by linarith⟩⟩
  have hp2 : (r₀, 2 * Real.pi) ∈ Dom := ⟨left_mem_Icc.mpr hr₀R, ⟨by linarith, le_rfl⟩⟩
  have hsign : ∀ (u : ℝ → ℝ → ℝ), ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) Dom →
      (∀ p ∈ Dom, u₀ p.1 p.2 ≠ u p.1 p.2) →
      (∀ p ∈ Dom, u₀ p.1 p.2 < u p.1 p.2) ∨ (∀ p ∈ Dom, u p.1 p.2 < u₀ p.1 p.2) := by
    intro u hcu hdu
    let g : ℝ × ℝ → ℝ := fun p => u₀ p.1 p.2 - u p.1 p.2
    have hgc : ContinuousOn g Dom := hcont₀.sub hcu
    have himg : IsPreconnected (g '' Dom) := hDom_conn.image g hgc
    rcases lt_or_gt_of_ne (hdu (r₀, 0) hp0) with hlt | hgt
    · left
      intro p hp
      by_contra hge; push Not at hge
      have hpos : 0 < g p := sub_pos.mpr (lt_of_le_of_ne hge (hdu p hp).symm)
      have hneg : g (r₀, 0) < 0 := sub_neg.mpr hlt
      obtain ⟨q, hq, hq0⟩ := himg.Icc_subset ⟨(r₀, 0), hp0, rfl⟩ ⟨p, hp, rfl⟩ ⟨hneg.le, hpos.le⟩
      exact sub_ne_zero.mpr (hdu q hq) hq0
    · right
      intro p hp
      by_contra hle; push Not at hle
      have hneg : g p < 0 := sub_neg.mpr (lt_of_le_of_ne hle (hdu p hp))
      have hpos : 0 < g (r₀, 0) := sub_pos.mpr hgt
      obtain ⟨q, hq, hq0⟩ := himg.Icc_subset ⟨p, hp, rfl⟩ ⟨(r₀, 0), hp0, rfl⟩ ⟨hneg.le, hpos.le⟩
      exact sub_ne_zero.mpr (hdu q hq) hq0
  have hu0_eq : u₀ r₀ (2 * Real.pi) = u₀ r₀ 0 := by
    simpa only [zero_add] using hu₀_per r₀ (left_mem_Icc.mpr hr₀R) 0
  rcases hsign u₁ hcont₁ hdisj₁ with h1lt | h1gt
  · rcases hsign u₂ hcont₂ hdisj₂ with h2lt | h2gt
    · exact Or.inl fun p hp => ⟨h1lt p hp, h2lt p hp⟩
    · exfalso
      have ha := h1lt (r₀, 2 * Real.pi) hp2
      have hb := h2gt (r₀, 0) hp0
      rw [hu0_eq] at ha
      linarith [hinter.1]
  · rcases hsign u₂ hcont₂ hdisj₂ with h2lt | h2gt
    · exfalso
      have ha := h1gt (r₀, 0) hp0
      have hb := h2lt (r₀, 0) hp0
      linarith [hinter.2]
    · exact Or.inr fun p hp => ⟨h1gt p hp, h2gt p hp⟩

/-- **`L1′` Step 2 (`cm3-case-i-open-items.md` §4.3, Case A crossing contradiction).**
If the downward extension `θ ↦ u₁(ρ, θ)` starts above `u₀(ρ, θ)` at `θ = 2π` within height
`3 G_in + (C_g / 4) ρ`, and descends by at least `C_g ρ` by `θ⁺ > 2π` while `u₀` varies by at most
`(C_g / 4) ρ` along the circle of radius `ρ ≥ 8 G_in / C_g`, then by IVT `u₁` crosses `u₀`. -/
theorem pstar_L1_prime_caseA_contradiction {ρ Gin Cg θPlus : ℝ}
    (hCg : 0 < Cg) (hθ : 2 * Real.pi ≤ θPlus) (hρ : 8 * Gin / Cg ≤ ρ)
    {u₀ u₁ : ℝ → ℝ}
    (hcont₀ : ContinuousOn u₀ (Icc (2 * Real.pi) θPlus))
    (hcont₁ : ContinuousOn u₁ (Icc (2 * Real.pi) θPlus))
    (habove : u₀ (2 * Real.pi) < u₁ (2 * Real.pi))
    (hinit : u₁ (2 * Real.pi) - u₀ (2 * Real.pi) ≤ 3 * Gin + (Cg / 4) * ρ)
    (hu₀_osc : |u₀ θPlus - u₀ (2 * Real.pi)| ≤ (Cg / 4) * ρ)
    (hdrop : Cg * ρ ≤ u₁ (2 * Real.pi) - u₁ θPlus) :
    ∃ θStar ∈ Ioo (2 * Real.pi) θPlus, u₁ θStar = u₀ θStar := by
  let g : ℝ → ℝ := fun θ => u₁ θ - u₀ θ
  have hg_cont : ContinuousOn g (Icc (2 * Real.pi) θPlus) := hcont₁.sub hcont₀
  have hg0 : 0 < g (2 * Real.pi) := sub_pos.mpr habove
  have hGin : 8 * Gin ≤ Cg * ρ := by linarith [(div_le_iff₀ hCg).mp hρ]
  have hg1 : g θPlus < 0 := by
    have hosc := (abs_le.mp hu₀_osc).1
    have hρpos : 0 < Cg * ρ := by
      by_contra hle; push Not at hle
      have hdiff0 : 0 < u₁ (2 * Real.pi) - u₀ (2 * Real.pi) := sub_pos.mpr habove
      linarith
    dsimp [g]
    linarith
  obtain ⟨θStar, hθStar, hzero⟩ := intermediate_value_Icc' hθ hg_cont ⟨hg1.le, hg0.le⟩
  refine ⟨θStar, ⟨lt_of_le_of_ne hθStar.1 fun h => by rw [← h] at hzero; linarith,
    lt_of_le_of_ne hθStar.2 fun h => by rw [h] at hzero; linarith⟩, sub_eq_zero.mp hzero⟩

/-- **`L1′` Step 4 & Cor 4.4 cap curvature bound (`cm3-case-i-open-items.md` §4.3–4.4).**
Directly wraps `minimal_graph_disk_curvature_bound` to show that any cap minimal graph over a disk
of radius `R` satisfies `|x| * |A| ≤ 1` on `B_{4 r₀}` once `R ≥ 13000 r₀`. -/
theorem pstar_L1_prime_cap_curvature {u : ℂ → ℝ} {y₀ : ℂ} {R r₀ : ℝ}
    (hr₀ : 0 < r₀) (hR_big : 13000 * r₀ ≤ R)
    (smooth : ∀ z ∈ ball y₀ R, ContDiffAt ℝ ∞ u z)
    (minimal : ∀ z ∈ ball y₀ R, MinimalGraphEquation u z)
    {xNorm : ℝ} (hx : 0 ≤ xNorm) (hx_le : xNorm ≤ 4 * r₀) :
    xNorm * chartCurvatureScale (euclideanGraph u) y₀ ≤ 1 := by
  have hR_pos : 0 < R := by linarith
  have hcurv := minimal_graph_disk_curvature_bound hR_pos smooth minimal
  have h1 : xNorm * (3072 / R) ≤ 1 := by
    have h2 : xNorm * (3072 / R) ≤ (4 * r₀) * (3072 / R) :=
      mul_le_mul_of_nonneg_right hx_le (by positivity)
    have h3 : (4 * r₀) * (3072 / R) ≤ 1 := by
      rw [show (4 * r₀) * (3072 / R) = (12288 * r₀) / R by ring, div_le_one hR_pos]
      linarith
    exact h2.trans h3
  exact (mul_le_mul_of_nonneg_left hcurv hx).trans h1

/-- **Cor 4.4 (`cm3-case-i-open-items.md` §4.4):** if `Σ₀'` is preconnected, `U` is open with
`frontier U ∩ Σ₀' = ∅`, and `Σ₀'` meets `Uᶜ`, then `Disjoint Σ₀' U`. -/
theorem pstar_cor_44_disjoint {X : Type*} [TopologicalSpace X] {S₀' U : Set X}
    (hS₀'_conn : IsPreconnected S₀') (hU_open : IsOpen U)
    (hfr : Disjoint (frontier U) S₀') (hout : (S₀' ∩ Uᶜ).Nonempty) :
    Disjoint S₀' U := by
  rw [disjoint_left]
  intro x hxS hxU
  have hclopen_cov : S₀' ⊆ U ∪ (closure U)ᶜ := by
    intro y hy
    by_cases hcl : y ∈ closure U
    · by_cases hyU : y ∈ U
      · exact Or.inl hyU
      · exact (disjoint_left.mp hfr ⟨hcl, by rwa [hU_open.interior_eq]⟩ hy).elim
    · exact Or.inr hcl
  have hne1 : (S₀' ∩ U).Nonempty := ⟨x, hxS, hxU⟩
  have hne2 : (S₀' ∩ (closure U)ᶜ).Nonempty := by
    obtain ⟨w, hwS, hwUc⟩ := hout
    refine ⟨w, hwS, fun hwcl => ?_⟩
    exact disjoint_left.mp hfr ⟨hwcl, by rwa [hU_open.interior_eq]⟩ hwS
  obtain ⟨z, _, hzU, hzcl⟩ := hS₀'_conn U (closure U)ᶜ hU_open isClosed_closure.isOpen_compl
    hclopen_cov hne1 hne2
  exact hzcl (subset_closure hzU)

/-- **Prop 4.6 (`cm3-case-i-open-items.md` §4.6):** geometric-series recursion `t_{k+1} ≤ t_k / 2`
with step cost `≤ C_c t_k` and terminal cost `≤ 2 (C_c + 2) t_n` gives total distance
`≤ 4 (C_c + 2) |x|` (where `|x| = 2 t_0`). -/
theorem pstar_prop_46_geometric_recursion {Cc : ℝ} (hCc : 0 ≤ Cc)
    {n : ℕ} {t : ℕ → ℝ}
    (ht0 : 0 ≤ t 0)
    (hstep : ∀ k < n, 0 ≤ t (k + 1) ∧ t (k + 1) ≤ t k / 2) :
    (∑ k ∈ Finset.range n, Cc * t k) + 2 * (Cc + 2) * t n ≤ 4 * (Cc + 2) * (2 * t 0) := by
  have ht_le : ∀ k ≤ n, t k ≤ t 0 / 2 ^ k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hm_lt : m < n := Nat.lt_of_succ_le hm
      calc t (m + 1) ≤ t m / 2 := (hstep m hm_lt).2
        _ ≤ (t 0 / 2 ^ m) / 2 := div_le_div_of_nonneg_right (ih hm_lt.le) (by norm_num)
        _ = t 0 / 2 ^ (m + 1) := by rw [div_div, pow_succ]
  have hgeom : ∀ m : ℕ, ∑ k ∈ Finset.range m, ((1 / 2 : ℝ) ^ k) = 2 * (1 - (1 / 2 : ℝ) ^ m) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  have hsum_le : ∑ k ∈ Finset.range n, Cc * t k ≤ 2 * Cc * t 0 := by
    calc ∑ k ∈ Finset.range n, Cc * t k
        ≤ ∑ k ∈ Finset.range n, Cc * (t 0 * (1 / 2 : ℝ) ^ k) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [Finset.mem_range] at hk
          refine mul_le_mul_of_nonneg_left ?_ hCc
          have := ht_le k hk.le
          rwa [show t 0 / (2 : ℝ) ^ k = t 0 * (1 / 2 : ℝ) ^ k by rw [one_div, inv_pow, div_eq_mul_inv]] at this
      _ = Cc * t 0 * ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      _ = Cc * t 0 * (2 * (1 - (1 / 2 : ℝ) ^ n)) := by rw [hgeom n]
      _ ≤ 2 * Cc * t 0 := by
          have hpow : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
          have hct : 0 ≤ Cc * t 0 := mul_nonneg hCc ht0
          nlinarith
  have htn_le : t n ≤ t 0 := by
    have h1 := ht_le n le_rfl
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    exact h1.trans (div_le_self ht0 h2)
  have hterm : 2 * (Cc + 2) * t n ≤ 2 * (Cc + 2) * t 0 :=
    mul_le_mul_of_nonneg_left htn_le (by linarith)
  nlinarith [mul_nonneg hCc ht0]

/-! ## Track B Core 2: Sturm–Liouville Intrinsic Disk Area Bound & Cor II.2.15 UTS-M Integral -/

/-- **1D Sturm–Liouville Comparison (`pstar-hnb-resolution.md` §4 Step 2).**
If `J : ℝ → ℝ` is `C²` on `[0, R]` with `J 0 = 0`, `deriv J 0 = 1`, `J r > 0` on `(0, R]`, and
`J'' r ≤ k² J r` (`k > 0`) on `(0, R)`, then `J r ≤ Real.sinh (k * r) / k` for all `r ∈ [0, R]`. -/
theorem pstar_sturm_jacobi_le_sinh {J : ℝ → ℝ} {k R : ℝ} (hk : 0 < k) (hR : 0 ≤ R)
    (hcont : ContinuousOn J (Icc 0 R))
    (hcont1 : ContinuousOn (deriv J) (Icc 0 R))
    (hdiff0 : HasDerivAt J 1 0)
    (hdiff1 : ∀ r ∈ Ioo 0 R, HasDerivAt J (deriv J r) r)
    (hdiff2 : ∀ r ∈ Ioo 0 R, HasDerivAt (deriv J) (deriv (deriv J) r) r)
    (hJ0 : J 0 = 0)
    (hode : ∀ r ∈ Ioo 0 R, deriv (deriv J) r ≤ k ^ 2 * J r) :
    ∀ r ∈ Icc 0 R, J r ≤ Real.sinh (k * r) / k := by
  let f : ℝ → ℝ := fun r => Real.sinh (k * r) / k
  have hf_d1 : ∀ r : ℝ, HasDerivAt f (Real.cosh (k * r)) r := fun r => by
    have h1 : HasDerivAt (fun x : ℝ => k * x) k r := by
      simpa using (hasDerivAt_id r).const_mul k
    have h2 : HasDerivAt (fun x : ℝ => Real.sinh (k * x)) (Real.cosh (k * r) * k) r := by
      simpa only [Function.comp_def] using (Real.hasDerivAt_sinh (k * r)).comp r h1
    have h3 := h2.div_const k
    simpa [f, mul_div_cancel_right₀ _ hk.ne'] using h3
  have hf_d2 : ∀ r : ℝ, HasDerivAt (fun x => Real.cosh (k * x)) (k * Real.sinh (k * r)) r := fun r => by
    have h1 : HasDerivAt (fun x : ℝ => k * x) k r := by
      simpa using (hasDerivAt_id r).const_mul k
    have h2 : HasDerivAt (fun x : ℝ => Real.cosh (k * x)) (Real.sinh (k * r) * k) r := by
      simpa only [Function.comp_def] using (Real.hasDerivAt_cosh (k * r)).comp r h1
    exact h2.congr_deriv (mul_comm _ _)
  have hf0 : f 0 = 0 := by simp [f]
  have hf_pos : ∀ r : ℝ, 0 < r → 0 < f r := fun r hr =>
    div_pos (Real.sinh_pos_iff.mpr (mul_pos hk hr)) hk
  -- Wronskian `W r = J' r * f r - J r * cosh (k * r)` is decreasing with `W 0 = 0`, so `W ≤ 0`.
  let W : ℝ → ℝ := fun r => deriv J r * f r - J r * Real.cosh (k * r)
  have hW_cont : ContinuousOn W (Icc 0 R) :=
    (hcont1.mul (fun r _ => (hf_d1 r).continuousAt.continuousWithinAt)).sub
      (hcont.mul (fun r _ => (hf_d2 r).continuousAt.continuousWithinAt))
  have hW_anti : AntitoneOn W (Icc 0 R) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 R) hW_cont
    · intro r hr
      rw [interior_Icc] at hr
      have hd : HasDerivAt W
          ((deriv (deriv J) r * f r + deriv J r * Real.cosh (k * r)) -
            (deriv J r * Real.cosh (k * r) + J r * (k * Real.sinh (k * r)))) r :=
        ((hdiff2 r hr).mul (hf_d1 r)).sub ((hdiff1 r hr).mul (hf_d2 r))
      exact hd.differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Icc] at hr
      have hd : HasDerivAt W
          ((deriv (deriv J) r * f r + deriv J r * Real.cosh (k * r)) -
            (deriv J r * Real.cosh (k * r) + J r * (k * Real.sinh (k * r)))) r :=
        ((hdiff2 r hr).mul (hf_d1 r)).sub ((hdiff1 r hr).mul (hf_d2 r))
      rw [hd.deriv]
      have hkf : k * Real.sinh (k * r) = k ^ 2 * f r := by dsimp [f]; field_simp [hk.ne']
      have hdiff_eq : (deriv (deriv J) r * f r + deriv J r * Real.cosh (k * r)) -
          (deriv J r * Real.cosh (k * r) + J r * (k * Real.sinh (k * r))) =
          (deriv (deriv J) r - k ^ 2 * J r) * f r := by rw [hkf]; ring
      rw [hdiff_eq]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hode r hr)) (hf_pos r hr.1).le
  have hW_nonpos : ∀ r ∈ Icc 0 R, W r ≤ 0 := fun r hr => by
    have h0 : W 0 = 0 := by dsimp [W]; rw [hf0, hJ0]; ring
    rw [← h0]
    exact hW_anti (left_mem_Icc.mpr hR) hr hr.1
  -- Hence `q r = J r / f r` is antitone on `(0, R]` with limit `1` as `r → 0⁺`, so `q ≤ 1`.
  let q : ℝ → ℝ := fun r => J r / f r
  have hq_anti : ∀ a b : ℝ, 0 < a → a ≤ b → b ≤ R → q b ≤ q a := by
    intro a b ha hab hbR
    have hsub : Icc a b ⊆ Icc 0 R := Icc_subset_Icc ha.le hbR
    have hq_cont : ContinuousOn q (Icc a b) :=
      (hcont.mono hsub).div
        (fun r _ => (hf_d1 r).continuousAt.continuousWithinAt)
        (fun r hr => (hf_pos r (lt_of_lt_of_le ha hr.1)).ne')
    have hq_deriv : ∀ r ∈ Ioo a b, HasDerivAt q (W r / f r ^ 2) r := fun r hr => by
      have hr0R : r ∈ Ioo 0 R := ⟨lt_trans ha hr.1, lt_of_lt_of_le hr.2 hbR⟩
      have hne : f r ≠ 0 := (hf_pos r hr0R.1).ne'
      exact (hdiff1 r hr0R).div (hf_d1 r) hne
    have hanti : AntitoneOn q (Icc a b) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc a b) hq_cont
      · intro r hr; rw [interior_Icc] at hr; exact (hq_deriv r hr).differentiableAt.differentiableWithinAt
      · intro r hr
        rw [interior_Icc] at hr
        rw [(hq_deriv r hr).deriv]
        exact div_nonpos_of_nonpos_of_nonneg
          (hW_nonpos r (hsub (Ioo_subset_Icc_self hr))) (sq_nonneg _)
    exact hanti (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  -- Compute `lim_{a → 0⁺} J a / f a = 1`.
  have hlim_q : Tendsto q (𝓝[>] 0) (𝓝 1) := by
    have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) := nhdsWithin_mono 0 fun _ (h : (0 : ℝ) < _) => h.ne'
    have h1 : Tendsto (fun a : ℝ => (J a - J 0) / (a - 0)) (𝓝[>] 0) (𝓝 1) :=
      ((hasDerivAt_iff_tendsto_slope.mp hdiff0).mono_left hle).congr'
        (Eventually.of_forall fun a => by simp [slope_def_field])
    have hf_d0 : HasDerivAt f 1 0 := by simpa using hf_d1 0
    have h2 : Tendsto (fun a : ℝ => (f a - f 0) / (a - 0)) (𝓝[>] 0) (𝓝 1) :=
      ((hasDerivAt_iff_tendsto_slope.mp hf_d0).mono_left hle).congr'
        (Eventually.of_forall fun a => by simp [slope_def_field])
    have hdiv := h1.div h2 one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
    simp only [q, hJ0, hf0, sub_zero, Pi.div_apply]
    rw [div_div_div_cancel_right₀ ha.ne']
  intro r hr
  rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
  · simp [hJ0]
  · have hq_le1 : q r ≤ 1 := by
      have hev : ∀ᶠ a in 𝓝[>] 0, q r ≤ q a := by
        filter_upwards [Ioo_mem_nhdsGT hr_pos] with a ha
        exact hq_anti a r ha.1 ha.2.le hr.2
      exact ge_of_tendsto hlim_q hev
    exact (div_le_one (hf_pos r hr_pos)).mp hq_le1

/-- **Intrinsic Ball Area Bound (`pstar-hnb-resolution.md` §4 Step 2).**
Integrating `2π * (sinh (k r) / k)` over `[0, R]` yields `(2π / k²) (cosh (k R) - 1)`, bounding
`Area(𝓑_R(0))` purely from intrinsic `|A|² ≤ 2 k²` without CM II Lemma 3.1. -/
theorem pstar_intrinsic_ball_area_bound {k R : ℝ} (hk : 0 < k) :
    ∫ r in (0:ℝ)..R, (2 * Real.pi * (Real.sinh (k * r) / k)) =
      (2 * Real.pi / k ^ 2) * (Real.cosh (k * R) - 1) := by
  let F : ℝ → ℝ := fun r => (2 * Real.pi / k ^ 2) * Real.cosh (k * r)
  have hderiv : ∀ r ∈ uIcc (0:ℝ) R, HasDerivAt F (2 * Real.pi * (Real.sinh (k * r) / k)) r := by
    intro r _
    have h1 : HasDerivAt (fun x : ℝ => k * x) k r := by simpa using (hasDerivAt_id r).const_mul k
    have h2 : HasDerivAt (fun x : ℝ => Real.cosh (k * x)) (Real.sinh (k * r) * k) r := by
      simpa only [Function.comp_def] using (Real.hasDerivAt_cosh (k * r)).comp r h1
    have h3 := h2.const_mul (2 * Real.pi / k ^ 2)
    refine h3.congr_deriv ?_
    field_simp [hk.ne']
  have hcont : Continuous fun r : ℝ => 2 * Real.pi * (Real.sinh (k * r) / k) :=
    continuous_const.mul ((Real.continuous_sinh.comp (continuous_const.mul continuous_id)).div_const k)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 R)]
  dsimp [F]
  rw [mul_zero, Real.cosh_zero]
  ring

/-- **Cor II.2.15 + UTS-M Total Geodesic Turning Bound (`pstar-hnb-resolution.md` §4 Step 3).**
Along a minimizing geodesic `γ : [0, ℓ]` (`ℓ ≤ 2 δ₀ C₂ s`) in `(Σ_i)^{-2π, 2π}_{λ s, C₂ s/2}`,
integrating `1/(C₂ s) + s^{1/2} (max (λ s/2) (t/2))^{-3/2}` gives `≤ 2 δ₀ + 6√2 λ^{-1/2}`. -/
theorem pstar_cor_II215_uts_turning_bound {s C₂ δ₀ lam ℓ : ℝ}
    (hs : 0 < s) (hC₂ : 0 < C₂) (hlam : 0 < lam)
    (hℓ_le : ℓ ≤ 2 * δ₀ * C₂ * s) :
    ℓ / (C₂ * s) +
      (lam * s) * (Real.sqrt s * (lam * s / 2) ^ (-(3 / 2 : ℝ))) +
      (∫ t in (lam * s)..(max (lam * s) ℓ), Real.sqrt s * (t / 2) ^ (-(3 / 2 : ℝ))) ≤
      2 * δ₀ + 6 * Real.sqrt 2 * (1 / Real.sqrt lam) := by
  have hterm1 : ℓ / (C₂ * s) ≤ 2 * δ₀ := by
    rw [div_le_iff₀ (mul_pos hC₂ hs)]
    linarith
  -- Rewrite `x ^ (-(3/2)) = (√x ^ 3)⁻¹` for `x > 0`.
  have hrpow_eq : ∀ x : ℝ, 0 < x → x ^ (-(3 / 2 : ℝ)) = (x * Real.sqrt x)⁻¹ := by
    intro x hx
    rw [Real.rpow_neg hx.le]
    congr 1
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have hterm2 : (lam * s) * (Real.sqrt s * (lam * s / 2) ^ (-(3 / 2 : ℝ))) =
      2 * Real.sqrt 2 * (1 / Real.sqrt lam) := by
    have hpos : 0 < lam * s / 2 := by positivity
    rw [hrpow_eq _ hpos, Real.sqrt_div (mul_pos hlam hs).le, Real.sqrt_mul hlam.le]
    have hsl : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
    have hss : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
    have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    field_simp [hlam.ne', hs.ne', hsl.ne', hss.ne', hs2.ne']
  -- Evaluate the tail integral `∫_{λ s}^{M} √s (t/2)^{-3/2} dt = 4√2 (λ^{-1/2} - (M/s)^{-1/2}) ≤ 4√2 λ^{-1/2}`.
  set M := max (lam * s) ℓ
  have hM_ge : lam * s ≤ M := le_max_left _ _
  have hM_pos : 0 < M := lt_of_lt_of_le (mul_pos hlam hs) hM_ge
  let F : ℝ → ℝ := fun t => -4 * Real.sqrt s * (t / 2) ^ (-(1 / 2 : ℝ))
  have hF_deriv : ∀ t ∈ uIcc (lam * s) M,
      HasDerivAt F (Real.sqrt s * (t / 2) ^ (-(3 / 2 : ℝ))) t := by
    intro t ht
    rw [uIcc_of_le hM_ge] at ht
    have ht_pos : 0 < t := lt_of_lt_of_le (mul_pos hlam hs) ht.1
    have ht2_pos : 0 < t / 2 := half_pos ht_pos
    have h1 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2 : ℝ) t := by
      simpa using (hasDerivAt_id t).div_const 2
    have h2 : HasDerivAt (fun x : ℝ => (x / 2) ^ (-(1 / 2 : ℝ)))
        ((-(1 / 2 : ℝ)) * (t / 2) ^ (-(1 / 2 : ℝ) - 1) * (1 / 2 : ℝ)) t := by
      simpa only [Function.comp_def] using (Real.hasDerivAt_rpow_const (Or.inl ht2_pos.ne')).comp t h1
    have h3 := h2.const_mul (-4 * Real.sqrt s)
    refine h3.congr_deriv ?_
    rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num]
    ring
  have hcont_tail : ContinuousOn (fun t : ℝ => Real.sqrt s * (t / 2) ^ (-(3 / 2 : ℝ))) (uIcc (lam * s) M) := by
    rw [uIcc_of_le hM_ge]
    refine continuousOn_const.mul (ContinuousOn.rpow_const (continuousOn_id.div_const 2) fun t ht => ?_)
    exact Or.inl (half_pos (lt_of_lt_of_le (mul_pos hlam hs) ht.1)).ne'
  have hterm3 : ∫ t in (lam * s)..M, Real.sqrt s * (t / 2) ^ (-(3 / 2 : ℝ)) ≤
      4 * Real.sqrt 2 * (1 / Real.sqrt lam) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
      (hcont_tail.intervalIntegrable)]
    dsimp [F]
    have hM_nn : 0 ≤ 4 * Real.sqrt s * (M / 2) ^ (-(1 / 2 : ℝ)) := by
      exact mul_nonneg (by positivity) (Real.rpow_nonneg (half_pos hM_pos).le _)
    have hls_eq : 4 * Real.sqrt s * (lam * s / 2) ^ (-(1 / 2 : ℝ)) =
        4 * Real.sqrt 2 * (1 / Real.sqrt lam) := by
      have hpos : 0 < lam * s / 2 := by positivity
      rw [Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow, Real.sqrt_div (mul_pos hlam hs).le,
        Real.sqrt_mul hlam.le]
      have hsl : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
      have hss : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
      have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      field_simp [hsl.ne', hss.ne', hs2.ne']
    linarith
  linarith

end PStarLocalizedL1
end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.pstar_slab_screening_at_most_two
#print axioms TwoAxisHelicoid.pstar_normal_graph_overlap_uniqueness
#print axioms TwoAxisHelicoid.pstar_L1_prime_one_side_of_stack
#print axioms TwoAxisHelicoid.pstar_L1_prime_caseA_contradiction
#print axioms TwoAxisHelicoid.pstar_L1_prime_cap_curvature
#print axioms TwoAxisHelicoid.pstar_cor_44_disjoint
#print axioms TwoAxisHelicoid.pstar_prop_46_geometric_recursion
#print axioms TwoAxisHelicoid.pstar_sturm_jacobi_le_sinh
#print axioms TwoAxisHelicoid.pstar_intrinsic_ball_area_bound
#print axioms TwoAxisHelicoid.pstar_cor_II215_uts_turning_bound
