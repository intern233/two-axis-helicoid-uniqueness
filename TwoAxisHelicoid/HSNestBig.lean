import TwoAxisHelicoid.HSNestBigA1
import TwoAxisHelicoid.HSNestBigA
import TwoAxisHelicoid.HSNestBigA3
import TwoAxisHelicoid.ThinSlabPropII13Regraph8x

/-!
# Thin-slab CM IV Prop II.1.3 nesting: Big-Overlap Case B & Assembly (`NestingBig`)

Completes Big-Overlap (`thinSlab_nested_big_overlap`):
1. Radial ray escape (`≤ 3.85 * s'` → `3.9 * s' ∈ (3.8 * s', 4 * s')`) reduces Case B Type I and
   Case B Type II to `thinSlab_nested_big_kill_type1` and `thinSlab_nested_big_kill_type2` using
   the `4 * s'` buffer shell (`frontier W'_side ∩ B_{4 * s'}(y') ⊆ Σ_{y', 4 * s'} ⊆ B.oh.SigmaMinus`).
2. `minimal_manifold_no_local_distance_max` on `O := W'_side ∩ B_opp ∩ {dist(·, y') < 3.85 * s'}`
   reduces Case B Type III to `thinSlab_nested_big_kill_type3` (at `3.85 * s'`) or Case B Type I/II
   (on `frontier B_opp`).
3. Connectedness of `W'_side` with a seed point in `B'.oh.SigmaMinus ∩ Σ_{y', 4 * s'} ⊆ B.oh.SigmaMinus`
   yields `W'_side ⊆ B.oh.SigmaMinus ∪ Σ_{y, 4 * s}`, hence `B'.oh.SigmaMinus ⊆ B.oh.SigmaMinus ∪ Σ_{y, 4 * s}`.
-/

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section

namespace TwoAxisHelicoid.HSNest
open TwoAxisHelicoid
open Complex Set Metric Matrix Topology Filter Function InnerProductSpace Manifold
open scoped Matrix RealInnerProductSpace ContDiff Manifold ENNReal

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ## 1. Radial escape helper for Case B Type I / Type II -/

private theorem thinSlab_radial_escape_to_39s
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀)
    {y' : M} {s' : ℝ} (hs'_pos : 0 < s')
    {W'_side SM : Set M} (hW'_open : IsOpen W'_side)
    (hfr_in_SM : ∀ p ∈ frontier W'_side,
      dist (coordinateToEuclidean (Y p)) (coordinateToEuclidean (Y y')) < 4 * s' → p ∈ SM)
    {ρ : ℝ} {γ : ℝ → M} (hγ_cont : ContinuousOn γ (Icc ρ (ρ + 8 * s')))
    (hγ_start : γ ρ ∈ W'_side)
    (hγ_disj : ∀ t ∈ Icc ρ (ρ + 8 * s'), γ t ∉ SM)
    (hstart_le : dist (coordinateToEuclidean (Y (γ ρ))) (coordinateToEuclidean (Y y')) ≤ (385 / 100 : ℝ) * s')
    (hend_gt : (39 / 10 : ℝ) * s' < dist (coordinateToEuclidean (Y (γ (ρ + 8 * s')))) (coordinateToEuclidean (Y y'))) :
    ∃ t_star ∈ Icc ρ (ρ + 8 * s'), γ t_star ∈ W'_side ∧
      dist (coordinateToEuclidean (Y (γ t_star))) (coordinateToEuclidean (Y y')) = (39 / 10 : ℝ) * s' := by
  let f : ℝ → ℝ := fun t => dist (coordinateToEuclidean (Y (γ t))) (coordinateToEuclidean (Y y'))
  have hf_cont : ContinuousOn f (Icc ρ (ρ + 8 * s')) :=
    ((coordinateToEuclidean.continuous.comp d.closedEmbedding.continuous).dist continuous_const).continuousOn.comp
      hγ_cont (mapsTo_univ _ _)
  let S : Set ℝ := {t ∈ Icc ρ (ρ + 8 * s') | (39 / 10 : ℝ) * s' ≤ f t}
  have hS_ne : S.Nonempty := ⟨ρ + 8 * s', right_mem_Icc.mpr (by linarith only [hs'_pos]), hend_gt.le⟩
  have hS_bdd : BddBelow S := ⟨ρ, fun t ht => ht.1.1⟩
  have hS_closed : IsClosed S := by
    have hEq : S = Icc ρ (ρ + 8 * s') ∩ {t | (39 / 10 : ℝ) * s' ≤ f t} := rfl
    rw [hEq]
    exact hf_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  set t_star : ℝ := sInf S
  have ht_mem : t_star ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have ht_Icc : t_star ∈ Icc ρ (ρ + 8 * s') := ht_mem.1
  have hρ_lt_t : ρ < t_star := by
    rcases eq_or_lt_of_le ht_Icc.1 with hEq | hlt
    · exfalso; have h1 := ht_mem.2; rw [← hEq] at h1; linarith only [h1, hstart_le, hs'_pos]
    · exact hlt
  have hf_t_eq : f t_star = (39 / 10 : ℝ) * s' := by
    apply le_antisymm _ ht_mem.2
    by_contra hgt; push Not at hgt
    have hcont_t : ContinuousWithinAt f (Icc ρ (ρ + 8 * s')) t_star := hf_cont t_star ht_Icc
    have hnhds := hcont_t (Ioi_mem_nhds hgt)
    rw [Filter.mem_map, Metric.mem_nhdsWithin_iff] at hnhds
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := hnhds
    set t' : ℝ := max ρ (t_star - δ / 2)
    have ht'_Icc : t' ∈ Icc ρ (ρ + 8 * s') :=
      ⟨le_max_left _ _, max_le (by linarith only [hs'_pos]) (by linarith only [ht_Icc.2, hδ_pos])⟩
    have ht'_lt : t' < t_star := max_lt hρ_lt_t (by linarith only [hδ_pos])
    have ht'_ball : t' ∈ Metric.ball t_star δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr ht'_lt)]
      have h1 : t_star - δ / 2 ≤ t' := le_max_right _ _
      linarith only [h1, hδ_pos]
    have hft' : (39 / 10 : ℝ) * s' < f t' := hδ_sub ⟨ht'_ball, ht'_Icc⟩
    exact not_lt_of_ge (csInf_le hS_bdd ⟨ht'_Icc, hft'.le⟩) ht'_lt
  have hle_on : ∀ t ∈ Icc ρ t_star, f t < 4 * s' := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · linarith only [hf_t_eq, hs'_pos]
    · have hnot : t ∉ S := fun h => not_lt_of_ge (csInf_le hS_bdd h) hlt
      have ht_big : t ∈ Icc ρ (ρ + 8 * s') := ⟨ht.1, ht.2.trans ht_Icc.2⟩
      have hlt39 : f t < (39 / 10 : ℝ) * s' := by
        by_contra hge; push Not at hge; exact hnot ⟨ht_big, hge⟩
      linarith only [hlt39, hs'_pos]
  have hno_fr : ∀ t ∈ Icc ρ t_star, γ t ∉ frontier W'_side := fun t ht hfr =>
    hγ_disj t ⟨ht.1, ht.2.trans ht_Icc.2⟩ (hfr_in_SM (γ t) hfr (hle_on t ht))
  have hsub_W' : γ '' Icc ρ t_star ⊆ W'_side := by
    rintro _ ⟨t, ht, rfl⟩
    by_contra hnot
    have hconn : IsPreconnected (γ '' Icc ρ t_star) :=
      isPreconnected_Icc.image γ (hγ_cont.mono (Icc_subset_Icc_right ht_Icc.2))
    have h1 : ((γ '' Icc ρ t_star) ∩ W'_side).Nonempty := ⟨γ ρ, ⟨ρ, left_mem_Icc.mpr ht_Icc.1, rfl⟩, hγ_start⟩
    have h2 : ((γ '' Icc ρ t_star) ∩ (closure W'_side)ᶜ).Nonempty :=
      ⟨γ t, ⟨t, ht, rfl⟩, fun hcl => hno_fr t ht ⟨hcl, by rwa [hW'_open.interior_eq]⟩⟩
    have hcov : γ '' Icc ρ t_star ⊆ W'_side ∪ (closure W'_side)ᶜ := by
      rintro _ ⟨u, hu, rfl⟩
      by_cases huW : γ u ∈ W'_side
      · exact Or.inl huW
      · exact Or.inr (fun hcl => hno_fr u hu ⟨hcl, by rwa [hW'_open.interior_eq]⟩)
    obtain ⟨m, -, hmW, hmNot⟩ := hconn W'_side (closure W'_side)ᶜ hW'_open isClosed_closure.isOpen_compl hcov h1 h2
    exact hmNot (subset_closure hmW)
  exact ⟨t_star, ht_Icc, hsub_W' ⟨t_star, right_mem_Icc.mpr ht_Icc.1, rfl⟩, hf_t_eq⟩

/-! ## 2. Factored helpers (`K₁`/`K₂` disjointness, Case B Type I/II/III kills, seed point) -/

private theorem big_k1_k2_not_SM
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀}
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s)
    (hN : 24 ≤ N) (hC₂ : 8 ≤ C₂)
    (hscale : 8 * C₂ * thinSlabPropII13C0 * s < R_loc)
    {g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃}
    (B : ThinSlabRegionsBundle d g) :
    (∀ ρ ∈ Icc ((4 / 5 : ℝ) * s) (R_loc / (3 * C₂)),
      ∀ θ ∈ Icc (g.α + 2 * Real.pi) (g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ)),
      g.Ψ ((Real.log ρ : ℂ) + (θ : ℂ) * I) ∉ B.oh.SigmaMinus) ∧
    (∀ ρ ∈ Icc ((4 / 5 : ℝ) * s) (R_loc / (4 * C₂) - s / 4),
      ∀ θ ∈ Icc (B.ds.α₂ + 2 * Real.pi) (B.ds.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ)),
      B.ds.Ψ₂ ((Real.log ρ : ℂ) + (θ : ℂ) * I) ∉ B.oh.SigmaMinus) := by
  have hs_pos : 0 < s := hp.s_pos
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  have hs_out : 100 * s < R_loc / (2 * C₂) := by
    have h1 : 8 * C₂ * 100 * s ≤ 8 * C₂ * thinSlabPropII13C0 * s :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left thinSlabPropII13C0_ge_100 (by positivity)) hs_pos.le
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)]
    nlinarith only [h1.trans_lt hscale, hC₂_pos, hs_pos]
  have hN24 : (24 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN1 : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N)
  have hN2 : ((N - 2 : ℕ) : ℝ) + 1 = ((N - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N - 1)
  have hN3 : ((N - 3 : ℕ) : ℝ) + 1 = ((N - 2 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N - 2)
  have hN4 : ((N - 4 : ℕ) : ℝ) + 1 = ((N - 3 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N - 3)
  have hN20 : (20 : ℝ) ≤ ((N - 4 : ℕ) : ℝ) := by exact_mod_cast (show 20 ≤ N - 4 by omega)
  constructor
  · intro ρ hρ θ hθ hSM
    have hρp : 0 < ρ := by linarith only [hρ.1, hs_pos]
    have hR3_lt2 : R_loc / (3 * C₂) < R_loc / (2 * C₂) := by
      have hpos : 0 < R_loc / C₂ := div_pos (by have h := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)).mp hs_out; nlinarith only [h, hs_pos, hC₂_pos]) hC₂_pos
      linarith only [hpos, show R_loc / (3 * C₂) = (1 / 3 : ℝ) * (R_loc / C₂) by ring,
        show R_loc / (2 * C₂) = (1 / 2 : ℝ) * (R_loc / C₂) by ring]
    have hcl_E : g.Ψ ((Real.log ρ : ℂ) + (θ : ℂ) * I) ∈ closure B.oh.E := by
      have h1 : g.Ψ ((Real.log ρ : ℂ) + (θ : ℂ) * I) ∈
          closure (g.Ψ '' almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (g.α + 2 * Real.pi) (N - 2)) := by
        let seq : ℕ → ℂ := fun n =>
          (Real.log ρ : ℂ) + ((if θ < g.α + 3 * Real.pi then θ + 1 / (n + 2 : ℝ) else θ - 1 / (n + 2 : ℝ) : ℝ) : ℂ) * I
        have hw_dom : (Real.log ρ : ℂ) + (θ : ℂ) * I ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N :=
          ⟨by simp; exact Real.log_lt_log (by positivity) (by linarith only [hρ.1, hs_pos]),
           by simp; exact Real.log_lt_log hρp (hρ.2.trans_lt hR3_lt2),
           by simp; linarith only [hθ.1, Real.pi_pos], by simp; nlinarith only [hθ.2, hN1, Real.pi_pos]⟩
        have hopen_reg : IsOpen (almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N) := by
          have hEq : almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N =
              ({z : ℂ | Real.log (s / 4) < z.re} ∩ {z : ℂ | z.re < Real.log (R_loc / (2 * C₂))}) ∩
              ({z : ℂ | g.α < z.im} ∩ {z : ℂ | z.im < g.α + 2 * Real.pi * (N : ℝ)}) := by ext z; simp [almostFlatLogRegion]; tauto
          rw [hEq]
          exact ((isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)).inter
            ((isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const))
        have hcont : ContinuousAt g.Ψ ((Real.log ρ : ℂ) + (θ : ℂ) * I) :=
          (g.mg.continuous _ hw_dom).continuousAt (hopen_reg.mem_nhds hw_dom)
        have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          ((tendsto_const_div_atTop_nhds_zero_nat 1).comp (tendsto_add_atTop_nat 2)).congr
            (fun n => by dsimp [Function.comp_apply]; push_cast; rfl)
        have htend : Tendsto seq atTop (𝓝 ((Real.log ρ : ℂ) + (θ : ℂ) * I)) := by
          by_cases hlt : θ < g.α + 3 * Real.pi
          · have h1 := tendsto_const_nhds (x := θ) |>.add h0; rw [add_zero] at h1
            simpa [seq, hlt] using tendsto_const_nhds.add ((Complex.continuous_ofReal.continuousAt.tendsto.comp h1).mul tendsto_const_nhds)
          · have h1 := tendsto_const_nhds (x := θ) |>.sub h0; rw [sub_zero] at h1
            simpa [seq, hlt] using tendsto_const_nhds.add ((Complex.continuous_ofReal.continuousAt.tendsto.comp h1).mul tendsto_const_nhds)
        exact mem_closure_of_tendsto (hcont.tendsto.comp htend) (Eventually.of_forall fun n => by
          have hp1 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
          have hp2 : (1 : ℝ) / ((n : ℝ) + 2) < 1 := div_lt_one (by positivity) |>.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
          refine ⟨seq n, ⟨by simpa only [seq, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero] using hw_dom.1,
            by simpa only [seq, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero] using hw_dom.2.1,
            ?_, ?_⟩, rfl⟩
          · simp only [seq, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero, zero_add]
            split_ifs with hlt <;> linarith only [hθ.1, hp1, hp2, hlt, Real.pi_gt_three]
          · simp only [seq, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero, zero_add]
            split_ifs with hlt <;> nlinarith only [hθ.2, hp1, hp2, hlt, hN24, hN1, hN2, Real.pi_gt_three])
      exact closure_mono (fun p hp' => B.E_eq.symm ▸ Or.inl (Or.inr hp')) h1
    exact (B.oh.disjoint_E_SigmaMinus.closure_left B.oh.open_SigmaMinus).le_bot ⟨hcl_E, hSM⟩
  · intro ρ hρ θ hθ hSM
    have hρp : 0 < ρ := by linarith only [hρ.1, hs_pos]
    have hcl_E : B.ds.Ψ₂ ((Real.log ρ : ℂ) + (θ : ℂ) * I) ∈ closure B.oh.E := by
      have h1 : B.ds.Ψ₂ ((Real.log ρ : ℂ) + (θ : ℂ) * I) ∈
          closure (B.ds.Ψ₂ '' almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) (B.ds.α₂ + 2 * Real.pi) (N - 4)) := by
        let seq : ℕ → ℂ := fun n =>
          (Real.log ρ : ℂ) + ((if θ < B.ds.α₂ + 3 * Real.pi then θ + 1 / (n + 2 : ℝ) else θ - 1 / (n + 2 : ℝ) : ℝ) : ℂ) * I
        have hw_dom : (Real.log ρ : ℂ) + (θ : ℂ) * I ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) B.ds.α₂ (N - 2) :=
          ⟨by simp; exact Real.log_lt_log (by positivity) (by linarith only [hρ.1, hs_pos]),
           by simp; exact Real.log_lt_log hρp (by linarith only [hρ.2, hs_pos]),
           by simp; linarith only [hθ.1, Real.pi_pos], by simp; nlinarith only [hθ.2, hN3, Real.pi_pos]⟩
        have hopen_reg : IsOpen (almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) B.ds.α₂ (N - 2)) := by
          have hEq : almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) B.ds.α₂ (N - 2) =
              ({z : ℂ | Real.log (3 * s / 4) < z.re} ∩ {z : ℂ | z.re < Real.log (R_loc / (4 * C₂))}) ∩
              ({z : ℂ | B.ds.α₂ < z.im} ∩ {z : ℂ | z.im < B.ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ)}) := by ext z; simp [almostFlatLogRegion]; tauto
          rw [hEq]
          exact ((isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)).inter
            ((isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const))
        have hcont : ContinuousAt B.ds.Ψ₂ ((Real.log ρ : ℂ) + (θ : ℂ) * I) :=
          (B.ds.mg₂.continuous _ hw_dom).continuousAt (hopen_reg.mem_nhds hw_dom)
        have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          ((tendsto_const_div_atTop_nhds_zero_nat 1).comp (tendsto_add_atTop_nat 2)).congr
            (fun n => by dsimp [Function.comp_apply]; push_cast; rfl)
        have htend : Tendsto seq atTop (𝓝 ((Real.log ρ : ℂ) + (θ : ℂ) * I)) := by
          by_cases hlt : θ < B.ds.α₂ + 3 * Real.pi
          · have h1 := tendsto_const_nhds (x := θ) |>.add h0; rw [add_zero] at h1
            simpa [seq, hlt] using tendsto_const_nhds.add ((Complex.continuous_ofReal.continuousAt.tendsto.comp h1).mul tendsto_const_nhds)
          · have h1 := tendsto_const_nhds (x := θ) |>.sub h0; rw [sub_zero] at h1
            simpa [seq, hlt] using tendsto_const_nhds.add ((Complex.continuous_ofReal.continuousAt.tendsto.comp h1).mul tendsto_const_nhds)
        exact mem_closure_of_tendsto (hcont.tendsto.comp htend) (Eventually.of_forall fun n => by
          have hp1 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
          have hp2 : (1 : ℝ) / ((n : ℝ) + 2) < 1 := div_lt_one (by positivity) |>.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
          refine ⟨seq n, ⟨by simpa only [seq, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero] using hw_dom.1,
            by simpa only [seq, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero] using hw_dom.2.1,
            ?_, ?_⟩, rfl⟩
          · simp only [seq, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero, zero_add]
            split_ifs with hlt <;> linarith only [hθ.1, hp1, hp2, hlt, Real.pi_gt_three]
          · simp only [seq, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero, zero_add]
            split_ifs with hlt <;> nlinarith only [hθ.2, hp1, hp2, hlt, hN20, hN4, Real.pi_gt_three])
      exact closure_mono (fun p hp' => B.E_eq.symm ▸ Or.inr hp') h1
    exact (B.oh.disjoint_E_SigmaMinus.closure_left B.oh.open_SigmaMinus).le_bot ⟨hcl_E, hSM⟩

private theorem big_kill_type1_all
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀}
    {y y' : M} {s s' R_loc R_loc' : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s) (hp' : ThinSlabPairIII11 d C₁ 8 y' s')
    (hN : 24 ≤ N) (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 10000)
    (hNε : 2 * Real.pi * (N : ℝ) * ε ≤ 1 / 100)
    (hC₁ : 1 ≤ C₁) (hC₂ : 8 ≤ C₂)
    (hscale : 8 * C₂ * thinSlabPropII13C0 * s < R_loc)
    (hscale' : 8 * C₂ * thinSlabPropII13C0 * s' < R_loc')
    {g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃}
    {g' : ThinSlabPairGraph d y' s' R_loc' N ε C₂ C₃}
    (hβ : Real.sqrt ((g.T ![0, 0, 1] 0) ^ 2 + (g.T ![0, 0, 1] 1) ^ 2) ≤ 1 / 2000)
    (hβ' : Real.sqrt ((g'.T ![0, 0, 1] 0) ^ 2 + (g'.T ![0, 0, 1] 1) ^ 2) ≤ 1 / 2000)
    (B : ThinSlabRegionsBundle d g) (B' : ThinSlabRegionsBundle d g')
    (th₁ : ThinSlabTightHorizData g.mg) (th₂ : ThinSlabTightHorizData g'.mg)
    (hR_nest : R_loc' + 4 * C₂ * (dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) + s) ≤ R_loc)
    (hy'_sm : y' ∈ B.oh.SigmaMinus)
    (hCore4' : thinSlabExtrinsicBallComponent Y V y' (4 * s') ⊆
      B.oh.SigmaMinus \ (B.oh.E ∪ thinSlabExtrinsicBallComponent Y V y (4 * s)))
    (hregime :
      (dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) ≤ 4 * s ∧
       y' ∉ thinSlabExtrinsicBallComponent Y V y (8 * s) ∧
       32 * s' ≤ s ∧
       8 * s ≤ dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) + B'.base.R_out) ∨
      (4 * s < dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) ∧
       32 * s' ≤ dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) ∧
       ((7 / 8 : ℝ) * dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) ≤ B'.base.R_out ∨
        dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) - (11 / 10 : ℝ) * s ≤ B'.base.R_out)))
    (hK1_not_SM : ∀ ρ ∈ Icc ((4 / 5 : ℝ) * s) (R_loc / (3 * C₂)),
      ∀ θ ∈ Icc (g.α + 2 * Real.pi) (g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ)),
      g.Ψ ((Real.log ρ : ℂ) + (θ : ℂ) * I) ∉ B.oh.SigmaMinus)
    {q : M} (hqW : q ∈ if 0 ≤ B'.ds.L_norm ![0, 0, 1] 2 then B'.sp.W_low else B'.sp.W_high)
    (hq_ge4 : 4 * s ≤ dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)))
    {ρ : ℝ} (hρ : ρ ∈ Icc ((4 / 5 : ℝ) * s) (R_loc / (3 * C₂)))
    {θ : ℝ} (hθ : θ ∈ Icc (g.α + 2 * Real.pi) (g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ)))
    (hq_eq : q = g.Ψ ((Real.log ρ : ℂ) + (θ : ℂ) * I)) :
    False := by
  have hs_pos : 0 < s := hp.s_pos
  have hs'_pos : 0 < s' := hp'.s_pos
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  have hε_milli : ε ≤ 1 / 1000 := by linarith only [hε_le]
  have hs_out : 100 * s < R_loc / (2 * C₂) := by
    have h1 : 8 * C₂ * 100 * s ≤ 8 * C₂ * thinSlabPropII13C0 * s :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left thinSlabPropII13C0_ge_100 (by positivity)) hs_pos.le
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)]
    nlinarith only [h1.trans_lt hscale, hC₂_pos, hs_pos]
  have hs'_out : 100 * s' < R_loc' / (2 * C₂) := by
    have h1 : 8 * C₂ * 100 * s' ≤ 8 * C₂ * thinSlabPropII13C0 * s' :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left thinSlabPropII13C0_ge_100 (by positivity)) hs'_pos.le
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)]
    nlinarith only [h1.trans_lt hscale', hC₂_pos, hs'_pos]
  have hs'_out4 : 50 * s' < R_loc' / (4 * C₂) := by
    linarith only [hs'_out, show R_loc' / (2 * C₂) = 2 * (R_loc' / (4 * C₂)) by ring]
  have hN1 : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N)
  have ⟨_, hclD'_sub_D⟩ := thinSlab_nested_closure_D'_sub_D hp hp' hC₂ B B' hR_nest hy'_sm
  let W'_side : Set M := if 0 ≤ B'.ds.L_norm ![0, 0, 1] 2 then B'.sp.W_low else B'.sp.W_high
  have hW'_open : IsOpen W'_side := by dsimp [W'_side]; split_ifs <;> [exact B'.sp.W_low_open; exact B'.sp.W_high_open]
  have hW'_sub_D' : W'_side ⊆ B'.base.D := by dsimp [W'_side]; split_ifs <;> [exact B'.sp.W_low_sub_D; exact B'.sp.W_high_sub_D]
  have hW'_gt2_sm' : ∀ p ∈ W'_side, 2 * s' < dist (coordinateToEuclidean (Y p)) (coordinateToEuclidean (Y y')) →
      p ∈ B'.oh.SigmaMinus := by
    intro p hpW hgt2
    have hSM'_eq : B'.oh.SigmaMinus = W'_side \ closure (thinSlabExtrinsicBallComponent Y V y' (2 * s')) := by
      rw [B'.SigmaMinus_eq]; dsimp [W'_side]; split_ifs <;> [exact B'.sp.U_low_eq; exact B'.sp.U_high_eq]
    rw [hSM'_eq]; refine ⟨hpW, fun hcl => ?_⟩
    have hle2 : dist (coordinateToEuclidean (Y p)) (coordinateToEuclidean (Y y')) ≤ 2 * s' :=
      closure_minimal (fun m hm2 => (mem_ball.mp (connectedComponentIn_subset _ _ hm2).2).le)
        (isClosed_le ((coordinateToEuclidean.continuous.comp d.closedEmbedding.continuous).dist continuous_const) continuous_const) hcl
    linarith only [hle2, hgt2]
  have hfrW'_in_SM : ∀ p ∈ frontier W'_side,
      dist (coordinateToEuclidean (Y p)) (coordinateToEuclidean (Y y')) < 4 * s' → p ∈ B.oh.SigmaMinus :=
    fun p hpfr hlt => (hCore4' (thinSlab_frontier_W_side_in_Core4 hp' hN hε_pos hε_milli hC₂ hscale' B' hpfr hlt)).1
  by_cases hgt : (38 / 10 : ℝ) * s' < dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y'))
  · exact thinSlab_nested_big_kill_type1 hp hp' hN hε_pos hε_le hNε hC₁ hC₂ hscale hscale' hβ hβ'
      B B' th₁ th₂ hR_nest hy'_sm hregime (hW'_gt2_sm' q hqW (by linarith only [hgt, hs'_pos])) hgt hq_ge4 hρ hθ hq_eq
  · push Not at hgt
    have hρp : 0 < ρ := by linarith only [hρ.1, hs_pos]
    have hR3_lt2 : R_loc / (3 * C₂) < R_loc / (2 * C₂) := by
      have hpos : 0 < R_loc / C₂ := div_pos (by have h := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)).mp hs_out; nlinarith only [h, hs_pos, hC₂_pos]) hC₂_pos
      linarith only [hpos, show R_loc / (3 * C₂) = (1 / 3 : ℝ) * (R_loc / C₂) by ring,
        show R_loc / (2 * C₂) = (1 / 2 : ℝ) * (R_loc / C₂) by ring]
    have hρ_lt_R4 : ρ < R_loc / (4 * C₂) := by
      have hdom : (Real.log ρ : ℂ) + (θ : ℂ) * I ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N :=
        ⟨by simp; exact Real.log_lt_log (by positivity) (by linarith only [hρ.1, hs_pos]),
         by simp; exact Real.log_lt_log hρp (hρ.2.trans_lt hR3_lt2),
         by simp; linarith only [hθ.1, Real.pi_pos], by simp; nlinarith only [hθ.2, hN1, Real.pi_pos]⟩
      have hsq := thinSlab_dist_sq_g_eq B.ds hdom
      have hre : ((Real.log ρ : ℂ) + (θ : ℂ) * I).re = Real.log ρ := by simp
      rw [← hq_eq, hre, Real.exp_log hρp] at hsq
      have hρ_le_d : ρ ≤ dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) :=
        le_of_sq_le_sq (by nlinarith only [hsq, sq_nonneg (B.ds.u_norm ((Real.log ρ : ℂ) + (θ : ℂ) * I))]) dist_nonneg
      have hq_lt_R : dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) < B.base.R_out :=
        mem_ball.mp (B.base.D_maps (hclD'_sub_D (subset_closure (hW'_sub_D' hqW))))
      linarith only [hρ_le_d, hq_lt_R, B.base.R_out_mem.2, hs_pos]
    have hρ_end_lt3 : ρ + 8 * s' < R_loc / (3 * C₂) := by
      have hR'leR : R_loc' ≤ R_loc := by
        nlinarith only [hR_nest, hC₂_pos, hs_pos,
          dist_nonneg (x := coordinateToEuclidean (Y y')) (y := coordinateToEuclidean (Y y))]
      have h8_25 : 8 * s' < R_loc / (25 * C₂) := by
        have h1 : 8 * s' < R_loc' / (25 * C₂) := by
          linarith only [hs'_out4, hs'_pos, show R_loc' / (4 * C₂) = (25 / 4 : ℝ) * (R_loc' / (25 * C₂)) by ring]
        exact h1.trans_le (div_le_div_of_nonneg_right hR'leR (by positivity))
      have hpos : 0 < R_loc / C₂ := div_pos (by have h := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)).mp hs_out; nlinarith only [h, hs_pos, hC₂_pos]) hC₂_pos
      linarith only [hρ_lt_R4, h8_25, hpos,
        show R_loc / (4 * C₂) = (1 / 4 : ℝ) * (R_loc / C₂) by ring,
        show R_loc / (25 * C₂) = (1 / 25 : ℝ) * (R_loc / C₂) by ring,
        show R_loc / (3 * C₂) = (1 / 3 : ℝ) * (R_loc / C₂) by ring]
    let γ : ℝ → M := fun t => g.Ψ ((Real.log t : ℂ) + (θ : ℂ) * I)
    have hdom_seg : ∀ t ∈ Icc ρ (ρ + 8 * s'),
        (Real.log t : ℂ) + (θ : ℂ) * I ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N := fun t ht =>
      ⟨by simp; exact Real.log_lt_log (by positivity) (by linarith only [ht.1, hρ.1, hs_pos]),
       by simp; exact Real.log_lt_log (hρp.trans_le ht.1) ((ht.2.trans_lt hρ_end_lt3).trans hR3_lt2),
       by simp; linarith only [hθ.1, Real.pi_pos], by simp; nlinarith only [hθ.2, hN1, Real.pi_pos]⟩
    have hγ_cont : ContinuousOn γ (Icc ρ (ρ + 8 * s')) :=
      g.mg.continuous.comp (fun t ht => by
        have htp : 0 < t := hρp.trans_le ht.1
        exact ((Complex.continuous_ofReal.continuousAt.comp (f := Real.log) (Real.continuousAt_log htp.ne')).add
          continuousAt_const).continuousWithinAt) hdom_seg
    have hend_gt : (39 / 10 : ℝ) * s' < dist (coordinateToEuclidean (Y (γ (ρ + 8 * s')))) (coordinateToEuclidean (Y y')) := by
      obtain ⟨hdp_lo, _, _⟩ := thinSlab_g_radial_shift_bounds hp hN hε_pos hε_le hC₂ hscale hβ
        (ρ := ρ) (δ := 8 * s') (θ := θ) (by linarith only [hρ.1, hs_pos]) (by positivity)
        (hρ_end_lt3.trans hR3_lt2) (by linarith only [hθ.1, Real.pi_pos]) (by nlinarith only [hθ.2, hN1, Real.pi_pos])
      have hd_ge : (99 / 100 : ℝ) * (8 * s') ≤ dist (coordinateToEuclidean (Y (γ (ρ + 8 * s')))) (coordinateToEuclidean (Y q)) := by
        rw [hq_eq]; exact hdp_lo.trans (norm_spatialGraphProjection_sub_le_dist _ _)
      have htri := dist_triangle (coordinateToEuclidean (Y (γ (ρ + 8 * s')))) (coordinateToEuclidean (Y y'))
        (coordinateToEuclidean (Y q))
      rw [dist_comm (coordinateToEuclidean (Y y'))] at htri
      linarith only [hd_ge, htri, hgt, hs'_pos]
    obtain ⟨t_star, ht_Icc, ht_W', ht_dist⟩ := thinSlab_radial_escape_to_39s d hs'_pos hW'_open hfrW'_in_SM hγ_cont
      (by dsimp only [γ]; rwa [← hq_eq])
      (fun t ht => hK1_not_SM t ⟨hρ.1.trans ht.1, ht.2.trans hρ_end_lt3.le⟩ θ hθ)
      (by dsimp only [γ]; rw [← hq_eq]; linarith only [hgt, hs'_pos]) hend_gt
    have hmono := thinSlab_radial_strict_mono_sq_any B.ds.mg_norm hε_pos.le hε_milli (θ := θ) (r₁ := ρ) (r₂ := t_star)
      hρp (fun t ht => hdom_seg t ⟨ht.1, ht.2.trans ht_Icc.2⟩) (fun t ht => by
        have hu := B.ds.height_3ρ _ (hdom_seg t ⟨ht.1.le, ht.2.le.trans ht_Icc.2⟩)
          (by simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero,
                Real.exp_log (hρp.trans ht.1)]; linarith only [ht.1, hρ.1, hs_pos])
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero,
          Real.exp_log (hρp.trans ht.1)] at hu
        linarith only [hu, hρp.trans ht.1])
    have hge4_star : 4 * s ≤ dist (coordinateToEuclidean (Y (γ t_star))) (coordinateToEuclidean (Y y)) := by
      have hsq1 := thinSlab_dist_sq_g_eq B.ds (hdom_seg ρ (left_mem_Icc.mpr (by linarith only [hs'_pos])))
      have hsq2 := thinSlab_dist_sq_g_eq B.ds (hdom_seg t_star ht_Icc)
      have hre1 : ((Real.log ρ : ℂ) + (θ : ℂ) * I).re = Real.log ρ := by simp
      have hre2 : ((Real.log t_star : ℂ) + (θ : ℂ) * I).re = Real.log t_star := by simp
      rw [← hq_eq, hre1, Real.exp_log hρp] at hsq1
      rw [hre2, Real.exp_log (hρp.trans_le ht_Icc.1)] at hsq2
      have hle := hmono.monotoneOn (left_mem_Icc.mpr ht_Icc.1) (right_mem_Icc.mpr ht_Icc.1) ht_Icc.1
      have h4sq : (4 * s) ^ 2 ≤ dist (coordinateToEuclidean (Y (γ t_star))) (coordinateToEuclidean (Y y)) ^ 2 := by
        have hq4 : (4 * s) ^ 2 ≤ dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hq_ge4 2
        dsimp only [γ] at hsq2 hle ⊢; linarith only [hq4, hsq1, hsq2, hle]
      exact le_of_sq_le_sq h4sq dist_nonneg
    exact thinSlab_nested_big_kill_type1 hp hp' hN hε_pos hε_le hNε hC₁ hC₂ hscale hscale' hβ hβ'
      B B' th₁ th₂ hR_nest hy'_sm hregime
      (hW'_gt2_sm' (γ t_star) ht_W' (by linarith only [ht_dist, hs'_pos]))
      (by linarith only [ht_dist, hs'_pos]) hge4_star ⟨hρ.1.trans ht_Icc.1, ht_Icc.2.trans hρ_end_lt3.le⟩ hθ rfl

private theorem big_kill_type2_all
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀}
    {y y' : M} {s s' R_loc R_loc' : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s) (hp' : ThinSlabPairIII11 d C₁ 8 y' s')
    (hN : 24 ≤ N) (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 10000)
    (hNε : 2 * Real.pi * (N : ℝ) * ε ≤ 1 / 100)
    (hC₁ : 1 ≤ C₁) (hC₂ : 8 ≤ C₂)
    (hscale : 8 * C₂ * thinSlabPropII13C0 * s < R_loc)
    (hscale' : 8 * C₂ * thinSlabPropII13C0 * s' < R_loc')
    {g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃}
    {g' : ThinSlabPairGraph d y' s' R_loc' N ε C₂ C₃}
    (hβ : Real.sqrt ((g.T ![0, 0, 1] 0) ^ 2 + (g.T ![0, 0, 1] 1) ^ 2) ≤ 1 / 2000)
    (hβ' : Real.sqrt ((g'.T ![0, 0, 1] 0) ^ 2 + (g'.T ![0, 0, 1] 1) ^ 2) ≤ 1 / 2000)
    (B : ThinSlabRegionsBundle d g) (B' : ThinSlabRegionsBundle d g')
    (th₁ : ThinSlabTightHorizData g.mg) (th₂ : ThinSlabTightHorizData g'.mg)
    (hR_nest : R_loc' + 4 * C₂ * (dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) + s) ≤ R_loc)
    (hy'_sm : y' ∈ B.oh.SigmaMinus)
    (hCore4' : thinSlabExtrinsicBallComponent Y V y' (4 * s') ⊆
      B.oh.SigmaMinus \ (B.oh.E ∪ thinSlabExtrinsicBallComponent Y V y (4 * s)))
    (hregime :
      (dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) ≤ 4 * s ∧
       y' ∉ thinSlabExtrinsicBallComponent Y V y (8 * s) ∧
       32 * s' ≤ s ∧
       8 * s ≤ dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) + B'.base.R_out) ∨
      (4 * s < dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) ∧
       32 * s' ≤ dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) ∧
       ((7 / 8 : ℝ) * dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) ≤ B'.base.R_out ∨
        dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) - (11 / 10 : ℝ) * s ≤ B'.base.R_out)))
    (hK2_not_SM : ∀ ρ ∈ Icc ((4 / 5 : ℝ) * s) (R_loc / (4 * C₂) - s / 4),
      ∀ θ ∈ Icc (B.ds.α₂ + 2 * Real.pi) (B.ds.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ)),
      B.ds.Ψ₂ ((Real.log ρ : ℂ) + (θ : ℂ) * I) ∉ B.oh.SigmaMinus)
    {q : M} (hqW : q ∈ if 0 ≤ B'.ds.L_norm ![0, 0, 1] 2 then B'.sp.W_low else B'.sp.W_high)
    (hq_ge4 : 4 * s ≤ dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)))
    {ρ : ℝ} (hρ : ρ ∈ Icc ((4 / 5 : ℝ) * s) (R_loc / (4 * C₂) - s / 4))
    {θ : ℝ} (hθ : θ ∈ Icc (B.ds.α₂ + 2 * Real.pi) (B.ds.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ)))
    (hq_eq : q = B.ds.Ψ₂ ((Real.log ρ : ℂ) + (θ : ℂ) * I)) :
    False := by
  have hs_pos : 0 < s := hp.s_pos
  have hs'_pos : 0 < s' := hp'.s_pos
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  have hε_milli : ε ≤ 1 / 1000 := by linarith only [hε_le]
  have hs_out : 100 * s < R_loc / (2 * C₂) := by
    have h1 : 8 * C₂ * 100 * s ≤ 8 * C₂ * thinSlabPropII13C0 * s :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left thinSlabPropII13C0_ge_100 (by positivity)) hs_pos.le
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)]
    nlinarith only [h1.trans_lt hscale, hC₂_pos, hs_pos]
  have hs_out4 : 50 * s < R_loc / (4 * C₂) := by
    linarith only [hs_out, show R_loc / (2 * C₂) = 2 * (R_loc / (4 * C₂)) by ring]
  have hN2 : ((N - 2 : ℕ) : ℝ) + 1 = ((N - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N - 1)
  have hN3 : ((N - 3 : ℕ) : ℝ) + 1 = ((N - 2 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N - 2)
  have ⟨_, hclD'_sub_D⟩ := thinSlab_nested_closure_D'_sub_D hp hp' hC₂ B B' hR_nest hy'_sm
  let W'_side : Set M := if 0 ≤ B'.ds.L_norm ![0, 0, 1] 2 then B'.sp.W_low else B'.sp.W_high
  have hW'_open : IsOpen W'_side := by dsimp [W'_side]; split_ifs <;> [exact B'.sp.W_low_open; exact B'.sp.W_high_open]
  have hW'_sub_D' : W'_side ⊆ B'.base.D := by dsimp [W'_side]; split_ifs <;> [exact B'.sp.W_low_sub_D; exact B'.sp.W_high_sub_D]
  have hW'_gt2_sm' : ∀ p ∈ W'_side, 2 * s' < dist (coordinateToEuclidean (Y p)) (coordinateToEuclidean (Y y')) →
      p ∈ B'.oh.SigmaMinus := by
    intro p hpW hgt2
    have hSM'_eq : B'.oh.SigmaMinus = W'_side \ closure (thinSlabExtrinsicBallComponent Y V y' (2 * s')) := by
      rw [B'.SigmaMinus_eq]; dsimp [W'_side]; split_ifs <;> [exact B'.sp.U_low_eq; exact B'.sp.U_high_eq]
    rw [hSM'_eq]; refine ⟨hpW, fun hcl => ?_⟩
    have hle2 : dist (coordinateToEuclidean (Y p)) (coordinateToEuclidean (Y y')) ≤ 2 * s' :=
      closure_minimal (fun m hm2 => (mem_ball.mp (connectedComponentIn_subset _ _ hm2).2).le)
        (isClosed_le ((coordinateToEuclidean.continuous.comp d.closedEmbedding.continuous).dist continuous_const) continuous_const) hcl
    linarith only [hle2, hgt2]
  have hfrW'_in_SM : ∀ p ∈ frontier W'_side,
      dist (coordinateToEuclidean (Y p)) (coordinateToEuclidean (Y y')) < 4 * s' → p ∈ B.oh.SigmaMinus :=
    fun p hpfr hlt => (hCore4' (thinSlab_frontier_W_side_in_Core4 hp' hN hε_pos hε_milli hC₂ hscale' B' hpfr hlt)).1
  by_cases hgt : (38 / 10 : ℝ) * s' < dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y'))
  · exact thinSlab_nested_big_kill_type2 hp hp' hN hε_pos hε_le hNε hC₁ hC₂ hscale hscale' hβ hβ'
      B B' th₁ th₂ hR_nest hy'_sm hregime (hW'_gt2_sm' q hqW (by linarith only [hgt, hs'_pos])) hgt hq_ge4 hρ hθ hq_eq
  · push Not at hgt
    have hρp : 0 < ρ := by linarith only [hρ.1, hs_pos]
    have hR4_ext : R_loc / (4 * C₂) < (7 / 24 : ℝ) * R_loc / C₂ := by
      have hpos : 0 < R_loc / (4 * C₂) := by linarith only [hs_out4, hs_pos]
      linarith only [hpos, show (7 / 24 : ℝ) * R_loc / C₂ = (7 / 6 : ℝ) * (R_loc / (4 * C₂)) by ring]
    have hρ_end_lt : ρ + 8 * s' < R_loc / (4 * C₂) - s / 4 := by
      have hdom_q : (Real.log ρ : ℂ) + (θ : ℂ) * I ∈ thinSlabOtherHalfUExt s R_loc C₂ g.α N :=
        ⟨by simp; exact Real.log_lt_log (by positivity) (by linarith only [hρ.1, hs_pos]),
         by simp; exact Real.log_lt_log hρp (by linarith only [hρ.2, hR4_ext, hs_pos]),
         by simp; rw [B.ds.α₂_eq] at hθ; linarith only [hθ.1, Real.pi_pos],
         by simp; rw [B.ds.α₂_eq] at hθ; nlinarith only [hθ.2, hN2, hN3, Real.pi_pos]⟩
      have hsq := thinSlab_dist_sq_Ψ₂_eq B.ds hdom_q
      have hre : ((Real.log ρ : ℂ) + (θ : ℂ) * I).re = Real.log ρ := by simp
      rw [← hq_eq, hre, Real.exp_log hρp] at hsq
      have hρ_le_d : ρ ≤ dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) :=
        le_of_sq_le_sq (by nlinarith only [hsq, sq_nonneg (B.ds.u₂_norm ((Real.log ρ : ℂ) + (θ : ℂ) * I))]) dist_nonneg
      rcases hregime with ⟨-, -, h32, -⟩ | ⟨hfar, h32, hbig⟩
      · have hq_lt_R : dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) < B.base.R_out :=
          mem_ball.mp (B.base.D_maps (hclD'_sub_D (subset_closure (hW'_sub_D' hqW))))
        linarith only [hρ_le_d, hq_lt_R, B.base.R_out_mem.2, h32, hs_pos, hs'_pos]
      · have ⟨hD32_lt, _⟩ := thinSlab_nested_far_bigOverlap_bounds hp hp' hC₂ hscale B' hR_nest hfar hbig
        have htri := dist_triangle (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y'))
          (coordinateToEuclidean (Y y))
        have hR5_R4 : R_loc / (5 * C₂) = (4 / 5 : ℝ) * (R_loc / (4 * C₂)) := by ring
        linarith only [hρ_le_d, htri, hgt, h32, hD32_lt, hR5_R4, hfar, hs_pos, hs'_pos]
    let γ : ℝ → M := fun t => B.ds.Ψ₂ ((Real.log t : ℂ) + (θ : ℂ) * I)
    have hdom_seg : ∀ t ∈ Icc ρ (ρ + 8 * s'),
        (Real.log t : ℂ) + (θ : ℂ) * I ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) B.ds.α₂ (N - 2) := fun t ht =>
      ⟨by simp; exact Real.log_lt_log (by positivity) (by linarith only [ht.1, hρ.1, hs_pos]),
       by simp; exact Real.log_lt_log (hρp.trans_le ht.1) (by linarith only [ht.2, hρ_end_lt, hs_pos]),
       by simp; linarith only [hθ.1, Real.pi_pos], by simp; nlinarith only [hθ.2, hN3, Real.pi_pos]⟩
    have hdom_ext : ∀ t ∈ Icc ρ (ρ + 8 * s'),
        (Real.log t : ℂ) + (θ : ℂ) * I ∈ thinSlabOtherHalfUExt s R_loc C₂ g.α N := fun t ht =>
      ⟨by simp; exact Real.log_lt_log (by positivity) (by linarith only [ht.1, hρ.1, hs_pos]),
       by simp; exact Real.log_lt_log (hρp.trans_le ht.1) (by linarith only [ht.2, hρ_end_lt, hR4_ext, hs_pos]),
       by simp; rw [B.ds.α₂_eq] at hθ; linarith only [hθ.1, Real.pi_pos],
       by simp; rw [B.ds.α₂_eq] at hθ; nlinarith only [hθ.2, hN2, hN3, Real.pi_pos]⟩
    have hγ_cont : ContinuousOn γ (Icc ρ (ρ + 8 * s')) :=
      B.ds.mg₂.continuous.comp (fun t ht => by
        have htp : 0 < t := hρp.trans_le ht.1
        exact ((Complex.continuous_ofReal.continuousAt.comp (f := Real.log) (Real.continuousAt_log htp.ne')).add
          continuousAt_const).continuousWithinAt) hdom_seg
    have hend_gt : (39 / 10 : ℝ) * s' < dist (coordinateToEuclidean (Y (γ (ρ + 8 * s')))) (coordinateToEuclidean (Y y')) := by
      have hd_ge : 8 * s' ≤ dist (coordinateToEuclidean (Y (γ (ρ + 8 * s')))) (coordinateToEuclidean (Y q)) := by
        have h1 : dist (coordinateToEuclidean (Y (γ (ρ + 8 * s')))) (coordinateToEuclidean (Y q)) =
            ‖coordinateToEuclidean (B.ds.L_norm (Y (γ (ρ + 8 * s')) - Y q))‖ := by
          rw [orthogonal_coord_norm_eq B.ds.L_orth, map_sub, dist_eq_norm]
        rw [h1, show Y (γ (ρ + 8 * s')) - Y q = (Y (γ (ρ + 8 * s')) - Y y) - (Y q - Y y) by abel, map_sub,
          B.ds.Ψ₂_graph_ext _ (hdom_ext (ρ + 8 * s') (right_mem_Icc.mpr (by linarith only [hs'_pos]))),
          hq_eq, B.ds.Ψ₂_graph_ext _ (hdom_ext ρ (left_mem_Icc.mpr (by linarith only [hs'_pos])))]
        have hexp1 : exp ((Real.log ρ : ℂ) + (θ : ℂ) * I) = (ρ : ℂ) * exp ((θ : ℂ) * I) := by
          rw [exp_add, ← Complex.ofReal_exp, Real.exp_log hρp]
        have hexp2 : exp ((Real.log (ρ + 8 * s') : ℂ) + (θ : ℂ) * I) = ((ρ + 8 * s' : ℝ) : ℂ) * exp ((θ : ℂ) * I) := by
          rw [exp_add, ← Complex.ofReal_exp, Real.exp_log (by linarith only [hρp, hs'_pos])]
        refine le_of_sq_le_sq ?_ (norm_nonneg _)
        rw [← real_inner_self_eq_norm_sq, coordinateToEuclidean_apply, EuclideanSpace.inner_toLp_toLp, star_trivial]
        simp only [dotProduct, Fin.sum_univ_three, Pi.sub_apply, logarithmicGraph, hexp1, hexp2,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
          mul_re, mul_im, ofReal_re, ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
          zero_mul, sub_zero, add_zero]
        have hcs := Real.cos_sq_add_sin_sq θ
        nlinarith only [hcs, sq_nonneg (B.ds.u₂_norm ((Real.log (ρ + 8 * s') : ℂ) + (θ : ℂ) * I) -
          B.ds.u₂_norm ((Real.log ρ : ℂ) + (θ : ℂ) * I)), hs'_pos]
      have htri := dist_triangle (coordinateToEuclidean (Y (γ (ρ + 8 * s')))) (coordinateToEuclidean (Y y'))
        (coordinateToEuclidean (Y q))
      rw [dist_comm (coordinateToEuclidean (Y y'))] at htri
      linarith only [hd_ge, htri, hgt, hs'_pos]
    obtain ⟨t_star, ht_Icc, ht_W', ht_dist⟩ := thinSlab_radial_escape_to_39s d hs'_pos hW'_open hfrW'_in_SM hγ_cont
      (by dsimp only [γ]; rwa [← hq_eq])
      (fun t ht => hK2_not_SM t ⟨hρ.1.trans ht.1, ht.2.trans hρ_end_lt.le⟩ θ hθ)
      (by dsimp only [γ]; rw [← hq_eq]; linarith only [hgt, hs'_pos]) hend_gt
    have hmg₂_norm : AlmostFlatMultigraph (fun p => Y p - Y y) (surfaceCurvatureScale Y) B.ds.L_norm
        B.ds.Ψ₂ B.ds.u₂_norm (3 * s / 4) (R_loc / (4 * C₂)) B.ds.α₂ (N - 2) (1 / 1000) := by
      rcases B.ds.choice with ⟨hff, hL, _⟩ | ⟨hft, hL, _⟩
      · rw [hL, B.ds.u₂_norm_eq.1 hff]; exact B.ds.mg₂
      · rw [hL, B.ds.u₂_norm_eq.2 hft]; exact almostFlatMultigraph_flip_sign B.ds.mg₂
    have hmono := thinSlab_radial_strict_mono_sq_any hmg₂_norm (by norm_num) le_rfl (θ := θ) (r₁ := ρ) (r₂ := t_star)
      hρp (fun t ht => hdom_seg t ⟨ht.1, ht.2.trans ht_Icc.2⟩) (fun t ht => by
        have h1 := B.ds.height₂ _ (hdom_seg t ⟨ht.1.le, ht.2.le.trans ht_Icc.2⟩)
        have hu_eq : |B.ds.u₂_norm ((Real.log t : ℂ) + (θ : ℂ) * I)| = |B.ds.u₂ ((Real.log t : ℂ) + (θ : ℂ) * I)| := by
          rcases B.ds.choice with ⟨hff, _, _⟩ | ⟨hft, _, _⟩
          · rw [B.ds.u₂_norm_eq.1 hff]
          · rw [B.ds.u₂_norm_eq.2 hft]; dsimp only; rw [abs_neg]
        rw [hu_eq]
        simpa only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero,
          Real.exp_log (hρp.trans ht.1)] using h1)
    have hge4_star : 4 * s ≤ dist (coordinateToEuclidean (Y (γ t_star))) (coordinateToEuclidean (Y y)) := by
      have hsq1 := thinSlab_dist_sq_Ψ₂_eq B.ds (hdom_ext ρ (left_mem_Icc.mpr (by linarith only [hs'_pos])))
      have hsq2 := thinSlab_dist_sq_Ψ₂_eq B.ds (hdom_ext t_star ht_Icc)
      have hre1 : ((Real.log ρ : ℂ) + (θ : ℂ) * I).re = Real.log ρ := by simp
      have hre2 : ((Real.log t_star : ℂ) + (θ : ℂ) * I).re = Real.log t_star := by simp
      rw [← hq_eq, hre1, Real.exp_log hρp] at hsq1
      rw [hre2, Real.exp_log (hρp.trans_le ht_Icc.1)] at hsq2
      have hle := hmono.monotoneOn (left_mem_Icc.mpr ht_Icc.1) (right_mem_Icc.mpr ht_Icc.1) ht_Icc.1
      have h4sq : (4 * s) ^ 2 ≤ dist (coordinateToEuclidean (Y (γ t_star))) (coordinateToEuclidean (Y y)) ^ 2 := by
        have hq4 : (4 * s) ^ 2 ≤ dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hq_ge4 2
        dsimp only [γ] at hsq2 hle ⊢; linarith only [hq4, hsq1, hsq2, hle]
      exact le_of_sq_le_sq h4sq dist_nonneg
    exact thinSlab_nested_big_kill_type2 hp hp' hN hε_pos hε_le hNε hC₁ hC₂ hscale hscale' hβ hβ'
      B B' th₁ th₂ hR_nest hy'_sm hregime
      (hW'_gt2_sm' (γ t_star) ht_W' (by linarith only [ht_dist, hs'_pos]))
      (by linarith only [ht_dist, hs'_pos]) hge4_star ⟨hρ.1.trans ht_Icc.1, ht_Icc.2.trans hρ_end_lt.le⟩ hθ rfl

private theorem big_kill_type3_all
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀}
    {y y' : M} {s s' R_loc R_loc' : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s) (hp' : ThinSlabPairIII11 d C₁ 8 y' s')
    (hN : 24 ≤ N) (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 10000)
    (hNε : 2 * Real.pi * (N : ℝ) * ε ≤ 1 / 100)
    (hC₁ : 1 ≤ C₁) (hC₂ : 8 ≤ C₂)
    (hscale : 8 * C₂ * thinSlabPropII13C0 * s < R_loc)
    (hscale' : 8 * C₂ * thinSlabPropII13C0 * s' < R_loc')
    {g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃}
    {g' : ThinSlabPairGraph d y' s' R_loc' N ε C₂ C₃}
    (hβ : Real.sqrt ((g.T ![0, 0, 1] 0) ^ 2 + (g.T ![0, 0, 1] 1) ^ 2) ≤ 1 / 2000)
    (hβ' : Real.sqrt ((g'.T ![0, 0, 1] 0) ^ 2 + (g'.T ![0, 0, 1] 1) ^ 2) ≤ 1 / 2000)
    (B : ThinSlabRegionsBundle d g) (B' : ThinSlabRegionsBundle d g')
    (th₁ : ThinSlabTightHorizData g.mg) (th₂ : ThinSlabTightHorizData g'.mg)
    (hR_nest : R_loc' + 4 * C₂ * (dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) + s) ≤ R_loc)
    (hy'_sm : y' ∈ B.oh.SigmaMinus)
    (hCore4' : thinSlabExtrinsicBallComponent Y V y' (4 * s') ⊆
      B.oh.SigmaMinus \ (B.oh.E ∪ thinSlabExtrinsicBallComponent Y V y (4 * s)))
    (hregime :
      (dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) ≤ 4 * s ∧
       y' ∉ thinSlabExtrinsicBallComponent Y V y (8 * s) ∧
       32 * s' ≤ s ∧
       8 * s ≤ dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) + B'.base.R_out) ∨
      (4 * s < dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) ∧
       32 * s' ≤ dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) ∧
       ((7 / 8 : ℝ) * dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) ≤ B'.base.R_out ∨
        dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) - (11 / 10 : ℝ) * s ≤ B'.base.R_out)))
    (hkill1 : ∀ q ∈ (if 0 ≤ B'.ds.L_norm ![0, 0, 1] 2 then B'.sp.W_low else B'.sp.W_high),
      4 * s ≤ dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) →
      ∀ ρ ∈ Icc ((4 / 5 : ℝ) * s) (R_loc / (3 * C₂)),
      ∀ θ ∈ Icc (g.α + 2 * Real.pi) (g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ)),
      q = g.Ψ ((Real.log ρ : ℂ) + (θ : ℂ) * I) → False)
    (hkill2 : ∀ q ∈ (if 0 ≤ B'.ds.L_norm ![0, 0, 1] 2 then B'.sp.W_low else B'.sp.W_high),
      4 * s ≤ dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) →
      ∀ ρ ∈ Icc ((4 / 5 : ℝ) * s) (R_loc / (4 * C₂) - s / 4),
      ∀ θ ∈ Icc (B.ds.α₂ + 2 * Real.pi) (B.ds.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ)),
      q = B.ds.Ψ₂ ((Real.log ρ : ℂ) + (θ : ℂ) * I) → False)
    {q : M} (hqW : q ∈ if 0 ≤ B'.ds.L_norm ![0, 0, 1] 2 then B'.sp.W_low else B'.sp.W_high)
    (hqOpp : q ∈ if 0 ≤ B.ds.L_norm ![0, 0, 1] 2 then B.sp.U_high else B.sp.U_low)
    (hq_ge4 : 4 * s ≤ dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y))) :
    False := by
  have hs_pos : 0 < s := hp.s_pos
  have hs'_pos : 0 < s' := hp'.s_pos
  have hε_milli : ε ≤ 1 / 1000 := by linarith only [hε_le]
  have hN24 : (24 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN1 : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N)
  have hN3 : ((N - 3 : ℕ) : ℝ) + 1 = ((N - 2 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N - 2)
  have hN4 : ((N - 4 : ℕ) : ℝ) + 1 = ((N - 3 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N - 3)
  have hN20 : (20 : ℝ) ≤ ((N - 4 : ℕ) : ℝ) := by exact_mod_cast (show 20 ≤ N - 4 by omega)
  have hN22 : (22 : ℝ) ≤ ((N - 2 : ℕ) : ℝ) := by exact_mod_cast (show 22 ≤ N - 2 by omega)
  have ⟨_, hclD'_sub_D⟩ := thinSlab_nested_closure_D'_sub_D hp hp' hC₂ B B' hR_nest hy'_sm
  let W'_side : Set M := if 0 ≤ B'.ds.L_norm ![0, 0, 1] 2 then B'.sp.W_low else B'.sp.W_high
  let B_opp : Set M := if 0 ≤ B.ds.L_norm ![0, 0, 1] 2 then B.sp.U_high else B.sp.U_low
  have hW'_open : IsOpen W'_side := by dsimp [W'_side]; split_ifs <;> [exact B'.sp.W_low_open; exact B'.sp.W_high_open]
  have hW'_sub_D' : W'_side ⊆ B'.base.D := by dsimp [W'_side]; split_ifs <;> [exact B'.sp.W_low_sub_D; exact B'.sp.W_high_sub_D]
  have hBopp_open : IsOpen B_opp := by dsimp [B_opp]; split_ifs <;> [exact B.sp.U_high_open; exact B.sp.U_low_open]
  have hW'_gt2_sm' : ∀ p ∈ W'_side, 2 * s' < dist (coordinateToEuclidean (Y p)) (coordinateToEuclidean (Y y')) →
      p ∈ B'.oh.SigmaMinus := by
    intro p hpW hgt2
    have hSM'_eq : B'.oh.SigmaMinus = W'_side \ closure (thinSlabExtrinsicBallComponent Y V y' (2 * s')) := by
      rw [B'.SigmaMinus_eq]; dsimp [W'_side]; split_ifs <;> [exact B'.sp.U_low_eq; exact B'.sp.U_high_eq]
    rw [hSM'_eq]; refine ⟨hpW, fun hcl => ?_⟩
    have hle2 : dist (coordinateToEuclidean (Y p)) (coordinateToEuclidean (Y y')) ≤ 2 * s' :=
      closure_minimal (fun m hm2 => (mem_ball.mp (connectedComponentIn_subset _ _ hm2).2).le)
        (isClosed_le ((coordinateToEuclidean.continuous.comp d.closedEmbedding.continuous).dist continuous_const) continuous_const) hcl
    linarith only [hle2, hgt2]
  have hfrW'_in_SM : ∀ p ∈ frontier W'_side,
      dist (coordinateToEuclidean (Y p)) (coordinateToEuclidean (Y y')) < 4 * s' → p ∈ B.oh.SigmaMinus :=
    fun p hpfr hlt => (hCore4' (thinSlab_frontier_W_side_in_Core4 hp' hN hε_pos hε_milli hC₂ hscale' B' hpfr hlt)).1
  by_cases hgt : (38 / 10 : ℝ) * s' < dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y'))
  · exact thinSlab_nested_big_kill_type3 hp hp' hN hε_pos hε_le hNε hC₁ hC₂ hscale hscale' hβ hβ'
      B B' th₁ th₂ hR_nest hy'_sm hregime
      (subset_closure (hW'_gt2_sm' q hqW (by linarith only [hgt, hs'_pos])))
      (subset_closure hqOpp) hgt hq_ge4
  · push Not at hgt
    let O : Set M := W'_side ∩ B_opp ∩ {m | dist (coordinateToEuclidean (Y m)) (coordinateToEuclidean (Y y')) < (385 / 100 : ℝ) * s'}
    have hO_open : IsOpen O :=
      (hW'_open.inter hBopp_open).inter
        (isOpen_lt ((coordinateToEuclidean.continuous.comp d.closedEmbedding.continuous).dist continuous_const) continuous_const)
    have hqO : q ∈ O := ⟨⟨hqW, hqOpp⟩, show dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y')) < (385 / 100 : ℝ) * s' by linarith only [hgt, hs'_pos]⟩
    have hclO_sub_D' : closure O ⊆ closure B'.base.D := closure_mono (fun m hm => hW'_sub_D' hm.1.1)
    have hclO_cpt : IsCompact (closure O) := B'.base.D_compact.of_isClosed_subset isClosed_closure hclO_sub_D'
    obtain ⟨q_max, hqmax_cl, hqmax_max⟩ := hclO_cpt.exists_isMaxOn ⟨q, subset_closure hqO⟩
      ((coordinateToEuclidean.continuous.comp d.closedEmbedding.continuous).dist continuous_const).continuousOn
    have hqmax_ge4 : 4 * s ≤ dist (coordinateToEuclidean (Y q_max)) (coordinateToEuclidean (Y y)) :=
      hq_ge4.trans (hqmax_max (subset_closure hqO))
    have hqmax_not_O : q_max ∉ O := fun hmem => by
      apply minimal_manifold_no_local_distance_max d.regular d.minimal q_max (coordinateToEuclidean (Y y))
      filter_upwards [hO_open.mem_nhds hmem] with m hm
      exact hqmax_max (subset_closure hm)
    have hqmax_le385 : dist (coordinateToEuclidean (Y q_max)) (coordinateToEuclidean (Y y')) ≤ (385 / 100 : ℝ) * s' :=
      closure_minimal (fun m hm => show dist ((coordinateToEuclidean ∘ Y) m) (coordinateToEuclidean (Y y')) ≤ (385 / 100 : ℝ) * s' from hm.2.le)
        (isClosed_le ((coordinateToEuclidean.continuous.comp d.closedEmbedding.continuous).dist continuous_const) continuous_const) hqmax_cl
    have hqmax_clOpp : q_max ∈ closure B_opp := closure_mono (fun m hm => hm.1.2) hqmax_cl
    have hqmax_clW' : q_max ∈ closure W'_side := closure_mono (fun m hm => hm.1.1) hqmax_cl
    have hqmax_in_W' : q_max ∈ W'_side := by
      by_contra hnot
      have hfrW : q_max ∈ frontier W'_side := ⟨hqmax_clW', by rwa [hW'_open.interior_eq]⟩
      have hqmax_SM : q_max ∈ B.oh.SigmaMinus := hfrW'_in_SM q_max hfrW (by linarith only [hqmax_le385, hs'_pos])
      have hO3 : IsOpen (B.oh.SigmaMinus ∩ {m | 3 * s < dist (coordinateToEuclidean (Y m)) (coordinateToEuclidean (Y y))}) :=
        B.oh.open_SigmaMinus.inter
          (isOpen_lt continuous_const ((coordinateToEuclidean.continuous.comp d.closedEmbedding.continuous).dist continuous_const))
      obtain ⟨m, ⟨hmSM, hm3⟩, hmOpp⟩ := _root_.mem_closure_iff.mp hqmax_clOpp _ hO3
        ⟨hqmax_SM, show 3 * s < dist (coordinateToEuclidean (Y q_max)) (coordinateToEuclidean (Y y)) by linarith only [hqmax_ge4, hs_pos]⟩
      rw [B.SigmaMinus_eq] at hmSM; dsimp only [B_opp] at hmOpp
      split_ifs at hmSM hmOpp with hL
      · exact not_le_of_gt hm3 (thinSlab_U_low_U_high_disj_gt3s hp hN hC₂ hscale B hmSM hmOpp)
      · exact not_le_of_gt hm3 (thinSlab_U_low_U_high_disj_gt3s hp hN hC₂ hscale B hmOpp hmSM)
    by_cases hlt385 : dist (coordinateToEuclidean (Y q_max)) (coordinateToEuclidean (Y y')) < (385 / 100 : ℝ) * s'
    · have hqmax_not_Opp : q_max ∉ B_opp := fun h => hqmax_not_O ⟨⟨hqmax_in_W', h⟩, hlt385⟩
      have hqmax_frOpp : q_max ∈ frontier B_opp := ⟨hqmax_clOpp, by rwa [hBopp_open.interior_eq]⟩
      have hqmax_lt_Rout : dist (coordinateToEuclidean (Y q_max)) (coordinateToEuclidean (Y y)) < B.base.R_out :=
        mem_ball.mp (B.base.D_maps (hclD'_sub_D (subset_closure (hW'_sub_D' hqmax_in_W'))))
      have hclC2_abs : q_max ∈ closure (thinSlabExtrinsicBallComponent Y V y (2 * s)) → False := fun hcl => by
        have hle2 : dist (coordinateToEuclidean (Y q_max)) (coordinateToEuclidean (Y y)) ≤ 2 * s :=
          closure_minimal (fun p hp2 => (mem_ball.mp (connectedComponentIn_subset _ _ hp2).2).le)
            (isClosed_le ((coordinateToEuclidean.continuous.comp d.closedEmbedding.continuous).dist continuous_const) continuous_const) hcl
        linarith only [hle2, hqmax_ge4, hs_pos]
      dsimp only [B_opp] at hqmax_frOpp
      split_ifs at hqmax_frOpp with hL
      · rcases B.sp.frontier_U_high_in_D q_max hqmax_frOpp hqmax_lt_Rout with (⟨ρ, hρ, hEq⟩ | ⟨ρ, hρ, hEq⟩) | hcl
        · have ht1 : g.α + 2 * Real.pi ∈ Icc (g.α + Real.pi) (g.α + 2 * Real.pi * (N : ℝ) - Real.pi) :=
            ⟨by linarith only [Real.pi_pos], by nlinarith only [hN24, Real.pi_pos]⟩
          exact hkill1 q_max hqmax_in_W' hqmax_ge4 ρ ⟨hρ.1, hρ.2.trans (B.base.rStar₁_spec _ ht1).2.1.le⟩
            (g.α + 2 * Real.pi) ⟨le_rfl, by nlinarith only [hN24, hN1, Real.pi_pos]⟩ hEq.symm
        · have ht2 : B.ds.α₂ + 2 * Real.pi ∈ Icc (B.ds.α₂ + Real.pi / 2) (B.ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi / 2) :=
            ⟨by linarith only [Real.pi_pos], by nlinarith only [hN22, Real.pi_pos]⟩
          exact hkill2 q_max hqmax_in_W' hqmax_ge4 ρ ⟨hρ.1, hρ.2.trans (B.base.rStar₂_spec _ ht2).2.1.le⟩
            (B.ds.α₂ + 2 * Real.pi) ⟨le_rfl, by nlinarith only [hN20, hN4, Real.pi_pos]⟩ hEq.symm
        · exact hclC2_abs hcl
      · rcases B.sp.frontier_U_low_in_D q_max hqmax_frOpp hqmax_lt_Rout with (⟨ρ, hρ, hEq⟩ | ⟨ρ, hρ, hEq⟩) | hcl
        · have ht1 : g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ) ∈ Icc (g.α + Real.pi) (g.α + 2 * Real.pi * (N : ℝ) - Real.pi) :=
            ⟨by nlinarith only [hN24, hN1, Real.pi_pos], by nlinarith only [hN1, Real.pi_pos]⟩
          exact hkill1 q_max hqmax_in_W' hqmax_ge4 ρ ⟨hρ.1, hρ.2.trans (B.base.rStar₁_spec _ ht1).2.1.le⟩
            (g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ)) ⟨by nlinarith only [hN24, hN1, Real.pi_pos], le_rfl⟩ hEq.symm
        · have ht2 : B.ds.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ) ∈ Icc (B.ds.α₂ + Real.pi / 2) (B.ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi / 2) :=
            ⟨by nlinarith only [hN20, hN4, Real.pi_pos], by nlinarith only [hN3, Real.pi_pos]⟩
          exact hkill2 q_max hqmax_in_W' hqmax_ge4 ρ ⟨hρ.1, hρ.2.trans (B.base.rStar₂_spec _ ht2).2.1.le⟩
            (B.ds.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ)) ⟨by nlinarith only [hN20, hN4, Real.pi_pos], le_rfl⟩ hEq.symm
        · exact hclC2_abs hcl
    · push Not at hlt385
      exact thinSlab_nested_big_kill_type3 hp hp' hN hε_pos hε_le hNε hC₁ hC₂ hscale hscale' hβ hβ'
        B B' th₁ th₂ hR_nest hy'_sm hregime
        (subset_closure (hW'_gt2_sm' q_max hqmax_in_W' (by linarith only [hlt385, hs'_pos])))
        hqmax_clOpp (by linarith only [hlt385, hs'_pos]) hqmax_ge4

private theorem big_seed_point
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀}
    {y' : M} {s' R_loc' : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp' : ThinSlabPairIII11 d C₁ 8 y' s')
    (hN : 24 ≤ N) (hC₂ : 8 ≤ C₂)
    (hscale' : 8 * C₂ * thinSlabPropII13C0 * s' < R_loc')
    {g' : ThinSlabPairGraph d y' s' R_loc' N ε C₂ C₃}
    (B' : ThinSlabRegionsBundle d g') :
    ∃ q_sd : M,
      q_sd ∈ (if 0 ≤ B'.ds.L_norm ![0, 0, 1] 2 then B'.sp.W_low else B'.sp.W_high) ∧
      q_sd ∈ thinSlabExtrinsicBallComponent Y V y' (4 * s') := by
  have hs'_pos : 0 < s' := hp'.s_pos
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  have hs'_out : 100 * s' < R_loc' / (2 * C₂) := by
    have h1 : 8 * C₂ * 100 * s' ≤ 8 * C₂ * thinSlabPropII13C0 * s' :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left thinSlabPropII13C0_ge_100 (by positivity)) hs'_pos.le
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)]
    nlinarith only [h1.trans_lt hscale', hC₂_pos, hs'_pos]
  have hN24 : (24 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN1 : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N)
  let θ_sd : ℝ := if 0 ≤ B'.ds.L_norm ![0, 0, 1] 2 then g'.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ) + Real.pi else g'.α + Real.pi
  set q_sd : M := g'.Ψ ((Real.log ((25 / 10 : ℝ) * s') : ℂ) + (θ_sd : ℂ) * I)
  have hR5'_gt : (25 / 10 : ℝ) * s' < R_loc' / (5 * C₂) := by
    linarith only [hs'_out, hs'_pos, show R_loc' / (5 * C₂) = (2 / 5 : ℝ) * (R_loc' / (2 * C₂)) by ring]
  have hqsd_W' : q_sd ∈ if 0 ≤ B'.ds.L_norm ![0, 0, 1] 2 then B'.sp.W_low else B'.sp.W_high := by
    dsimp only [q_sd, θ_sd]
    split_ifs with hL
    · exact (B'.sp.U_low_eq ▸ B'.sp.g_bot_in_U_low ((25 / 10 : ℝ) * s') ⟨by linarith only [hs'_pos], hR5'_gt⟩ _
        ⟨by linarith only [Real.pi_pos], by nlinarith only [hN1, Real.pi_pos]⟩).1
    · exact (B'.sp.U_high_eq ▸ B'.sp.g_top_in_U_high ((25 / 10 : ℝ) * s') ⟨by linarith only [hs'_pos], hR5'_gt⟩ _
        ⟨by linarith only [Real.pi_pos], by linarith only [Real.pi_pos]⟩).1
  have hθ_in : θ_sd ∈ Ioo g'.α (g'.α + 2 * Real.pi * (N : ℝ)) := by
    dsimp only [θ_sd]; split_ifs with hL
    · exact ⟨by nlinarith only [hN24, hN1, Real.pi_pos], by nlinarith only [hN1, Real.pi_pos]⟩
    · exact ⟨by linarith only [Real.pi_pos], by nlinarith only [hN24, Real.pi_pos]⟩
  have hqsd_C4' : q_sd ∈ thinSlabExtrinsicBallComponent Y V y' (4 * s') := by
    have hdom_seg : ∀ t ∈ Icc ((4 / 5 : ℝ) * s') ((25 / 10 : ℝ) * s'),
        (Real.log t : ℂ) + (θ_sd : ℂ) * I ∈ almostFlatLogRegion (s' / 4) (R_loc' / (2 * C₂)) g'.α N := fun t ht =>
      ⟨by simp; exact Real.log_lt_log (by positivity) (by linarith only [ht.1, hs'_pos]),
       by simp; exact Real.log_lt_log (by linarith only [ht.1, hs'_pos]) (by linarith only [ht.2, hs'_out, hs'_pos]),
       by simp; exact hθ_in.1, by simp; exact hθ_in.2⟩
    let seg : ℝ → M := fun t => g'.Ψ ((Real.log t : ℂ) + (θ_sd : ℂ) * I)
    have hseg_cont : ContinuousOn seg (Icc ((4 / 5 : ℝ) * s') ((25 / 10 : ℝ) * s')) :=
      g'.mg.continuous.comp (fun t ht => by
        have htp : 0 < t := by linarith only [ht.1, hs'_pos]
        exact ((Complex.continuous_ofReal.continuousAt.comp (f := Real.log) (Real.continuousAt_log htp.ne')).add
          continuousAt_const).continuousWithinAt) hdom_seg
    have hseg_sub : seg '' Icc ((4 / 5 : ℝ) * s') ((25 / 10 : ℝ) * s') ⊆
        V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (coordinateToEuclidean (Y y')) (4 * s') := by
      rintro _ ⟨t, ht, rfl⟩
      refine ⟨(connectedComponentIn_subset _ _ (g'.mapsTo_comp _ (hdom_seg t ht))).1, mem_ball.mpr ?_⟩
      have hsq := thinSlab_dist_sq_g_eq B'.ds (hdom_seg t ht)
      have hre : ((Real.log t : ℂ) + (θ_sd : ℂ) * I).re = Real.log t := by simp
      rw [hre, Real.exp_log (by linarith only [ht.1, hs'_pos])] at hsq
      have hu := B'.ds.height_3s t ⟨by linarith only [ht.1, hs'_pos], by linarith only [ht.2, hs'_pos]⟩ θ_sd hθ_in
      have hu_sq : B'.ds.u_norm ((Real.log t : ℂ) + (θ_sd : ℂ) * I) ^ 2 ≤ ((176 / 100 : ℝ) * s') ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu 2
      have h4 : dist (coordinateToEuclidean (Y (seg t))) (coordinateToEuclidean (Y y')) ^ 2 < (4 * s') ^ 2 := by
        dsimp only [seg] at hsq ⊢; nlinarith only [hsq, hu_sq, ht.1, ht.2, hs'_pos]
      change dist (coordinateToEuclidean (Y (seg t))) (coordinateToEuclidean (Y y')) < 4 * s'
      nlinarith only [h4, hs'_pos,
        dist_nonneg (x := coordinateToEuclidean (Y (seg t))) (y := coordinateToEuclidean (Y y'))]
    have hbase4 : seg ((4 / 5 : ℝ) * s') ∈ thinSlabExtrinsicBallComponent Y V y' (4 * s') :=
      connectedComponentIn_mono y' (inter_subset_inter_right V
        (preimage_mono (ball_subset_ball (by linarith only [hs'_pos])))) (B'.ds.g_in_B2s θ_sd hθ_in)
    have hcomp_eq : connectedComponentIn
        (V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (coordinateToEuclidean (Y y')) (4 * s'))
        (seg ((4 / 5 : ℝ) * s')) = thinSlabExtrinsicBallComponent Y V y' (4 * s') :=
      (connectedComponentIn_eq hbase4).symm
    have hsub := (isPreconnected_Icc.image seg hseg_cont).subset_connectedComponentIn
      ⟨(4 / 5 : ℝ) * s', left_mem_Icc.mpr (by linarith only [hs'_pos]), rfl⟩ hseg_sub
    rw [hcomp_eq] at hsub
    exact hsub ⟨(25 / 10 : ℝ) * s', right_mem_Icc.mpr (by linarith only [hs'_pos]), rfl⟩
  exact ⟨q_sd, hqsd_W', hqsd_C4'⟩

/-! ## 3. Big-Overlap main nesting theorem -/

theorem thinSlab_nested_big_overlap
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀}
    {y y' : M} {s s' R_loc R_loc' : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s) (hp' : ThinSlabPairIII11 d C₁ 8 y' s')
    (hN : 24 ≤ N) (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 10000)
    (hNε : 2 * Real.pi * (N : ℝ) * ε ≤ 1 / 100)
    (hC₁ : 1 ≤ C₁) (hC₂ : 8 ≤ C₂)
    (hscale : 8 * C₂ * thinSlabPropII13C0 * s < R_loc)
    (hscale' : 8 * C₂ * thinSlabPropII13C0 * s' < R_loc')
    {g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃}
    {g' : ThinSlabPairGraph d y' s' R_loc' N ε C₂ C₃}
    (hβ : Real.sqrt ((g.T ![0, 0, 1] 0) ^ 2 + (g.T ![0, 0, 1] 1) ^ 2) ≤ 1 / 2000)
    (hβ' : Real.sqrt ((g'.T ![0, 0, 1] 0) ^ 2 + (g'.T ![0, 0, 1] 1) ^ 2) ≤ 1 / 2000)
    (B : ThinSlabRegionsBundle d g) (B' : ThinSlabRegionsBundle d g')
    (hR_nest : R_loc' + 4 * C₂ * (dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) + s) ≤ R_loc)
    (hy'_sm : y' ∈ B.oh.SigmaMinus)
    (hCore4' : thinSlabExtrinsicBallComponent Y V y' (4 * s') ⊆
      B.oh.SigmaMinus \ (B.oh.E ∪ thinSlabExtrinsicBallComponent Y V y (4 * s)))
    (hregime :
      (dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) ≤ 4 * s ∧
       y' ∉ thinSlabExtrinsicBallComponent Y V y (8 * s) ∧
       32 * s' ≤ s ∧
       8 * s ≤ dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) + B'.base.R_out) ∨
      (4 * s < dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) ∧
       32 * s' ≤ dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) ∧
       ((7 / 8 : ℝ) * dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) ≤ B'.base.R_out ∨
        dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) - (11 / 10 : ℝ) * s ≤ B'.base.R_out))) :
    B'.oh.SigmaMinus ⊆ B.oh.SigmaMinus ∪ thinSlabExtrinsicBallComponent Y V y (4 * s) := by
  have hs_pos : 0 < s := hp.s_pos
  have hs'_pos : 0 < s' := hp'.s_pos
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  have hε_milli : ε ≤ 1 / 1000 := by linarith only [hε_le]
  have hs_out : 100 * s < R_loc / (2 * C₂) := by
    have h1 : 8 * C₂ * 100 * s ≤ 8 * C₂ * thinSlabPropII13C0 * s :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left thinSlabPropII13C0_ge_100 (by positivity)) hs_pos.le
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)]
    nlinarith only [h1.trans_lt hscale, hC₂_pos, hs_pos]
  have hs'_out : 100 * s' < R_loc' / (2 * C₂) := by
    have h1 : 8 * C₂ * 100 * s' ≤ 8 * C₂ * thinSlabPropII13C0 * s' :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left thinSlabPropII13C0_ge_100 (by positivity)) hs'_pos.le
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)]
    nlinarith only [h1.trans_lt hscale', hC₂_pos, hs'_pos]
  have hs_out4 : 50 * s < R_loc / (4 * C₂) := by
    linarith only [hs_out, show R_loc / (2 * C₂) = 2 * (R_loc / (4 * C₂)) by ring]
  have ⟨_, hclD'_sub_D⟩ := thinSlab_nested_closure_D'_sub_D hp hp' hC₂ B B' hR_nest hy'_sm
  have htilt_g : Real.sqrt ((g.T ![0, 0, 1] 0) ^ 2 + (g.T ![0, 0, 1] 1) ^ 2) ≤ 1 / 2000 :=
    hβ
  have htilt_g' : Real.sqrt ((g'.T ![0, 0, 1] 0) ^ 2 + (g'.T ![0, 0, 1] 1) ^ 2) ≤ 1 / 2000 :=
    hβ'
  have htight := thinSlab_doubleSpiral_tight_height hp hε_pos hε_milli hN hC₂ hscale B.ds
  have htight' := thinSlab_doubleSpiral_tight_height hp' hε_pos hε_milli hN hC₂ hscale' B'.ds
  have hheight_g : ∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N, |g.u w| ≤ 8 * Real.exp w.re := fun w hw => by
    have hρ_lo : s / 4 < Real.exp w.re := by
      calc s / 4 = Real.exp (Real.log (s / 4)) := (Real.exp_log (by positivity)).symm
        _ < Real.exp w.re := Real.exp_lt_exp.mpr hw.1
    have hρ_hi : Real.exp w.re < R_loc / (2 * C₂) := by
      calc Real.exp w.re < Real.exp (Real.log (R_loc / (2 * C₂))) := Real.exp_lt_exp.mpr hw.2.1
        _ = R_loc / (2 * C₂) := Real.exp_log (by linarith only [hs_out, hs_pos])
    have h1 := htight.1 (Real.exp w.re) ⟨hρ_lo, hρ_hi⟩ w.im ⟨hw.2.2.1, hw.2.2.2⟩
    rw [Real.log_exp, Complex.re_add_im] at h1
    have hu_eq : |g.u w| = |B.ds.u_norm w| := by
      rcases B.ds.choice with ⟨_, _, hu⟩ | ⟨_, _, hu⟩
      · rw [hu]
      · rw [hu]; dsimp only; rw [abs_neg]
    rw [hu_eq]
    have habs : |Real.exp w.re - s| ≤ Real.exp w.re + s :=
      abs_le.mpr ⟨by linarith only [Real.exp_pos w.re, hs_pos], by linarith only [Real.exp_pos w.re, hs_pos]⟩
    linarith only [h1, habs, hρ_lo, hs_pos]
  have hheight_g' : ∀ w ∈ almostFlatLogRegion (s' / 4) (R_loc' / (2 * C₂)) g'.α N, |g'.u w| ≤ 8 * Real.exp w.re := fun w hw => by
    have hρ_lo : s' / 4 < Real.exp w.re := by
      calc s' / 4 = Real.exp (Real.log (s' / 4)) := (Real.exp_log (by positivity)).symm
        _ < Real.exp w.re := Real.exp_lt_exp.mpr hw.1
    have hρ_hi : Real.exp w.re < R_loc' / (2 * C₂) := by
      calc Real.exp w.re < Real.exp (Real.log (R_loc' / (2 * C₂))) := Real.exp_lt_exp.mpr hw.2.1
        _ = R_loc' / (2 * C₂) := Real.exp_log (by linarith only [hs'_out, hs'_pos])
    have h1 := htight'.1 (Real.exp w.re) ⟨hρ_lo, hρ_hi⟩ w.im ⟨hw.2.2.1, hw.2.2.2⟩
    rw [Real.log_exp, Complex.re_add_im] at h1
    have hu_eq : |g'.u w| = |B'.ds.u_norm w| := by
      rcases B'.ds.choice with ⟨_, _, hu⟩ | ⟨_, _, hu⟩
      · rw [hu]
      · rw [hu]; dsimp only; rw [abs_neg]
    rw [hu_eq]
    have habs : |Real.exp w.re - s'| ≤ Real.exp w.re + s' :=
      abs_le.mpr ⟨by linarith only [Real.exp_pos w.re, hs'_pos], by linarith only [Real.exp_pos w.re, hs'_pos]⟩
    linarith only [h1, habs, hρ_lo, hs'_pos]
  obtain ⟨th₁⟩ := thinSlab_regraph_horizontal_tight_8x g.mg hε_pos.le hε_milli
    htilt_g (by positivity) (by linarith only [hs_out, hs_pos]) (by omega) hheight_g
  obtain ⟨th₂⟩ := thinSlab_regraph_horizontal_tight_8x g'.mg hε_pos.le hε_milli
    htilt_g' (by positivity) (by linarith only [hs'_out, hs'_pos]) (by omega) hheight_g'
  obtain ⟨hK1_not_SM, hK2_not_SM⟩ := big_k1_k2_not_SM hp hN hC₂ hscale B
  let W'_side : Set M := if 0 ≤ B'.ds.L_norm ![0, 0, 1] 2 then B'.sp.W_low else B'.sp.W_high
  let B_opp : Set M := if 0 ≤ B.ds.L_norm ![0, 0, 1] 2 then B.sp.U_high else B.sp.U_low
  let U_targ : Set M := B.oh.SigmaMinus ∪ thinSlabExtrinsicBallComponent Y V y (4 * s)
  have hW'_conn : IsConnected W'_side := by dsimp [W'_side]; split_ifs <;> [exact B'.sp.W_low_conn; exact B'.sp.W_high_conn]
  have hW'_sub_D' : W'_side ⊆ B'.base.D := by dsimp [W'_side]; split_ifs <;> [exact B'.sp.W_low_sub_D; exact B'.sp.W_high_sub_D]
  have hSM'_eq : B'.oh.SigmaMinus = W'_side \ closure (thinSlabExtrinsicBallComponent Y V y' (2 * s')) := by
    rw [B'.SigmaMinus_eq]; dsimp [W'_side]; split_ifs <;> [exact B'.sp.U_low_eq; exact B'.sp.U_high_eq]
  have hkill1 : ∀ q ∈ W'_side, 4 * s ≤ dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) →
      ∀ ρ ∈ Icc ((4 / 5 : ℝ) * s) (R_loc / (3 * C₂)),
      ∀ θ ∈ Icc (g.α + 2 * Real.pi) (g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ)),
      q = g.Ψ ((Real.log ρ : ℂ) + (θ : ℂ) * I) → False :=
    fun _ hqW hge4 _ hρ _ hθ hEq =>
      big_kill_type1_all hp hp' hN hε_pos hε_le hNε hC₁ hC₂ hscale hscale' hβ hβ'
        B B' th₁ th₂ hR_nest hy'_sm hCore4' hregime hK1_not_SM hqW hge4 hρ hθ hEq
  have hkill2 : ∀ q ∈ W'_side, 4 * s ≤ dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) →
      ∀ ρ ∈ Icc ((4 / 5 : ℝ) * s) (R_loc / (4 * C₂) - s / 4),
      ∀ θ ∈ Icc (B.ds.α₂ + 2 * Real.pi) (B.ds.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ)),
      q = B.ds.Ψ₂ ((Real.log ρ : ℂ) + (θ : ℂ) * I) → False :=
    fun _ hqW hge4 _ hρ _ hθ hEq =>
      big_kill_type2_all hp hp' hN hε_pos hε_le hNε hC₁ hC₂ hscale hscale' hβ hβ'
        B B' th₁ th₂ hR_nest hy'_sm hCore4' hregime hK2_not_SM hqW hge4 hρ hθ hEq
  have hkill3 : ∀ q ∈ W'_side, q ∈ B_opp →
      4 * s ≤ dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) → False :=
    fun _ hqW hqOpp hge4 =>
      big_kill_type3_all hp hp' hN hε_pos hε_le hNε hC₁ hC₂ hscale hscale' hβ hβ'
        B B' th₁ th₂ hR_nest hy'_sm hCore4' hregime hkill1 hkill2 hqW hqOpp hge4
  let instLC : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace ℂ M
  have hCore4_open : IsOpen (thinSlabExtrinsicBallComponent Y V y (4 * s)) :=
    (d.openV.inter ((coordinateToEuclidean.continuous.comp d.closedEmbedding.continuous).isOpen_preimage _
      isOpen_ball)).connectedComponentIn
  have hUtarg_open : IsOpen U_targ := B.oh.open_SigmaMinus.union hCore4_open
  have hno_fr : Disjoint W'_side (frontier U_targ) := by
    rw [disjoint_left]; intro q hqW hqfr
    have hnot_in : q ∉ U_targ := by rw [← hUtarg_open.interior_eq]; exact hqfr.2
    have hnot_SM : q ∉ B.oh.SigmaMinus := fun h => hnot_in (Or.inl h)
    have hnot_C4 : q ∉ thinSlabExtrinsicBallComponent Y V y (4 * s) := fun h => hnot_in (Or.inr h)
    have hge4 : 4 * s ≤ dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) := by
      by_contra hlt4; push Not at hlt4
      have hclU : q ∈ closure B.oh.SigmaMinus ∪ closure (thinSlabExtrinsicBallComponent Y V y (4 * s)) := by
        rw [← closure_union]; exact hqfr.1
      rcases hclU with hclSM | hclC4
      · have hfrSM : q ∈ frontier B.oh.SigmaMinus := ⟨hclSM, by rwa [B.oh.open_SigmaMinus.interior_eq]⟩
        have hclCore_sub : closure (thinSlabExtrinsicBallComponent Y V y (2 * s)) ⊆
            thinSlabExtrinsicBallComponent Y V y (4 * s) := by
          have hCore_sub_D : thinSlabExtrinsicBallComponent Y V y (2 * s) ⊆ B.base.D := by
            rw [B.base.D_eq]
            exact connectedComponentIn_mono y (inter_subset_inter_right V
              (preimage_mono (ball_subset_ball (by linarith only [B.base.R_out_mem.1, hs_out4, hs_pos]))))
          have hcl_V : closure (thinSlabExtrinsicBallComponent Y V y (2 * s)) ⊆ V :=
            (closure_mono hCore_sub_D).trans B.base.D_cl_sub_V
          have hcl_le : closure (thinSlabExtrinsicBallComponent Y V y (2 * s)) ⊆
              {p : M | dist (coordinateToEuclidean (Y p)) (coordinateToEuclidean (Y y)) ≤ 2 * s} :=
            closure_minimal (fun p hp2 => (mem_ball.mp (connectedComponentIn_subset _ _ hp2).2).le)
              (isClosed_le ((coordinateToEuclidean.continuous.comp d.closedEmbedding.continuous).dist continuous_const) continuous_const)
          exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
            (subset_closure (mem_connectedComponentIn ⟨hp.memV, mem_ball_self (by positivity)⟩))
            (fun p hpcl => ⟨hcl_V hpcl, mem_ball.mpr (lt_of_le_of_lt (hcl_le hpcl) (by linarith only [hs_pos]))⟩)
        have hnot_C2 : q ∉ closure (thinSlabExtrinsicBallComponent Y V y (2 * s)) := fun h => hnot_C4 (hclCore_sub h)
        have hfrW : q ∈ frontier (if 0 ≤ B.ds.L_norm ![0, 0, 1] 2 then B.sp.W_low else B.sp.W_high) := by
          rw [B.SigmaMinus_eq] at hfrSM
          split_ifs at hfrSM ⊢ with hL
          · refine ⟨closure_mono (B.sp.U_low_eq ▸ sdiff_subset) hfrSM.1, ?_⟩
            rw [B.sp.W_low_open.interior_eq]; intro hW
            exact hfrSM.2 (by rw [B.sp.U_low_open.interior_eq, B.sp.U_low_eq]; exact ⟨hW, hnot_C2⟩)
          · refine ⟨closure_mono (B.sp.U_high_eq ▸ sdiff_subset) hfrSM.1, ?_⟩
            rw [B.sp.W_high_open.interior_eq]; intro hW
            exact hfrSM.2 (by rw [B.sp.U_high_open.interior_eq, B.sp.U_high_eq]; exact ⟨hW, hnot_C2⟩)
        exact hnot_C4 (thinSlab_frontier_W_side_in_Core4 hp hN hε_pos hε_milli hC₂ hscale B hfrW hlt4)
      · have hqO : q ∈ V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (coordinateToEuclidean (Y y)) (4 * s) :=
          ⟨B'.base.D_cl_sub_V (subset_closure (hW'_sub_D' hqW)), mem_ball.mpr hlt4⟩
        have hO_open : IsOpen (V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (coordinateToEuclidean (Y y)) (4 * s)) :=
          d.openV.inter ((coordinateToEuclidean.continuous.comp d.closedEmbedding.continuous).isOpen_preimage _ isOpen_ball)
        have hcc_open : IsOpen (connectedComponentIn
            (V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (coordinateToEuclidean (Y y)) (4 * s)) q) :=
          hO_open.connectedComponentIn
        obtain ⟨p, hp_cc, hp_C4⟩ := _root_.mem_closure_iff.mp hclC4 _ hcc_open (mem_connectedComponentIn hqO)
        have h1 := (connectedComponentIn_eq hp_cc).symm
        have h2 := (connectedComponentIn_eq hp_C4).symm
        have hq_in : q ∈ thinSlabExtrinsicBallComponent Y V y (4 * s) := by
          rw [thinSlabExtrinsicBallComponent, ← h2, h1]; exact mem_connectedComponentIn hqO
        exact hnot_C4 hq_in
    have hqBD : q ∈ B.base.D := hclD'_sub_D (subset_closure (hW'_sub_D' hqW))
    rcases B.sp.annulus_decomp q hqBD (by linarith only [hge4, hs_pos]) with hUl | hUh | ⟨ρ, hρ, θ, hθ, hEq⟩ | ⟨ρ, hρ, θ, hθ, hEq⟩
    · by_cases hL : 0 ≤ B.ds.L_norm ![0, 0, 1] 2
      · exact hnot_SM (by rw [B.SigmaMinus_eq]; simp only [hL, ↓reduceIte]; exact hUl)
      · exact hkill3 q hqW (by simp only [B_opp, hL, ↓reduceIte]; exact hUl) hge4
    · by_cases hL : 0 ≤ B.ds.L_norm ![0, 0, 1] 2
      · exact hkill3 q hqW (by simp only [B_opp, hL, ↓reduceIte]; exact hUh) hge4
      · exact hnot_SM (by rw [B.SigmaMinus_eq]; simp only [hL, ↓reduceIte]; exact hUh)
    · exact hkill1 q hqW hge4 ρ hρ θ hθ hEq
    · exact hkill2 q hqW hge4 ρ hρ θ hθ hEq
  have hseed : (W'_side ∩ U_targ).Nonempty := by
    obtain ⟨q_sd, hqsd_W', hqsd_C4'⟩ := big_seed_point hp' hN hC₂ hscale' B'
    exact ⟨q_sd, hqsd_W', Or.inl (hCore4' hqsd_C4').1⟩
  have hW'_sub : W'_side ⊆ U_targ := by
    intro q hqW
    by_contra hnot
    have h2 : (W'_side ∩ (closure U_targ)ᶜ).Nonempty :=
      ⟨q, hqW, fun hcl => disjoint_left.mp hno_fr hqW ⟨hcl, by rwa [hUtarg_open.interior_eq]⟩⟩
    have hcov : W'_side ⊆ U_targ ∪ (closure U_targ)ᶜ := fun m hm => by
      by_cases hmU : m ∈ U_targ
      · exact Or.inl hmU
      · exact Or.inr (fun hcl => disjoint_left.mp hno_fr hm ⟨hcl, by rwa [hUtarg_open.interior_eq]⟩)
    obtain ⟨m, -, hmU, hmNot⟩ := hW'_conn.isPreconnected U_targ (closure U_targ)ᶜ
      hUtarg_open isClosed_closure.isOpen_compl hcov hseed h2
    exact hmNot (subset_closure hmU)
  intro q hq
  rw [hSM'_eq] at hq
  exact hW'_sub hq.1

end TwoAxisHelicoid.HSNest
