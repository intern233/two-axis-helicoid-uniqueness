import TwoAxisHelicoid.PStarSurfaceWedgeCutoff

/-!
# Surface Bridge Module 3B-4B1: Curve First-Exit, Half-Length Split & Log-Graph Hop Helpers

Standalone geometric/topological primitives for `PStarSurfaceWedgeEdge`:
1. `pstar_lintegral_monotone_iUnion_le`: upper bound on `∫⁻ x in ⋃ n, B n, f x` for any monotone
   measurable chain `B : ℕ → Set α` (requires NO measurability of `f`).
2. `pstar_curve_exit_and_midpoint`: any `C¹` curve of length `< L` starting in open `S_int` and
   ending outside `closure S_int` hits `p ∈ frontier S_int` with `d(q, p) < L` and a midpoint
   `m_mid` satisfying `d(q, m_mid) < L / 2` and `d(m_mid, p) < L / 2`.
3. `pstar_wedge_one_hop_log_ball` & `pstar_wedge_two_hop_log_ball`: pull back points at distance
   `< (1 / 4) e^{w_p.re}` (one hop) or via a half-length midpoint (two hops) into the log-graph
   domain `U` with `‖w_q - w_p‖ < 1 / 2` (resp. `< 1`).
4. `pstar_wedge_flap_closure`: closure membership of a conditional open log-graph rectangle.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
section PStarSurfaceWedgeEdgeHelpers

open Set Function Bundle Manifold Complex Filter Metric MeasureTheory Topology Matrix
  InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis
open scoped Manifold ContDiff Topology ENNReal Matrix RealInnerProductSpace Classical

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-! ## 1. Monotone Measurable Union Lebesgue Integral Bound -/

theorem pstar_lintegral_monotone_iUnion_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : α → ℝ≥0∞) {B : ℕ → Set α} (hB_meas : ∀ n, MeasurableSet (B n)) (hB_mono : Monotone B)
    {c : ℝ≥0∞} (hB_le : ∀ n, ∫⁻ x in B n, f x ∂μ ≤ c) :
    ∫⁻ x in ⋃ n, B n, f x ∂μ ≤ c := by
  let D : ℕ → Set α := fun n => match n with
    | 0 => B 0
    | k + 1 => B (k + 1) \ B k
  have hD_meas : ∀ n, MeasurableSet (D n) := fun n => by
    cases n with
    | zero => exact hB_meas 0
    | succ k => exact (hB_meas (k + 1)).diff (hB_meas k)
  have hD_disj : Pairwise (Disjoint on D) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (by omega)).symm
    rw [Function.onFun, Set.disjoint_left]
    intro x hxi hxj
    cases j with
    | zero => omega
    | succ k =>
      have hsub : D i ⊆ B k := by
        cases i with
        | zero => exact hB_mono (Nat.zero_le k)
        | succ m => exact Set.sdiff_subset.trans (hB_mono (by omega : m + 1 ≤ k))
      exact hxj.2 (hsub hxi)
  have hD_union_fin : ∀ N : ℕ, (⋃ i ∈ Finset.range (N + 1), D i) = B N := by
    intro N; induction N with
    | zero => ext x; simp [D]
    | succ k ih =>
      rw [Finset.range_add_one]
      ext x; simp only [Finset.mem_insert, mem_iUnion]
      constructor
      · rintro ⟨i, rfl | hi, hxi⟩
        · exact hxi.1
        · have hxBk : x ∈ B k := by rw [← ih]; exact mem_iUnion₂.mpr ⟨i, hi, hxi⟩
          exact hB_mono (Nat.le_succ k) hxBk
      · intro hx
        by_cases hk : x ∈ B k
        · rw [← ih] at hk; obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hk
          exact ⟨i, Or.inr hi, hxi⟩
        · exact ⟨k + 1, Or.inl rfl, hx, hk⟩
  have hD_union_all : (⋃ n, D n) = ⋃ n, B n := by
    ext x; simp only [mem_iUnion]; constructor
    · rintro ⟨n, hn⟩
      cases n with
      | zero => exact ⟨0, hn⟩
      | succ k => exact ⟨k + 1, hn.1⟩
    · rintro ⟨n, hn⟩
      have hx : x ∈ ⋃ i ∈ Finset.range (n + 1), D i := by rw [hD_union_fin n]; exact hn
      obtain ⟨i, -, hxi⟩ := mem_iUnion₂.mp hx
      exact ⟨i, hxi⟩
  rw [← hD_union_all, MeasureTheory.lintegral_iUnion hD_meas hD_disj, ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun N => ?_
  cases N with
  | zero => simp
  | succ k =>
    have hsum : ∑ i ∈ Finset.range (k + 1), ∫⁻ x in D i, f x ∂μ = ∫⁻ x in B k, f x ∂μ := by
      rw [← hD_union_fin k, MeasureTheory.lintegral_biUnion_finset
        (fun i _ j _ hij => hD_disj hij) (fun i _ => hD_meas i)]
    rw [hsum]; exact hB_le k

/-! ## 2. First-Exit to `frontier S_int` & Half-Length Midpoint Split -/

theorem pstar_curve_exit_and_midpoint
    {V₀ : Type*} [TopologicalSpace V₀] [T2Space V₀] [ChartedSpace ℂ V₀] [IsManifold 𝓘(ℝ,ℂ) ∞ V₀]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) V₀)
    {S_int : Set V₀} (hS_open : IsOpen S_int)
    {q x : V₀} (hqS : q ∈ S_int) (hx_not : x ∉ closure S_int)
    {L : ℝ} (hL_pos : 0 < L) (hd : riemannianEDistOf g q x < ENNReal.ofReal L) :
    ∃ (p m_mid : V₀),
      p ∈ frontier S_int ∧
      riemannianEDistOf g q p < ENNReal.ofReal L ∧
      riemannianEDistOf g q m_mid < ENNReal.ofReal (L / 2) ∧
      riemannianEDistOf g m_mid p < ENNReal.ofReal (L / 2) := by
  let _ : RiemannianBundle (TangentSpace 𝓘(ℝ,ℂ) : V₀ → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨γ, hγ0, hγ1, hγC1, hpathLen⟩ := exists_lt_of_riemannianEDist_lt hd
  rw [← riemannianCurveELength_eq_pathELength g] at hpathLen
  have hγ_cont : ContinuousOn γ (Icc (0 : ℝ) 1) := hγC1.continuousOn
  set St : Set ℝ := {τ ∈ Icc (0 : ℝ) 1 | γ τ ∈ S_int}
  have hSt_ne : St.Nonempty := ⟨0, left_mem_Icc.mpr zero_le_one, hγ0 ▸ hqS⟩
  have hSt_bdd : BddAbove St := ⟨1, fun _ h => h.1.2⟩
  set t_star : ℝ := sSup St
  have ht_mem : t_star ∈ Icc (0 : ℝ) 1 :=
    ⟨le_csSup hSt_bdd ⟨left_mem_Icc.mpr zero_le_one, hγ0 ▸ hqS⟩, csSup_le hSt_ne fun _ h => h.1.2⟩
  have hγt_cl : γ t_star ∈ closure S_int := by
    rw [_root_.mem_closure_iff]; intro U hUo hpU
    have hc := (hγ_cont t_star ht_mem).preimage_mem_nhdsWithin (hUo.mem_nhds hpU)
    rw [Metric.mem_nhdsWithin_iff] at hc
    obtain ⟨δ, hδ0, hδ⟩ := hc
    obtain ⟨τ, hτS, hτ_gt⟩ := exists_lt_of_lt_csSup hSt_ne (by linarith only [hδ0] : t_star - δ < sSup St)
    have hdist : dist τ t_star < δ := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (le_csSup hSt_bdd hτS))]; linarith only [hτ_gt]
    exact ⟨γ τ, hδ ⟨hdist, hτS.1⟩, hτS.2⟩
  have ht_lt1 : t_star < 1 := by
    rcases eq_or_lt_of_le ht_mem.2 with heq | hlt
    · exfalso; exact hx_not (hγ1 ▸ heq ▸ hγt_cl)
    · exact hlt
  have hγt_not : γ t_star ∉ S_int := by
    intro hmem
    have hc := (hγ_cont t_star ht_mem).preimage_mem_nhdsWithin (hS_open.mem_nhds hmem)
    rw [Metric.mem_nhdsWithin_iff] at hc
    obtain ⟨δ, hδ0, hδ⟩ := hc
    set τ' : ℝ := t_star + min (δ / 2) ((1 - t_star) / 2)
    have hmin_pos : 0 < min (δ / 2) ((1 - t_star) / 2) := lt_min (by positivity) (by linarith only [ht_lt1])
    have hτ'_Icc : τ' ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith only [ht_mem.1, hmin_pos], by linarith only [min_le_right (δ / 2) ((1 - t_star) / 2), ht_lt1]⟩
    have hτ'_dist : dist τ' t_star < δ := by
      rw [Real.dist_eq, abs_of_pos (by linarith only [hmin_pos])]
      linarith only [min_le_left (δ / 2) ((1 - t_star) / 2), hδ0]
    exact not_lt_of_ge (le_csSup hSt_bdd ⟨hτ'_Icc, hδ ⟨hτ'_dist, hτ'_Icc⟩⟩) (by linarith only [hmin_pos])
  have hγt_fr : γ t_star ∈ frontier S_int := ⟨hγt_cl, by rw [hS_open.interior_eq]; exact hγt_not⟩
  have ht_pos : 0 < t_star := by
    rcases eq_or_lt_of_le ht_mem.1 with heq | hlt
    · exfalso; exact hγt_not (heq ▸ hγ0.symm ▸ hqS)
    · exact hlt
  have hlen_tot_lt : riemannianCurveELength g γ 0 t_star < ENNReal.ofReal L :=
    (lintegral_mono_set (Icc_subset_Icc_right ht_mem.2)).trans_lt hpathLen
  have hlen_ne_top : riemannianCurveELength g γ 0 t_star ≠ ⊤ := ne_top_of_lt hlen_tot_lt
  set L_tot : ℝ := (riemannianCurveELength g γ 0 t_star).toReal
  have hLtot_eq : ENNReal.ofReal L_tot = riemannianCurveELength g γ 0 t_star := ENNReal.ofReal_toReal hlen_ne_top
  have hLtot_nn : 0 ≤ L_tot := ENNReal.toReal_nonneg
  have hLtot_lt : L_tot < L := by
    rw [← hLtot_eq] at hlen_tot_lt; exact (ENNReal.ofReal_lt_ofReal_iff hL_pos).mp hlen_tot_lt
  set Smid : Set ℝ := {τ ∈ Icc (0 : ℝ) t_star | riemannianCurveELength g γ 0 τ ≤ ENNReal.ofReal (L_tot / 2)}
  have h0_mid : (0 : ℝ) ∈ Smid := by
    refine ⟨left_mem_Icc.mpr ht_pos.le, ?_⟩
    unfold riemannianCurveELength
    rw [Icc_self, MeasureTheory.setLIntegral_measure_zero _ _ (MeasureTheory.measure_singleton _)]
    exact bot_le
  have hSmid_bdd : BddAbove Smid := ⟨t_star, fun _ h => h.1.2⟩
  set τ_mid : ℝ := sSup Smid
  have hτm_mem : τ_mid ∈ Icc (0 : ℝ) t_star :=
    ⟨le_csSup hSmid_bdd h0_mid, csSup_le ⟨0, h0_mid⟩ fun _ h => h.1.2⟩
  have hleft_le : riemannianCurveELength g γ 0 τ_mid ≤ ENNReal.ofReal (L_tot / 2) := by
    rcases eq_or_lt_of_le hτm_mem.1 with h0 | hpos
    · rw [← h0]; exact h0_mid.2
    · unfold riemannianCurveELength
      rw [← MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ico_ae_eq_Icc]
      have hunion : Ico (0 : ℝ) τ_mid = ⋃ n : ℕ, Icc (0 : ℝ) (τ_mid - τ_mid / ((n : ℝ) + 2)) := by
        ext u; simp only [mem_Ico, mem_iUnion, mem_Icc]; constructor
        · rintro ⟨hu0, hult⟩
          obtain ⟨n, hn⟩ := exists_nat_gt (τ_mid / (τ_mid - u))
          refine ⟨n, hu0, ?_⟩
          have h1 : τ_mid / ((n : ℝ) + 2) < τ_mid - u := by
            rw [div_lt_iff₀ (by positivity)]
            have h2 := (div_lt_iff₀ (sub_pos.mpr hult)).mp hn
            nlinarith only [h2, hult]
          linarith only [h1]
        · rintro ⟨n, hu0, hule⟩
          exact ⟨hu0, hule.trans_lt (by linarith only [div_pos hpos (by positivity : (0 : ℝ) < (n : ℝ) + 2)])⟩
      rw [hunion]
      refine pstar_lintegral_monotone_iUnion_le volume _ (fun _ => measurableSet_Icc)
        (fun a b hab => Icc_subset_Icc_right (sub_le_sub_left
          (div_le_div_of_nonneg_left hpos.le (by positivity) (by exact_mod_cast (by omega : a + 2 ≤ b + 2))) τ_mid))
        fun n => ?_
      have hlt_m : τ_mid - τ_mid / ((n : ℝ) + 2) < sSup Smid :=
        by linarith only [div_pos hpos (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
      obtain ⟨τ', hτ'S, hτ'_gt⟩ := exists_lt_of_lt_csSup ⟨0, h0_mid⟩ hlt_m
      exact (lintegral_mono_set (Icc_subset_Icc_right hτ'_gt.le)).trans hτ'S.2
  have hright_le : riemannianCurveELength g γ τ_mid t_star ≤ ENNReal.ofReal (L_tot / 2) := by
    rcases eq_or_lt_of_le hτm_mem.2 with heq | hlt
    · rw [heq]; unfold riemannianCurveELength
      rw [Icc_self, MeasureTheory.setLIntegral_measure_zero _ _ (MeasureTheory.measure_singleton _)]; exact bot_le
    · unfold riemannianCurveELength
      rw [← MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioc_ae_eq_Icc]
      have hgap : 0 < t_star - τ_mid := sub_pos.mpr hlt
      have hunion : Ioc τ_mid t_star = ⋃ n : ℕ, Icc (τ_mid + (t_star - τ_mid) / ((n : ℝ) + 2)) t_star := by
        ext u; simp only [mem_Ioc, mem_iUnion, mem_Icc]; constructor
        · rintro ⟨hugt, hule⟩
          obtain ⟨n, hn⟩ := exists_nat_gt ((t_star - τ_mid) / (u - τ_mid))
          refine ⟨n, ?_, hule⟩
          have h1 : (t_star - τ_mid) / ((n : ℝ) + 2) < u - τ_mid := by
            rw [div_lt_iff₀ (by positivity)]
            have h2 := (div_lt_iff₀ (sub_pos.mpr hugt)).mp hn
            nlinarith only [h2, hugt]
          linarith only [h1]
        · rintro ⟨n, huge, hule⟩
          exact ⟨lt_of_lt_of_le (by linarith only [div_pos hgap (by positivity : (0 : ℝ) < (n : ℝ) + 2)]) huge, hule⟩
      rw [hunion]
      refine pstar_lintegral_monotone_iUnion_le volume _ (fun _ => measurableSet_Icc)
        (fun a b hab => Icc_subset_Icc_left (add_le_add_right
          (div_le_div_of_nonneg_left hgap.le (by positivity) (by exact_mod_cast (by omega : a + 2 ≤ b + 2))) τ_mid))
        fun n => ?_
      set τ_n : ℝ := τ_mid + (t_star - τ_mid) / ((n : ℝ) + 2)
      have hτn_gt : τ_mid < τ_n := by linarith only [div_pos hgap (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
      have hτn_le : τ_n ≤ t_star := by
        have h1 : (t_star - τ_mid) / ((n : ℝ) + 2) ≤ t_star - τ_mid :=
          div_le_self hgap.le (by linarith only [Nat.cast_nonneg (α := ℝ) n])
        linarith only [h1]
      have hτn_not : τ_n ∉ Smid := fun hmem => not_lt_of_ge (le_csSup hSmid_bdd hmem) hτn_gt
      have hleft_gt : ENNReal.ofReal (L_tot / 2) < riemannianCurveELength g γ 0 τ_n := by
        by_contra hle; push Not at hle
        exact hτn_not ⟨⟨hτm_mem.1.trans hτn_gt.le, hτn_le⟩, hle⟩
      have hsplit : riemannianCurveELength g γ 0 τ_n + ∫⁻ u in Ioc τ_n t_star,
          ENNReal.ofReal (riemannianCurveSpeed g γ u) = ENNReal.ofReal L_tot := by
        rw [hLtot_eq]; unfold riemannianCurveELength
        rw [← MeasureTheory.lintegral_union measurableSet_Ioc (Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2 h2.1),
          Set.Icc_union_Ioc_eq_Icc (hτm_mem.1.trans hτn_gt.le) hτn_le]
      have hIcc_eq : ∫⁻ u in Icc τ_n t_star, ENNReal.ofReal (riemannianCurveSpeed g γ u) =
          ∫⁻ u in Ioc τ_n t_star, ENNReal.ofReal (riemannianCurveSpeed g γ u) := by
        rw [MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioc_ae_eq_Icc]
      rw [hIcc_eq]
      by_contra hgt; push Not at hgt
      have hadd_gt : ENNReal.ofReal (L_tot / 2) + ENNReal.ofReal (L_tot / 2) <
          riemannianCurveELength g γ 0 τ_n + ∫⁻ u in Ioc τ_n t_star, ENNReal.ofReal (riemannianCurveSpeed g γ u) :=
        ENNReal.add_lt_add hleft_gt hgt
      rw [hsplit, ← ENNReal.ofReal_add (by positivity) (by positivity), add_halves] at hadd_gt
      exact lt_irrefl _ hadd_gt
  have hdist_qp : riemannianEDistOf g q (γ t_star) < ENNReal.ofReal L := by
    have h1 := Manifold.riemannianEDist_le_pathELength (hγC1.mono (Icc_subset_Icc_right ht_mem.2)) hγ0 rfl ht_mem.1
    rw [← riemannianCurveELength_eq_pathELength g] at h1
    exact h1.trans_lt hlen_tot_lt
  have hdist_qm : riemannianEDistOf g q (γ τ_mid) < ENNReal.ofReal (L / 2) := by
    have h1 := Manifold.riemannianEDist_le_pathELength
      (hγC1.mono (Icc_subset_Icc_right (hτm_mem.2.trans ht_mem.2))) hγ0 rfl hτm_mem.1
    rw [← riemannianCurveELength_eq_pathELength g] at h1
    exact (h1.trans hleft_le).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith only [hLtot_lt]))
  have hdist_mp : riemannianEDistOf g (γ τ_mid) (γ t_star) < ENNReal.ofReal (L / 2) := by
    have h1 := Manifold.riemannianEDist_le_pathELength
      (hγC1.mono (Icc_subset_Icc hτm_mem.1 ht_mem.2)) rfl rfl hτm_mem.2
    rw [← riemannianCurveELength_eq_pathELength g] at h1
    exact (h1.trans hright_le).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith only [hLtot_lt]))
  exact ⟨γ t_star, γ τ_mid, hγt_fr, hdist_qp, hdist_qm, hdist_mp⟩

/-! ## 3. One-Hop & Two-Hop Log-Graph Intrinsic Ball Pullbacks -/

/-- Radius bounds `e^{w.re} ≤ |Ψ w - y₀| ≤ (13 / 10) e^{w.re}` when `|u w| ≤ (4 / 5) e^{w.re}`. -/
theorem pstar_wedge_log_graph_dist_bounds
    {M : Type*} {Y : M → Fin 3 → ℝ} {y₀ : M}
    {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} (horth : ∀ a b, T a ⬝ᵥ T b = a ⬝ᵥ b)
    {Ψ : ℂ → M} {u : ℂ → ℝ} {w : ℂ}
    (hgr : T (Y (Ψ w) - Y y₀) = logarithmicGraph u w)
    (hu : |u w| ≤ (4 / 5 : ℝ) * Real.exp w.re) :
    Real.exp w.re ≤ dist (coordinateToEuclidean (Y (Ψ w))) (coordinateToEuclidean (Y y₀)) ∧
    dist (coordinateToEuclidean (Y (Ψ w))) (coordinateToEuclidean (Y y₀)) ≤ (13 / 10 : ℝ) * Real.exp w.re := by
  have hnsq : dist (coordinateToEuclidean (Y (Ψ w))) (coordinateToEuclidean (Y y₀)) ^ 2 =
      Real.exp w.re ^ 2 + (u w) ^ 2 := by
    rw [dist_eq_norm, ← map_sub, ← pstar_orth_norm_eq T horth, hgr,
      coordinateToEuclidean_apply, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, logarithmicGraph, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have hxy : (Complex.exp w).re ^ 2 + (Complex.exp w).im ^ 2 = Real.exp w.re ^ 2 := by
      have h1 : (Complex.exp w).re ^ 2 + (Complex.exp w).im ^ 2 = ‖Complex.exp w‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [h1, Complex.norm_exp]
    linarith only [hxy]
  have husq : (u w) ^ 2 ≤ ((4 / 5 : ℝ) * Real.exp w.re) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu 2
  exact ⟨(sq_le_sq₀ (Real.exp_pos _).le dist_nonneg).mp (by nlinarith only [hnsq, sq_nonneg (u w)]),
    (sq_le_sq₀ dist_nonneg (by positivity)).mp (by nlinarith only [hnsq, husq, sq_nonneg (Real.exp w.re)])⟩

/-- Two-hop pullback along a half-length midpoint into a log-graph domain `U`. -/
theorem pstar_wedge_two_hop_log_ball
    {V₀ : Type*} [TopologicalSpace V₀] [T2Space V₀] [ChartedSpace ℂ V₀] [IsManifold 𝓘(ℝ,ℂ) ∞ V₀]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) V₀) {Y : V₀ → Fin 3 → ℝ}
    (embedded : IsEmbedding Y) (smoothY : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (q : V₀) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q w⟫ = g.inner q v w)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (y₀ : V₀) {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} (horth : ∀ a b, T a ⬝ᵥ T b = a ⬝ᵥ b)
    {Ψ : ℂ → V₀} {u : ℂ → ℝ} {U : Set ℂ} (openU : IsOpen U) (hinj : InjOn Ψ U)
    (hsmooth : ∀ w ∈ U, ContDiffAt ℝ ∞ u w)
    (hgraph : ∀ w ∈ U, T (Y (Ψ w) - Y y₀) = logarithmicGraph u w)
    {w_p : ℂ} (hball_p : ball w_p 1 ⊆ U)
    (hball_mid : ∀ w₁ : ℂ, w₁ ∈ ball w_p (1 / 2) → ball w₁ 1 ⊆ U)
    (hu_bd : ∀ w ∈ U, ‖w - w_p‖ < 1 / 2 → |u w| ≤ (2 / 5 : ℝ) * Real.exp w.re)
    {q m_mid : V₀} {r_q : ℝ} (hrq_pos : 0 < r_q)
    (hrq_le : r_q ≤ dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y₀)))
    (hd1 : riemannianEDistOf g q m_mid < ENNReal.ofReal ((3 / 20 : ℝ) * r_q))
    (hd2 : riemannianEDistOf g m_mid (Ψ w_p) < ENNReal.ofReal ((3 / 20 : ℝ) * r_q)) :
    ∃ w_q ∈ U, q = Ψ w_q ∧ ‖w_q - w_p‖ < 1 := by
  have hnorm_11 : ∀ w ∈ U, ‖w - w_p‖ < 1 / 2 →
      dist (coordinateToEuclidean (Y (Ψ w))) (coordinateToEuclidean (Y y₀)) ≤ (11 / 10 : ℝ) * Real.exp w.re :=
    fun w hw hclose => by
      have hnsq : dist (coordinateToEuclidean (Y (Ψ w))) (coordinateToEuclidean (Y y₀)) ^ 2 =
          Real.exp w.re ^ 2 + (u w) ^ 2 := by
        rw [dist_eq_norm, ← map_sub, ← pstar_orth_norm_eq T horth, hgraph w hw,
          coordinateToEuclidean_apply, EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_three, logarithmicGraph, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        have hxy : (Complex.exp w).re ^ 2 + (Complex.exp w).im ^ 2 = Real.exp w.re ^ 2 := by
          have h1 : (Complex.exp w).re ^ 2 + (Complex.exp w).im ^ 2 = ‖Complex.exp w‖ ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply]; ring
          rw [h1, Complex.norm_exp]
        linarith only [hxy]
      have husq : (u w) ^ 2 ≤ ((2 / 5 : ℝ) * Real.exp w.re) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hu_bd w hw hclose) 2
      exact (sq_le_sq₀ dist_nonneg (by positivity)).mp (by nlinarith only [hnsq, husq, sq_nonneg (Real.exp w.re)])
  have hd_qm_euc := pstar_surface_dist_le_riemannianEDist g smoothY isometric (by positivity) hd1.le
  have hd_mp_euc := pstar_surface_dist_le_riemannianEDist g smoothY isometric (by positivity) hd2.le
  have hpm_ge : (7 / 10 : ℝ) * r_q ≤ dist (coordinateToEuclidean (Y (Ψ w_p))) (coordinateToEuclidean (Y y₀)) := by
    have htri1 := dist_triangle (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y m_mid)) (coordinateToEuclidean (Y y₀))
    have htri2 := dist_triangle (coordinateToEuclidean (Y m_mid)) (coordinateToEuclidean (Y (Ψ w_p))) (coordinateToEuclidean (Y y₀))
    linarith only [hrq_le, hd_qm_euc, hd_mp_euc, htri1, htri2]
  have hwp_rad := hnorm_11 w_p (hball_p (mem_ball_self one_pos)) (by simp)
  have hd2_lt : riemannianEDistOf g (Ψ w_p) m_mid < ENNReal.ofReal (Real.exp w_p.re / 4) := by
    rw [riemannianEDistOf_comm]
    exact hd2.trans ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith only [hpm_ge, hwp_rad, hrq_pos]))
  obtain ⟨w₁, hw₁_ball, hw₁_eq⟩ := pstar_surface_log_graph_intrinsic_ball g embedded smoothY isometric
    regular y₀ horth openU hinj hsmooth hgraph hball_p hd2_lt
  have hmm_ge : (17 / 20 : ℝ) * r_q ≤ dist (coordinateToEuclidean (Y m_mid)) (coordinateToEuclidean (Y y₀)) := by
    have htri1 := dist_triangle (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y m_mid)) (coordinateToEuclidean (Y y₀))
    linarith only [hrq_le, hd_qm_euc, htri1]
  have hw₁_rad := hnorm_11 w₁ (hball_p (ball_subset_ball (by norm_num) hw₁_ball)) (mem_ball_iff_norm.mp hw₁_ball)
  rw [hw₁_eq] at hw₁_rad
  have hd1_lt : riemannianEDistOf g (Ψ w₁) q < ENNReal.ofReal (Real.exp w₁.re / 4) := by
    rw [hw₁_eq, riemannianEDistOf_comm]
    exact hd1.trans ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith only [hmm_ge, hw₁_rad, hrq_pos]))
  obtain ⟨w_q, hwq_ball, hwq_eq⟩ := pstar_surface_log_graph_intrinsic_ball g embedded smoothY isometric
    regular y₀ horth openU hinj hsmooth hgraph (hball_mid w₁ hw₁_ball) hd1_lt
  refine ⟨w_q, hball_mid w₁ hw₁_ball (ball_subset_ball (by norm_num) hwq_ball), hwq_eq.symm, ?_⟩
  have h1 : ‖w_q - w₁‖ < 1 / 2 := mem_ball_iff_norm.mp hwq_ball
  have h2 : ‖w₁ - w_p‖ < 1 / 2 := mem_ball_iff_norm.mp hw₁_ball
  calc ‖w_q - w_p‖ = ‖(w_q - w₁) + (w₁ - w_p)‖ := by congr 1; ring
    _ ≤ ‖w_q - w₁‖ + ‖w₁ - w_p‖ := norm_add_le _ _
    _ < 1 / 2 + 1 / 2 := add_lt_add h1 h2
    _ = 1 := by norm_num

/-! ## 4. Closure Membership of a Conditional Open Log-Graph Rectangle -/

theorem pstar_wedge_flap_closure
    {V₀ : Type*} [TopologicalSpace V₀] [T2Space V₀]
    {Ψ : ℂ → V₀} {U : Set ℂ} {a b lo hi : ℝ} {P : Prop} {m : V₀}
    (hΨc : ContinuousOn Ψ U)
    (hrect : {w : ℂ | a ≤ w.re ∧ w.re ≤ b ∧ lo ≤ w.im ∧ w.im ≤ hi} ⊆ U)
    (hm : m ∈ closure (if P then Ψ '' {w : ℂ | a < w.re ∧ w.re < b ∧ lo < w.im ∧ w.im < hi} else ∅)) :
    P ∧ ∃ w : ℂ, a ≤ w.re ∧ w.re ≤ b ∧ lo ≤ w.im ∧ w.im ≤ hi ∧ m = Ψ w := by
  by_cases hP : P
  · simp only [hP, ↓reduceIte] at hm
    let K : Set ℂ := {w : ℂ | a ≤ w.re ∧ w.re ≤ b ∧ lo ≤ w.im ∧ w.im ≤ hi}
    have hsub : Ψ '' {w : ℂ | a < w.re ∧ w.re < b ∧ lo < w.im ∧ w.im < hi} ⊆ Ψ '' K :=
      image_mono fun w hw => ⟨hw.1.le, hw.2.1.le, hw.2.2.1.le, hw.2.2.2.le⟩
    have hK_cl : IsClosed (Ψ '' K) :=
      ((pstar_complex_closedRect_compact a b lo hi).image_of_continuousOn (hΨc.mono hrect)).isClosed
    obtain ⟨w, hw, heq⟩ := closure_minimal hsub hK_cl hm
    exact ⟨hP, w, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2, heq.symm⟩
  · simp only [hP, ↓reduceIte, closure_empty] at hm
    exact hm.elim

end PStarSurfaceWedgeEdgeHelpers
end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.pstar_lintegral_monotone_iUnion_le
#print axioms TwoAxisHelicoid.pstar_curve_exit_and_midpoint
#print axioms TwoAxisHelicoid.pstar_wedge_log_graph_dist_bounds
#print axioms TwoAxisHelicoid.pstar_wedge_two_hop_log_ball
#print axioms TwoAxisHelicoid.pstar_wedge_flap_closure
