import TwoAxisHelicoid.ThinSlabPropII13Frontier
import TwoAxisHelicoid.ThinSlabPropII13HalfTurn

/-!
# Thin-slab CM IV Prop II.1.3 closed intrinsic ball separation

Proves `thinSlab_intrinsic_ball_in_U_low` and `thinSlab_intrinsic_ball_in_U_high`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Metric Matrix Topology Filter Function InnerProductSpace Manifold
open DifferentialGeometry MeasureTheory Bundle
open scoped Matrix RealInnerProductSpace ContDiff Manifold ENNReal

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)


/-- Closed intrinsic ball separation `ℬ̄_{|q - y|/2}(q) ⊆ U_low` for `q ∈ U_low \ Ehat`. -/
theorem thinSlab_intrinsic_ball_in_U_low
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀}
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s)
    (hε_pos : 0 < ε) (hε_milli : ε ≤ 1 / 1000) (hN : 24 ≤ N) (hC₂ : 8 ≤ C₂)
    (hscale : 8 * C₂ * thinSlabPropII13C0 * s < R_loc)
    {g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃}
    {ds : ThinSlabDoubleSpiralData d g}
    {base : ThinSlabDiskBaseData d g ds}
    (sp : ThinSlabDiskSplitData d g ds base)
    {q : M} (hq : q ∈ sp.U_low)
    (hq_not : q ∉ thinSlabExtrinsicBallComponent Y V y (2 * s) ∪
      g.Ψ '' almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N ∪
      ds.Ψ₂ '' almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) ds.α₂ (N - 2))
    (hgt : 4 * s < dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)))
    (hlt : dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) * 3 / 2 < R_loc / (5 * C₂)) :
    thinSlabIntrinsicClosedBall d q
      (dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) / 2) ⊆ sp.U_low := by
  have hs_pos : 0 < s := hp.s_pos
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  have hs_out : 100 * s < R_loc / (2 * C₂) := by
    have h1 : 8 * C₂ * 100 * s ≤ 8 * C₂ * thinSlabPropII13C0 * s :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left thinSlabPropII13C0_ge_100 (by positivity)) hs_pos.le
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)]
    nlinarith only [h1.trans_lt hscale, hC₂_pos, hs_pos]
  have hs_out4 : 50 * s < R_loc / (4 * C₂) := by
    linarith only [hs_out, show R_loc / (2 * C₂) = 2 * (R_loc / (4 * C₂)) by ring]
  have hR_pos : 0 < R_loc := by
    have h := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)).mp hs_out; nlinarith only [h, hs_pos, hC₂_pos]
  have hR5_lt_out : R_loc / (5 * C₂) < base.R_out := by
    have hpos : 0 < R_loc / C₂ := div_pos hR_pos hC₂_pos
    linarith only [base.R_out_mem.1, hs_out4, hs_pos, hpos,
      show R_loc / (5 * C₂) = (1 / 5 : ℝ) * (R_loc / C₂) by ring,
      show R_loc / (4 * C₂) = (1 / 4 : ℝ) * (R_loc / C₂) by ring]
  have hR5_lt_R4 : R_loc / (5 * C₂) < R_loc / (4 * C₂) := by
    have hpos : 0 < R_loc / C₂ := div_pos hR_pos hC₂_pos
    linarith only [hpos, show R_loc / (5 * C₂) = (1 / 5 : ℝ) * (R_loc / C₂) by ring,
      show R_loc / (4 * C₂) = (1 / 4 : ℝ) * (R_loc / C₂) by ring]
  have hR3_lt2 : R_loc / (3 * C₂) < R_loc / (2 * C₂) := by
    have hpos : 0 < R_loc / C₂ := div_pos hR_pos hC₂_pos
    linarith only [hpos, show R_loc / (3 * C₂) = (1 / 3 : ℝ) * (R_loc / C₂) by ring,
      show R_loc / (2 * C₂) = (1 / 2 : ℝ) * (R_loc / C₂) by ring]
  have hN24 : (24 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN1 : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N)
  have hN2 : ((N - 2 : ℕ) : ℝ) + 1 = ((N - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N - 1)
  have hN3 : ((N - 3 : ℕ) : ℝ) + 1 = ((N - 2 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N - 2)
  have hN4 : ((N - 4 : ℕ) : ℝ) + 1 = ((N - 3 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N - 3)
  have hN21 : (21 : ℝ) ≤ ((N - 3 : ℕ) : ℝ) := by exact_mod_cast (show 21 ≤ N - 3 by omega)
  have htight := thinSlab_doubleSpiral_tight_height hp hε_pos hε_milli hN hC₂ hscale ds
  have hreg₂_sub_ext : ∀ z ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) ds.α₂ (N - 2),
      z ∈ thinSlabOtherHalfUExt s R_loc C₂ g.α N := fun z hz => by
    have h1 : R_loc / (4 * C₂) < (7 / 24 : ℝ) * R_loc / C₂ := by
      have hpos : 0 < R_loc / (4 * C₂) := by linarith only [hs_out4, hs_pos]
      linarith only [hpos, show (7 / 24 : ℝ) * R_loc / C₂ = (7 / 6 : ℝ) * (R_loc / (4 * C₂)) by ring]
    exact ⟨(Real.log_lt_log (by positivity) (by linarith only [hs_pos])).trans hz.1,
           hz.2.1.trans (Real.log_lt_log (by linarith only [hs_out4, hs_pos]) h1),
           by rw [ds.α₂_eq] at hz; linarith only [hz.2.2.1, Real.pi_pos],
           by rw [ds.α₂_eq] at hz; nlinarith only [hz.2.2.2, hN1, hN2, Real.pi_pos]⟩
  have hmg₂_norm : AlmostFlatMultigraph (fun p => Y p - Y y) (surfaceCurvatureScale Y) ds.L_norm
      ds.Ψ₂ ds.u₂_norm (3 * s / 4) (R_loc / (4 * C₂)) ds.α₂ (N - 2) (1 / 1000) := by
    rcases ds.choice with ⟨hff, hL, _⟩ | ⟨hft, hL, _⟩
    · rw [hL, ds.u₂_norm_eq.1 hff]; exact ds.mg₂
    · rw [hL, ds.u₂_norm_eq.2 hft]; exact almostFlatMultigraph_flip_sign ds.mg₂
  intro p hp_ball
  by_contra hp_not
  set d₀ : ℝ := dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y))
  have hd0_pos : 0 < d₀ := by linarith only [hgt, hs_pos]
  set δ : ℝ := min (d₀ / 200) (min ((d₀ - 4 * s) / 4) ((R_loc / (5 * C₂) - d₀ * 3 / 2) / 4))
  have hδ_pos : 0 < δ := lt_min (by positivity) (lt_min (by linarith only [hgt]) (by linarith only [hlt]))
  set L : ℝ := d₀ / 2 + δ with hL_def
  have hL_pos : 0 < L := by linarith only [hL_def, hd0_pos, hδ_pos]
  have hL_lt51 : L < (51 / 100 : ℝ) * d₀ := by
    have h1 : δ ≤ d₀ / 200 := min_le_left _ _
    linarith only [hL_def, h1, hd0_pos]
  have hd0_sub_L : 2 * s < d₀ - L := by
    have h1 : δ ≤ (d₀ - 4 * s) / 4 := (min_le_right _ _).trans (min_le_left _ _)
    linarith only [hL_def, h1, hgt]
  have hd0_add_L : d₀ + L < R_loc / (5 * C₂) := by
    have h1 : δ ≤ (R_loc / (5 * C₂) - d₀ * 3 / 2) / 4 := (min_le_right _ _).trans (min_le_right _ _)
    linarith only [hL_def, h1, hlt]
  let instT3 : T3Space M := d.closedEmbedding.isEmbedding.t3Space
  let instRB : RiemannianBundle (TangentSpace 𝓘(ℝ,ℂ) : M → Type _) :=
    ⟨(euclideanImmersionMetric (coordinateToEuclidean ∘ Y)
      (thinSlabEuclideanSmooth d) (thinSlabEuclideanImmersion d)).toRiemannianMetric⟩
  have hlt_ed : riemannianEDist 𝓘(ℝ,ℂ) q p < ENNReal.ofReal L :=
    hp_ball.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hL_pos).mpr (by linarith only [hL_def, hδ_pos]))
  obtain ⟨γ, hγ0, hγ1, hγ, hlen, -, -⟩ :=
    exists_lt_locally_constant_of_riemannianEDist_lt hlt_ed (a := (0 : ℝ)) (b := 1) zero_lt_one
  have hγ_ann : ∀ t ∈ Icc (0 : ℝ) 1,
      2 * s < dist (coordinateToEuclidean (Y (γ t))) (coordinateToEuclidean (Y y)) ∧
      dist (coordinateToEuclidean (Y (γ t))) (coordinateToEuclidean (Y y)) < R_loc / (5 * C₂) := by
    intro t ht
    have h0t := thinSlab_path_two_chord_lt d hγ hL_pos hlen ht.1 le_rfl ht.2
    rw [dist_self, add_zero, hγ0] at h0t
    have htri1 := dist_triangle (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y (γ t))) (coordinateToEuclidean (Y y))
    have htri2 := dist_triangle (coordinateToEuclidean (Y (γ t))) (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y))
    rw [dist_comm (coordinateToEuclidean (Y (γ t))) (coordinateToEuclidean (Y q))] at htri2
    exact ⟨by linarith only [htri1, h0t, hd0_sub_L], by linarith only [htri2, h0t, hd0_add_L]⟩
  let S_exit : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | γ t ∉ sp.U_low}
  have hSexit_cl : IsClosed S_exit := isClosed_Icc.inter (sp.U_low_open.isClosed_compl.preimage hγ.continuous)
  have hSexit_ne : S_exit.Nonempty := ⟨1, ⟨right_mem_Icc.mpr zero_le_one, hγ1.symm ▸ hp_not⟩⟩
  have hSexit_bdd : BddBelow S_exit := ⟨0, fun _ ht => ht.1.1⟩
  set t_c : ℝ := sInf S_exit
  have htc_mem : t_c ∈ S_exit := hSexit_cl.csInf_mem hSexit_ne hSexit_bdd
  have htc_pos : 0 < t_c := lt_of_le_of_ne htc_mem.1.1 (fun h => htc_mem.2 (by rw [← h, hγ0]; exact hq))
  have hIco_in : ∀ t ∈ Ico (0 : ℝ) t_c, γ t ∈ sp.U_low := fun t ht => by
    by_contra hnot
    exact not_le_of_gt ht.2 (csInf_le hSexit_bdd ⟨⟨ht.1, ht.2.le.trans htc_mem.1.2⟩, hnot⟩)
  have hγ_tc_fr : γ t_c ∈ frontier sp.U_low := by
    refine ⟨?_, by rw [sp.U_low_open.interior_eq]; exact htc_mem.2⟩
    let seq : ℕ → ℝ := fun n => t_c - t_c / (n + 2 : ℝ)
    have htend : Tendsto seq atTop (𝓝 t_c) := by
      have h0 : Tendsto (fun n : ℕ => t_c / (n + 2 : ℝ)) atTop (𝓝 0) :=
        ((tendsto_const_div_atTop_nhds_zero_nat t_c).comp (tendsto_add_atTop_nat 2)).congr
          (fun n => by dsimp only [Function.comp_apply]; push_cast; rfl)
      have h1 : Tendsto (fun n : ℕ => t_c - t_c / (n + 2 : ℝ)) atTop (𝓝 (t_c - 0)) :=
        tendsto_const_nhds.sub h0
      simpa [seq] using h1
    exact mem_closure_of_tendsto (hγ.continuous.continuousAt.tendsto.comp htend) (Eventually.of_forall fun n =>
      hIco_in (seq n) ⟨by dsimp [seq]
                          have hlt1 : t_c / ((n : ℝ) + 2) < t_c := div_lt_self htc_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
                          linarith only [hlt1],
                       by dsimp [seq]; linarith [div_pos htc_pos (by positivity : (0 : ℝ) < n + 2)]⟩)
  have htc_dist := hγ_ann t_c htc_mem.1
  rcases sp.frontier_U_low_in_D (γ t_c) hγ_tc_fr (htc_dist.2.trans hR5_lt_out) with (⟨ρ_c, hρ_c, hEq⟩ | ⟨ρ_c, hρ_c, hEq⟩) | hcl
  · have ht₁ : g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ) ∈ Icc (g.α + Real.pi) (g.α + 2 * Real.pi * (N : ℝ) - Real.pi) :=
      ⟨by nlinarith only [hN24, hN1, Real.pi_pos], by nlinarith only [hN1, Real.pi_pos]⟩
    exact thinSlab_half_turn_contradiction hp ds (by omega : 4 ≤ N) (by positivity) (by linarith only [hs_pos])
      (hR5_lt_R4.trans (by linarith only [hs_out, hs_out4, hs_pos, show R_loc / (2 * C₂) = 2 * (R_loc / (4 * C₂)) by ring]))
      ds.mg_norm g.injOn (fun z hz => thinSlab_dist_sq_g_eq ds hz)
      (fun z hz => by
        have hρ_lo : s / 4 < Real.exp z.re := by rw [← Real.exp_log (by positivity : (0 : ℝ) < s / 4)]; exact Real.exp_lt_exp.mpr hz.1
        have hρ_hi : Real.exp z.re < R_loc / (2 * C₂) := by
          rw [← Real.exp_log (by linarith only [hs_out, hs_pos] : (0 : ℝ) < R_loc / (2 * C₂))]; exact Real.exp_lt_exp.mpr hz.2.1
        have h := htight.1 (Real.exp z.re) ⟨hρ_lo, hρ_hi⟩ z.im ⟨hz.2.2.1, hz.2.2.2⟩
        rwa [Real.log_exp, Complex.re_add_im] at h)
      hγ hL_pos hlen (hγ0.symm ▸ hgt) (hγ0.symm ▸ hL_lt51) hγ_ann
      (fun h => hq_not (Or.inl (Or.inr (hγ0 ▸ h)))) ⟨htc_pos, htc_mem.1.2⟩ hρ_c.1
      ((hρ_c.2.trans_lt (base.rStar₁_spec _ ht₁).2.1).trans hR3_lt2)
      ⟨by nlinarith only [hN24, hN1, Real.pi_pos], by nlinarith only [hN1, Real.pi_pos]⟩ hEq.symm
      (Or.inl ⟨by nlinarith only [hN1, Real.pi_pos], fun t ht z hz hΨz hband =>
        disjoint_left.mp sp.disj_U_low_E (hIco_in t ht) (Or.inl ⟨z,
          ⟨hz.1, hz.2.1, hband.1, by nlinarith only [hband.2, hN2, Real.pi_pos]⟩, hΨz⟩)⟩)
  · have ht₂ : ds.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ) ∈
        Icc (ds.α₂ + Real.pi / 2) (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi / 2) :=
      ⟨by nlinarith only [hN21, Real.pi_pos], by nlinarith only [hN3, Real.pi_pos]⟩
    exact thinSlab_half_turn_contradiction hp ds (by omega : 4 ≤ N - 2) (by positivity) (by linarith only [hs_pos])
      hR5_lt_R4 hmg₂_norm ds.injOn₂ (fun z hz => thinSlab_dist_sq_Ψ₂_eq ds (hreg₂_sub_ext z hz))
      (fun z hz => htight.2 z (hreg₂_sub_ext z hz))
      hγ hL_pos hlen (hγ0.symm ▸ hgt) (hγ0.symm ▸ hL_lt51) hγ_ann
      (fun h => hq_not (Or.inr (hγ0 ▸ h))) ⟨htc_pos, htc_mem.1.2⟩ hρ_c.1
      ((hρ_c.2.trans_lt (base.rStar₂_spec _ ht₂).2.1).trans (by linarith only [hs_pos]))
      ⟨by nlinarith only [hN21, Real.pi_pos], by nlinarith only [hN3, Real.pi_pos]⟩ hEq.symm
      (Or.inl ⟨by nlinarith only [hN3, Real.pi_pos], fun t ht z hz hΨz hband =>
        disjoint_left.mp sp.disj_U_low_E (hIco_in t ht) (Or.inr ⟨z,
          ⟨hz.1, hz.2.1, hband.1, by nlinarith only [hband.2, hN4, Real.pi_pos]⟩, hΨz⟩)⟩)
  · have hle2 : dist (coordinateToEuclidean (Y (γ t_c))) (coordinateToEuclidean (Y y)) ≤ 2 * s :=
      closure_minimal (fun p' hp' => (mem_ball.mp (connectedComponentIn_subset _ _ hp').2).le)
        (isClosed_le ((coordinateToEuclidean.continuous.comp d.closedEmbedding.continuous).dist continuous_const) continuous_const) hcl
    linarith only [hle2, htc_dist.1]

/-- Closed intrinsic ball separation `ℬ̄_{|q - y|/2}(q) ⊆ U_high` for `q ∈ U_high \ Ehat`. -/
theorem thinSlab_intrinsic_ball_in_U_high
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀}
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s)
    (hε_pos : 0 < ε) (hε_milli : ε ≤ 1 / 1000) (hN : 24 ≤ N) (hC₂ : 8 ≤ C₂)
    (hscale : 8 * C₂ * thinSlabPropII13C0 * s < R_loc)
    {g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃}
    {ds : ThinSlabDoubleSpiralData d g}
    {base : ThinSlabDiskBaseData d g ds}
    (sp : ThinSlabDiskSplitData d g ds base)
    {q : M} (hq : q ∈ sp.U_high)
    (hq_not : q ∉ thinSlabExtrinsicBallComponent Y V y (2 * s) ∪
      g.Ψ '' almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N ∪
      ds.Ψ₂ '' almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) ds.α₂ (N - 2))
    (hgt : 4 * s < dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)))
    (hlt : dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) * 3 / 2 < R_loc / (5 * C₂)) :
    thinSlabIntrinsicClosedBall d q
      (dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) / 2) ⊆ sp.U_high := by
  have hs_pos : 0 < s := hp.s_pos
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  have hs_out : 100 * s < R_loc / (2 * C₂) := by
    have h1 : 8 * C₂ * 100 * s ≤ 8 * C₂ * thinSlabPropII13C0 * s :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left thinSlabPropII13C0_ge_100 (by positivity)) hs_pos.le
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)]
    nlinarith only [h1.trans_lt hscale, hC₂_pos, hs_pos]
  have hs_out4 : 50 * s < R_loc / (4 * C₂) := by
    linarith only [hs_out, show R_loc / (2 * C₂) = 2 * (R_loc / (4 * C₂)) by ring]
  have hR_pos : 0 < R_loc := by
    have h := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)).mp hs_out; nlinarith only [h, hs_pos, hC₂_pos]
  have hR5_lt_out : R_loc / (5 * C₂) < base.R_out := by
    have hpos : 0 < R_loc / C₂ := div_pos hR_pos hC₂_pos
    linarith only [base.R_out_mem.1, hs_out4, hs_pos, hpos,
      show R_loc / (5 * C₂) = (1 / 5 : ℝ) * (R_loc / C₂) by ring,
      show R_loc / (4 * C₂) = (1 / 4 : ℝ) * (R_loc / C₂) by ring]
  have hR5_lt_R4 : R_loc / (5 * C₂) < R_loc / (4 * C₂) := by
    have hpos : 0 < R_loc / C₂ := div_pos hR_pos hC₂_pos
    linarith only [hpos, show R_loc / (5 * C₂) = (1 / 5 : ℝ) * (R_loc / C₂) by ring,
      show R_loc / (4 * C₂) = (1 / 4 : ℝ) * (R_loc / C₂) by ring]
  have hR3_lt2 : R_loc / (3 * C₂) < R_loc / (2 * C₂) := by
    have hpos : 0 < R_loc / C₂ := div_pos hR_pos hC₂_pos
    linarith only [hpos, show R_loc / (3 * C₂) = (1 / 3 : ℝ) * (R_loc / C₂) by ring,
      show R_loc / (2 * C₂) = (1 / 2 : ℝ) * (R_loc / C₂) by ring]
  have hN24 : (24 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN1 : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N)
  have hN2 : ((N - 2 : ℕ) : ℝ) + 1 = ((N - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N - 1)
  have hN3 : ((N - 3 : ℕ) : ℝ) + 1 = ((N - 2 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N - 2)
  have hN4 : ((N - 4 : ℕ) : ℝ) + 1 = ((N - 3 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N - 3)
  have hN22 : (22 : ℝ) ≤ ((N - 2 : ℕ) : ℝ) := by exact_mod_cast (show 22 ≤ N - 2 by omega)
  have htight := thinSlab_doubleSpiral_tight_height hp hε_pos hε_milli hN hC₂ hscale ds
  have hreg₂_sub_ext : ∀ z ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) ds.α₂ (N - 2),
      z ∈ thinSlabOtherHalfUExt s R_loc C₂ g.α N := fun z hz => by
    have h1 : R_loc / (4 * C₂) < (7 / 24 : ℝ) * R_loc / C₂ := by
      have hpos : 0 < R_loc / (4 * C₂) := by linarith only [hs_out4, hs_pos]
      linarith only [hpos, show (7 / 24 : ℝ) * R_loc / C₂ = (7 / 6 : ℝ) * (R_loc / (4 * C₂)) by ring]
    exact ⟨(Real.log_lt_log (by positivity) (by linarith only [hs_pos])).trans hz.1,
           hz.2.1.trans (Real.log_lt_log (by linarith only [hs_out4, hs_pos]) h1),
           by rw [ds.α₂_eq] at hz; linarith only [hz.2.2.1, Real.pi_pos],
           by rw [ds.α₂_eq] at hz; nlinarith only [hz.2.2.2, hN1, hN2, Real.pi_pos]⟩
  have hmg₂_norm : AlmostFlatMultigraph (fun p => Y p - Y y) (surfaceCurvatureScale Y) ds.L_norm
      ds.Ψ₂ ds.u₂_norm (3 * s / 4) (R_loc / (4 * C₂)) ds.α₂ (N - 2) (1 / 1000) := by
    rcases ds.choice with ⟨hff, hL, _⟩ | ⟨hft, hL, _⟩
    · rw [hL, ds.u₂_norm_eq.1 hff]; exact ds.mg₂
    · rw [hL, ds.u₂_norm_eq.2 hft]; exact almostFlatMultigraph_flip_sign ds.mg₂
  intro p hp_ball
  by_contra hp_not
  set d₀ : ℝ := dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y))
  have hd0_pos : 0 < d₀ := by linarith only [hgt, hs_pos]
  set δ : ℝ := min (d₀ / 200) (min ((d₀ - 4 * s) / 4) ((R_loc / (5 * C₂) - d₀ * 3 / 2) / 4))
  have hδ_pos : 0 < δ := lt_min (by positivity) (lt_min (by linarith only [hgt]) (by linarith only [hlt]))
  set L : ℝ := d₀ / 2 + δ with hL_def
  have hL_pos : 0 < L := by linarith only [hL_def, hd0_pos, hδ_pos]
  have hL_lt51 : L < (51 / 100 : ℝ) * d₀ := by
    have h1 : δ ≤ d₀ / 200 := min_le_left _ _
    linarith only [hL_def, h1, hd0_pos]
  have hd0_sub_L : 2 * s < d₀ - L := by
    have h1 : δ ≤ (d₀ - 4 * s) / 4 := (min_le_right _ _).trans (min_le_left _ _)
    linarith only [hL_def, h1, hgt]
  have hd0_add_L : d₀ + L < R_loc / (5 * C₂) := by
    have h1 : δ ≤ (R_loc / (5 * C₂) - d₀ * 3 / 2) / 4 := (min_le_right _ _).trans (min_le_right _ _)
    linarith only [hL_def, h1, hlt]
  let instT3 : T3Space M := d.closedEmbedding.isEmbedding.t3Space
  let instRB : RiemannianBundle (TangentSpace 𝓘(ℝ,ℂ) : M → Type _) :=
    ⟨(euclideanImmersionMetric (coordinateToEuclidean ∘ Y)
      (thinSlabEuclideanSmooth d) (thinSlabEuclideanImmersion d)).toRiemannianMetric⟩
  have hlt_ed : riemannianEDist 𝓘(ℝ,ℂ) q p < ENNReal.ofReal L :=
    hp_ball.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hL_pos).mpr (by linarith only [hL_def, hδ_pos]))
  obtain ⟨γ, hγ0, hγ1, hγ, hlen, -, -⟩ :=
    exists_lt_locally_constant_of_riemannianEDist_lt hlt_ed (a := (0 : ℝ)) (b := 1) zero_lt_one
  have hγ_ann : ∀ t ∈ Icc (0 : ℝ) 1,
      2 * s < dist (coordinateToEuclidean (Y (γ t))) (coordinateToEuclidean (Y y)) ∧
      dist (coordinateToEuclidean (Y (γ t))) (coordinateToEuclidean (Y y)) < R_loc / (5 * C₂) := by
    intro t ht
    have h0t := thinSlab_path_two_chord_lt d hγ hL_pos hlen ht.1 le_rfl ht.2
    rw [dist_self, add_zero, hγ0] at h0t
    have htri1 := dist_triangle (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y (γ t))) (coordinateToEuclidean (Y y))
    have htri2 := dist_triangle (coordinateToEuclidean (Y (γ t))) (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y))
    rw [dist_comm (coordinateToEuclidean (Y (γ t))) (coordinateToEuclidean (Y q))] at htri2
    exact ⟨by linarith only [htri1, h0t, hd0_sub_L], by linarith only [htri2, h0t, hd0_add_L]⟩
  let S_exit : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | γ t ∉ sp.U_high}
  have hSexit_cl : IsClosed S_exit := isClosed_Icc.inter (sp.U_high_open.isClosed_compl.preimage hγ.continuous)
  have hSexit_ne : S_exit.Nonempty := ⟨1, ⟨right_mem_Icc.mpr zero_le_one, hγ1.symm ▸ hp_not⟩⟩
  have hSexit_bdd : BddBelow S_exit := ⟨0, fun _ ht => ht.1.1⟩
  set t_c : ℝ := sInf S_exit
  have htc_mem : t_c ∈ S_exit := hSexit_cl.csInf_mem hSexit_ne hSexit_bdd
  have htc_pos : 0 < t_c := lt_of_le_of_ne htc_mem.1.1 (fun h => htc_mem.2 (by rw [← h, hγ0]; exact hq))
  have hIco_in : ∀ t ∈ Ico (0 : ℝ) t_c, γ t ∈ sp.U_high := fun t ht => by
    by_contra hnot
    exact not_le_of_gt ht.2 (csInf_le hSexit_bdd ⟨⟨ht.1, ht.2.le.trans htc_mem.1.2⟩, hnot⟩)
  have hγ_tc_fr : γ t_c ∈ frontier sp.U_high := by
    refine ⟨?_, by rw [sp.U_high_open.interior_eq]; exact htc_mem.2⟩
    let seq : ℕ → ℝ := fun n => t_c - t_c / (n + 2 : ℝ)
    have htend : Tendsto seq atTop (𝓝 t_c) := by
      have h0 : Tendsto (fun n : ℕ => t_c / (n + 2 : ℝ)) atTop (𝓝 0) :=
        ((tendsto_const_div_atTop_nhds_zero_nat t_c).comp (tendsto_add_atTop_nat 2)).congr
          (fun n => by dsimp only [Function.comp_apply]; push_cast; rfl)
      have h1 : Tendsto (fun n : ℕ => t_c - t_c / (n + 2 : ℝ)) atTop (𝓝 (t_c - 0)) :=
        tendsto_const_nhds.sub h0
      simpa [seq] using h1
    exact mem_closure_of_tendsto (hγ.continuous.continuousAt.tendsto.comp htend) (Eventually.of_forall fun n =>
      hIco_in (seq n) ⟨by dsimp [seq]
                          have hlt1 : t_c / ((n : ℝ) + 2) < t_c := div_lt_self htc_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
                          linarith only [hlt1],
                       by dsimp [seq]; linarith [div_pos htc_pos (by positivity : (0 : ℝ) < n + 2)]⟩)
  have htc_dist := hγ_ann t_c htc_mem.1
  rcases sp.frontier_U_high_in_D (γ t_c) hγ_tc_fr (htc_dist.2.trans hR5_lt_out) with (⟨ρ_c, hρ_c, hEq⟩ | ⟨ρ_c, hρ_c, hEq⟩) | hcl
  · have ht₁ : g.α + 2 * Real.pi ∈ Icc (g.α + Real.pi) (g.α + 2 * Real.pi * (N : ℝ) - Real.pi) :=
      ⟨by linarith only [Real.pi_pos], by nlinarith only [hN24, Real.pi_pos]⟩
    exact thinSlab_half_turn_contradiction hp ds (by omega : 4 ≤ N) (by positivity) (by linarith only [hs_pos])
      (hR5_lt_R4.trans (by linarith only [hs_out, hs_out4, hs_pos, show R_loc / (2 * C₂) = 2 * (R_loc / (4 * C₂)) by ring]))
      ds.mg_norm g.injOn (fun z hz => thinSlab_dist_sq_g_eq ds hz)
      (fun z hz => by
        have hρ_lo : s / 4 < Real.exp z.re := by rw [← Real.exp_log (by positivity : (0 : ℝ) < s / 4)]; exact Real.exp_lt_exp.mpr hz.1
        have hρ_hi : Real.exp z.re < R_loc / (2 * C₂) := by
          rw [← Real.exp_log (by linarith only [hs_out, hs_pos] : (0 : ℝ) < R_loc / (2 * C₂))]; exact Real.exp_lt_exp.mpr hz.2.1
        have h := htight.1 (Real.exp z.re) ⟨hρ_lo, hρ_hi⟩ z.im ⟨hz.2.2.1, hz.2.2.2⟩
        rwa [Real.log_exp, Complex.re_add_im] at h)
      hγ hL_pos hlen (hγ0.symm ▸ hgt) (hγ0.symm ▸ hL_lt51) hγ_ann
      (fun h => hq_not (Or.inl (Or.inr (hγ0 ▸ h)))) ⟨htc_pos, htc_mem.1.2⟩ hρ_c.1
      ((hρ_c.2.trans_lt (base.rStar₁_spec _ ht₁).2.1).trans hR3_lt2)
      ⟨by linarith only [Real.pi_pos], by nlinarith only [hN24, Real.pi_pos]⟩ hEq.symm
      (Or.inr ⟨rfl, fun t ht z hz hΨz hband =>
        disjoint_left.mp sp.disj_U_high_E (hIco_in t ht) (Or.inl ⟨z,
          ⟨hz.1, hz.2.1, hband.1, by nlinarith only [hband.2, hN1, hN2, Real.pi_pos]⟩, hΨz⟩)⟩)
  · have ht₂ : ds.α₂ + 2 * Real.pi ∈
        Icc (ds.α₂ + Real.pi / 2) (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi / 2) :=
      ⟨by linarith only [Real.pi_pos], by nlinarith only [hN22, Real.pi_pos]⟩
    exact thinSlab_half_turn_contradiction hp ds (by omega : 4 ≤ N - 2) (by positivity) (by linarith only [hs_pos])
      hR5_lt_R4 hmg₂_norm ds.injOn₂ (fun z hz => thinSlab_dist_sq_Ψ₂_eq ds (hreg₂_sub_ext z hz))
      (fun z hz => htight.2 z (hreg₂_sub_ext z hz))
      hγ hL_pos hlen (hγ0.symm ▸ hgt) (hγ0.symm ▸ hL_lt51) hγ_ann
      (fun h => hq_not (Or.inr (hγ0 ▸ h))) ⟨htc_pos, htc_mem.1.2⟩ hρ_c.1
      ((hρ_c.2.trans_lt (base.rStar₂_spec _ ht₂).2.1).trans (by linarith only [hs_pos]))
      ⟨by linarith only [Real.pi_pos], by nlinarith only [hN22, Real.pi_pos]⟩ hEq.symm
      (Or.inr ⟨rfl, fun t ht z hz hΨz hband =>
        disjoint_left.mp sp.disj_U_high_E (hIco_in t ht) (Or.inr ⟨z,
          ⟨hz.1, hz.2.1, hband.1, by nlinarith only [hband.2, hN3, hN4, Real.pi_pos]⟩, hΨz⟩)⟩)
  · have hle2 : dist (coordinateToEuclidean (Y (γ t_c))) (coordinateToEuclidean (Y y)) ≤ 2 * s :=
      closure_minimal (fun p' hp' => (mem_ball.mp (connectedComponentIn_subset _ _ hp').2).le)
        (isClosed_le ((coordinateToEuclidean.continuous.comp d.closedEmbedding.continuous).dist continuous_const) continuous_const) hcl
    linarith only [hle2, htc_dist.1]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.thinSlab_Ehat_inner_sub_comp
#print axioms TwoAxisHelicoid.thinSlab_frontier_U_low_sub
#print axioms TwoAxisHelicoid.thinSlab_frontier_U_high_sub
#print axioms TwoAxisHelicoid.thinSlab_intrinsic_ball_in_U_low
#print axioms TwoAxisHelicoid.thinSlab_intrinsic_ball_in_U_high
