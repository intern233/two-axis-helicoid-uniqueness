import TwoAxisHelicoid.ThinSlabPropII13DoubleSpiral

/-!
# Thin-slab CM IV Prop II.1.3 one-half-turn opposite-ray contradiction

Exports `thinSlab_path_two_chord_lt` and `thinSlab_half_turn_contradiction`.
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


theorem thinSlab_path_two_chord_lt
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 γ) {L : ℝ} (hL : 0 < L)
    (hlen : letI : RiemannianBundle (TangentSpace 𝓘(ℝ,ℂ) : M → Type _) :=
        ⟨(euclideanImmersionMetric (coordinateToEuclidean ∘ Y)
          (thinSlabEuclideanSmooth d) (thinSlabEuclideanImmersion d)).toRiemannianMetric⟩
      pathELength 𝓘(ℝ,ℂ) γ 0 1 < ENNReal.ofReal L)
    {t₁ t₂ : ℝ} (ht₁0 : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂1 : t₂ ≤ 1) :
    dist (coordinateToEuclidean (Y (γ 0))) (coordinateToEuclidean (Y (γ t₁))) +
      dist (coordinateToEuclidean (Y (γ t₁))) (coordinateToEuclidean (Y (γ t₂))) < L := by
  let instT3 : T3Space M := d.closedEmbedding.isEmbedding.t3Space
  let instRB : RiemannianBundle (TangentSpace 𝓘(ℝ,ℂ) : M → Type _) :=
    ⟨(euclideanImmersionMetric (coordinateToEuclidean ∘ Y)
      (thinSlabEuclideanSmooth d) (thinSlabEuclideanImmersion d)).toRiemannianMetric⟩
  have hed1 : edist (coordinateToEuclidean (Y (γ 0))) (coordinateToEuclidean (Y (γ t₁))) ≤
      pathELength 𝓘(ℝ,ℂ) γ 0 t₁ :=
    (edist_le_riemannianEDist_of_differential_bound (thinSlabEuclideanSmooth d)
      (fun u v => (euclideanImmersionMetric_norm (coordinateToEuclidean ∘ Y)
        (thinSlabEuclideanSmooth d) (thinSlabEuclideanImmersion d) u v).symm.le) (γ 0) (γ t₁)).trans
      (riemannianEDist_le_pathELength hγ.contMDiffOn rfl rfl ht₁0)
  have hed2 : edist (coordinateToEuclidean (Y (γ t₁))) (coordinateToEuclidean (Y (γ t₂))) ≤
      pathELength 𝓘(ℝ,ℂ) γ t₁ t₂ :=
    (edist_le_riemannianEDist_of_differential_bound (thinSlabEuclideanSmooth d)
      (fun u v => (euclideanImmersionMetric_norm (coordinateToEuclidean ∘ Y)
        (thinSlabEuclideanSmooth d) (thinSlabEuclideanImmersion d) u v).symm.le) (γ t₁) (γ t₂)).trans
      (riemannianEDist_le_pathELength hγ.contMDiffOn rfl rfl ht₁₂)
  have hadd_len : pathELength 𝓘(ℝ,ℂ) γ 0 t₁ + pathELength 𝓘(ℝ,ℂ) γ t₁ t₂ ≤
      pathELength 𝓘(ℝ,ℂ) γ 0 1 := by
    rw [pathELength_eq_lintegral_mfderiv_Icc, pathELength_eq_lintegral_mfderiv_Icc,
      pathELength_eq_lintegral_mfderiv_Icc]
    set f : ℝ → ℝ≥0∞ := fun t => ‖mfderiv 𝓘(ℝ) 𝓘(ℝ,ℂ) γ t (1 : ℝ)‖ₑ
    have hae : (∫⁻ t in Icc (0 : ℝ) t₁, f t) = ∫⁻ t in Ico (0 : ℝ) t₁, f t :=
      MeasureTheory.setLIntegral_congr MeasureTheory.Ico_ae_eq_Icc.symm
    change (∫⁻ t in Icc (0 : ℝ) t₁, f t) + (∫⁻ t in Icc t₁ t₂, f t) ≤ ∫⁻ t in Icc (0 : ℝ) 1, f t
    rw [hae, ← MeasureTheory.lintegral_union measurableSet_Icc
        (Set.disjoint_left.mpr fun x hx1 hx2 => not_lt_of_ge hx2.1 hx1.2)]
    exact MeasureTheory.lintegral_mono_set (union_subset
      (Ico_subset_Icc_self.trans (Icc_subset_Icc_right (ht₁₂.trans ht₂1)))
      (Icc_subset_Icc ht₁0 ht₂1))
  have hsum_ed : ENNReal.ofReal (dist (coordinateToEuclidean (Y (γ 0))) (coordinateToEuclidean (Y (γ t₁))) +
      dist (coordinateToEuclidean (Y (γ t₁))) (coordinateToEuclidean (Y (γ t₂)))) < ENNReal.ofReal L := by
    rw [ENNReal.ofReal_add dist_nonneg dist_nonneg, ← edist_dist, ← edist_dist]
    exact ((add_le_add hed1 hed2).trans hadd_len).trans_lt hlen
  exact (ENNReal.ofReal_lt_ofReal_iff hL).mp hsum_ed

/-- Shared one-half-turn opposite-ray contradiction: if a smooth curve `γ` of length `< L < (51/100) d₀`
starts at `q ∉ Ψ '' U` at distance `d₀ > 4 * s` from `y`, stays in the annulus `(2 * s, R_loc / (5 * C₂))`,
and first exits `U_side` on the sheet boundary `θ = θ_c` (`α + 2π` or `α + 2π(m - 1)`), while avoiding the
interior of the sheet for `t < t_c`, then `γ` must traverse a half-turn `Δθ = π` across `Ψ '' U`, forcing
`L > d₀ - |u₁| + ρ₂ > (55 / 100) d₀ > L`, contradiction. -/
theorem thinSlab_half_turn_contradiction
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀}
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s)
    {g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃}
    (ds : ThinSlabDoubleSpiralData d g)
    {Ψ : ℂ → M} {u : ℂ → ℝ} {r_in r_out α ε' : ℝ} {m : ℕ}
    (hm : 4 ≤ m) (hr_in_pos : 0 < r_in) (hr_in_lt : r_in < (4 / 5 : ℝ) * s)
    (hr_out_gt : R_loc / (5 * C₂) < r_out)
    (hmg : AlmostFlatMultigraph (fun p => Y p - Y y) (surfaceCurvatureScale Y) ds.L_norm Ψ u r_in r_out α m ε')
    (hinj : InjOn Ψ (almostFlatLogRegion r_in r_out α m))
    (hdist_sq : ∀ z ∈ almostFlatLogRegion r_in r_out α m,
      dist (coordinateToEuclidean (Y (Ψ z))) (coordinateToEuclidean (Y y)) ^ 2 =
        Real.exp z.re ^ 2 + u z ^ 2)
    (htight_u : ∀ z ∈ almostFlatLogRegion r_in r_out α m,
      |u z| ≤ (175 / 100 : ℝ) * s + (1 / 1000 : ℝ) * |Real.exp z.re - s|)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 γ) {L : ℝ}
    (hL_pos : 0 < L)
    (hlen : letI : RiemannianBundle (TangentSpace 𝓘(ℝ,ℂ) : M → Type _) :=
        ⟨(euclideanImmersionMetric (coordinateToEuclidean ∘ Y)
          (thinSlabEuclideanSmooth d) (thinSlabEuclideanImmersion d)).toRiemannianMetric⟩
      pathELength 𝓘(ℝ,ℂ) γ 0 1 < ENNReal.ofReal L)
    (hd0_gt : 4 * s < dist (coordinateToEuclidean (Y (γ 0))) (coordinateToEuclidean (Y y)))
    (hL_lt : L < (51 / 100 : ℝ) * dist (coordinateToEuclidean (Y (γ 0))) (coordinateToEuclidean (Y y)))
    (hγ_ann : ∀ t ∈ Icc (0 : ℝ) 1,
      2 * s < dist (coordinateToEuclidean (Y (γ t))) (coordinateToEuclidean (Y y)) ∧
      dist (coordinateToEuclidean (Y (γ t))) (coordinateToEuclidean (Y y)) < R_loc / (5 * C₂))
    (hγ0_not : γ 0 ∉ Ψ '' almostFlatLogRegion r_in r_out α m)
    {t_c ρ_c θ_c : ℝ} (ht_c : t_c ∈ Ioc (0 : ℝ) 1)
    (hρ_c_lo : (4 / 5 : ℝ) * s ≤ ρ_c) (hρ_c_hi : ρ_c < r_out)
    (hθ_c_mem : θ_c ∈ Ioo α (α + 2 * Real.pi * (m : ℝ)))
    (hγ_tc : γ t_c = Ψ ((Real.log ρ_c : ℂ) + (θ_c : ℂ) * I))
    (hside : (θ_c = α + 2 * Real.pi * (m : ℝ) - 2 * Real.pi ∧
        ∀ t ∈ Ico (0 : ℝ) t_c, ∀ z ∈ almostFlatLogRegion r_in r_out α m,
          Ψ z = γ t → ¬(α + 2 * Real.pi < z.im ∧ z.im < θ_c)) ∨
      (θ_c = α + 2 * Real.pi ∧
        ∀ t ∈ Ico (0 : ℝ) t_c, ∀ z ∈ almostFlatLogRegion r_in r_out α m,
          Ψ z = γ t → ¬(θ_c < z.im ∧ z.im < α + 2 * Real.pi * (m : ℝ) - 2 * Real.pi))) :
    False := by
  have hs_pos : 0 < s := hp.s_pos
  set d₀ : ℝ := dist (coordinateToEuclidean (Y (γ 0))) (coordinateToEuclidean (Y y))
  have hd0_pos : 0 < d₀ := by linarith only [hd0_gt, hs_pos]
  let U : Set ℂ := almostFlatLogRegion r_in r_out α m
  have hU_open : IsOpen U := by
    have hEq : U = ({z : ℂ | Real.log r_in < z.re} ∩ {z : ℂ | z.re < Real.log r_out}) ∩
        ({z : ℂ | α < z.im} ∩ {z : ℂ | z.im < α + 2 * Real.pi * (m : ℝ)}) := by
      ext z; simp [U, almostFlatLogRegion, and_assoc]
    rw [hEq]
    exact ((isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const))
  have hY_norm_emb : IsClosedEmbedding (fun p => ds.L_norm (Y p - Y y)) :=
    ds.L_norm.toHomeomorph.isClosedEmbedding.comp
      ((Homeomorph.subRight (Y y)).isClosedEmbedding.comp d.closedEmbedding)
  have hY_norm_reg : ∀ p : M, RegularImmersionChart (fun q => ds.L_norm (Y q - Y y)) (chartAt ℂ p) := fun p z hz => by
    obtain ⟨hsm, hinj'⟩ := d.regular p z hz
    refine ⟨ds.L_norm.contDiff.contDiffAt.comp _ (hsm.sub contDiffAt_const), ?_⟩
    have hfd : fderiv ℝ ((fun q => ds.L_norm (Y q - Y y)) ∘ (chartAt ℂ p).symm) z =
        ds.L_norm.toContinuousLinearMap.comp (fderiv ℝ (Y ∘ (chartAt ℂ p).symm) z) :=
      (ds.L_norm.hasFDerivAt.comp z ((hsm.differentiableAt (by simp)).hasFDerivAt.sub_const (Y y))).fderiv
    rw [hfd]; exact ds.L_norm.injective.comp hinj'
  have hΨ_open_sub : ∀ {W : Set ℂ}, IsOpen W → W ⊆ U → IsOpen (Ψ '' W) := fun hWo hWsub =>
    thinSlab_log_graph_image_isOpen hY_norm_emb hY_norm_reg hWo (hmg.continuous.mono hWsub)
      (fun z hz => ⟨hmg.graph z (hWsub hz), hmg.smooth z (hWsub hz)⟩)
  have hΨU_open : IsOpen (Ψ '' U) := hΨ_open_sub hU_open Subset.rfl
  have hγ_cont : Continuous γ := hγ.continuous
  let S_out : Set ℝ := {t ∈ Icc (0 : ℝ) t_c | γ t ∉ Ψ '' U}
  have hSout_cl : IsClosed S_out := isClosed_Icc.inter (hΨU_open.isClosed_compl.preimage hγ_cont)
  have hSout_ne : S_out.Nonempty := ⟨0, ⟨left_mem_Icc.mpr ht_c.1.le, hγ0_not⟩⟩
  have hSout_bdd : BddAbove S_out := ⟨t_c, fun _ ht => ht.1.2⟩
  set t_a : ℝ := sSup S_out
  have hta_mem : t_a ∈ S_out := hSout_cl.csSup_mem hSout_ne hSout_bdd
  have hwc_mem : (Real.log ρ_c : ℂ) + (θ_c : ℂ) * I ∈ U :=
    ⟨by simp; exact Real.log_lt_log hr_in_pos (hr_in_lt.trans_le hρ_c_lo),
     by simp; exact Real.log_lt_log (by linarith only [hρ_c_lo, hs_pos]) hρ_c_hi,
     by simp; exact hθ_c_mem.1, by simp; exact hθ_c_mem.2⟩
  have htc_in : γ t_c ∈ Ψ '' U := ⟨_, hwc_mem, hγ_tc.symm⟩
  have hta_lt_tc : t_a < t_c := lt_of_le_of_ne hta_mem.1.2 (fun h => hta_mem.2 (h ▸ htc_in))
  have hIoc_in : ∀ t ∈ Ioc t_a t_c, γ t ∈ Ψ '' U := fun t ht => by
    by_contra hnot
    have hmem : t ∈ S_out := ⟨⟨hta_mem.1.1.trans ht.1.le, ht.2⟩, hnot⟩
    exact not_le_of_gt ht.1 (le_csSup hSout_bdd hmem)
  -- Continuous lift `w : ℝ → ℂ` on `Ioc t_a t_c`.
  let w : ℝ → ℂ := fun t =>
    if ht : t ∈ Ioc t_a t_c then (hIoc_in t ht).choose else 0
  have hw_mem : ∀ t ∈ Ioc t_a t_c, w t ∈ U := fun t ht => by
    simp only [w, ht, ↓reduceDIte]; exact (hIoc_in t ht).choose_spec.1
  have hw_eq : ∀ t ∈ Ioc t_a t_c, Ψ (w t) = γ t := fun t ht => by
    simp only [w, ht, ↓reduceDIte]; exact (hIoc_in t ht).choose_spec.2
  have hw_tc : w t_c = (Real.log ρ_c : ℂ) + (θ_c : ℂ) * I :=
    hinj (hw_mem t_c (right_mem_Ioc.mpr hta_lt_tc)) hwc_mem
      ((hw_eq t_c (right_mem_Ioc.mpr hta_lt_tc)).trans hγ_tc)
  have hw_cont : ContinuousOn w (Ioc t_a t_c) := by
    intro t₀ ht₀
    rw [Metric.continuousWithinAt_iff]
    intro δ hδ
    let W : Set ℂ := ball (w t₀) δ ∩ U
    have hW_open : IsOpen W := isOpen_ball.inter hU_open
    have hΨW_open : IsOpen (Ψ '' W) := hΨ_open_sub hW_open inter_subset_right
    have hγt₀_W : γ t₀ ∈ Ψ '' W := ⟨w t₀, ⟨mem_ball_self hδ, hw_mem t₀ ht₀⟩, hw_eq t₀ ht₀⟩
    obtain ⟨η, hη, hη_sub⟩ := Metric.isOpen_iff.mp (hΨW_open.preimage hγ_cont) t₀ hγt₀_W
    refine ⟨η, hη, fun t ht hdist_t => ?_⟩
    obtain ⟨z, hzW, hΨz⟩ := hη_sub hdist_t
    have hz_eq : w t = z := hinj (hw_mem t ht) hzW.2 ((hw_eq t ht).trans hΨz.symm)
    rw [hz_eq]; exact mem_ball.mp hzW.1
  -- Radial bounds on `w t` for all `t ∈ Ioc t_a t_c`.
  have hw_re_bounds : ∀ t ∈ Ioc t_a t_c,
      Real.log ((4 / 5 : ℝ) * s) ≤ (w t).re ∧ (w t).re ≤ Real.log (R_loc / (5 * C₂)) := by
    intro t ht
    have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨hta_mem.1.1.trans ht.1.le, ht.2.trans ht_c.2⟩
    obtain ⟨hgt2, hlt5⟩ := hγ_ann t ht01
    have hsq := hdist_sq (w t) (hw_mem t ht)
    rw [hw_eq t ht] at hsq
    set ρt : ℝ := Real.exp (w t).re
    have hρt_pos : 0 < ρt := Real.exp_pos _
    have hρt_ge : (4 / 5 : ℝ) * s ≤ ρt := by
      by_contra hlt; push Not at hlt
      have hu := htight_u (w t) (hw_mem t ht)
      have habs : |ρt - s| ≤ s := abs_le.mpr ⟨by linarith only [hρt_pos, hs_pos], by linarith only [hlt, hs_pos]⟩
      have hu_sq : u (w t) ^ 2 ≤ ((176 / 100 : ℝ) * s) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by linarith only [hu, habs, hs_pos]) 2
      have h2sq : (2 * s) ^ 2 < dist (coordinateToEuclidean (Y (γ t))) (coordinateToEuclidean (Y y)) ^ 2 :=
        sq_lt_sq' (by linarith only [dist_nonneg (x := coordinateToEuclidean (Y (γ t))) (y := coordinateToEuclidean (Y y)), hs_pos]) hgt2
      nlinarith only [hsq, hu_sq, h2sq, hlt, hρt_pos, hs_pos]
    have hρt_le : ρt ≤ R_loc / (5 * C₂) := by
      have h5sq : dist (coordinateToEuclidean (Y (γ t))) (coordinateToEuclidean (Y y)) ^ 2 < (R_loc / (5 * C₂)) ^ 2 :=
        sq_lt_sq' (by linarith only [dist_nonneg (x := coordinateToEuclidean (Y (γ t))) (y := coordinateToEuclidean (Y y)), hgt2, hs_pos, hlt5]) hlt5
      nlinarith only [hsq, h5sq, sq_nonneg (u (w t)), hρt_pos, hgt2, hlt5, hs_pos]
    exact ⟨by rw [← Real.log_exp (w t).re]; exact Real.log_le_log (by positivity) hρt_ge,
           by rw [← Real.log_exp (w t).re]; exact Real.log_le_log hρt_pos hρt_le⟩
  -- Find `t₁ ∈ Ioo t_a t_c` and `t₂ ∈ Icc t₁ t_c` with `(w t₂).im = (w t₁).im ± π`!
  have hex_opp : ∃ t₁ ∈ Ioo t_a t_c, ∃ t₂ ∈ Icc t₁ t_c,
      (w t₂).im = (w t₁).im - Real.pi ∨ (w t₂).im = (w t₁).im + Real.pi := by
    let seq : ℕ → ℝ := fun n => t_a + (t_c - t_a) / (n + 2 : ℝ)
    have hseq_Ioc : ∀ n : ℕ, seq n ∈ Ioc t_a t_c := fun n =>
      ⟨by dsimp [seq]; linarith [div_pos (sub_pos.mpr hta_lt_tc) (by positivity : (0 : ℝ) < n + 2)],
       by dsimp [seq]
          have hlt : (t_c - t_a) / ((n : ℝ) + 2) < t_c - t_a :=
            div_lt_self (sub_pos.mpr hta_lt_tc) (by linarith [Nat.cast_nonneg (α := ℝ) n])
          linarith only [hlt]⟩
    have hseq_Ioo : ∀ n : ℕ, seq n ∈ Ioo t_a t_c := fun n =>
      ⟨(hseq_Ioc n).1, by
        dsimp [seq]
        have hlt : (t_c - t_a) / ((n : ℝ) + 2) < t_c - t_a :=
          div_lt_self (sub_pos.mpr hta_lt_tc) (by linarith [Nat.cast_nonneg (α := ℝ) n])
        linarith only [hlt]⟩
    have hseq_tend : Tendsto seq atTop (𝓝 t_a) := by
      have h0 : Tendsto (fun n : ℕ => (t_c - t_a) / (n + 2 : ℝ)) atTop (𝓝 0) :=
        ((tendsto_const_div_atTop_nhds_zero_nat (t_c - t_a)).comp (tendsto_add_atTop_nat 2)).congr
          (fun n => by dsimp only [Function.comp_apply]; push_cast; rfl)
      have h1 : Tendsto (fun n : ℕ => t_a + (t_c - t_a) / (n + 2 : ℝ)) atTop (𝓝 (t_a + 0)) :=
        tendsto_const_nhds.add h0
      simpa [seq] using h1
    have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    rcases hside with ⟨hθ_eq, havoid⟩ | ⟨hθ_eq, havoid⟩
    · -- Lower side: `θ_c = α + 2π m - 2π`, `(w t).im ∈ [θ_c, α + 2π m)` for all `t ∈ (t_a, t_c]`.
      have him_ge : ∀ t ∈ Ioc t_a t_c, θ_c ≤ (w t).im := by
        intro t ht
        by_contra hlt; push Not at hlt
        have hle_lo : (w t).im ≤ α + 2 * Real.pi := by
          by_contra hgt; push Not at hgt
          exact havoid t ⟨hta_mem.1.1.trans ht.1.le, lt_of_le_of_ne ht.2 (fun h => by subst h; rw [hw_tc] at hlt; simp at hlt)⟩
            (w t) (hw_mem t ht) (hw_eq t ht) ⟨hgt, hlt⟩
        have hmid_val : α + 3 * Real.pi ∈ Icc ((w t).im) ((w t_c).im) :=
          ⟨by linarith only [hle_lo, Real.pi_pos], by rw [hw_tc, hθ_eq]; simp; nlinarith only [hm4, Real.pi_pos]⟩
        obtain ⟨t', ht', ht'_eq⟩ := intermediate_value_Icc ht.2
          (Complex.continuous_im.comp_continuousOn (hw_cont.mono (Icc_subset_Ioc_left ht.1))) hmid_val
        change (w t').im = α + 3 * Real.pi at ht'_eq
        have ht'_Ioc : t' ∈ Ioc t_a t_c := ⟨ht.1.trans_le ht'.1, ht'.2⟩
        have ht'_lt : t' < t_c := lt_of_le_of_ne ht'.2 (fun h => by
          subst h; rw [hw_tc, hθ_eq] at ht'_eq; simp at ht'_eq; nlinarith only [ht'_eq, hm4, Real.pi_pos])
        exact havoid t' ⟨hta_mem.1.1.trans ht'_Ioc.1.le, ht'_lt⟩ (w t') (hw_mem t' ht'_Ioc) (hw_eq t' ht'_Ioc)
          ⟨by linarith only [ht'_eq, Real.pi_pos], by rw [hθ_eq]; nlinarith only [ht'_eq, hm4, Real.pi_pos]⟩
      let K_box : Set ℂ := Complex.equivRealProdCLM.symm ''
        (Icc (Real.log ((4 / 5 : ℝ) * s)) (Real.log (R_loc / (5 * C₂))) ×ˢ Icc θ_c (α + 2 * Real.pi * (m : ℝ)))
      have hK_comp : IsCompact K_box := (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
      have hseq_K : ∀ n : ℕ, w (seq n) ∈ K_box := fun n =>
        ⟨((w (seq n)).re, (w (seq n)).im),
          ⟨hw_re_bounds (seq n) (hseq_Ioc n), ⟨him_ge (seq n) (hseq_Ioc n), (hw_mem (seq n) (hseq_Ioc n)).2.2.2.le⟩⟩,
          Complex.ext (by simp) (by simp)⟩
      obtain ⟨w_a, hw_a_K, φ, hφ_mono, hw_tend⟩ := hK_comp.tendsto_subseq hseq_K
      obtain ⟨⟨re_a, im_a⟩, ⟨hre_a, him_a⟩, hwa_eq⟩ := hw_a_K
      have hre_a_eq : w_a.re = re_a := by rw [← hwa_eq]; simp
      have him_a_eq : w_a.im = im_a := by rw [← hwa_eq]; simp
      have hwa_im_eq : w_a.im = α + 2 * Real.pi * (m : ℝ) := by
        by_contra hne
        have hlt_hi : w_a.im < α + 2 * Real.pi * (m : ℝ) := lt_of_le_of_ne (him_a_eq ▸ him_a.2) hne
        have hwa_U : w_a ∈ U :=
          ⟨(Real.log_lt_log hr_in_pos hr_in_lt).trans_le (hre_a_eq ▸ hre_a.1),
           (hre_a_eq ▸ hre_a.2).trans_lt (Real.log_lt_log (by linarith only [(hγ_ann 0 (left_mem_Icc.mpr zero_le_one)).1, (hγ_ann 0 (left_mem_Icc.mpr zero_le_one)).2, hs_pos]) hr_out_gt),
           by rw [him_a_eq]; linarith only [him_a.1, hθ_c_mem.1], hlt_hi⟩
        have h1 : Tendsto (fun n => Ψ (w (seq (φ n)))) atTop (𝓝 (Ψ w_a)) :=
          ((hmg.continuous w_a hwa_U).continuousAt (hU_open.mem_nhds hwa_U)).tendsto.comp hw_tend
        have h2 : Tendsto (fun n => γ (seq (φ n))) atTop (𝓝 (γ t_a)) :=
          hγ_cont.continuousAt.tendsto.comp (hseq_tend.comp hφ_mono.tendsto_atTop)
        have h2' : Tendsto (fun n => Ψ (w (seq (φ n)))) atTop (𝓝 (γ t_a)) :=
          h2.congr fun n => (hw_eq (seq (φ n)) (hseq_Ioc (φ n))).symm
        exact hta_mem.2 ⟨w_a, hwa_U, tendsto_nhds_unique h1 h2'⟩
      have him_tend : Tendsto (fun n => (w (seq (φ n))).im) atTop (𝓝 (α + 2 * Real.pi * (m : ℝ))) :=
        hwa_im_eq ▸ Complex.continuous_im.continuousAt.tendsto.comp hw_tend
      obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp him_tend (Real.pi / 2) (by positivity)
      have hdist_N₀ := hN₀ N₀ le_rfl
      rw [Real.dist_eq, abs_lt] at hdist_N₀
      set t₁ : ℝ := seq (φ N₀)
      have ht₁_Ioo : t₁ ∈ Ioo t_a t_c := hseq_Ioo (φ N₀)
      have htarget : (w t₁).im - Real.pi ∈ Icc ((w t_c).im) ((w t₁).im) :=
        ⟨by rw [hw_tc, hθ_eq]; simp; linarith only [hdist_N₀.1, Real.pi_pos], by linarith only [Real.pi_pos]⟩
      obtain ⟨t₂, ht₂, ht₂_eq⟩ := intermediate_value_Icc' ht₁_Ioo.2.le
        (Complex.continuous_im.comp_continuousOn (hw_cont.mono (Icc_subset_Ioc_left ht₁_Ioo.1))) htarget
      exact ⟨t₁, ht₁_Ioo, t₂, ht₂, Or.inl ht₂_eq⟩
    · -- Upper side: `θ_c = α + 2π`, `(w t).im ∈ (α, θ_c]` for all `t ∈ (t_a, t_c]`.
      have him_le : ∀ t ∈ Ioc t_a t_c, (w t).im ≤ θ_c := by
        intro t ht
        by_contra hgt; push Not at hgt
        have hge_hi : α + 2 * Real.pi * (m : ℝ) - 2 * Real.pi ≤ (w t).im := by
          by_contra hlt; push Not at hlt
          exact havoid t ⟨hta_mem.1.1.trans ht.1.le, lt_of_le_of_ne ht.2 (fun h => by subst h; rw [hw_tc] at hgt; simp at hgt)⟩
            (w t) (hw_mem t ht) (hw_eq t ht) ⟨hgt, hlt⟩
        have hmid_val : α + 3 * Real.pi ∈ Icc ((w t_c).im) ((w t).im) :=
          ⟨by rw [hw_tc, hθ_eq]; simp; linarith only [Real.pi_pos], by nlinarith only [hge_hi, hm4, Real.pi_pos]⟩
        obtain ⟨t', ht', ht'_eq⟩ := intermediate_value_Icc' ht.2
          (Complex.continuous_im.comp_continuousOn (hw_cont.mono (Icc_subset_Ioc_left ht.1))) hmid_val
        change (w t').im = α + 3 * Real.pi at ht'_eq
        have ht'_Ioc : t' ∈ Ioc t_a t_c := ⟨ht.1.trans_le ht'.1, ht'.2⟩
        have ht'_lt : t' < t_c := lt_of_le_of_ne ht'.2 (fun h => by
          subst h; rw [hw_tc, hθ_eq] at ht'_eq; simp at ht'_eq)
        exact havoid t' ⟨hta_mem.1.1.trans ht'_Ioc.1.le, ht'_lt⟩ (w t') (hw_mem t' ht'_Ioc) (hw_eq t' ht'_Ioc)
          ⟨by rw [hθ_eq]; linarith only [ht'_eq, Real.pi_pos], by nlinarith only [ht'_eq, hm4, Real.pi_pos]⟩
      let K_box : Set ℂ := Complex.equivRealProdCLM.symm ''
        (Icc (Real.log ((4 / 5 : ℝ) * s)) (Real.log (R_loc / (5 * C₂))) ×ˢ Icc α θ_c)
      have hK_comp : IsCompact K_box := (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
      have hseq_K : ∀ n : ℕ, w (seq n) ∈ K_box := fun n =>
        ⟨((w (seq n)).re, (w (seq n)).im),
          ⟨hw_re_bounds (seq n) (hseq_Ioc n), ⟨(hw_mem (seq n) (hseq_Ioc n)).2.2.1.le, him_le (seq n) (hseq_Ioc n)⟩⟩,
          Complex.ext (by simp) (by simp)⟩
      obtain ⟨w_a, hw_a_K, φ, hφ_mono, hw_tend⟩ := hK_comp.tendsto_subseq hseq_K
      obtain ⟨⟨re_a, im_a⟩, ⟨hre_a, him_a⟩, hwa_eq⟩ := hw_a_K
      have hre_a_eq : w_a.re = re_a := by rw [← hwa_eq]; simp
      have him_a_eq : w_a.im = im_a := by rw [← hwa_eq]; simp
      have hwa_im_eq : w_a.im = α := by
        by_contra hne
        have hgt_lo : α < w_a.im := lt_of_le_of_ne (him_a_eq ▸ him_a.1) (Ne.symm hne)
        have hwa_U : w_a ∈ U :=
          ⟨(Real.log_lt_log hr_in_pos hr_in_lt).trans_le (hre_a_eq ▸ hre_a.1),
           (hre_a_eq ▸ hre_a.2).trans_lt (Real.log_lt_log (by linarith only [(hγ_ann 0 (left_mem_Icc.mpr zero_le_one)).1, (hγ_ann 0 (left_mem_Icc.mpr zero_le_one)).2, hs_pos]) hr_out_gt),
           hgt_lo, by rw [him_a_eq]; linarith only [him_a.2, hθ_c_mem.2]⟩
        have h1 : Tendsto (fun n => Ψ (w (seq (φ n)))) atTop (𝓝 (Ψ w_a)) :=
          ((hmg.continuous w_a hwa_U).continuousAt (hU_open.mem_nhds hwa_U)).tendsto.comp hw_tend
        have h2 : Tendsto (fun n => γ (seq (φ n))) atTop (𝓝 (γ t_a)) :=
          hγ_cont.continuousAt.tendsto.comp (hseq_tend.comp hφ_mono.tendsto_atTop)
        have h2' : Tendsto (fun n => Ψ (w (seq (φ n)))) atTop (𝓝 (γ t_a)) :=
          h2.congr fun n => (hw_eq (seq (φ n)) (hseq_Ioc (φ n))).symm
        exact hta_mem.2 ⟨w_a, hwa_U, tendsto_nhds_unique h1 h2'⟩
      have him_tend : Tendsto (fun n => (w (seq (φ n))).im) atTop (𝓝 α) :=
        hwa_im_eq ▸ Complex.continuous_im.continuousAt.tendsto.comp hw_tend
      obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp him_tend (Real.pi / 2) (by positivity)
      have hdist_N₀ := hN₀ N₀ le_rfl
      rw [Real.dist_eq, abs_lt] at hdist_N₀
      set t₁ : ℝ := seq (φ N₀)
      have ht₁_Ioo : t₁ ∈ Ioo t_a t_c := hseq_Ioo (φ N₀)
      have htarget : (w t₁).im + Real.pi ∈ Icc ((w t₁).im) ((w t_c).im) :=
        ⟨by linarith only [Real.pi_pos], by rw [hw_tc, hθ_eq]; simp; linarith only [hdist_N₀.2, Real.pi_pos]⟩
      obtain ⟨t₂, ht₂, ht₂_eq⟩ := intermediate_value_Icc ht₁_Ioo.2.le
        (Complex.continuous_im.comp_continuousOn (hw_cont.mono (Icc_subset_Ioc_left ht₁_Ioo.1))) htarget
      exact ⟨t₁, ht₁_Ioo, t₂, ht₂, Or.inr ht₂_eq⟩
  -- Opposite-ray Euclidean chord bound: `L > d₀ - |u₁| + ρ₂ > (55/100) d₀ > L`!
  obtain ⟨t₁, ht₁, t₂, ht₂, hopp⟩ := hex_opp
  have ht₁_Ioc : t₁ ∈ Ioc t_a t_c := Ioo_subset_Ioc_self ht₁
  have ht₂_Ioc : t₂ ∈ Ioc t_a t_c := ⟨ht₁.1.trans_le ht₂.1, ht₂.2⟩
  have hchord := thinSlab_path_two_chord_lt d hγ hL_pos hlen (hta_mem.1.1.trans ht₁.1.le) ht₂.1 (ht₂.2.trans ht_c.2)
  set ρ₁ : ℝ := Real.exp (w t₁).re
  set ρ₂ : ℝ := Real.exp (w t₂).re
  have hρ₁_pos : 0 < ρ₁ := Real.exp_pos _
  have hρ₂_pos : 0 < ρ₂ := Real.exp_pos _
  have hexp_opp : Complex.exp (w t₁) - Complex.exp (w t₂) =
      ((ρ₁ + ρ₂ : ℝ) : ℂ) * Complex.exp (((w t₁).im : ℂ) * I) := by
    have h1 : Complex.exp (w t₁) = (ρ₁ : ℂ) * Complex.exp (((w t₁).im : ℂ) * I) := by
      conv_lhs => rw [← Complex.re_add_im (w t₁)]
      rw [Complex.exp_add, ← Complex.ofReal_exp]
    have h2 : Complex.exp (w t₂) = -((ρ₂ : ℂ) * Complex.exp (((w t₁).im : ℂ) * I)) := by
      conv_lhs => rw [← Complex.re_add_im (w t₂)]
      rw [Complex.exp_add, ← Complex.ofReal_exp]
      rcases hopp with hsub | hadd
      · rw [hsub, Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I]; ring
      · rw [hadd, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]; ring
    rw [h1, h2]; push_cast; ring
  have hnorm_exp : ‖Complex.exp (w t₁) - Complex.exp (w t₂)‖ = ρ₁ + ρ₂ := by
    rw [hexp_opp, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (add_pos hρ₁_pos hρ₂_pos),
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hdist12_ge : ρ₁ + ρ₂ ≤ dist (coordinateToEuclidean (Y (γ t₁))) (coordinateToEuclidean (Y (γ t₂))) := by
    have hv_eq : dist (coordinateToEuclidean (Y (γ t₁))) (coordinateToEuclidean (Y (γ t₂))) =
        ‖coordinateToEuclidean (ds.L_norm (Y (γ t₁) - Y (γ t₂)))‖ := by
      rw [orthogonal_coord_norm_eq ds.L_orth, map_sub, dist_eq_norm]
    set v : Fin 3 → ℝ := ds.L_norm (Y (γ t₁) - Y (γ t₂))
    have hproj : spatialGraphProjection 0 1 v = Complex.exp (w t₁) - Complex.exp (w t₂) := by
      have hsub : v = ds.L_norm (Y (γ t₁) - Y y) - ds.L_norm (Y (γ t₂) - Y y) := by
        dsimp [v]; rw [← map_sub]; congr 1; ext i; simp
      rw [hsub, map_sub, ← hw_eq t₁ ht₁_Ioc, ← hw_eq t₂ ht₂_Ioc,
        hmg.graph (w t₁) (hw_mem t₁ ht₁_Ioc), hmg.graph (w t₂) (hw_mem t₂ ht₂_Ioc)]
      apply Complex.ext <;> simp [spatialGraphProjection, logarithmicGraph]
    have hnorm_sq : ‖coordinateToEuclidean v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, coordinateToEuclidean_apply, EuclideanSpace.inner_toLp_toLp, star_trivial]
      simp [dotProduct, Fin.sum_univ_three]; ring
    have hproj_sq : ‖spatialGraphProjection 0 1 v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hre : (spatialGraphProjection 0 1 v).re = v 0 := by simp [spatialGraphProjection]
      have him : (spatialGraphProjection 0 1 v).im = v 1 := by simp [spatialGraphProjection]
      rw [hre, him]; ring
    rw [hv_eq, ← hnorm_exp, ← hproj]
    nlinarith only [hnorm_sq, hproj_sq, sq_nonneg (v 2), norm_nonneg (coordinateToEuclidean v),
      norm_nonneg (spatialGraphProjection 0 1 v)]
  have hdist01_ge : d₀ - (ρ₁ + |u (w t₁)|) ≤ dist (coordinateToEuclidean (Y (γ 0))) (coordinateToEuclidean (Y (γ t₁))) := by
    have htri := dist_triangle (coordinateToEuclidean (Y (γ 0))) (coordinateToEuclidean (Y (γ t₁)))
      (coordinateToEuclidean (Y y))
    have hsq := hdist_sq (w t₁) (hw_mem t₁ ht₁_Ioc)
    rw [hw_eq t₁ ht₁_Ioc] at hsq
    have hd1_le : dist (coordinateToEuclidean (Y (γ t₁))) (coordinateToEuclidean (Y y)) ≤ ρ₁ + |u (w t₁)| := by
      nlinarith only [hsq, sq_abs (u (w t₁)), hρ₁_pos, abs_nonneg (u (w t₁)),
        dist_nonneg (x := coordinateToEuclidean (Y (γ t₁))) (y := coordinateToEuclidean (Y y))]
    linarith only [htri, hd1_le]
  have hρ₁_le_d : ρ₁ ≤ d₀ + L := by
    have htri := dist_triangle (coordinateToEuclidean (Y (γ t₁))) (coordinateToEuclidean (Y (γ 0)))
      (coordinateToEuclidean (Y y))
    have h01_lt : dist (coordinateToEuclidean (Y (γ 0))) (coordinateToEuclidean (Y (γ t₁))) < L := by
      linarith only [hchord, dist_nonneg (x := coordinateToEuclidean (Y (γ t₁))) (y := coordinateToEuclidean (Y (γ t₂)))]
    have hsq := hdist_sq (w t₁) (hw_mem t₁ ht₁_Ioc)
    rw [hw_eq t₁ ht₁_Ioc] at hsq
    have hd1_lt : dist (coordinateToEuclidean (Y (γ t₁))) (coordinateToEuclidean (Y y)) < d₀ + L := by
      rw [dist_comm] at h01_lt; linarith only [htri, h01_lt]
    nlinarith only [hsq, sq_nonneg (u (w t₁)), hd1_lt, hρ₁_pos, hd0_pos, hL_pos,
      dist_nonneg (x := coordinateToEuclidean (Y (γ t₁))) (y := coordinateToEuclidean (Y y))]
  have hu₁ := htight_u (w t₁) (hw_mem t₁ ht₁_Ioc)
  have habs₁ : |ρ₁ - s| ≤ ρ₁ + s := abs_le.mpr ⟨by linarith only [hρ₁_pos, hs_pos], by linarith only [hρ₁_pos, hs_pos]⟩
  linarith only [hchord, hdist01_ge, hdist12_ge, hρ₂_pos, hu₁, habs₁, hρ₁_le_d, hd0_gt, hL_lt, hs_pos]


end TwoAxisHelicoid
