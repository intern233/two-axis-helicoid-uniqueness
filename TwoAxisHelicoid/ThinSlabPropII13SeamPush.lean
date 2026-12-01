import TwoAxisHelicoid.ThinSlabPropII13DiskSplit
import TwoAxisHelicoid.ThinSlabPropII13SeamSec

/-!
# Thin-slab CM IV Prop II.1.3 shared angular-edge pushoff

Exports `thinSlab_edge_pushoff`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Metric Matrix Topology Filter Function InnerProductSpace Manifold
open DifferentialGeometry
open scoped Matrix RealInnerProductSpace ContDiff Manifold ENNReal

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)


/-! ## 2. Shared edge pushoff for both sheets and both sides -/

theorem thinSlab_edge_pushoff
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀}
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s)
    (hε_pos : 0 < ε) (hε_milli : ε ≤ 1 / 1000) (_hN : 24 ≤ N) (hC₂ : 8 ≤ C₂)
    (hscale : 8 * C₂ * thinSlabPropII13C0 * s < R_loc)
    {g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃}
    {ds : ThinSlabDoubleSpiralData d g}
    {base : ThinSlabDiskBaseData d g ds}
    (_sp : ThinSlabDiskSplitData d g ds base)
    {Ψ Ψ_other : ℂ → M} {u u_other : ℂ → ℝ}
    {r_in r_out α r_in_o r_out_o α_o ε' ε'_o : ℝ} {m m_o : ℕ}
    (hm : 4 ≤ m) (hr_in_pos : 0 < r_in) (hr_in_lt : r_in < s)
    (hr_out_gt : R_loc / (5 * C₂) < r_out)
    (hr_in_o_pos : 0 < r_in_o) (hr_in_o_lt : r_in_o < s)
    (hr_out_o_gt : R_loc / (5 * C₂) < r_out_o)
    (hε'_nn : 0 ≤ ε') (hε'_le : ε' ≤ 1 / 1000)
    (hmg : AlmostFlatMultigraph (fun p => Y p - Y y) (surfaceCurvatureScale Y) ds.L_norm Ψ u r_in r_out α m ε')
    (hmg_o : AlmostFlatMultigraph (fun p => Y p - Y y) (surfaceCurvatureScale Y) ds.L_norm Ψ_other u_other r_in_o r_out_o α_o m_o ε'_o)
    (hinj : InjOn Ψ (almostFlatLogRegion r_in r_out α m))
    (hdisj_sheets : Disjoint (Ψ '' almostFlatLogRegion r_in r_out α m)
      (Ψ_other '' almostFlatLogRegion r_in_o r_out_o α_o m_o))
    (hdist_sq : ∀ z ∈ almostFlatLogRegion r_in r_out α m,
      dist (coordinateToEuclidean (Y (Ψ z))) (coordinateToEuclidean (Y y)) ^ 2 =
        Real.exp z.re ^ 2 + u z ^ 2)
    (htight_u : ∀ z ∈ almostFlatLogRegion r_in r_out α m,
      |u z| ≤ (175 / 100 : ℝ) * s + (1 / 1000 : ℝ) * |Real.exp z.re - s|)
    (hα_opp : Complex.exp ((α_o : ℂ) * I) = -Complex.exp ((α : ℂ) * I))
    {U_side : Set M} (hU_open : IsOpen U_side) (hU_sub_D : U_side ⊆ base.D)
    (hU_fr : ∀ p ∈ frontier U_side,
      dist (coordinateToEuclidean (Y p)) (coordinateToEuclidean (Y y)) < base.R_out →
      p ∈ Ψ '' almostFlatLogRegion r_in r_out α m ∪
        Ψ_other '' almostFlatLogRegion r_in_o r_out_o α_o m_o ∪
        closure (thinSlabExtrinsicBallComponent Y V y (2 * s)))
    (hU_disj_mid : Disjoint U_side (Ψ '' almostFlatLogRegion r_in r_out (α + 2 * Real.pi) (m - 2)))
    (is_low : Bool)
    (hbuf_in : ∀ ρ ∈ Ioo (2 * s) (R_loc / (5 * C₂)),
      ∀ θ, (if is_low then θ ∈ Ioo (α + 2 * Real.pi * ((m - 1 : ℕ) : ℝ)) (α + 2 * Real.pi * (m : ℝ))
            else θ ∈ Ioo α (α + 2 * Real.pi)) →
        Ψ ((Real.log ρ : ℂ) + (θ : ℂ) * I) ∈ U_side)
    (hbuf_other_disj : ∀ ρ ∈ Ioo (2 * s) (R_loc / (5 * C₂)),
      ∀ θ, (if is_low then θ ∈ Ioo α (α + 2 * Real.pi)
            else θ ∈ Ioo (α + 2 * Real.pi * ((m - 1 : ℕ) : ℝ)) (α + 2 * Real.pi * (m : ℝ))) →
        Ψ ((Real.log ρ : ℂ) + (θ : ℂ) * I) ∉ U_side)
    {ρ : ℝ} (hρ_lo : 4 * s < ρ) (hρ_hi : ρ < R_loc / (5 * C₂))
    {η : ℝ} (hη_pos : 0 < η) :
    ∃ w ∈ almostFlatLogRegion r_in r_out α m,
      w.re = Real.log ρ ∧
      |w.im - (if is_low then α + 2 * Real.pi * (m : ℝ) else α)| < η ∧
      ∃ q ∈ U_side \ closure (Ψ '' almostFlatLogRegion r_in r_out α m ∪
          Ψ_other '' almostFlatLogRegion r_in_o r_out_o α_o m_o),
        thinSlabIntrinsicEDist d (Ψ w) q < ENNReal.ofReal η := by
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
  have hρ_pos : 0 < ρ := by linarith only [hρ_lo, hs_pos]
  have hm1 : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ m)
  have hm2 : ((m - 2 : ℕ) : ℝ) + 1 = ((m - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ m - 1)
  have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  let U : Set ℂ := almostFlatLogRegion r_in r_out α m
  let U_o : Set ℂ := almostFlatLogRegion r_in_o r_out_o α_o m_o
  have hU_open_c : IsOpen U := by
    have hEq : U = ({z : ℂ | Real.log r_in < z.re} ∩ {z : ℂ | z.re < Real.log r_out}) ∩
        ({z : ℂ | α < z.im} ∩ {z : ℂ | z.im < α + 2 * Real.pi * (m : ℝ)}) := by
      ext z; simp [U, almostFlatLogRegion, and_assoc]
    rw [hEq]
    exact ((isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const))
  have hUo_open_c : IsOpen U_o := by
    have hEq : U_o = ({z : ℂ | Real.log r_in_o < z.re} ∩ {z : ℂ | z.re < Real.log r_out_o}) ∩
        ({z : ℂ | α_o < z.im} ∩ {z : ℂ | z.im < α_o + 2 * Real.pi * (m_o : ℝ)}) := by
      ext z; simp [U_o, almostFlatLogRegion, and_assoc]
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
  have hΨo_open : IsOpen (Ψ_other '' U_o) :=
    thinSlab_log_graph_image_isOpen hY_norm_emb hY_norm_reg hUo_open_c hmg_o.continuous
      (fun z hz => ⟨hmg_o.graph z hz, hmg_o.smooth z hz⟩)
  -- Sequence approaching the edge `θ_edge`.
  set θ_edge : ℝ := if is_low then α + 2 * Real.pi * (m : ℝ) else α
  let θ_seq : ℕ → ℝ := fun n =>
    if is_low then θ_edge - 1 / (n + 2 : ℝ) else θ_edge + 1 / (n + 2 : ℝ)
  let w_seq : ℕ → ℂ := fun n => (Real.log ρ : ℂ) + (θ_seq n : ℂ) * I
  have hθ_tend : Tendsto θ_seq atTop (𝓝 θ_edge) := by
    have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 2 : ℝ)) atTop (𝓝 0) :=
      ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 2)).congr
        (fun n => by dsimp only [Function.comp_apply]; push_cast; rfl)
    cases is_low <;> simp only [θ_seq, Bool.false_eq_true, ↓reduceIte]
    · simpa using (tendsto_const_nhds (x := θ_edge)).add h0
    · simpa using (tendsto_const_nhds (x := θ_edge)).sub h0
  have hw_mem : ∀ n, w_seq n ∈ U := fun n => by
    have h1 : (0 : ℝ) < 1 / (n + 2 : ℝ) := by positivity
    have h2 : 1 / (n + 2 : ℝ) < 1 := div_lt_one (by positivity) |>.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    refine ⟨by simp [w_seq]; exact Real.log_lt_log hr_in_pos (by linarith only [hr_in_lt, hρ_lo, hs_pos]),
            by simp [w_seq]; exact Real.log_lt_log hρ_pos (hρ_hi.trans hr_out_gt), ?_, ?_⟩
    · cases is_low <;> simp only [w_seq, θ_seq, θ_edge, Bool.false_eq_true, ↓reduceIte,
        add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im, mul_one, add_zero, zero_add]
      · linarith only [h1]
      · nlinarith only [h2, hm4, Real.pi_gt_three]
    · cases is_low <;> simp only [w_seq, θ_seq, θ_edge, Bool.false_eq_true, ↓reduceIte,
        add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im, mul_one, add_zero, zero_add]
      · nlinarith only [h2, hm4, Real.pi_gt_three]
      · linarith only [h1]
  have hp_in_U : ∀ n, Ψ (w_seq n) ∈ U_side := fun n => by
    have h1 : (0 : ℝ) < 1 / (n + 2 : ℝ) := by positivity
    have h2 : 1 / (n + 2 : ℝ) < 1 := div_lt_one (by positivity) |>.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    apply hbuf_in ρ ⟨by linarith only [hρ_lo, hs_pos], hρ_hi⟩ (θ_seq n)
    cases is_low <;> simp only [θ_seq, θ_edge, Bool.false_eq_true, ↓reduceIte, mem_Ioo]
    · exact ⟨by linarith only [h1], by linarith only [h2, Real.pi_gt_three]⟩
    · exact ⟨by nlinarith only [h2, hm1, Real.pi_gt_three], by linarith only [h1]⟩
  -- Extract convergent subsequence `Ψ (w_seq (φ n)) → p_edge ∈ closure base.D`.
  let instFC : FirstCountableTopology M := d.closedEmbedding.isEmbedding.firstCountableTopology
  obtain ⟨p_edge, -, φ, hφ_mono, hp_tend⟩ :=
    base.D_compact.tendsto_subseq (fun n => subset_closure (hU_sub_D (hp_in_U n)))
  have hθ_sub_tend : Tendsto (fun n => θ_seq (φ n)) atTop (𝓝 θ_edge) :=
    hθ_tend.comp hφ_mono.tendsto_atTop
  have hdist_edge : ρ ≤ dist (coordinateToEuclidean (Y p_edge)) (coordinateToEuclidean (Y y)) ∧
      dist (coordinateToEuclidean (Y p_edge)) (coordinateToEuclidean (Y y)) < base.R_out := by
    have hdt : Tendsto (fun n => dist (coordinateToEuclidean (Y (Ψ (w_seq (φ n))))) (coordinateToEuclidean (Y y)))
        atTop (𝓝 (dist (coordinateToEuclidean (Y p_edge)) (coordinateToEuclidean (Y y)))) :=
      ((coordinateToEuclidean.continuous.comp d.closedEmbedding.continuous).dist continuous_const).continuousAt.tendsto.comp hp_tend
    have hge : ∀ n, ρ ≤ dist (coordinateToEuclidean (Y (Ψ (w_seq (φ n))))) (coordinateToEuclidean (Y y)) := fun n => by
      have hsq := hdist_sq (w_seq (φ n)) (hw_mem (φ n))
      have hre : (w_seq (φ n)).re = Real.log ρ := by simp [w_seq]
      rw [hre, Real.exp_log hρ_pos] at hsq
      nlinarith only [hsq, sq_nonneg (u (w_seq (φ n))), hρ_pos,
        dist_nonneg (x := coordinateToEuclidean (Y (Ψ (w_seq (φ n))))) (y := coordinateToEuclidean (Y y))]
    have hle : ∀ n, dist (coordinateToEuclidean (Y (Ψ (w_seq (φ n))))) (coordinateToEuclidean (Y y)) ≤ (11 / 10 : ℝ) * ρ := fun n => by
      have hsq := hdist_sq (w_seq (φ n)) (hw_mem (φ n))
      have hu := htight_u (w_seq (φ n)) (hw_mem (φ n))
      have hre : (w_seq (φ n)).re = Real.log ρ := by simp [w_seq]
      rw [hre, Real.exp_log hρ_pos] at hsq hu
      have habs : |ρ - s| ≤ ρ + s := abs_le.mpr ⟨by linarith only [hρ_pos, hs_pos], by linarith only [hρ_pos, hs_pos]⟩
      have hu_lt : |u (w_seq (φ n))| ≤ (45 / 100 : ℝ) * ρ := by linarith only [hu, habs, hρ_lo, hs_pos]
      have hu_sq : u (w_seq (φ n)) ^ 2 ≤ ((45 / 100 : ℝ) * ρ) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu_lt 2
      nlinarith only [hsq, hu_sq, hρ_pos,
        dist_nonneg (x := coordinateToEuclidean (Y (Ψ (w_seq (φ n))))) (y := coordinateToEuclidean (Y y))]
    have h11_lt : (11 / 10 : ℝ) * ρ < base.R_out := by
      have hpos : 0 < R_loc / C₂ := div_pos hR_pos hC₂_pos
      have e1 : R_loc / (5 * C₂) = (1 / 5 : ℝ) * (R_loc / C₂) := by ring
      have e2 : R_loc / (4 * C₂) = (1 / 4 : ℝ) * (R_loc / C₂) := by ring
      linarith only [hρ_hi, base.R_out_mem.1, hs_out4, hs_pos, hpos, e1, e2]
    exact ⟨ge_of_tendsto hdt (Eventually.of_forall hge),
      (le_of_tendsto hdt (Eventually.of_forall hle)).trans_lt h11_lt⟩
  -- `p_edge ∉ Ψ '' U` and `p_edge ∉ Ψ_other '' U_o`, hence `p_edge ∈ U_side`.
  have hp_not_Ψ : p_edge ∉ Ψ '' U := by
    rintro ⟨z, hz, hEq⟩
    cases hbl : is_low
    · set z_lo : ℝ := (α + z.im) / 2
      have hW_open : IsOpen (U ∩ {ζ : ℂ | z_lo < ζ.im}) := hU_open_c.inter (isOpen_lt continuous_const Complex.continuous_im)
      have hΨW : IsOpen (Ψ '' (U ∩ {ζ : ℂ | z_lo < ζ.im})) := hΨ_open_sub hW_open inter_subset_left
      have hp_W : p_edge ∈ Ψ '' (U ∩ {ζ : ℂ | z_lo < ζ.im}) := ⟨z, ⟨hz, by dsimp [z_lo]; linarith only [hz.2.2.1]⟩, hEq⟩
      obtain ⟨N₁, hN₁⟩ := (eventually_atTop.mp (hp_tend.eventually (hΨW.mem_nhds hp_W)))
      have hα_lt : α < z_lo := by dsimp [z_lo]; linarith only [hz.2.2.1]
      have hθ_t : Tendsto (fun n => θ_seq (φ n)) atTop (𝓝 α) := by simpa [θ_edge, hbl] using hθ_sub_tend
      obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hθ_t.eventually (Iio_mem_nhds hα_lt))
      obtain ⟨ζ, ⟨hζU, hζim⟩, hζeq⟩ := hN₁ (max N₁ N₂) (le_max_left _ _)
      have hw_eq := hinj (hw_mem (φ (max N₁ N₂))) hζU hζeq.symm
      have him_eq : θ_seq (φ (max N₁ N₂)) = ζ.im := by simpa [w_seq] using congrArg Complex.im hw_eq
      linarith only [show z_lo < ζ.im from hζim, him_eq, hN₂ (max N₁ N₂) (le_max_right _ _)]
    · set z_hi : ℝ := (z.im + (α + 2 * Real.pi * (m : ℝ))) / 2
      have hW_open : IsOpen (U ∩ {ζ : ℂ | ζ.im < z_hi}) := hU_open_c.inter (isOpen_lt Complex.continuous_im continuous_const)
      have hΨW : IsOpen (Ψ '' (U ∩ {ζ : ℂ | ζ.im < z_hi})) := hΨ_open_sub hW_open inter_subset_left
      have hp_W : p_edge ∈ Ψ '' (U ∩ {ζ : ℂ | ζ.im < z_hi}) := ⟨z, ⟨hz, by dsimp [z_hi]; linarith only [hz.2.2.2]⟩, hEq⟩
      obtain ⟨N₁, hN₁⟩ := (eventually_atTop.mp (hp_tend.eventually (hΨW.mem_nhds hp_W)))
      have hlt_hi : z_hi < α + 2 * Real.pi * (m : ℝ) := by dsimp [z_hi]; linarith only [hz.2.2.2]
      have hθ_t : Tendsto (fun n => θ_seq (φ n)) atTop (𝓝 (α + 2 * Real.pi * (m : ℝ))) := by simpa [θ_edge, hbl] using hθ_sub_tend
      obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hθ_t.eventually (Ioi_mem_nhds hlt_hi))
      obtain ⟨ζ, ⟨hζU, hζim⟩, hζeq⟩ := hN₁ (max N₁ N₂) (le_max_left _ _)
      have hw_eq := hinj (hw_mem (φ (max N₁ N₂))) hζU hζeq.symm
      have him_eq : θ_seq (φ (max N₁ N₂)) = ζ.im := by simpa [w_seq] using congrArg Complex.im hw_eq
      linarith only [show ζ.im < z_hi from hζim, him_eq, hN₂ (max N₁ N₂) (le_max_right _ _)]
  have hp_not_Ψo : p_edge ∉ Ψ_other '' U_o := fun hmem => by
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hp_tend.eventually (hΨo_open.mem_nhds hmem))
    exact disjoint_left.mp hdisj_sheets ⟨w_seq (φ N₁), hw_mem (φ N₁), rfl⟩ (hN₁ N₁ le_rfl)
  have hp_in_Uside : p_edge ∈ U_side := by
    have hcl : p_edge ∈ closure U_side := mem_closure_of_tendsto hp_tend (Eventually.of_forall fun n => hp_in_U (φ n))
    by_contra hnot
    have hfr : p_edge ∈ frontier U_side := ⟨hcl, by rwa [hU_open.interior_eq]⟩
    rcases hU_fr p_edge hfr hdist_edge.2 with (h1 | h2) | h3
    · exact hp_not_Ψ h1
    · exact hp_not_Ψo h2
    · have hle2 : dist (coordinateToEuclidean (Y p_edge)) (coordinateToEuclidean (Y y)) ≤ 2 * s :=
        closure_minimal (fun q hq => (mem_ball.mp (connectedComponentIn_subset _ _ hq).2).le)
          (isClosed_le ((coordinateToEuclidean.continuous.comp d.closedEmbedding.continuous).dist continuous_const) continuous_const) h3
      linarith only [hle2, hdist_edge.1, hρ_lo, hs_pos]
  -- Projection at `p_edge` is `ρ * exp(i α)`.
  have hπ_edge : spatialGraphProjection 0 1 (ds.L_norm (Y p_edge - Y y)) =
      (ρ : ℂ) * Complex.exp ((α : ℂ) * I) := by
    have ht1 : Tendsto (fun n => spatialGraphProjection 0 1 (ds.L_norm (Y (Ψ (w_seq (φ n))) - Y y)))
        atTop (𝓝 (spatialGraphProjection 0 1 (ds.L_norm (Y p_edge - Y y)))) :=
      ((spatialGraphProjection 0 1).continuous.comp (ds.L_norm.continuous.comp
        (d.closedEmbedding.continuous.sub continuous_const))).continuousAt.tendsto.comp hp_tend
    have ht2 : Tendsto (fun n => (ρ : ℂ) * Complex.exp ((θ_seq (φ n) : ℂ) * I))
        atTop (𝓝 ((ρ : ℂ) * Complex.exp ((θ_edge : ℂ) * I))) :=
      tendsto_const_nhds.mul (Complex.continuous_exp.continuousAt.tendsto.comp
        ((Complex.continuous_ofReal.continuousAt.tendsto.comp hθ_sub_tend).mul tendsto_const_nhds))
    have ht1' : Tendsto (fun n => (ρ : ℂ) * Complex.exp ((θ_seq (φ n) : ℂ) * I))
        atTop (𝓝 (spatialGraphProjection 0 1 (ds.L_norm (Y p_edge - Y y)))) :=
      ht1.congr fun n => by
        rw [hmg.graph (w_seq (φ n)) (hw_mem (φ n))]
        have hproj : spatialGraphProjection 0 1 (logarithmicGraph u (w_seq (φ n))) = Complex.exp (w_seq (φ n)) := by
          apply Complex.ext <;> simp [spatialGraphProjection, logarithmicGraph]
        rw [hproj]; dsimp only [w_seq]
        rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hρ_pos]
    have hEq := tendsto_nhds_unique ht1' ht2
    rw [hEq]; congr 1
    cases is_low <;> simp only [θ_edge, Bool.false_eq_true, ↓reduceIte]
    rw [Complex.ofReal_add, add_mul, Complex.exp_add]
    have hper : Complex.exp (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * I) = 1 := by
      have h : ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * I = (m : ℂ) * (2 * Real.pi * I) := by push_cast; ring
      rw [h, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
    rw [hper, mul_one]
  -- `p_edge ∉ closure (Ψ_other '' U_o)` since `exp(i α_o) = -exp(i α) ≠ exp(i α)`.
  have hp_not_cl_o : p_edge ∉ closure (Ψ_other '' U_o) := by
    intro hcl
    obtain ⟨q_seq, hq_mem, hq_tend⟩ := mem_closure_iff_seq_limit.mp hcl
    choose z_seq hz_mem hz_eq using hq_mem
    have hπ_tend : Tendsto (fun n => Complex.exp (z_seq n)) atTop (𝓝 ((ρ : ℂ) * Complex.exp ((α : ℂ) * I))) := by
      have h1 : Tendsto (fun n => spatialGraphProjection 0 1 (ds.L_norm (Y (q_seq n) - Y y)))
          atTop (𝓝 (spatialGraphProjection 0 1 (ds.L_norm (Y p_edge - Y y)))) :=
        ((spatialGraphProjection 0 1).continuous.comp (ds.L_norm.continuous.comp
          (d.closedEmbedding.continuous.sub continuous_const))).continuousAt.tendsto.comp hq_tend
      rw [hπ_edge] at h1
      refine h1.congr fun n => ?_
      rw [← hz_eq n, hmg_o.graph (z_seq n) (hz_mem n)]
      apply Complex.ext <;> simp [spatialGraphProjection, logarithmicGraph]
    have hre_tend : Tendsto (fun n => Real.exp (z_seq n).re) atTop (𝓝 ρ) := by
      have h := continuous_norm.continuousAt.tendsto.comp hπ_tend
      have hnorm_rhs : ‖(ρ : ℂ) * Complex.exp ((α : ℂ) * I)‖ = ρ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one]
      rw [hnorm_rhs] at h
      exact h.congr (fun n => by simp only [Function.comp_apply, Complex.norm_exp])
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hre_tend.eventually (Ioo_mem_nhds (by linarith only [hρ_lo, hs_pos] : s < ρ) hρ_hi))
    let K_o : Set ℂ := Complex.equivRealProdCLM.symm ''
      (Icc (Real.log s) (Real.log (R_loc / (5 * C₂))) ×ˢ Icc α_o (α_o + 2 * Real.pi * (m_o : ℝ)))
    have hKo_comp : IsCompact K_o := (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
    have hz_Ko : ∀ k, z_seq (k + N₁) ∈ K_o := fun k => by
      have hbd := hN₁ (k + N₁) (Nat.le_add_left N₁ k)
      have hzU := hz_mem (k + N₁)
      exact ⟨((z_seq (k + N₁)).re, (z_seq (k + N₁)).im),
        ⟨⟨by rw [← Real.log_exp (z_seq (k + N₁)).re]; exact Real.log_le_log hs_pos hbd.1.le,
          by rw [← Real.log_exp (z_seq (k + N₁)).re]; exact Real.log_le_log (Real.exp_pos _) hbd.2.le⟩,
         ⟨hzU.2.2.1.le, hzU.2.2.2.le⟩⟩, Complex.ext (by simp) (by simp)⟩
    obtain ⟨z_lim, hz_lim_K, ψ, hψ_mono, hz_tend⟩ := hKo_comp.tendsto_subseq hz_Ko
    have hexp_lim : Complex.exp z_lim = (ρ : ℂ) * Complex.exp ((α : ℂ) * I) :=
      tendsto_nhds_unique (Complex.continuous_exp.continuousAt.tendsto.comp hz_tend)
        (hπ_tend.comp ((tendsto_add_atTop_nat N₁).comp hψ_mono.tendsto_atTop))
    have hre_lim : Real.exp z_lim.re = ρ := by
      have h := congrArg norm hexp_lim
      simpa [Complex.norm_exp, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le,
        Complex.norm_exp_ofReal_mul_I] using h
    have hexp_im : Complex.exp ((z_lim.im : ℂ) * I) = Complex.exp ((α : ℂ) * I) := by
      have h1 : Complex.exp z_lim = (ρ : ℂ) * Complex.exp ((z_lim.im : ℂ) * I) := by
        conv_lhs => rw [← Complex.re_add_im z_lim]
        rw [Complex.exp_add, ← Complex.ofReal_exp, hre_lim]
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hρ_pos.ne') (h1.symm.trans hexp_lim)
    obtain ⟨⟨re_l, im_l⟩, ⟨hre_l, him_l⟩, hzl_eq⟩ := hz_lim_K
    have him_eq : z_lim.im = im_l := by rw [← hzl_eq]; simp
    have hne_lo : z_lim.im ≠ α_o := fun h => by
      rw [h, hα_opp] at hexp_im
      exact Complex.exp_ne_zero ((α : ℂ) * I) (by linear_combination -hexp_im / 2)
    have hne_hi : z_lim.im ≠ α_o + 2 * Real.pi * (m_o : ℝ) := fun h => by
      have hper : Complex.exp (((2 * Real.pi * (m_o : ℝ) : ℝ) : ℂ) * I) = 1 := by
        have h' : ((2 * Real.pi * (m_o : ℝ) : ℝ) : ℂ) * I = (m_o : ℂ) * (2 * Real.pi * I) := by push_cast; ring
        rw [h', Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
      rw [h, Complex.ofReal_add, add_mul, Complex.exp_add, hper, mul_one, hα_opp] at hexp_im
      exact Complex.exp_ne_zero ((α : ℂ) * I) (by linear_combination -hexp_im / 2)
    have hz_lim_U : z_lim ∈ U_o :=
      ⟨by rw [← Real.log_exp z_lim.re, hre_lim]; exact Real.log_lt_log hr_in_o_pos (by linarith only [hr_in_o_lt, hρ_lo, hs_pos]),
       by rw [← Real.log_exp z_lim.re, hre_lim]; exact Real.log_lt_log hρ_pos (hρ_hi.trans hr_out_o_gt),
       lt_of_le_of_ne (him_eq ▸ him_l.1) hne_lo.symm, lt_of_le_of_ne (him_eq ▸ him_l.2) hne_hi⟩
    have hΨ_lim : Tendsto (fun k => Ψ_other (z_seq (ψ k + N₁))) atTop (𝓝 (Ψ_other z_lim)) :=
      ((hmg_o.continuous z_lim hz_lim_U).continuousAt (hUo_open_c.mem_nhds hz_lim_U)).tendsto.comp hz_tend
    have hq_lim : Tendsto (fun k => Ψ_other (z_seq (ψ k + N₁))) atTop (𝓝 p_edge) :=
      (hq_tend.comp ((tendsto_add_atTop_nat N₁).comp hψ_mono.tendsto_atTop)).congr fun k => (hz_eq (ψ k + N₁)).symm
    exact hp_not_Ψo ⟨z_lim, hz_lim_U, tendsto_nhds_unique hΨ_lim hq_lim⟩
  -- Compact previous-turn guard `K_prev ⊆ U`, closed in `M`, not containing `p_edge`.
  let K_prev : Set ℂ := Complex.equivRealProdCLM.symm ''
    ({Real.log ρ} ×ˢ (if is_low then Icc (α + 2 * Real.pi * ((m - 1 : ℕ) : ℝ)) (α + 2 * Real.pi * ((m - 1 : ℕ) : ℝ) + Real.pi / 2)
                      else Icc (α + 2 * Real.pi - Real.pi / 2) (α + 2 * Real.pi)))
  have hKprev_comp : IsCompact K_prev := by
    refine (isCompact_singleton.prod ?_).image Complex.equivRealProdCLM.symm.continuous
    cases is_low <;> exact isCompact_Icc
  have hKprev_sub : K_prev ⊆ U := by
    rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
    simp only [mem_singleton_iff] at ha; subst ha
    refine ⟨by simp; exact Real.log_lt_log hr_in_pos (by linarith only [hr_in_lt, hρ_lo, hs_pos]),
            by simp; exact Real.log_lt_log hρ_pos (hρ_hi.trans hr_out_gt), ?_, ?_⟩
    · cases is_low <;> simp only [Bool.false_eq_true, ↓reduceIte, mem_Icc] at hb
      · simp; linarith only [hb.1, Real.pi_pos]
      · simp; nlinarith only [hb.1, hm1, hm4, Real.pi_pos]
    · cases is_low <;> simp only [Bool.false_eq_true, ↓reduceIte, mem_Icc] at hb
      · simp; nlinarith only [hb.2, hm4, Real.pi_pos]
      · simp; nlinarith only [hb.2, hm1, Real.pi_pos]
  have hΨKprev_cl : IsClosed (Ψ '' K_prev) :=
    (hKprev_comp.image_of_continuousOn (hmg.continuous.mono hKprev_sub)).isClosed
  have hp_not_Kprev : p_edge ∉ Ψ '' K_prev := fun h => hp_not_Ψ (Set.image_mono hKprev_sub h)
  -- Intrinsic open ball of radius `η / 2` around `p_edge` is open in `M`.
  let instEM : EMetricSpace M := thinSlabIntrinsicEMetric d
  have hball_open : IsOpen (thinSlabIntrinsicOpenBall d p_edge (η / 2)) := by
    have hEq : thinSlabIntrinsicOpenBall d p_edge (η / 2) = Metric.eball p_edge (ENNReal.ofReal (η / 2)) := by
      ext q; simp only [thinSlabIntrinsicOpenBall, mem_ofPred_eq, Metric.mem_eball, thinSlabIntrinsicEDist, edist_comm]
    rw [hEq]; exact Metric.isOpen_eball
  have hp_in_ball : p_edge ∈ thinSlabIntrinsicOpenBall d p_edge (η / 2) := by
    simp only [thinSlabIntrinsicOpenBall, mem_ofPred_eq, thinSlabIntrinsicEDist_self]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  let W_good : Set M := U_side ∩ (closure (Ψ_other '' U_o))ᶜ ∩ (Ψ '' K_prev)ᶜ ∩
    thinSlabIntrinsicOpenBall d p_edge (η / 2)
  have hWgood_open : IsOpen W_good :=
    ((hU_open.inter isClosed_closure.isOpen_compl).inter hΨKprev_cl.isOpen_compl).inter hball_open
  have hp_Wgood : p_edge ∈ W_good := ⟨⟨⟨hp_in_Uside, hp_not_cl_o⟩, hp_not_Kprev⟩, hp_in_ball⟩
  -- Local horizontal section `σ` around `π(p_edge) = ρ * exp(i α)`.
  obtain ⟨δ, σ, hδ_pos, hσ_cont, hσ_0, hσ_proj⟩ :=
    thinSlab_edge_local_section ds hε'_nn hε'_le hmg hρ_pos (fun n => hw_mem (φ n))
      (fun n => by simp [w_seq]) hp_tend
  let γ_t : ℝ → ℂ := fun t => (ρ : ℂ) * Complex.exp (((α + (if is_low then t else -t) : ℝ) : ℂ) * I)
  have hγt_cont : Continuous γ_t := by
    cases is_low <;> simp only [γ_t, Bool.false_eq_true, ↓reduceIte] <;> fun_prop
  have hγt_0 : γ_t 0 = spatialGraphProjection 0 1 (ds.L_norm (Y p_edge - Y y)) := by
    rw [hπ_edge]; cases is_low <;> simp [γ_t]
  have hσγ_cont : ContinuousAt (fun t => σ (γ_t t)) 0 :=
    ((hσ_cont _ (hγt_0 ▸ mem_ball_self hδ_pos)).continuousAt (isOpen_ball.mem_nhds (hγt_0 ▸ mem_ball_self hδ_pos))).comp hγt_cont.continuousAt
  have hσγ_0 : σ (γ_t 0) = p_edge := by rw [hγt_0, hσ_0]
  obtain ⟨t_max, ht_max_pos, ht_max_sub⟩ := Metric.isOpen_iff.mp
    ((isOpen_ball.preimage hγt_cont)) (0 : ℝ) (by rw [mem_preimage, hγt_0]; exact mem_ball_self hδ_pos)
  obtain ⟨t_w, ht_w_pos, ht_w_sub⟩ := Metric.mem_nhds_iff.mp
    (hσγ_cont.preimage_mem_nhds (hWgood_open.mem_nhds (hσγ_0.symm ▸ hp_Wgood)))
  set t₀ : ℝ := min (Real.pi / 4) (min (t_max / 2) (t_w / 2))
  have ht₀_pos : 0 < t₀ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have ht₀_lt_pi4 : t₀ ≤ Real.pi / 4 := min_le_left _ _
  have ht₀_le_tmax : t₀ ≤ t_max / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have ht₀_le_tw : t₀ ≤ t_w / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have ht₀_ball : γ_t t₀ ∈ ball (spatialGraphProjection 0 1 (ds.L_norm (Y p_edge - Y y))) δ :=
    ht_max_sub (by rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]; linarith only [ht₀_le_tmax, ht_max_pos])
  set q : M := σ (γ_t t₀)
  have hq_Wgood : q ∈ W_good :=
    ht_w_sub (by rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]; linarith only [ht₀_le_tw, ht_w_pos])
  have hq_π : spatialGraphProjection 0 1 (ds.L_norm (Y q - Y y)) = γ_t t₀ := hσ_proj _ ht₀_ball
  -- Prove `q ∉ closure (Ψ '' U)`!
  have hq_not_cl : q ∉ closure (Ψ '' U) := by
    intro hcl
    obtain ⟨q_seq, hq_mem, hq_tend⟩ := mem_closure_iff_seq_limit.mp hcl
    choose z_seq hz_mem hz_eq using hq_mem
    have hπ_tend : Tendsto (fun n => Complex.exp (z_seq n)) atTop (𝓝 (γ_t t₀)) := by
      have h1 : Tendsto (fun n => spatialGraphProjection 0 1 (ds.L_norm (Y (q_seq n) - Y y)))
          atTop (𝓝 (spatialGraphProjection 0 1 (ds.L_norm (Y q - Y y)))) :=
        ((spatialGraphProjection 0 1).continuous.comp (ds.L_norm.continuous.comp
          (d.closedEmbedding.continuous.sub continuous_const))).continuousAt.tendsto.comp hq_tend
      rw [hq_π] at h1
      refine h1.congr fun n => ?_
      rw [← hz_eq n, hmg.graph (z_seq n) (hz_mem n)]
      apply Complex.ext <;> simp [spatialGraphProjection, logarithmicGraph]
    have hre_tend : Tendsto (fun n => Real.exp (z_seq n).re) atTop (𝓝 ρ) := by
      have h := continuous_norm.continuousAt.tendsto.comp hπ_tend
      have hnorm_γ : ‖γ_t t₀‖ = ρ := by
        dsimp only [γ_t]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one]
      rw [hnorm_γ] at h
      exact h.congr (fun n => by simp only [Function.comp_apply, Complex.norm_exp])
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hre_tend.eventually (Ioo_mem_nhds (by linarith only [hρ_lo, hs_pos] : s < ρ) hρ_hi))
    let K_s : Set ℂ := Complex.equivRealProdCLM.symm ''
      (Icc (Real.log s) (Real.log (R_loc / (5 * C₂))) ×ˢ Icc α (α + 2 * Real.pi * (m : ℝ)))
    have hKs_comp : IsCompact K_s := (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
    have hz_Ks : ∀ k, z_seq (k + N₁) ∈ K_s := fun k => by
      have hbd := hN₁ (k + N₁) (Nat.le_add_left N₁ k)
      have hzU := hz_mem (k + N₁)
      exact ⟨((z_seq (k + N₁)).re, (z_seq (k + N₁)).im),
        ⟨⟨by rw [← Real.log_exp (z_seq (k + N₁)).re]; exact Real.log_le_log hs_pos hbd.1.le,
          by rw [← Real.log_exp (z_seq (k + N₁)).re]; exact Real.log_le_log (Real.exp_pos _) hbd.2.le⟩,
         ⟨hzU.2.2.1.le, hzU.2.2.2.le⟩⟩, Complex.ext (by simp) (by simp)⟩
    obtain ⟨z_lim, hz_lim_K, ψ, hψ_mono, hz_tend⟩ := hKs_comp.tendsto_subseq hz_Ks
    have hexp_lim : Complex.exp z_lim = γ_t t₀ :=
      tendsto_nhds_unique (Complex.continuous_exp.continuousAt.tendsto.comp hz_tend)
        (hπ_tend.comp ((tendsto_add_atTop_nat N₁).comp hψ_mono.tendsto_atTop))
    have hre_lim : Real.exp z_lim.re = ρ := by
      have h := congrArg norm hexp_lim
      have hnorm_γ : ‖γ_t t₀‖ = ρ := by
        dsimp only [γ_t]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one]
      simpa [Complex.norm_exp, hnorm_γ] using h
    have hexp_im : Complex.exp ((z_lim.im : ℂ) * I) = Complex.exp (((α + (if is_low then t₀ else -t₀) : ℝ) : ℂ) * I) := by
      have h1 : Complex.exp z_lim = (ρ : ℂ) * Complex.exp ((z_lim.im : ℂ) * I) := by
        conv_lhs => rw [← Complex.re_add_im z_lim]
        rw [Complex.exp_add, ← Complex.ofReal_exp, hre_lim]
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hρ_pos.ne') (h1.symm.trans hexp_lim)
    obtain ⟨k_int, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_im
    have him_diff : z_lim.im - (α + (if is_low then t₀ else -t₀)) = (k_int : ℝ) * (2 * Real.pi) := by
      have him := congrArg Complex.im hk
      simp only [add_im, mul_im, mul_re, re_ofNat, im_ofNat, intCast_re, intCast_im, ofReal_re, ofReal_im,
        I_re, I_im, mul_zero, mul_one, zero_mul, sub_zero, add_zero] at him
      linarith only [him]
    obtain ⟨⟨re_l, im_l⟩, ⟨hre_l, him_l⟩, hzl_eq⟩ := hz_lim_K
    have him_l_eq : z_lim.im = im_l := by rw [← hzl_eq]; simp
    have hz_im_lo : α < z_lim.im := by
      by_contra hle; push Not at hle
      have hEq : z_lim.im = α := le_antisymm hle (him_l_eq ▸ him_l.1)
      rw [hEq] at him_diff
      cases hbl : is_low <;> simp only [hbl, Bool.false_eq_true, ↓reduceIte] at him_diff
      · have hpi : (k_int : ℝ) * (2 * Real.pi) = t₀ := by linarith only [him_diff]
        have hk0 : k_int = 0 := by
          by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : (k_int : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
            nlinarith only [this, hpi, ht₀_pos, Real.pi_pos]
          · have : (1 : ℝ) ≤ (k_int : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
            nlinarith only [this, hpi, ht₀_lt_pi4, Real.pi_pos]
        subst hk0; simp at hpi; linarith only [hpi, ht₀_pos]
      · have hpi : (k_int : ℝ) * (2 * Real.pi) = -t₀ := by linarith only [him_diff]
        have hk0 : k_int = 0 := by
          by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : (k_int : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
            nlinarith only [this, hpi, ht₀_lt_pi4, Real.pi_pos]
          · have : (1 : ℝ) ≤ (k_int : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
            nlinarith only [this, hpi, ht₀_pos, Real.pi_pos]
        subst hk0; simp at hpi; linarith only [hpi, ht₀_pos]
    have hz_im_hi : z_lim.im < α + 2 * Real.pi * (m : ℝ) := by
      by_contra hge; push Not at hge
      have hEq : z_lim.im = α + 2 * Real.pi * (m : ℝ) := le_antisymm (him_l_eq ▸ him_l.2) hge
      rw [hEq] at him_diff
      cases hbl : is_low <;> simp only [hbl, Bool.false_eq_true, ↓reduceIte] at him_diff
      · have hpi : ((k_int - (m : ℤ) : ℤ) : ℝ) * (2 * Real.pi) = t₀ := by push_cast; linarith only [him_diff]
        have hk0 : k_int - (m : ℤ) = 0 := by
          by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : ((k_int - (m : ℤ) : ℤ) : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
            nlinarith only [this, hpi, ht₀_pos, Real.pi_pos]
          · have : (1 : ℝ) ≤ ((k_int - (m : ℤ) : ℤ) : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
            nlinarith only [this, hpi, ht₀_lt_pi4, Real.pi_pos]
        rw [hk0] at hpi; simp at hpi; linarith only [hpi, ht₀_pos]
      · have hpi : ((k_int - (m : ℤ) : ℤ) : ℝ) * (2 * Real.pi) = -t₀ := by push_cast; linarith only [him_diff]
        have hk0 : k_int - (m : ℤ) = 0 := by
          by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : ((k_int - (m : ℤ) : ℤ) : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
            nlinarith only [this, hpi, ht₀_lt_pi4, Real.pi_pos]
          · have : (1 : ℝ) ≤ ((k_int - (m : ℤ) : ℤ) : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
            nlinarith only [this, hpi, ht₀_pos, Real.pi_pos]
        rw [hk0] at hpi; simp at hpi; linarith only [hpi, ht₀_pos]
    have hz_lim_U : z_lim ∈ U :=
      ⟨by rw [← Real.log_exp z_lim.re, hre_lim]; exact Real.log_lt_log hr_in_pos (by linarith only [hr_in_lt, hρ_lo, hs_pos]),
       by rw [← Real.log_exp z_lim.re, hre_lim]; exact Real.log_lt_log hρ_pos (hρ_hi.trans hr_out_gt),
       hz_im_lo, hz_im_hi⟩
    have hΨ_lim : Tendsto (fun k => Ψ (z_seq (ψ k + N₁))) atTop (𝓝 (Ψ z_lim)) :=
      ((hmg.continuous z_lim hz_lim_U).continuousAt (hU_open_c.mem_nhds hz_lim_U)).tendsto.comp hz_tend
    have hq_lim : Tendsto (fun k => Ψ (z_seq (ψ k + N₁))) atTop (𝓝 q) :=
      (hq_tend.comp ((tendsto_add_atTop_nat N₁).comp hψ_mono.tendsto_atTop)).congr fun k => (hz_eq (ψ k + N₁)).symm
    have hq_eq_Ψ : q = Ψ z_lim := tendsto_nhds_unique hq_lim hΨ_lim
    have hzl_re : z_lim.re = Real.log ρ := by rw [← hre_lim, Real.log_exp]
    have hzl_eq_pol : z_lim = (Real.log ρ : ℂ) + (z_lim.im : ℂ) * I := by
      rw [← hzl_re]; exact (Complex.re_add_im z_lim).symm
    -- Split `z_lim.im` into 3 bands: middle `(α + 2π, α + 2π(m-1))`, opposite buffer turn, or previous turn `K_prev`!
    by_cases hmid : α + 2 * Real.pi < z_lim.im ∧ z_lim.im < α + 2 * Real.pi * ((m - 1 : ℕ) : ℝ)
    · exact disjoint_left.mp hU_disj_mid hq_Wgood.1.1.1
        ⟨z_lim, ⟨hz_lim_U.1, hz_lim_U.2.1, hmid.1, by nlinarith only [hmid.2, hm2, Real.pi_pos]⟩, hq_eq_Ψ.symm⟩
    · cases hbl : is_low
      · simp only [hbl, Bool.false_eq_true, ↓reduceIte] at him_diff
        by_cases hhi : α + 2 * Real.pi * ((m - 1 : ℕ) : ℝ) < z_lim.im
        · exact hbuf_other_disj ρ ⟨by linarith only [hρ_lo, hs_pos], hρ_hi⟩ z_lim.im
            (by simpa [hbl] using And.intro hhi hz_im_hi) (by rw [← hzl_eq_pol, ← hq_eq_Ψ]; exact hq_Wgood.1.1.1)
        · push Not at hhi
          have hle2 : z_lim.im ≤ α + 2 * Real.pi := by
            by_contra hgt; push Not at hgt
            rcases eq_or_lt_of_le hhi with heq | hlt
            · rw [heq] at him_diff
              have hpi : ((k_int - ((m - 1 : ℕ) : ℤ) : ℤ) : ℝ) * (2 * Real.pi) = t₀ := by push_cast; linarith only [him_diff]
              have hk0 : k_int - ((m - 1 : ℕ) : ℤ) = 0 := by
                by_contra hne; rcases lt_or_gt_of_ne hne with hlt' | hgt'
                · have : ((k_int - ((m - 1 : ℕ) : ℤ) : ℤ) : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt'
                  nlinarith only [this, hpi, ht₀_pos, Real.pi_pos]
                · have : (1 : ℝ) ≤ ((k_int - ((m - 1 : ℕ) : ℤ) : ℤ) : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt'
                  nlinarith only [this, hpi, ht₀_lt_pi4, Real.pi_pos]
              rw [hk0] at hpi; simp at hpi; linarith only [hpi, ht₀_pos]
            · exact hmid ⟨hgt, hlt⟩
          have hk1 : k_int = 1 := by
            by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
            · have : (k_int : ℝ) ≤ 0 := by exact_mod_cast Int.le_of_lt_add_one (by omega)
              nlinarith only [this, him_diff, hz_im_lo, ht₀_pos, Real.pi_pos]
            · have : (2 : ℝ) ≤ (k_int : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
              nlinarith only [this, him_diff, hle2, ht₀_lt_pi4, Real.pi_pos]
          have hmem_Kp : z_lim ∈ K_prev := by
            refine ⟨(Real.log ρ, z_lim.im), ⟨rfl, ?_⟩, Complex.ext (by simp [hzl_re]) (by simp)⟩
            simp only [hbl, Bool.false_eq_true, ↓reduceIte, mem_Icc]
            rw [hk1] at him_diff; simp at him_diff
            exact ⟨by linarith only [him_diff, ht₀_lt_pi4, Real.pi_pos], by linarith only [him_diff, ht₀_pos]⟩
          exact hq_Wgood.1.2 ⟨z_lim, hmem_Kp, hq_eq_Ψ.symm⟩
      · simp only [hbl, ↓reduceIte] at him_diff
        by_cases hlo : z_lim.im < α + 2 * Real.pi
        · exact hbuf_other_disj ρ ⟨by linarith only [hρ_lo, hs_pos], hρ_hi⟩ z_lim.im
            (by simpa [hbl] using And.intro hz_im_lo hlo) (by rw [← hzl_eq_pol, ← hq_eq_Ψ]; exact hq_Wgood.1.1.1)
        · push Not at hlo
          have hge_hi : α + 2 * Real.pi * ((m - 1 : ℕ) : ℝ) ≤ z_lim.im := by
            by_contra hlt; push Not at hlt
            rcases eq_or_lt_of_le hlo with heq | hgt
            · rw [← heq] at him_diff
              have hpi : ((k_int - 1 : ℤ) : ℝ) * (2 * Real.pi) = -t₀ := by push_cast; linarith only [him_diff]
              have hk0 : k_int - 1 = 0 := by
                by_contra hne; rcases lt_or_gt_of_ne hne with hlt' | hgt'
                · have : ((k_int - 1 : ℤ) : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt'
                  nlinarith only [this, hpi, ht₀_lt_pi4, Real.pi_pos]
                · have : (1 : ℝ) ≤ ((k_int - 1 : ℤ) : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt'
                  nlinarith only [this, hpi, ht₀_pos, Real.pi_pos]
              rw [hk0] at hpi; simp at hpi; linarith only [hpi, ht₀_pos]
            · exact hmid ⟨hgt, hlt⟩
          have hkm1 : k_int = ((m - 1 : ℕ) : ℤ) := by
            by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
            · have : (k_int : ℝ) ≤ ((m - 1 : ℕ) : ℝ) - 1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
              nlinarith only [this, him_diff, hge_hi, ht₀_lt_pi4, Real.pi_pos]
            · have : ((m : ℕ) : ℝ) ≤ (k_int : ℝ) := by
                have : (m : ℤ) ≤ k_int := by omega
                exact_mod_cast this
              nlinarith only [this, him_diff, hz_im_hi, ht₀_pos, Real.pi_pos]
          have hmem_Kp : z_lim ∈ K_prev := by
            refine ⟨(Real.log ρ, z_lim.im), ⟨rfl, ?_⟩, Complex.ext (by simp [hzl_re]) (by simp)⟩
            simp only [hbl, ↓reduceIte, mem_Icc]
            rw [hkm1] at him_diff; push_cast at him_diff
            exact ⟨by nlinarith only [him_diff, ht₀_pos], by nlinarith only [him_diff, ht₀_lt_pi4, Real.pi_pos]⟩
          exact hq_Wgood.1.2 ⟨z_lim, hmem_Kp, hq_eq_Ψ.symm⟩
  -- Pick `n` large enough that `|θ_seq (φ n) - θ_edge| < η` and `d_Σ(Ψ(w_seq(φ n)), p_edge) < η / 2`.
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hp_tend.eventually (hball_open.mem_nhds hp_in_ball))
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hθ_sub_tend η hη_pos
  set n₀ : ℕ := max N₁ N₂
  refine ⟨w_seq (φ n₀), hw_mem (φ n₀), by simp [w_seq], ?_, q, ?_, ?_⟩
  · have h := hN₂ n₀ (le_max_right _ _)
    rw [Real.dist_eq] at h
    simpa [w_seq, θ_edge] using h
  · refine ⟨hq_Wgood.1.1.1, ?_⟩
    rw [closure_union]; rintro (h1 | h2)
    · exact hq_not_cl h1
    · exact hq_Wgood.1.1.2 h2
  · have hd1 : thinSlabIntrinsicEDist d (Ψ (w_seq (φ n₀))) p_edge < ENNReal.ofReal (η / 2) := by
      rw [thinSlabIntrinsicEDist_comm]; exact hN₁ n₀ (le_max_left _ _)
    have hd2 : thinSlabIntrinsicEDist d p_edge q < ENNReal.ofReal (η / 2) := hq_Wgood.2
    have htri := thinSlabIntrinsicEDist_triangle d (Ψ (w_seq (φ n₀))) p_edge q
    have hsum : ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) = ENNReal.ofReal η := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
    exact htri.trans_lt (hsum ▸ ENNReal.add_lt_add hd1 hd2)


end TwoAxisHelicoid
