import TwoAxisHelicoid.ThinSlabPropII13IntrinsicBall
import TwoAxisHelicoid.ThinSlabPropII13Seam
import TwoAxisHelicoid.ThinSlabPropII13BelowGraph

/-!
# Thin-slab CM IV Prop II.1.3 regions assembly (`ThinSlabRegionsBundle`)

Assembles `ThinSlabRegionsBundle` and `thinSlab_propII13_regions`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Metric Matrix Topology Filter Function InnerProductSpace Manifold
open scoped Matrix RealInnerProductSpace ContDiff Manifold ENNReal

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)


/-! ## 3. Complete `ThinSlabOtherHalfData` bundle (`ThinSlabRegionsBundle`) -/

/-- Complete single-pair CM IV Prop II.1.3 region bundle: packages `ThinSlabOtherHalfData d g`
together with its underlying `ds`, `base`, and `sp` for the stacking nesting proof. -/
structure ThinSlabRegionsBundle
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀)
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₂ C₃ : ℝ}
    (g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃) where
  ds : ThinSlabDoubleSpiralData d g
  base : ThinSlabDiskBaseData d g ds
  sp : ThinSlabDiskSplitData d g ds base
  oh : ThinSlabOtherHalfData d g
  SigmaMinus_eq : oh.SigmaMinus = if 0 ≤ ds.L_norm ![0, 0, 1] 2 then sp.U_low else sp.U_high
  E_eq : oh.E = thinSlabExtrinsicBallComponent Y V y (2 * s) ∪
    g.Ψ '' almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (g.α + 2 * Real.pi) (N - 2) ∪
    ds.Ψ₂ '' almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) (ds.α₂ + 2 * Real.pi) (N - 4)
  Ehat_eq : oh.Ehat = thinSlabExtrinsicBallComponent Y V y (2 * s) ∪
    g.Ψ '' almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N ∪
    ds.Ψ₂ '' almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) ds.α₂ (N - 2)

/-- Builds `ThinSlabRegionsBundle d g` for any pair `(y, s)` with a `ThinSlabPairGraph g`
and CM I Theorem III.2.4. -/
theorem thinSlab_propII13_regions
    {d₁ d₂ : ℝ} (hd₁ : 8 ≤ d₁) (hd₂_pos : 0 < d₂)
    (hIII24 : ∀ (M' : Type) [TopologicalSpace M'] [T2Space M'] [ChartedSpace ℂ M']
      [IsManifold 𝓘(ℝ,ℂ) ∞ M'] (Y' : M' → Fin 3 → ℝ),
      IsClosedEmbedding Y' →
      (∀ q, RegularImmersionChart Y' (chartAt ℂ q)) →
      (∀ q, coordinateMeanCurvature (Y' ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0) →
      ∀ (U : Set M') (r₀ : ℝ) (y₀ : ℂ),
        IsOpen U → 0 < r₀ → ‖y₀‖ = 5 * r₀ →
        (∃ D : closedBall (0 : ℂ) 1 ≃ₜ closure U, ∀ z, z.1 ∈ ball (0 : ℂ) 1 ↔ (D z).1 ∈ U) →
        (∀ q ∈ frontier U, d₁ * r₀ ≤ dist (coordinateToEuclidean (Y' q)) 0) →
        ∀ (σ₁ σ₂ : ℂ → M') (v₁ v₂ : ℂ → ℝ),
          ContinuousOn σ₁ (ball y₀ (3 * r₀)) → ContinuousOn σ₂ (ball y₀ (3 * r₀)) →
          (∀ w ∈ ball y₀ (3 * r₀),
            σ₁ w ∈ U ∧ σ₂ w ∈ U ∧
            Y' (σ₁ w) = euclideanGraph v₁ w ∧ Y' (σ₂ w) = euclideanGraph v₂ w ∧
            v₁ w < v₂ w ∧ ContDiffAt ℝ ∞ v₁ w ∧ ContDiffAt ℝ ∞ v₂ w ∧
            ‖fderiv ℝ v₁ w‖ ≤ d₂ ∧ ‖fderiv ℝ v₂ w‖ ≤ d₂) →
          (∃ w₁ ∈ ball y₀ (3 * r₀),
            dist (coordinateToEuclidean (Y' (σ₁ w₁))) (coordinateToEuclidean ![y₀.re, y₀.im, 0]) < d₂ * r₀) →
          (∃ w₂ ∈ ball y₀ (3 * r₀),
            dist (coordinateToEuclidean (Y' (σ₂ w₂))) (coordinateToEuclidean ![y₀.re, y₀.im, 0]) < d₂ * r₀) →
          (∃ p₁ ∈ σ₁ '' ball y₀ (3 * r₀), ∃ p₂ ∈ σ₂ '' ball y₀ (3 * r₀),
            JoinedIn (U ∩ (coordinateToEuclidean ∘ Y') ⁻¹' ball (0 : 𝔼) (3 * r₀)) p₁ p₂) →
          ∀ q ∈ U,
            dist (coordinateToEuclidean (Y' q)) (coordinateToEuclidean ![y₀.re, y₀.im, 0]) < r₀ →
            v₁ (spatialGraphProjection 0 1 (Y' q)) < Y' q 2 →
            Y' q 2 < v₂ (spatialGraphProjection 0 1 (Y' q)) →
            let K := connectedComponentIn
              (U ∩ (coordinateToEuclidean ∘ Y') ⁻¹'
                ball (coordinateToEuclidean ![y₀.re, y₀.im, 0]) r₀) q
            InjOn (spatialGraphProjection 0 1 ∘ Y') K ∧
            ∀ p ∈ K, Function.Injective
              (fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y') ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p)))
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀}
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s)
    (hR_pos : 0 < R_loc) (hB : dist (coordinateToEuclidean (Y y)) 0 + R_loc < 2 * r)
    (hN : 24 ≤ N) (hε_pos : 0 < ε) (hε_milli : ε ≤ 1 / 1000)
    (hε_le : ε ≤ thinSlabPropII13Eps0 d₂)
    (hNε : 2 * Real.pi * (N : ℝ) * ε ≤ 1 / 100)
    (hC₂_min : thinSlabPropII13C2Min d₁ ≤ C₂)
    (hscale : 8 * C₂ * thinSlabPropII13C0 * s < R_loc)
    (hβ : β₀ * r ≤ thinSlabPropII13Beta C₂ * R_loc)
    (g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃) :
    Nonempty (ThinSlabRegionsBundle d g) := by
  have hC₂ : 8 ≤ C₂ := (thinSlabPropII13C2Min_ge_eight d₁).trans hC₂_min
  have hs_pos : 0 < s := hp.s_pos
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  have hs_out : 100 * s < R_loc / (2 * C₂) := by
    have h1 : 8 * C₂ * 100 * s ≤ 8 * C₂ * thinSlabPropII13C0 * s :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left thinSlabPropII13C0_ge_100 (by positivity)) hs_pos.le
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)]
    nlinarith only [h1.trans_lt hscale, hC₂_pos, hs_pos]
  have hs_out4 : 50 * s < R_loc / (4 * C₂) := by
    linarith only [hs_out, show R_loc / (2 * C₂) = 2 * (R_loc / (4 * C₂)) by ring]
  have hN1 : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N)
  have hN2 : ((N - 2 : ℕ) : ℝ) + 1 = ((N - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N - 1)
  have hN3 : ((N - 3 : ℕ) : ℝ) + 1 = ((N - 2 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N - 2)
  have hN4 : ((N - 4 : ℕ) : ℝ) + 1 = ((N - 3 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N - 3)
  have hN6 : ((N - 6 : ℕ) : ℝ) + 6 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 6 ≤ N)
  have hN22 : (22 : ℝ) ≤ ((N - 2 : ℕ) : ℝ) := by exact_mod_cast (show 22 ≤ N - 2 by omega)
  obtain ⟨ds⟩ := thinSlab_propII13_double_spiral hd₁ hd₂_pos hIII24 d hp hR_pos hB hN hε_pos hε_milli hε_le hNε hC₂_min hscale hβ g
  obtain ⟨base⟩ := thinSlab_propII13_disk_base d hp hR_pos hB hN hε_pos hε_milli hC₂ hscale g ds
  obtain ⟨sp⟩ := thinSlab_propII13_disk_split d hp hN hε_pos hε_milli hC₂ hscale g ds base
  let Core : Set M := thinSlabExtrinsicBallComponent Y V y (2 * s)
  let S₁_in : Set M := g.Ψ '' almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (g.α + 2 * Real.pi) (N - 2)
  let S₁_full : Set M := g.Ψ '' almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N
  let S₂_in : Set M := ds.Ψ₂ '' almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) (ds.α₂ + 2 * Real.pi) (N - 4)
  let S₂_full : Set M := ds.Ψ₂ '' almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) ds.α₂ (N - 2)
  let E : Set M := Core ∪ S₁_in ∪ S₂_in
  let Ehat : Set M := Core ∪ S₁_full ∪ S₂_full
  let SigmaMinus : Set M := if 0 ≤ ds.L_norm ![0, 0, 1] 2 then sp.U_low else sp.U_high
  -- Openness of `Core`, `S₁_in`, `S₁_full`, `S₂_in`, `S₂_full`.
  let instLC : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace ℂ M
  have hCore_open : IsOpen Core :=
    (d.openV.inter ((coordinateToEuclidean.continuous.comp d.closedEmbedding.continuous).isOpen_preimage _
      isOpen_ball)).connectedComponentIn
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
  have hlog_open : ∀ (a b c : ℝ) (m : ℕ), IsOpen (almostFlatLogRegion a b c m) := fun a b c m => by
    have hEq : almostFlatLogRegion a b c m = ({z : ℂ | Real.log a < z.re} ∩ {z : ℂ | z.re < Real.log b}) ∩
        ({z : ℂ | c < z.im} ∩ {z : ℂ | z.im < c + 2 * Real.pi * (m : ℝ)}) := by
      ext z; simp only [almostFlatLogRegion, mem_inter_iff]; exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ => ⟨h1, h2, h3, h4⟩⟩
    rw [hEq]
    exact ((isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const))
  have hmg₂_norm : AlmostFlatMultigraph (fun p => Y p - Y y) (surfaceCurvatureScale Y) ds.L_norm
      ds.Ψ₂ ds.u₂_norm (3 * s / 4) (R_loc / (4 * C₂)) ds.α₂ (N - 2) (1 / 1000) := by
    rcases ds.choice with ⟨hff, hL, _⟩ | ⟨hft, hL, _⟩
    · rw [hL, ds.u₂_norm_eq.1 hff]; exact ds.mg₂
    · rw [hL, ds.u₂_norm_eq.2 hft]; exact almostFlatMultigraph_flip_sign ds.mg₂
  have hsub₁ : almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (g.α + 2 * Real.pi) (N - 2) ⊆
      almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N := fun z hz =>
    ⟨hz.1, hz.2.1, by linarith only [hz.2.2.1, Real.pi_pos], by nlinarith only [hz.2.2.2, hN1, hN2, Real.pi_pos]⟩
  have hsub₂ : almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) (ds.α₂ + 2 * Real.pi) (N - 4) ⊆
      almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) ds.α₂ (N - 2) := fun z hz =>
    ⟨hz.1, hz.2.1, by linarith only [hz.2.2.1, Real.pi_pos], by nlinarith only [hz.2.2.2, hN3, hN4, Real.pi_pos]⟩
  have hS₁_in_open : IsOpen S₁_in :=
    thinSlab_log_graph_image_isOpen hY_norm_emb hY_norm_reg (hlog_open _ _ _ _) (ds.mg_norm.continuous.mono hsub₁)
      (fun z hz => ⟨ds.mg_norm.graph z (hsub₁ hz), ds.mg_norm.smooth z (hsub₁ hz)⟩)
  have hS₁_full_open : IsOpen S₁_full :=
    thinSlab_log_graph_image_isOpen hY_norm_emb hY_norm_reg (hlog_open _ _ _ _) ds.mg_norm.continuous
      (fun z hz => ⟨ds.mg_norm.graph z hz, ds.mg_norm.smooth z hz⟩)
  have hS₂_in_open : IsOpen S₂_in :=
    thinSlab_log_graph_image_isOpen hY_norm_emb hY_norm_reg (hlog_open _ _ _ _) (hmg₂_norm.continuous.mono hsub₂)
      (fun z hz => ⟨hmg₂_norm.graph z (hsub₂ hz), hmg₂_norm.smooth z (hsub₂ hz)⟩)
  have hS₂_full_open : IsOpen S₂_full :=
    thinSlab_log_graph_image_isOpen hY_norm_emb hY_norm_reg (hlog_open _ _ _ _) hmg₂_norm.continuous
      (fun z hz => ⟨hmg₂_norm.graph z hz, hmg₂_norm.smooth z hz⟩)
  have hSM_open : IsOpen SigmaMinus := by by_cases h : 0 ≤ ds.L_norm ![0, 0, 1] 2 <;> simp [SigmaMinus, h, sp.U_low_open, sp.U_high_open]
  have hSM_sub : SigmaMinus ⊆ thinSlabExtrinsicBallComponent Y V y (R_loc / (4 * C₂)) := by
    have hD_sub : base.D ⊆ thinSlabExtrinsicBallComponent Y V y (R_loc / (4 * C₂)) := by
      rw [base.D_eq]
      exact connectedComponentIn_mono y (inter_subset_inter_right V
        (preimage_mono (ball_subset_ball (by linarith only [base.R_out_mem.2, hs_pos]))))
    intro q hq
    by_cases h : 0 ≤ ds.L_norm ![0, 0, 1] 2
    · simp only [SigmaMinus, h, ↓reduceIte] at hq; exact hD_sub (sp.W_low_sub_D (sp.U_low_eq ▸ hq).1)
    · simp only [SigmaMinus, h, ↓reduceIte] at hq; exact hD_sub (sp.W_high_sub_D (sp.U_high_eq ▸ hq).1)
  have hdisj_E_SM : Disjoint E SigmaMinus := by
    rw [disjoint_left]; intro q hqE hqSM
    by_cases h : 0 ≤ ds.L_norm ![0, 0, 1] 2
    · simp only [SigmaMinus, h, ↓reduceIte] at hqSM
      rcases hqE with (hc | h1) | h2
      · exact (sp.U_low_eq ▸ hqSM).2 (subset_closure hc)
      · exact disjoint_left.mp sp.disj_U_low_E hqSM (Or.inl h1)
      · exact disjoint_left.mp sp.disj_U_low_E hqSM (Or.inr h2)
    · simp only [SigmaMinus, h, ↓reduceIte] at hqSM
      rcases hqE with (hc | h1) | h2
      · exact (sp.U_high_eq ▸ hqSM).2 (subset_closure hc)
      · exact disjoint_left.mp sp.disj_U_high_E hqSM (Or.inl h1)
      · exact disjoint_left.mp sp.disj_U_high_E hqSM (Or.inr h2)
  have hEhat_ann : ∀ q ∈ Ehat, 2 * s < dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) →
      dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) < R_loc / (5 * C₂) →
      q ∈ S₁_full ∨ q ∈ S₂_full := by
    intro q hq hgt2 _
    rcases hq with (hc | h1) | h2
    · exact absurd (mem_ball.mp (connectedComponentIn_subset _ _ hc).2) (not_lt_of_gt hgt2)
    · exact Or.inl h1
    · exact Or.inr h2
  have hreg₂_sub_ext : ∀ z ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) ds.α₂ (N - 2),
      z ∈ thinSlabOtherHalfUExt s R_loc C₂ g.α N := fun z hz => by
    have h1 : R_loc / (4 * C₂) < (7 / 24 : ℝ) * R_loc / C₂ := by
      have hpos : 0 < R_loc / (4 * C₂) := by linarith only [hs_out4, hs_pos]
      linarith only [hpos, show (7 / 24 : ℝ) * R_loc / C₂ = (7 / 6 : ℝ) * (R_loc / (4 * C₂)) by ring]
    exact ⟨(Real.log_lt_log (by positivity) (by linarith only [hs_pos])).trans hz.1,
           hz.2.1.trans (Real.log_lt_log (by linarith only [hs_out4, hs_pos]) h1),
           by rw [ds.α₂_eq] at hz; linarith only [hz.2.2.1, Real.pi_pos],
           by rw [ds.α₂_eq] at hz; nlinarith only [hz.2.2.2, hN1, hN2, Real.pi_pos]⟩
  -- `near_center₂`: radial segment from `(4/5) s` to `s` at `θ₂ := ds.α₂ + π` lies in `Σ_{y, 4 s}`.
  have hnear2 : ∃ θ₂ : ℝ, ds.α₂ < θ₂ ∧ θ₂ < ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) ∧
      ds.Ψ₂ ((Real.log s : ℂ) + (θ₂ : ℂ) * I) ∈ thinSlabExtrinsicBallComponent Y V y (4 * s) := by
    refine ⟨ds.α₂ + Real.pi, by linarith only [Real.pi_pos], by nlinarith only [hN22, Real.pi_pos], ?_⟩
    have hθ₂_mem : ds.α₂ + Real.pi ∈ Ioo ds.α₂ (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ)) :=
      ⟨by linarith only [Real.pi_pos], by nlinarith only [hN22, Real.pi_pos]⟩
    have htight := thinSlab_doubleSpiral_tight_height hp hε_pos hε_milli hN hC₂ hscale ds
    have hbase4 : ds.Ψ₂ ((Real.log ((4 / 5 : ℝ) * s) : ℂ) + ((ds.α₂ + Real.pi : ℝ) : ℂ) * I) ∈
        thinSlabExtrinsicBallComponent Y V y (4 * s) :=
      connectedComponentIn_mono y (inter_subset_inter_right V
        (preimage_mono (ball_subset_ball (by linarith only [hs_pos])))) (ds.Ψ₂_in_B2s _ hθ₂_mem)
    let seg : ℝ → M := fun t => ds.Ψ₂ ((Real.log t : ℂ) + ((ds.α₂ + Real.pi : ℝ) : ℂ) * I)
    have hdom_seg : ∀ t ∈ Icc ((4 / 5 : ℝ) * s) s,
        (Real.log t : ℂ) + ((ds.α₂ + Real.pi : ℝ) : ℂ) * I ∈
          almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) ds.α₂ (N - 2) := fun t ht =>
      ⟨by simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero]
          exact Real.log_lt_log (by positivity) (by linarith only [ht.1, hs_pos]),
       by simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero]
          exact Real.log_lt_log (by linarith only [ht.1, hs_pos]) (by linarith only [ht.2, hs_out4, hs_pos]),
       by simp only [add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im, mul_one, add_zero, zero_add]
          exact hθ₂_mem.1,
       by simp only [add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im, mul_one, add_zero, zero_add]
          exact hθ₂_mem.2⟩
    have hseg_cont : ContinuousOn seg (Icc ((4 / 5 : ℝ) * s) s) :=
      hmg₂_norm.continuous.comp (fun t ht => by
        have htp : 0 < t := by linarith only [ht.1, hs_pos]
        exact ((Complex.continuous_ofReal.continuousAt.comp (f := Real.log) (Real.continuousAt_log htp.ne')).add
          continuousAt_const).continuousWithinAt) hdom_seg
    have hseg_sub : seg '' Icc ((4 / 5 : ℝ) * s) s ⊆
        V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (coordinateToEuclidean (Y y)) (4 * s) := by
      rintro _ ⟨t, ht, rfl⟩
      have hdom := hdom_seg t ht
      refine ⟨(connectedComponentIn_subset _ _ (ds.mapsTo_comp₂ _ hdom)).1, mem_ball.mpr ?_⟩
      have hsq := thinSlab_dist_sq_Ψ₂_eq ds (hreg₂_sub_ext _ hdom)
      have hu := htight.2 _ (hreg₂_sub_ext _ hdom)
      have htp : 0 < t := by linarith only [ht.1, hs_pos]
      have hre : ((Real.log t : ℂ) + ((ds.α₂ + Real.pi : ℝ) : ℂ) * I).re = Real.log t := by simp
      rw [hre, Real.exp_log htp] at hsq hu
      have habs : |t - s| ≤ s := abs_le.mpr ⟨by linarith only [htp, hs_pos], by linarith only [ht.2, hs_pos]⟩
      have hu_sq : ds.u₂_norm ((Real.log t : ℂ) + ((ds.α₂ + Real.pi : ℝ) : ℂ) * I) ^ 2 ≤ (2 * s) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by linarith only [hu, habs, hs_pos]) 2
      have hd_sq : dist (coordinateToEuclidean (Y (seg t))) (coordinateToEuclidean (Y y)) ^ 2 < (4 * s) ^ 2 := by
        nlinarith only [hsq, hu_sq, ht.1, ht.2, hs_pos]
      change dist (coordinateToEuclidean (Y (seg t))) (coordinateToEuclidean (Y y)) < 4 * s
      nlinarith only [hd_sq, hs_pos,
        dist_nonneg (x := coordinateToEuclidean (Y (seg t))) (y := coordinateToEuclidean (Y y))]
    have hcomp_eq := connectedComponentIn_eq hbase4
    have hsub_cc : seg '' Icc ((4 / 5 : ℝ) * s) s ⊆ thinSlabExtrinsicBallComponent Y V y (4 * s) := by
      rw [thinSlabExtrinsicBallComponent, hcomp_eq]
      exact (isPreconnected_Icc.image seg hseg_cont).subset_connectedComponentIn
        ⟨(4 / 5 : ℝ) * s, left_mem_Icc.mpr (by linarith only [hs_pos]), rfl⟩ hseg_sub
    exact hsub_cc ⟨s, right_mem_Icc.mpr (by linarith only [hs_pos]), rfl⟩
  -- Interleaving helper (sign-aware via `ds.choice`).
  have hinter : ∀ w₂ ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) ds.α₂ (N - 2),
      ∃ w_lo ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N,
      ∃ w_hi ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N,
        Complex.exp w_lo = Complex.exp w₂ ∧ Complex.exp w_hi = Complex.exp w₂ ∧
        g.u w_lo < ds.u₂ w₂ ∧ ds.u₂ w₂ < g.u w_hi := by
    intro w₂ hw₂
    have hbt := ds.Ψ₂_between_ext w₂ (hreg₂_sub_ext w₂ hw₂)
    have hR4_lt2 : R_loc / (4 * C₂) < R_loc / (2 * C₂) := by
      linarith only [hs_out, hs_out4, hs_pos, show R_loc / (2 * C₂) = 2 * (R_loc / (4 * C₂)) by ring]
    have hw₂_g : w₂ ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N :=
      ⟨(Real.log_lt_log (by positivity) (by linarith only [hs_pos])).trans hw₂.1,
       hw₂.2.1.trans (Real.log_lt_log (by linarith only [hs_out4, hs_pos]) hR4_lt2),
       by rw [ds.α₂_eq] at hw₂; linarith only [hw₂.2.2.1, Real.pi_pos],
       by rw [ds.α₂_eq] at hw₂; nlinarith only [hw₂.2.2.2, hN1, hN2, Real.pi_pos]⟩
    have hw₂s_g : w₂ + logarithmicGraphStep ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N :=
      ⟨by simpa [logarithmicGraphStep] using hw₂_g.1,
       by simpa [logarithmicGraphStep] using hw₂_g.2.1,
       by simp [logarithmicGraphStep]; linarith only [hw₂_g.2.2.1, Real.pi_pos],
       by simp [logarithmicGraphStep]; rw [ds.α₂_eq] at hw₂; nlinarith only [hw₂.2.2.2, hN1, hN2, Real.pi_pos]⟩
    have hexp_s : Complex.exp (w₂ + logarithmicGraphStep) = Complex.exp w₂ := by
      rw [logarithmicGraphStep, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rcases ds.choice with ⟨hff, _, hu⟩ | ⟨hft, _, hu⟩
    · refine ⟨w₂ + logarithmicGraphStep, hw₂s_g, w₂, hw₂_g, hexp_s, rfl, ?_, ?_⟩
      · simpa [hu, ds.u₂_norm_eq.1 hff] using hbt.1
      · simpa [hu, ds.u₂_norm_eq.1 hff] using hbt.2
    · refine ⟨w₂, hw₂_g, w₂ + logarithmicGraphStep, hw₂s_g, rfl, hexp_s, ?_, ?_⟩
      · have h := hbt.2; rw [hu, ds.u₂_norm_eq.2 hft] at h; linarith only [h]
      · have h := hbt.1; rw [hu, ds.u₂_norm_eq.2 hft] at h; linarith only [h]
  have hinter_in : ∀ w₂ ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) (ds.α₂ + 4 * Real.pi) (N - 6),
      ∃ w_lo ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (g.α + 2 * Real.pi) (N - 2),
      ∃ w_hi ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (g.α + 2 * Real.pi) (N - 2),
        Complex.exp w_lo = Complex.exp w₂ ∧ Complex.exp w_hi = Complex.exp w₂ ∧
        g.u w_lo < ds.u₂ w₂ ∧ ds.u₂ w₂ < g.u w_hi := by
    intro w₂ hw₂
    have hw₂_full : w₂ ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) ds.α₂ (N - 2) :=
      ⟨hw₂.1, hw₂.2.1, by linarith only [hw₂.2.2.1, Real.pi_pos],
       by nlinarith only [hw₂.2.2.2, hN1, hN2, hN6, Real.pi_pos]⟩
    have hbt := ds.Ψ₂_between_ext w₂ (hreg₂_sub_ext w₂ hw₂_full)
    have hR4_lt2 : R_loc / (4 * C₂) < R_loc / (2 * C₂) := by
      linarith only [hs_out, hs_out4, hs_pos, show R_loc / (2 * C₂) = 2 * (R_loc / (4 * C₂)) by ring]
    have hw₂_g : w₂ ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (g.α + 2 * Real.pi) (N - 2) :=
      ⟨(Real.log_lt_log (by positivity) (by linarith only [hs_pos])).trans hw₂.1,
       hw₂.2.1.trans (Real.log_lt_log (by linarith only [hs_out4, hs_pos]) hR4_lt2),
       by rw [ds.α₂_eq] at hw₂; linarith only [hw₂.2.2.1, Real.pi_pos],
       by rw [ds.α₂_eq] at hw₂; nlinarith only [hw₂.2.2.2, hN1, hN2, hN6, Real.pi_pos]⟩
    have hw₂s_g : w₂ + logarithmicGraphStep ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (g.α + 2 * Real.pi) (N - 2) :=
      ⟨by simpa [logarithmicGraphStep] using hw₂_g.1,
       by simpa [logarithmicGraphStep] using hw₂_g.2.1,
       by simp [logarithmicGraphStep]; linarith only [hw₂_g.2.2.1, Real.pi_pos],
       by simp [logarithmicGraphStep]; rw [ds.α₂_eq] at hw₂; nlinarith only [hw₂.2.2.2, hN1, hN2, hN6, Real.pi_pos]⟩
    have hexp_s : Complex.exp (w₂ + logarithmicGraphStep) = Complex.exp w₂ := by
      rw [logarithmicGraphStep, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rcases ds.choice with ⟨hff, _, hu⟩ | ⟨hft, _, hu⟩
    · refine ⟨w₂ + logarithmicGraphStep, hw₂s_g, w₂, hw₂_g, hexp_s, rfl, ?_, ?_⟩
      · simpa [hu, ds.u₂_norm_eq.1 hff] using hbt.1
      · simpa [hu, ds.u₂_norm_eq.1 hff] using hbt.2
    · refine ⟨w₂, hw₂_g, w₂ + logarithmicGraphStep, hw₂s_g, rfl, hexp_s, ?_, ?_⟩
      · have h := hbt.2; rw [hu, ds.u₂_norm_eq.2 hft] at h; linarith only [h]
      · have h := hbt.1; rw [hu, ds.u₂_norm_eq.2 hft] at h; linarith only [h]
  -- Assemble `ThinSlabOtherHalfData d g`!
  let oh : ThinSlabOtherHalfData d g := {
    E := E, Ehat := Ehat, SigmaMinus := SigmaMinus,
    open_E := (hCore_open.union hS₁_in_open).union hS₂_in_open,
    open_Ehat := (hCore_open.union hS₁_full_open).union hS₂_full_open,
    open_SigmaMinus := hSM_open,
    E_sub_Ehat := union_subset_union (union_subset_union Subset.rfl (image_mono hsub₁)) (image_mono hsub₂),
    SigmaMinus_sub_comp := hSM_sub,
    disjoint_E_SigmaMinus := hdisj_E_SM,
    graph_sub_E := fun w hw => Or.inl (Or.inr ⟨w, hw, rfl⟩),
    graph_sub_Ehat := fun w hw => Or.inl (Or.inr ⟨w, hw, rfl⟩),
    other_half_graph := ⟨g.T, ds.Ψ₂, ds.u₂, ds.α₂, ds.mg₂, ds.height₂, fun q hq hgt hlt => by
      rcases hEhat_ann q hq hgt hlt with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
      · exact Or.inl ⟨w, hw, rfl⟩
      · exact Or.inr ⟨w, hw, rfl⟩⟩,
    intrinsic_ball_in_SigmaMinus := fun q hq hnot hgt hlt => by
      by_cases h : 0 ≤ ds.L_norm ![0, 0, 1] 2
      · simp only [SigmaMinus, h, ↓reduceIte] at hq ⊢
        exact thinSlab_intrinsic_ball_in_U_low hp hε_pos hε_milli hN hC₂ hscale sp hq hnot hgt hlt
      · simp only [SigmaMinus, h, ↓reduceIte] at hq ⊢
        exact thinSlab_intrinsic_ball_in_U_high hp hε_pos hε_milli hN hC₂ hscale sp hq hnot hgt hlt,
    frontier_sub := fun q hq hlt => by
      by_cases h : 0 ≤ ds.L_norm ![0, 0, 1] 2
      · simp only [SigmaMinus, h, ↓reduceIte] at hq
        exact (thinSlab_frontier_U_low_sub hp hN hC₂ hscale sp hq hlt).1
      · simp only [SigmaMinus, h, ↓reduceIte] at hq
        exact (thinSlab_frontier_U_high_sub hp hN hC₂ hscale sp hq hlt).1,
    below_graph := fun htilt q hq hgt w hw hproj =>
      thinSlab_below_graph_ambient hp hε_pos hε_milli hN hC₂ hscale sp htilt hq hgt hw hproj,
    Ψ₂ := ds.Ψ₂, u₂ := ds.u₂, α₂ := ds.α₂, mg₂ := ds.mg₂,
    mapsTo_comp₂ := ds.mapsTo_comp₂, injOn₂ := ds.injOn₂, height₂ := ds.height₂,
    disjoint_graphs := ds.disjoint_graphs,
    graph₂_sub_E := fun w hw => Or.inr ⟨w, hw, rfl⟩,
    graph₂_sub_Ehat := fun w hw => Or.inr ⟨w, hw, rfl⟩,
    near_center₂ := hnear2,
    interleaved := hinter, interleaved_inner := hinter_in,
    Ehat_inner_sub_comp := fun q hq hlt => thinSlab_Ehat_inner_sub_comp hp hε_pos hε_milli hN hC₂ hscale ds hq hlt,
    Ehat_annulus_sub_graphs := hEhat_ann,
    frontier_sub_core := fun q hq hlt => by
      by_cases h : 0 ≤ ds.L_norm ![0, 0, 1] 2
      · simp only [SigmaMinus, h, ↓reduceIte] at hq
        exact (thinSlab_frontier_U_low_sub hp hN hC₂ hscale sp hq hlt).2
      · simp only [SigmaMinus, h, ↓reduceIte] at hq
        exact (thinSlab_frontier_U_high_sub hp hN hC₂ hscale sp hq hlt).2,
    bottom_seam_in_SigmaMinus := thinSlab_bottom_seam_in_SigmaMinus hp hε_pos hε_milli hN hC₂ hscale sp
  }
  exact ⟨{ ds := ds, base := base, sp := sp, oh := oh, SigmaMinus_eq := rfl, E_eq := rfl, Ehat_eq := rfl }⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.thinSlab_below_graph_ambient
#print axioms TwoAxisHelicoid.thinSlab_propII13_regions
