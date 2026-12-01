import TwoAxisHelicoid.ThinSlabPropII13B2s
import TwoAxisHelicoid.ThinSlabPropII13Sphere

/-!
# Thin-slab CM IV Prop II.1.3 raw other-half sheet (`Ψ₂` on `U_ext`)

Applies `thinSlab_disk_frontier_hits_band` (to find `q_hit ∈ Σ_{y, 2 * s}` inside the band),
`thinSlab_local_horiz_graph_of_cm1_thmIII24`, and `otherHalf_propII13_complete` on the
path-connected component `M_c = connectedComponentOpen y` to construct the complete
other-half sheet `Ψ₂ : U_ext → V` together with `band_eq_ext`, `injOn₂_ext`, and `q_hit`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Metric Matrix Topology Filter Function InnerProductSpace Manifold
open scoped Matrix RealInnerProductSpace ContDiff Manifold ENNReal

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ## 1. Raw other-half sheet bundle -/

/-- Raw other-half sheet package on the extended strip `thinSlabOtherHalfUExt s R_loc C₂ g.α N`. -/
structure ThinSlabOtherHalfSheetData
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀)
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₂ C₃ : ℝ}
    (g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃) where
  L_norm : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)
  u_norm : ℂ → ℝ
  flipped : Bool
  L_orth : ∀ a b, L_norm a ⬝ᵥ L_norm b = a ⬝ᵥ b
  choice : (flipped = false ∧ L_norm = g.T ∧ u_norm = g.u) ∨
           (flipped = true ∧ L_norm = g.T.trans utsMgHeightFlip ∧ u_norm = fun w => -g.u w)
  mg_norm : AlmostFlatMultigraph (fun q => Y q - Y y) (surfaceCurvatureScale Y) L_norm
    g.Ψ u_norm (s / 4) (R_loc / (2 * C₂)) g.α N ε
  sep_norm : ∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N,
    w + logarithmicGraphStep ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N →
    u_norm (w + logarithmicGraphStep) < u_norm w
  N_V : M → 𝔼
  NV_cont : ContinuousOn N_V V
  NV_unit : ∀ q ∈ V, TubeUnitNormalAt (fun m => L_norm (Y m - Y y)) q (N_V q)
  NV_up_g : ∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N, 0 < N_V (g.Ψ w) 2
  height_s : ∀ θ ∈ Ioo g.α (g.α + 2 * Real.pi * (N : ℝ)),
    |u_norm ((Real.log s : ℂ) + (θ : ℂ) * I)| ≤ (175 / 100 : ℝ) * s
  height_3s : ∀ ρ ∈ Icc (3 * s / 4) (3 * s), ∀ θ ∈ Ioo g.α (g.α + 2 * Real.pi * (N : ℝ)),
    |u_norm ((Real.log ρ : ℂ) + (θ : ℂ) * I)| ≤ (176 / 100 : ℝ) * s
  height_3ρ : ∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N,
    (21 / 32 : ℝ) * s ≤ Real.exp w.re → |u_norm w| ≤ 3 * Real.exp w.re
  height_cone : ∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N,
    4 * s ≤ Real.exp w.re → |u_norm w| ≤ Real.exp w.re
  g_in_B2s : ∀ θ ∈ Ioo g.α (g.α + 2 * Real.pi * (N : ℝ)),
    g.Ψ ((Real.log ((4 / 5 : ℝ) * s) : ℂ) + (θ : ℂ) * I) ∈
      thinSlabExtrinsicBallComponent Y V y (2 * s)
  Ψ₂ : ℂ → M
  u₂ : ℂ → ℝ
  u₂_norm : ℂ → ℝ
  α₂ : ℝ
  α₂_eq : α₂ = g.α + Real.pi
  u₂_norm_eq : (flipped = false → u₂_norm = u₂) ∧ (flipped = true → u₂_norm = fun w => -u₂ w)
  Ψ₂_in_V_ext : ∀ w ∈ thinSlabOtherHalfUExt s R_loc C₂ g.α N, Ψ₂ w ∈ V
  Ψ₂_cont_ext : ContinuousOn Ψ₂ (thinSlabOtherHalfUExt s R_loc C₂ g.α N)
  Ψ₂_graph_ext : ∀ w ∈ thinSlabOtherHalfUExt s R_loc C₂ g.α N,
    L_norm (Y (Ψ₂ w) - Y y) = logarithmicGraph u₂_norm w
  Ψ₂_down_ext : ∀ w ∈ thinSlabOtherHalfUExt s R_loc C₂ g.α N, N_V (Ψ₂ w) 2 < 0
  Ψ₂_between_ext : ∀ w ∈ thinSlabOtherHalfUExt s R_loc C₂ g.α N,
    u_norm (w + logarithmicGraphStep) < u₂_norm w ∧ u₂_norm w < u_norm w
  injOn₂_ext : InjOn Ψ₂ (thinSlabOtherHalfUExt s R_loc C₂ g.α N)
  band_eq_ext :
    otherHalfBandSpace ((21 / 32 : ℝ) * s) ((7 / 24 : ℝ) * R_loc / C₂)
      (g.α + Real.pi / 2) (g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ) - Real.pi / 2)
      (fun x => u_norm ((Real.log x.1 : ℂ) + (x.2 : ℂ) * I)) ∩
      (fun q => L_norm (Y q - Y y)) '' V =
    otherHalfStripGraph ((21 / 32 : ℝ) * s) ((7 / 24 : ℝ) * R_loc / C₂)
      (g.α + Real.pi / 2) (g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ) - Real.pi / 2)
      (fun x => u₂_norm ((Real.log x.1 : ℂ) + (x.2 : ℂ) * I))
  q_hit_ex : ∃ q_hit ∈ V,
    q_hit ∈ thinSlabExtrinsicBallComponent Y V y (2 * s) ∧
    L_norm (Y q_hit - Y y) ∈ otherHalfBandSpace ((4 / 5 : ℝ) * s) (3 * s)
      α₂ (α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ))
      (fun x => u_norm ((Real.log x.1 : ℂ) + (x.2 : ℂ) * I))

/-! ## 2. Sphere-hitting witness `q_hit ∈ Σ_{y, 2 * s}` inside `otherHalfBandSpace` -/

private theorem thinSlab_otherHalf_hit_B2s
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀)
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s)
    (hN : 24 ≤ N) (hε_pos : 0 < ε) (hε_milli : ε ≤ 1 / 1000)
    (hs_out : 100 * s < R_loc / (2 * C₂)) (h4s_lt : 4 * s < R_loc)
    (g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃)
    {L_norm : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} {u_norm : ℂ → ℝ}
    (hL_orth : ∀ a b, L_norm a ⬝ᵥ L_norm b = a ⬝ᵥ b)
    (hY_norm_emb : IsClosedEmbedding (fun q => L_norm (Y q - Y y)))
    (hY_norm_reg : ∀ q : M, RegularImmersionChart (fun m => L_norm (Y m - Y y)) (chartAt ℂ q))
    (hY_norm_min : ∀ q : M,
      coordinateMeanCurvature ((fun m => L_norm (Y m - Y y)) ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (hdist_fr : ∀ q ∈ frontier V, R_loc < dist (coordinateToEuclidean (L_norm (Y q - Y y))) 0)
    (hmg_norm : AlmostFlatMultigraph (fun q => Y q - Y y) (surfaceCurvatureScale Y) L_norm
      g.Ψ u_norm (s / 4) (R_loc / (2 * C₂)) g.α N ε)
    (hsep_norm : ∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N,
      w + logarithmicGraphStep ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N →
      u_norm (w + logarithmicGraphStep) < u_norm w)
    (hheight_3s : ∀ ρ ∈ Icc (3 * s / 4) (3 * s), ∀ θ ∈ Ioo g.α (g.α + 2 * Real.pi * (N : ℝ)),
      |u_norm ((Real.log ρ : ℂ) + (θ : ℂ) * I)| ≤ (176 / 100 : ℝ) * s)
    (hΨ_in_V : ∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N, g.Ψ w ∈ V)
    (hg_in_B2s : ∀ θ ∈ Ioo g.α (g.α + 2 * Real.pi * (N : ℝ)),
      g.Ψ ((Real.log ((4 / 5 : ℝ) * s) : ℂ) + (θ : ℂ) * I) ∈
        thinSlabExtrinsicBallComponent Y V y (2 * s)) :
    ∃ q_hit ∈ V,
      q_hit ∈ thinSlabExtrinsicBallComponent Y V y (2 * s) ∧
      L_norm (Y q_hit - Y y) ∈ otherHalfBandSpace ((4 / 5 : ℝ) * s) (3 * s)
        (g.α + Real.pi) (g.α + Real.pi + 2 * Real.pi * ((N - 2 : ℕ) : ℝ))
        (fun x => u_norm ((Real.log x.1 : ℂ) + (x.2 : ℂ) * I)) := by
  have hs_pos : 0 < s := hp.s_pos
  let Y_norm : M → Fin 3 → ℝ := fun q => L_norm (Y q - Y y)
  let u_pol : ℝ × ℝ → ℝ := fun x => u_norm ((Real.log x.1 : ℂ) + (x.2 : ℂ) * I)
  let α₂ : ℝ := g.α + Real.pi
  have hθ_in_dom : g.α + 2 * Real.pi ∈ Ioo g.α (g.α + 2 * Real.pi * (N : ℝ)) := by
    have hN24 : (24 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    exact ⟨by linarith only [Real.pi_pos], by nlinarith only [hN24, Real.pi_pos]⟩
  let q_in : M := g.Ψ ((Real.log ((4 / 5 : ℝ) * s) : ℂ) + ((g.α + 2 * Real.pi : ℝ) : ℂ) * I)
  have hq_in_B2 : q_in ∈ thinSlabExtrinsicBallComponent Y V y (2 * s) := hg_in_B2s _ hθ_in_dom
  have hB2_open : IsOpen (thinSlabExtrinsicBallComponent Y V y (2 * s)) := by
    have instLC : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace ℂ M
    exact (d.openV.inter (isOpen_ball.preimage
      (coordinateToEuclidean.continuous.comp d.closedEmbedding.continuous))).connectedComponentIn
  have hB2_joined : JoinedIn (thinSlabExtrinsicBallComponent Y V y (2 * s)) y q_in := by
    have instLPC : LocallyPathConnectedSpace M := chartedSpace_locallyPathConnectedSpace
    have hpc : IsPathConnected (thinSlabExtrinsicBallComponent Y V y (2 * s)) :=
      hB2_open.isConnected_iff_isPathConnected.mp
        ⟨⟨y, mem_connectedComponentIn ⟨hp.memV, mem_ball_self (by positivity)⟩⟩,
         isPreconnected_connectedComponentIn⟩
    exact hpc.joinedIn y (mem_connectedComponentIn ⟨hp.memV, mem_ball_self (by positivity)⟩) q_in hq_in_B2
  obtain ⟨γ_in, hγ_in_mem⟩ := hB2_joined
  have hcont_d : Continuous (fun τ : unitInterval =>
      dist (coordinateToEuclidean (Y (γ_in τ))) (coordinateToEuclidean (Y y))) :=
    ((coordinateToEuclidean.continuous.comp d.closedEmbedding.continuous).comp γ_in.continuous).dist continuous_const
  obtain ⟨τ_max, -, hτ_max⟩ := (isCompact_univ : IsCompact (univ : Set unitInterval)).exists_isMaxOn
    ⟨0, mem_univ _⟩ hcont_d.continuousOn
  set M_in : ℝ := dist (coordinateToEuclidean (Y (γ_in τ_max))) (coordinateToEuclidean (Y y))
  have hM_in_lt : M_in < 2 * s :=
    mem_ball.mp (connectedComponentIn_subset _ _ (hγ_in_mem τ_max)).2
  set t₁ : ℝ := max ((195 / 100 : ℝ) * s) ((M_in + 2 * s) / 2)
  set t₂ : ℝ := (t₁ + 2 * s) / 2
  have ht₁_ge : (195 / 100 : ℝ) * s ≤ t₁ := le_max_left _ _
  have ht₁_gt_M : M_in < t₁ := lt_of_lt_of_le (by linarith only [hM_in_lt]) (le_max_right _ _)
  have ht₁_lt_2s : t₁ < 2 * s := max_lt (by linarith only [hs_pos]) (by linarith only [hM_in_lt])
  have ht₁₂ : t₁ < t₂ := by dsimp [t₂]; linarith only [ht₁_lt_2s]
  have ht₂_lt_2s : t₂ < 2 * s := by dsimp [t₂]; linarith only [ht₁_lt_2s]
  have hq_in_t₁ : q_in ∈ connectedComponentIn (V ∩ (coordinateToEuclidean ∘ Y_norm) ⁻¹' ball 0 t₁) y := by
    have hsub : γ_in '' (univ : Set unitInterval) ⊆ V ∩ (coordinateToEuclidean ∘ Y_norm) ⁻¹' ball 0 t₁ := by
      rintro _ ⟨τ, -, rfl⟩
      refine ⟨(connectedComponentIn_subset _ _ (hγ_in_mem τ)).1, mem_ball.mpr ?_⟩
      have hd_eq : dist (coordinateToEuclidean (Y_norm (γ_in τ))) 0 =
          dist (coordinateToEuclidean (Y (γ_in τ))) (coordinateToEuclidean (Y y)) := by
        rw [dist_zero_right, orthogonal_coord_norm_eq hL_orth, map_sub, dist_eq_norm]
      change dist (coordinateToEuclidean (Y_norm (γ_in τ))) 0 < t₁
      rw [hd_eq]; exact (hτ_max (mem_univ τ)).trans_lt ht₁_gt_M
    exact (isPreconnected_univ.image γ_in γ_in.continuous.continuousOn).subset_connectedComponentIn
      ⟨0, mem_univ _, γ_in.source⟩ hsub ⟨1, mem_univ _, γ_in.target⟩
  obtain ⟨H, hH⟩ := d.closedDisk
  let θ_b_sph : ℝ := α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) + 2 * Real.pi
  have hθ_sub : Icc α₂ θ_b_sph ⊆ Ioo g.α (g.α + 2 * Real.pi * (N : ℝ)) := by
    intro θ hθ
    have hN2 : ((N - 2 : ℕ) : ℝ) + 2 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 2 ≤ N)
    dsimp [α₂, θ_b_sph] at hθ
    exact ⟨by linarith only [hθ.1, Real.pi_pos], by nlinarith only [hθ.2, hN2, Real.pi_pos]⟩
  have hdom_sph : ∀ x ∈ Icc ((4 / 5 : ℝ) * s) (3 * s) ×ˢ Icc α₂ θ_b_sph,
      (Real.log x.1 : ℂ) + (x.2 : ℂ) * I ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N := by
    intro x hx
    have hρ_pos : 0 < x.1 := by linarith only [hx.1.1, hs_pos]
    have hθ := hθ_sub hx.2
    exact ⟨by simp; exact Real.log_lt_log (by positivity) (by linarith only [hx.1.1, hs_pos]),
           by simp; exact Real.log_lt_log hρ_pos (by linarith only [hx.1.2, hs_out, hs_pos]),
           by simp; exact hθ.1, by simp; exact hθ.2⟩
  have hsph_deriv : ∀ θ ∈ Icc α₂ θ_b_sph, ∀ ρ ∈ Ioo ((4 / 5 : ℝ) * s) (3 * s),
      HasDerivAt (fun r => u_pol (r, θ)) (ρ⁻¹ * fderiv ℝ u_norm ((Real.log ρ : ℂ) + (θ : ℂ) * I) 1) ρ := by
    intro θ hθ ρ hρ
    have hρ_pos : 0 < ρ := by linarith only [hρ.1, hs_pos]
    have hm := hdom_sph (ρ, θ) ⟨Ioo_subset_Icc_self hρ, hθ⟩
    have hdu := (hmg_norm.smooth _ hm).differentiableAt (by simp)
    have hγd : HasDerivAt (fun r : ℝ => (Real.log r : ℂ) + (θ : ℂ) * I) ((ρ⁻¹ : ℝ) • (1 : ℂ)) ρ := by
      simpa [Complex.real_smul] using (Real.hasDerivAt_log hρ_pos.ne').ofReal_comp.add_const ((θ : ℂ) * I)
    have hc := hdu.hasFDerivAt.comp_hasDerivAt ρ hγd
    rw [map_smul, smul_eq_mul] at hc
    exact hc
  let instSC_M : SecondCountableTopology M := d.closedEmbedding.isEmbedding.secondCountableTopology
  obtain ⟨_, _, q_hit, hq_V, _, hq_t₂, hq_band⟩ :=
    thinSlab_disk_frontier_hits_band hY_norm_emb hY_norm_reg hY_norm_min
      d.openV H hH (r_lo := (4 / 5 : ℝ) * s) (r_hi := 3 * s) (θ_a := α₂) (θ_b := θ_b_sph)
      (t₁ := t₁) (t₂ := t₂) (by positivity)
      (by
        have hN2 : (22 : ℝ) ≤ ((N - 2 : ℕ) : ℝ) := by exact_mod_cast (show 22 ≤ N - 2 by omega)
        dsimp [θ_b_sph]; nlinarith only [hN2, Real.pi_pos])
      (by linarith only [ht₁_ge, hs_pos]) ht₁₂ (by linarith only [ht₂_lt_2s, hs_pos])
      (fun q hq => (by linarith only [ht₂_lt_2s, h4s_lt, hs_pos] : t₂ < R_loc).trans (hdist_fr q hq))
      (u := u_pol)
      (fun x hx => by
        have hρ_pos : 0 < x.1 := by linarith only [hx.1.1, hs_pos]
        have hcont_re : ContinuousAt (fun p : ℝ × ℝ => (Real.log p.1 : ℂ)) x :=
          ContinuousAt.comp Complex.continuous_ofReal.continuousAt
            (ContinuousAt.comp (Real.continuousAt_log hρ_pos.ne') continuous_fst.continuousAt)
        have hcont_im : ContinuousAt (fun p : ℝ × ℝ => (p.2 : ℂ) * I) x :=
          (Complex.continuous_ofReal.comp continuous_snd).continuousAt.mul continuousAt_const
        have hu_at : ContinuousAt u_norm ((fun p : ℝ × ℝ => (Real.log p.1 : ℂ) + (p.2 : ℂ) * I) x) :=
          (hmg_norm.smooth _ (hdom_sph x hx)).continuousAt
        exact (ContinuousAt.comp (g := u_norm)
          (f := fun p : ℝ × ℝ => (Real.log p.1 : ℂ) + (p.2 : ℂ) * I) hu_at (hcont_re.add hcont_im)).continuousWithinAt)
      (fun θ hθ ρ hρ => (hsph_deriv θ hθ ρ hρ).differentiableAt)
      (fun θ hθ ρ hρ => by
        have hρ_pos : 0 < ρ := by linarith only [hρ.1, hs_pos]
        rw [(hsph_deriv θ hθ ρ hρ).deriv, abs_mul, abs_inv, abs_of_pos hρ_pos]
        have hgr := hmg_norm.gradient _ (hdom_sph (ρ, θ) ⟨Ioo_subset_Icc_self hρ, hθ⟩)
        have hre : ((Real.log ρ : ℂ) + (θ : ℂ) * I).re = Real.log ρ := by simp
        have hexp : Real.exp (2 * Real.log ρ) = ρ ^ 2 := by
          rw [show 2 * Real.log ρ = Real.log ρ * 2 by ring, Real.exp_mul, Real.exp_log hρ_pos]; norm_num
        rw [hre, hexp] at hgr
        have hfd_abs : |fderiv ℝ u_norm ((Real.log ρ : ℂ) + (θ : ℂ) * I) 1| ≤ ε * ρ := by
          apply abs_le_of_sq_le_sq _ (mul_nonneg hε_pos.le hρ_pos.le)
          nlinarith only [hgr, sq_nonneg (fderiv ℝ u_norm ((Real.log ρ : ℂ) + (θ : ℂ) * I) I)]
        calc ρ⁻¹ * |fderiv ℝ u_norm ((Real.log ρ : ℂ) + (θ : ℂ) * I) 1|
            ≤ ρ⁻¹ * (ε * ρ) := mul_le_mul_of_nonneg_left hfd_abs (inv_nonneg.mpr hρ_pos.le)
          _ = ε := by field_simp [hρ_pos.ne']
          _ ≤ 1 / 100 := by linarith only [hε_milli])
      (fun ρ hρ θ hθ => by
        have hm1 := hdom_sph (ρ, θ) ⟨hρ, ⟨hθ.1, by linarith only [hθ.2, Real.pi_pos]⟩⟩
        have hm2 := hdom_sph (ρ, θ + 2 * Real.pi) ⟨hρ, ⟨by linarith only [hθ.1, Real.pi_pos], by linarith only [hθ.2]⟩⟩
        have heq : (Real.log ρ : ℂ) + (θ : ℂ) * I + logarithmicGraphStep =
            (Real.log ρ : ℂ) + ((θ + 2 * Real.pi : ℝ) : ℂ) * I := by simp [logarithmicGraphStep]; ring
        simpa [u_pol, heq] using hsep_norm _ hm1 (heq ▸ hm2))
      (fun θ hθ => by
        have hu := hheight_3s ((4 / 5 : ℝ) * s) ⟨by linarith only [hs_pos], by linarith only [hs_pos]⟩ θ (hθ_sub hθ)
        have hu_sq : u_pol ((4 / 5 : ℝ) * s, θ) ^ 2 ≤ ((176 / 100 : ℝ) * s) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu 2
        nlinarith only [hu_sq, ht₁_ge, hs_pos])
      (fun ρ hρ θ hθ => by
        have hu := hheight_3s ρ ⟨by linarith only [hρ.1, hs_pos], hρ.2⟩ θ (hθ_sub hθ)
        linarith only [hu, ht₁_ge, hs_pos])
      (fun ρ hρ θ hθ => by
        have hu := hheight_3s ρ ⟨by linarith only [hρ.1, hs_pos], hρ.2⟩ θ (hθ_sub hθ)
        linarith only [hu, hρ.1, hs_pos])
      (fun x hx => by
        have hm := hdom_sph x hx
        have hρ_pos : 0 < x.1 := by linarith only [hx.1.1, hs_pos]
        refine ⟨g.Ψ ((Real.log x.1 : ℂ) + (x.2 : ℂ) * I), hΨ_in_V _ hm, ?_⟩
        rw [hmg_norm.graph _ hm]
        have hexp_x : Complex.exp ((Real.log x.1 : ℂ) + (x.2 : ℂ) * I) = (x.1 : ℂ) * Complex.exp ((x.2 : ℂ) * I) := by
          rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hρ_pos]
        ext j; fin_cases j
        · simp [logarithmicGraph, otherHalfBandMap, hexp_x, Complex.exp_ofReal_mul_I_re]
        · simp [logarithmicGraph, otherHalfBandMap, hexp_x, Complex.exp_ofReal_mul_I_im]
        · simp [logarithmicGraph, otherHalfBandMap, u_pol])
      hp.memV (by simp; linarith only [ht₁_ge, hs_pos])
      (θ₀ := g.α + 2 * Real.pi)
      (by
        have hN2 : (22 : ℝ) ≤ ((N - 2 : ℕ) : ℝ) := by exact_mod_cast (show 22 ≤ N - 2 by omega)
        exact ⟨by dsimp [α₂]; linarith only [Real.pi_pos], by dsimp [θ_b_sph, α₂]; nlinarith only [hN2, Real.pi_pos]⟩)
      ⟨q_in, hq_in_t₁, by
        have hm := hdom_sph ((4 / 5 : ℝ) * s, g.α + 2 * Real.pi)
          ⟨⟨le_rfl, by linarith only [hs_pos]⟩,
           ⟨by dsimp [α₂]; linarith only [Real.pi_pos],
            by have hN2 : (22 : ℝ) ≤ ((N - 2 : ℕ) : ℝ) := by exact_mod_cast (show 22 ≤ N - 2 by omega)
               dsimp [θ_b_sph, α₂]; nlinarith only [hN2, Real.pi_pos]⟩⟩
        change L_norm (Y (g.Ψ ((Real.log ((4 / 5 : ℝ) * s) : ℂ) + ((g.α + 2 * Real.pi : ℝ) : ℂ) * I)) - Y y) = _
        rw [hmg_norm.graph _ hm]
        have hexp_q : Complex.exp ((Real.log ((4 / 5 : ℝ) * s) : ℂ) + ((g.α + 2 * Real.pi : ℝ) : ℂ) * I) =
            (((4 / 5 : ℝ) * s : ℝ) : ℂ) * Complex.exp (((g.α + 2 * Real.pi : ℝ) : ℂ) * I) := by
          rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (by positivity : (0 : ℝ) < (4 / 5 : ℝ) * s)]
        ext j; fin_cases j
        · change (Complex.exp ((Real.log ((4 / 5 : ℝ) * s) : ℂ) + ((g.α + 2 * Real.pi : ℝ) : ℂ) * I)).re =
            (4 / 5 : ℝ) * s * Real.cos (g.α + 2 * Real.pi)
          rw [hexp_q, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re]
          ring
        · change (Complex.exp ((Real.log ((4 / 5 : ℝ) * s) : ℂ) + ((g.α + 2 * Real.pi : ℝ) : ℂ) * I)).im =
            (4 / 5 : ℝ) * s * Real.sin (g.α + 2 * Real.pi)
          rw [hexp_q, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_im]
          ring
        · simp [logarithmicGraph, otherHalfBandMap, u_pol]⟩
  have hq_B2 : q_hit ∈ thinSlabExtrinsicBallComponent Y V y (2 * s) := by
    have hsub : V ∩ (coordinateToEuclidean ∘ Y_norm) ⁻¹' ball 0 t₂ ⊆
        V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (coordinateToEuclidean (Y y)) (2 * s) := by
      intro p hp'
      refine ⟨hp'.1, mem_ball.mpr ?_⟩
      have hd_eq : dist (coordinateToEuclidean (Y p)) (coordinateToEuclidean (Y y)) =
          dist (coordinateToEuclidean (Y_norm p)) 0 := by
        rw [dist_zero_right, orthogonal_coord_norm_eq hL_orth, map_sub, dist_eq_norm]
      change dist (coordinateToEuclidean (Y p)) (coordinateToEuclidean (Y y)) < 2 * s
      rw [hd_eq]; exact (mem_ball.mp hp'.2).trans ht₂_lt_2s
    exact connectedComponentIn_mono y hsub hq_t₂
  have hθ_b_sub : θ_b_sph - 2 * Real.pi = α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) := by dsimp [θ_b_sph]; ring
  rw [hθ_b_sub] at hq_band
  exact ⟨q_hit, hq_V, hq_B2, hq_band⟩

/-! ## 3. Constructing `ThinSlabOtherHalfSheetData` via `otherHalf_propII13_complete` -/

theorem thinSlab_propII13_other_half_sheet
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
    (d : ThinSlabVerticalDisk M Y V r β₀)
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
    Nonempty (ThinSlabOtherHalfSheetData d g) := by
  classical
  have hs_pos : 0 < s := hp.s_pos
  have hC₂ : 8 ≤ C₂ := le_trans (le_max_left _ _) hC₂_min
  have hd₁_C₂ : 2 * d₁ ≤ C₂ := le_trans (le_max_right _ _) hC₂_min
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  have hε_d₂ : ε ≤ d₂ / 100 := le_trans hε_le (le_trans (min_le_right _ _) (min_le_left _ _))
  have hε_epsS : ε ≤ otherHalfEpsS / 100 :=
    le_trans hε_le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hε_tilt : ε ≤ otherHalfLemmaBTiltMax / (10 * Real.pi) :=
    le_trans hε_le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hβ_H : thinSlabPropII13Beta C₂ ≤ otherHalfLemmaBHMax 1 * (7 / (96 * C₂)) := min_le_left _ _
  have hβ_tilt : thinSlabPropII13Beta C₂ ≤ otherHalfLemmaBTiltMax / (40 * C₂) := min_le_right _ _
  have hs_out : 100 * s < R_loc / (2 * C₂) := by
    have h1 : 8 * C₂ * 100 * s ≤ 8 * C₂ * thinSlabPropII13C0 * s :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left thinSlabPropII13C0_ge_100 (by positivity)) hs_pos.le
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)]
    nlinarith only [h1.trans_lt hscale, hC₂_pos, hs_pos]
  have h4s_lt : 4 * s < R_loc := by
    have h1 : 8 * C₂ * 100 * s < R_loc :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left thinSlabPropII13C0_ge_100 (by positivity))
        hs_pos.le).trans_lt hscale
    nlinarith only [h1, hC₂, hs_pos]
  -- Step 1: Sign-normalize `g`, extract global normal `N_V`, and inner entry `g_in_B2s`.
  obtain ⟨L_norm, u_norm, flipped, hL_orth, hchoice, hmg_norm, hsep_norm, hheight_s, hheight_3s,
    hheight_3ρ, hheight_cone, h2val, ⟨V_s, c_s, hVs_unit, hVs_tilt, hβr_pos, hH_le, hVs_slab⟩⟩ :=
    thinSlab_pairGraph_sign_norm_and_bounds d hp hR_pos hN hε_pos hε_milli hε_epsS hε_tilt hNε
      hC₂ thinSlabPropII13C0_ge_100 hscale hβ_H hβ_tilt hβ g
  let Y_norm : M → Fin 3 → ℝ := fun q => L_norm (Y q - Y y)
  have hY_norm_emb : IsClosedEmbedding Y_norm :=
    L_norm.toHomeomorph.isClosedEmbedding.comp
      ((Homeomorph.subRight (Y y)).isClosedEmbedding.comp d.closedEmbedding)
  have hY_norm_reg : ∀ q : M, RegularImmersionChart Y_norm (chartAt ℂ q) := by
    intro q z hz
    obtain ⟨hsm, hinj⟩ := d.regular q z hz
    refine ⟨L_norm.contDiff.contDiffAt.comp _ (hsm.sub contDiffAt_const), ?_⟩
    have hfd : fderiv ℝ (Y_norm ∘ (chartAt ℂ q).symm) z =
        L_norm.toContinuousLinearMap.comp (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) z) :=
      (L_norm.hasFDerivAt.comp z ((hsm.differentiableAt (by simp)).hasFDerivAt.sub_const (Y y))).fderiv
    rw [hfd]; exact L_norm.injective.comp hinj
  have hY_norm_min : ∀ q : M, coordinateMeanCurvature (Y_norm ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0 := by
    intro q
    have heq : Y_norm ∘ (chartAt ℂ q).symm = fun w => (-L_norm (Y y)) + L_norm ((Y ∘ (chartAt ℂ q).symm) w) := by
      funext w; change L_norm (Y ((chartAt ℂ q).symm w) - Y y) = -L_norm (Y y) + L_norm (Y ((chartAt ℂ q).symm w))
      rw [map_sub]; abel
    rw [heq]; exact coordinate_minimal_orthogonal_affine L_norm hL_orth (-L_norm (Y y)) (d.minimal q)
  have hΨ_in_V : ∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N, g.Ψ w ∈ V :=
    fun w hw => (connectedComponentIn_subset _ _ (g.mapsTo_comp w hw)).1
  obtain ⟨N_V, hNV_cont, hNV_unit, hNV_up_g⟩ :=
    thinSlab_disk_global_unit_normal d L_norm hL_orth (by positivity)
      (by linarith only [hs_out, hs_pos]) (by omega : 1 ≤ N) hmg_norm hΨ_in_V
  have hg_in_B2s : ∀ θ ∈ Ioo g.α (g.α + 2 * Real.pi * (N : ℝ)),
      g.Ψ ((Real.log ((4 / 5 : ℝ) * s) : ℂ) + (θ : ℂ) * I) ∈
        thinSlabExtrinsicBallComponent Y V y (2 * s) :=
    thinSlab_pairGraph_enters_B2s d hp hB hε_pos hε_milli h4s_lt (by linarith only [hs_out, hs_pos])
      g hL_orth hmg_norm hheight_3s
  have hdist_fr : ∀ q ∈ frontier V, R_loc < dist (coordinateToEuclidean (Y_norm q)) 0 := by
    intro q hq
    have hsph : dist (coordinateToEuclidean (Y q)) 0 = 2 * r := mem_sphere.mp (d.frontierOnSphere q hq)
    have htri := dist_triangle (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) 0
    have heq : dist (coordinateToEuclidean (Y_norm q)) 0 =
        dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) := by
      rw [dist_zero_right, orthogonal_coord_norm_eq hL_orth, map_sub, dist_eq_norm]
    rw [heq]; linarith only [hsph, htri, hB]
  -- Step 2: Obtain sphere-hitting witness `q_hit ∈ Σ_{y, 2 * s}`.
  have hhit := thinSlab_otherHalf_hit_B2s d hp hN hε_pos hε_milli hs_out h4s_lt g hL_orth
    hY_norm_emb hY_norm_reg hY_norm_min hdist_fr hmg_norm hsep_norm hheight_3s hΨ_in_V hg_in_B2s
  obtain ⟨q_hit, hq_hit_V, hq_hit_B2, hq_hit_band⟩ := hhit
  -- Step 3: Restrict to path-connected component `M_c = connectedComponentOpen y`.
  let M_c : TopologicalSpace.Opens M := DifferentialGeometry.connectedComponentOpen (I := 𝓘(ℝ,ℂ)) y
  let Y_sub : M_c → Fin 3 → ℝ := fun q => Y_norm q.1
  let V_sub : Set M_c := Subtype.val ⁻¹' V
  obtain ⟨hpath_Mc, hY_sub_emb, hY_sub_reg, hY_sub_min, hV_sub_open, hclV_sub, ⟨H_sub, hH_sub⟩, hfr_sub⟩ :=
    thinSlab_connectedComponent_submanifold d L_norm hL_orth hp.memV
  let Ψ₁_sub : ℂ → M_c := fun w =>
    if hw : w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N then
      ⟨g.Ψ w, hclV_sub (subset_closure (hΨ_in_V w hw))⟩
    else ⟨y, hclV_sub (subset_closure hp.memV)⟩
  let N_sub : M_c → 𝔼 := fun q => N_V q.1
  have hNV_sub_cont : ContinuousOn N_sub V_sub :=
    hNV_cont.comp continuous_subtype_val.continuousOn (fun _ h => h)
  have hNV_sub_unit : ∀ q ∈ V_sub, TubeUnitNormalAt Y_sub q (N_sub q) := by
    intro q hq
    have hq_src : q ∈ (chartAt ℂ q).source := mem_chart_source ℂ q
    have hq_t : (chartAt ℂ q) q ∈ (chartAt ℂ q).target := (chartAt ℂ q).map_source hq_src
    obtain ⟨h1, h2⟩ := tube_opens_chart_symm M_c q hq_t
    have heq : Y_sub ∘ (chartAt ℂ q).symm =ᶠ[𝓝 ((chartAt ℂ q) q)] Y_norm ∘ (chartAt ℂ q.1).symm := by
      filter_upwards [(chartAt ℂ q).open_target.mem_nhds hq_t] with w hw
      exact congrArg Y_norm (tube_opens_chart_symm M_c q hw).1
    have hval : (chartAt ℂ q) q = (chartAt ℂ q.1) q.1 := by
      have hsub : ((chartAt ℂ q).symm ((chartAt ℂ q) q) : M) = q.1 := congrArg Subtype.val ((chartAt ℂ q).left_inv hq_src)
      rw [h1] at hsub
      have := congrArg (chartAt ℂ q.1) hsub
      rwa [(chartAt ℂ q.1).right_inv h2] at this
    have hsign := tubeUnitNormalAt_eq (hY_norm_reg q.1) (mem_chart_source ℂ q.1) (hNV_unit q.1 hq)
    have hfd_eq : fderiv ℝ (coordinateToEuclidean ∘ (Y_sub ∘ (chartAt ℂ q).symm)) ((chartAt ℂ q) q) =
        fderiv ℝ (coordinateToEuclidean ∘ (Y_norm ∘ (chartAt ℂ q.1).symm)) ((chartAt ℂ q.1) q.1) := by
      rw [← hval]
      have heq_e : coordinateToEuclidean ∘ (Y_sub ∘ (chartAt ℂ q).symm) =ᶠ[𝓝 ((chartAt ℂ q) q)]
          coordinateToEuclidean ∘ (Y_norm ∘ (chartAt ℂ q.1).symm) :=
        heq.mono fun w hw => congrArg coordinateToEuclidean hw
      exact heq_e.fderiv_eq
    refine ⟨(hNV_unit q.1 hq).1, chartAt ℂ q, hY_sub_reg q, hq_src, fun v => ?_⟩
    rw [hfd_eq]
    have hperp_chart := tube_chart_normal_tangent (hY_norm_reg q.1)
      ((chartAt ℂ q.1).map_source (mem_chart_source ℂ q.1)) v
    rcases hsign with hpos | hneg
    · change ⟪N_V q.1, _⟫ = 0; rw [hpos]; exact hperp_chart
    · change ⟪N_V q.1, _⟫ = 0; rw [hneg, inner_neg_left, hperp_chart, neg_zero]
  have hcurv_sub : ∀ q : M_c, surfaceCurvatureScale Y_sub q = surfaceCurvatureScale Y q.1 := by
    intro q
    have hq_src : q ∈ (chartAt ℂ q).source := mem_chart_source ℂ q
    have hq_t : (chartAt ℂ q) q ∈ (chartAt ℂ q).target := (chartAt ℂ q).map_source hq_src
    obtain ⟨h1, h2⟩ := tube_opens_chart_symm M_c q hq_t
    have heq : Y_sub ∘ (chartAt ℂ q).symm =ᶠ[𝓝 ((chartAt ℂ q) q)] Y_norm ∘ (chartAt ℂ q.1).symm := by
      filter_upwards [(chartAt ℂ q).open_target.mem_nhds hq_t] with w hw
      exact congrArg Y_norm (tube_opens_chart_symm M_c q hw).1
    have hval : (chartAt ℂ q) q = (chartAt ℂ q.1) q.1 := by
      have hsub : ((chartAt ℂ q).symm ((chartAt ℂ q) q) : M) = q.1 := congrArg Subtype.val ((chartAt ℂ q).left_inv hq_src)
      rw [h1] at hsub
      have := congrArg (chartAt ℂ q.1) hsub
      rwa [(chartAt ℂ q.1).right_inv h2] at this
    have hsame : surfaceCurvatureScale Y_sub q = surfaceCurvatureScale Y_norm q.1 := by
      unfold surfaceCurvatureScale chartCurvatureScale chartGaussianCurvature
        chartScalarSecondFundamentalForm unitCrossNormal
      have hfd1 : fderiv ℝ (Y_sub ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) =
          fderiv ℝ (Y_norm ∘ (chartAt ℂ q.1).symm) ((chartAt ℂ q) q) := heq.fderiv_eq
      have hfd2 : iteratedFDeriv ℝ 2 (Y_sub ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) =
          iteratedFDeriv ℝ 2 (Y_norm ∘ (chartAt ℂ q.1).symm) ((chartAt ℂ q) q) :=
        (heq.iteratedFDeriv ℝ 2).self_of_nhds
      rw [hfd1, hfd2, hval]
    have hnorm_Y : surfaceCurvatureScale Y_norm q.1 = surfaceCurvatureScale Y q.1 := by
      have hfun : Y_norm = fun m => (-L_norm (Y y)) + L_norm (Y m) := by
        funext m; change L_norm (Y m - Y y) = _; rw [map_sub]; abel
      rw [hfun]
      exact thinSlab_surfaceCurvatureScale_orthogonal_affine L_norm hL_orth (-L_norm (Y y)) q.1
    exact hsame.trans hnorm_Y
  have hmg_sub : AlmostFlatMultigraph Y_sub (surfaceCurvatureScale Y_sub)
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ₁_sub u_norm (s / 4) (R_loc / (2 * C₂)) g.α N ε :=
    { orthogonal := fun _ _ => rfl
      continuous := by
        have h1 : ContinuousOn (fun w => (Ψ₁_sub w).1) (almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N) :=
          hmg_norm.continuous.congr fun w hw => by simp only [Ψ₁_sub, hw, ↓reduceDIte]
        exact continuousOn_iff_continuous_domRestrict.mpr
          (Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.mp h1) _)
      graph := fun w hw => by
        simp only [ContinuousLinearEquiv.refl_apply, Y_sub, Ψ₁_sub, hw, ↓reduceDIte]
        exact hmg_norm.graph w hw
      smooth := hmg_norm.smooth
      minimal := hmg_norm.minimal
      gradient := hmg_norm.gradient
      curvature := fun w hw => by
        rw [hcurv_sub]
        simp only [Ψ₁_sub, hw, ↓reduceDIte]
        exact hmg_norm.curvature w hw }
  -- Step 4: Extended strip parameters + `thinSlab_local_horiz_graph_of_cm1_thmIII24`.
  let r_in_ext : ℝ := (21 / 32 : ℝ) * s
  let r_out_ext : ℝ := (7 / 24 : ℝ) * R_loc / C₂
  let ρstar : ℝ := (7 / 48 : ℝ) * R_loc / C₂
  let φ_a : ℝ := g.α + Real.pi / 2
  let φ_b : ℝ := g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ) - Real.pi / 2
  let u_pol : ℝ × ℝ → ℝ := fun x => u_norm ((Real.log x.1 : ℂ) + (x.2 : ℂ) * I)
  let α₂ : ℝ := g.α + Real.pi
  have hr_in_ext_pos : 0 < r_in_ext := by dsimp [r_in_ext]; positivity
  have hρstar_pos : 0 < ρstar := by dsimp [ρstar]; positivity
  have hr_ext_lt : r_in_ext < r_out_ext := by
    dsimp [r_in_ext, r_out_ext]
    have h1 : (7 / 24 : ℝ) * R_loc / C₂ = (7 / 12 : ℝ) * (R_loc / (2 * C₂)) := by ring
    linarith only [h1, hs_out, hs_pos]
  have hmargin_in : s / 4 < (2 / 5 : ℝ) * r_in_ext := by dsimp [r_in_ext]; linarith only [hs_pos]
  have hmargin_out : (8 / 5 : ℝ) * r_out_ext < R_loc / (2 * C₂) := by
    dsimp [r_out_ext]
    have hpos : 0 < R_loc / C₂ := div_pos hR_pos hC₂_pos
    have h1 : (8 / 5 : ℝ) * ((7 / 24 : ℝ) * R_loc / C₂) = (7 / 15 : ℝ) * (R_loc / C₂) := by ring
    have h2 : R_loc / (2 * C₂) = (1 / 2 : ℝ) * (R_loc / C₂) := by ring
    linarith only [hpos, h1, h2]
  have hmargin_lo : g.α + 1 ≤ φ_a := by dsimp [φ_a]; linarith only [Real.pi_gt_three]
  have hmargin_hi : φ_b + 2 * Real.pi + 1 ≤ g.α + 2 * Real.pi * (N : ℝ) := by
    have hN1 : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N)
    dsimp [φ_b]; nlinarith only [hN1, Real.pi_gt_three]
  have hdom_ext_g : ∀ x ∈ Icc r_in_ext r_out_ext ×ˢ Icc φ_a (φ_b + 2 * Real.pi),
      (Real.log x.1 : ℂ) + (x.2 : ℂ) * I ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N := by
    intro x hx
    have hρ_pos : 0 < x.1 := hr_in_ext_pos.trans_le hx.1.1
    refine ⟨by simp; exact Real.log_lt_log (by positivity) (by linarith only [hmargin_in, hx.1.1, hr_in_ext_pos]),
            by simp; exact Real.log_lt_log hρ_pos (by linarith only [hmargin_out, hx.1.2, hr_in_ext_pos, hr_ext_lt]),
            by simp; linarith only [hmargin_lo, hx.2.1],
            by simp; linarith only [hmargin_hi, hx.2.2]⟩
  obtain ⟨hLoc_sub, hNV_ne_E1_sub⟩ :=
    thinSlab_local_horiz_graph_of_cm1_thmIII24 hY_sub_emb hY_sub_reg hY_sub_min
      hV_sub_open H_sub hH_sub hNV_sub_unit (by positivity) hmg_sub
      (fun w hw => by simp only [mem_preimage, Ψ₁_sub, hw, ↓reduceDIte]; exact hΨ_in_V w hw)
      hsep_norm hr_in_ext_pos hmargin_in hmargin_out hmargin_lo hmargin_hi
      hd₁ hd₂_pos hIII24 hε_pos hε_d₂ hε_milli
      (fun ρ hρ φ hφ q hq_fr => by
        have hdist_R := hdist_fr q.1 (hfr_sub q hq_fr)
        have hm1 := hdom_ext_g (ρ, φ) ⟨Ioo_subset_Icc_self hρ, ⟨hφ.1.le, by linarith only [hφ.2, Real.pi_pos]⟩⟩
        have hm2 := hdom_ext_g (ρ, φ + 2 * Real.pi) ⟨Ioo_subset_Icc_self hρ, ⟨by linarith only [hφ.1, Real.pi_pos], by linarith only [hφ.2]⟩⟩
        have hρ_pos : 0 < ρ := hr_in_ext_pos.trans hρ.1
        have hu1 := hheight_3ρ _ hm1 (by simp [Real.exp_log hρ_pos]; exact hρ.1.le)
        have hu2 := hheight_3ρ _ hm2 (by simp [Real.exp_log hρ_pos]; exact hρ.1.le)
        have hre1 : ((Real.log ρ : ℂ) + (φ : ℂ) * I).re = Real.log ρ := by simp
        have hre2 : ((Real.log ρ : ℂ) + ((φ + 2 * Real.pi : ℝ) : ℂ) * I).re = Real.log ρ := by simp
        rw [hre1, Real.exp_log hρ_pos] at hu1
        rw [hre2, Real.exp_log hρ_pos] at hu2
        set z_mid := (u_norm ((Real.log ρ : ℂ) + (φ : ℂ) * I) +
          u_norm ((Real.log ρ : ℂ) + ((φ + 2 * Real.pi : ℝ) : ℂ) * I)) / 2
        have hz_le : |z_mid| ≤ 3 * ρ := by
          dsimp [z_mid]; rw [abs_le]
          exact ⟨by linarith only [(abs_le.mp hu1).1, (abs_le.mp hu2).1],
                 by linarith only [(abs_le.mp hu1).2, (abs_le.mp hu2).2]⟩
        have hnorm_z : dist (coordinateToEuclidean (![0, 0, z_mid] : Fin 3 → ℝ)) 0 = |z_mid| := by
          rw [dist_zero_right]
          apply (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
          rw [sq_abs, ← real_inner_self_eq_norm_sq, coordinateToEuclidean_apply,
            EuclideanSpace.inner_toLp_toLp, star_trivial]
          simp [dotProduct, Fin.sum_univ_three]; ring
        have htri := dist_triangle (coordinateToEuclidean (Y_sub q)) (coordinateToEuclidean ![0, 0, z_mid]) 0
        have hcoeff : (d₁ / 5 + 3) * ρ < R_loc := by
          have h1 : d₁ / 5 + 3 ≤ (1 / 2 : ℝ) * C₂ := by linarith only [hd₁_C₂, hC₂]
          have h2 : (d₁ / 5 + 3) * ρ ≤ ((1 / 2 : ℝ) * C₂) * ((7 / 24 : ℝ) * R_loc / C₂) :=
            mul_le_mul h1 hρ.2.le hρ_pos.le (by positivity)
          have h3 : ((1 / 2 : ℝ) * C₂) * ((7 / 24 : ℝ) * R_loc / C₂) = (7 / 48 : ℝ) * R_loc := by
            field_simp [hC₂_pos.ne']; ring
          linarith only [h2, h3, hR_pos]
        change (d₁ / 5) * ρ ≤ dist (coordinateToEuclidean (Y_sub q)) (coordinateToEuclidean ![0, 0, z_mid])
        change R_loc < dist (coordinateToEuclidean (Y_sub q)) 0 at hdist_R
        linarith only [htri, hdist_R, hnorm_z, hz_le, hcoeff])
  -- Step 5: `otherHalf_propII13_complete` on `M_c`!
  have hB_ext : OtherHalfBand r_in_ext r_out_ext φ_a φ_b u_pol :=
    { r_in_pos := hr_in_ext_pos
      radii := hr_ext_lt
      angles := by
        have hN1 : (23 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (show 23 ≤ N - 1 by omega)
        dsimp [φ_a, φ_b]; nlinarith only [hN1, Real.pi_pos]
      continuousU := fun x hx => by
        have hρ_pos : 0 < x.1 := hr_in_ext_pos.trans_le hx.1.1
        have hcont_re : ContinuousAt (fun p : ℝ × ℝ => (Real.log p.1 : ℂ)) x :=
          ContinuousAt.comp Complex.continuous_ofReal.continuousAt
            (ContinuousAt.comp (Real.continuousAt_log hρ_pos.ne') continuous_fst.continuousAt)
        have hcont_im : ContinuousAt (fun p : ℝ × ℝ => (p.2 : ℂ) * I) x :=
          (Complex.continuous_ofReal.comp continuous_snd).continuousAt.mul continuousAt_const
        have hu_at : ContinuousAt u_norm ((fun p : ℝ × ℝ => (Real.log p.1 : ℂ) + (p.2 : ℂ) * I) x) :=
          (hmg_norm.smooth _ (hdom_ext_g x hx)).continuousAt
        exact (ContinuousAt.comp (g := u_norm)
          (f := fun p : ℝ × ℝ => (Real.log p.1 : ℂ) + (p.2 : ℂ) * I) hu_at (hcont_re.add hcont_im)).continuousWithinAt
      strictSep := fun ρ hρ φ hφ => by
        have hm1 := hdom_ext_g (ρ, φ) ⟨hρ, ⟨hφ.1, by linarith only [hφ.2, Real.pi_pos]⟩⟩
        have hm2 := hdom_ext_g (ρ, φ + 2 * Real.pi) ⟨hρ, ⟨by linarith only [hφ.1, Real.pi_pos], by linarith only [hφ.2]⟩⟩
        have heq : (Real.log ρ : ℂ) + (φ : ℂ) * I + logarithmicGraphStep =
            (Real.log ρ : ℂ) + ((φ + 2 * Real.pi : ℝ) : ℂ) * I := by simp [logarithmicGraphStep]; ring
        simpa [u_pol, heq] using hsep_norm _ hm1 (heq ▸ hm2) }
  have hNonempty_sub : (otherHalfBandSpace r_in_ext r_out_ext φ_a φ_b u_pol ∩ Y_sub '' V_sub).Nonempty := by
    refine ⟨Y_norm q_hit, ?_, ⟨⟨q_hit, hclV_sub (subset_closure hq_hit_V)⟩, hq_hit_V, rfl⟩⟩
    obtain ⟨⟨ρ_h, φ_h, z_h⟩, ⟨hρ_h, hφ_h, hlo_h, hhi_h⟩, hEq_h⟩ := hq_hit_band
    have hN2 : ((N - 2 : ℕ) : ℝ) + 1 = ((N - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N - 1)
    refine ⟨(ρ_h, φ_h, z_h), ⟨⟨by dsimp [r_in_ext]; linarith only [hρ_h.1, hs_pos],
      by dsimp [r_out_ext]
         have h1 : (7 / 24 : ℝ) * R_loc / C₂ = (7 / 12 : ℝ) * (R_loc / (2 * C₂)) := by ring
         linarith only [hρ_h.2, hs_out, hs_pos, h1]⟩,
      ⟨by dsimp [φ_a, α₂] at hφ_h ⊢; linarith only [hφ_h.1, Real.pi_pos],
       by dsimp [φ_b, α₂] at hφ_h ⊢; nlinarith only [hφ_h.2, hN2, Real.pi_pos]⟩,
      hlo_h, hhi_h⟩, hEq_h⟩
  have hCs_bound : otherHalfCs * (4 * s) ≤ ρstar / 4 := by
    have hC₀_ge : 16 * otherHalfCs ≤ thinSlabPropII13C0 := le_max_right _ _
    have h1 : 8 * C₂ * (16 * otherHalfCs) * s < R_loc :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC₀_ge (by positivity)) hs_pos.le).trans_lt hscale
    have h2 : otherHalfCs * (4 * s) < R_loc / (32 * C₂) := by
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 32 * C₂)]
      nlinarith only [h1]
    have h3 : R_loc / (32 * C₂) < ρstar / 4 := by
      dsimp [ρstar]
      have hpos : 0 < R_loc / C₂ := div_pos hR_pos hC₂_pos
      have e1 : R_loc / (32 * C₂) = (6 / 192 : ℝ) * (R_loc / C₂) := by ring
      have e2 : (7 / 48 : ℝ) * R_loc / C₂ / 4 = (7 / 192 : ℝ) * (R_loc / C₂) := by ring
      linarith only [hpos, e1, e2]
    linarith only [h2, h3]
  let instSC_M : SecondCountableTopology M := d.closedEmbedding.isEmbedding.secondCountableTopology
  let instSC_Mc : SecondCountableTopology M_c := hY_sub_emb.isEmbedding.secondCountableTopology
  obtain ⟨_, g₂_pol, hg₂_cont, hg₂_between, hBand_eq_sub, _, hg₂_neg_sub⟩ :=
    otherHalf_propII13_complete hY_sub_emb hpath_Mc hY_sub_reg hY_sub_min hV_sub_open H_sub hH_sub
      hB_ext (by dsimp [r_in_ext]; linarith only [hs_pos]) hρstar_pos hCs_bound
      (by dsimp [ρstar, r_out_ext]; ring_nf; exact le_rfl)
      (by
        have hN1 : (23 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (show 23 ≤ N - 1 by omega)
        dsimp [φ_a, φ_b]; nlinarith only [hN1, Real.pi_pos])
      h2val
      (fun q hq => by
        have h1 := hdist_fr q.1 (hfr_sub q hq)
        have h2 : 4 * ρstar < R_loc := by
          dsimp [ρstar]
          have h3 : 4 * ((7 / 48 : ℝ) * R_loc / C₂) = (7 / 12 : ℝ) * (R_loc / C₂) := by ring
          have h4 : R_loc / C₂ ≤ R_loc / 8 := div_le_div_of_nonneg_left hR_pos.le (by norm_num) hC₂
          linarith only [h3, h4, hR_pos]
        exact h2.trans h1)
      (fun q hq t ht hEq => by
        have h1 := hdist_fr q.1 (hfr_sub q hq)
        set ρm := (r_in_ext + r_out_ext) / 2
        set φm := (φ_a + φ_b) / 2
        have hρm_pos : 0 < ρm := by dsimp [ρm]; linarith only [hr_in_ext_pos, hr_ext_lt]
        have hρm_ge : r_in_ext ≤ ρm := by dsimp [ρm]; linarith only [hr_ext_lt]
        have hm1 := hdom_ext_g (ρm, φm) ⟨⟨hρm_ge, by dsimp [ρm]; linarith only [hr_ext_lt]⟩,
          ⟨by dsimp [φm]; linarith only [hB_ext.angles], by dsimp [φm]; linarith only [hB_ext.angles, Real.pi_pos]⟩⟩
        have hm2 := hdom_ext_g (ρm, φm + 2 * Real.pi) ⟨⟨hρm_ge, by dsimp [ρm]; linarith only [hr_ext_lt]⟩,
          ⟨by dsimp [φm]; linarith only [hB_ext.angles, Real.pi_pos], by dsimp [φm]; linarith only [hB_ext.angles, Real.pi_pos]⟩⟩
        have hre1 : ((Real.log ρm : ℂ) + (φm : ℂ) * I).re = Real.log ρm := by simp
        have hre2 : ((Real.log ρm : ℂ) + ((φm + 2 * Real.pi : ℝ) : ℂ) * I).re = Real.log ρm := by simp
        have hu1 := hheight_3ρ _ hm1 (by rw [hre1, Real.exp_log hρm_pos]; exact hρm_ge)
        have hu2 := hheight_3ρ _ hm2 (by rw [hre2, Real.exp_log hρm_pos]; exact hρm_ge)
        rw [hre1, Real.exp_log hρm_pos] at hu1
        rw [hre2, Real.exp_log hρm_pos] at hu2
        have ht_abs : |t| ≤ 3 * ρm := abs_le.mpr
          ⟨by linarith only [ht.1, (abs_le.mp hu2).1], by linarith only [ht.2, (abs_le.mp hu1).2]⟩
        have hdist_sq : dist (coordinateToEuclidean (Y_sub q)) 0 ^ 2 = ρm ^ 2 + t ^ 2 := by
          rw [dist_zero_right, ← real_inner_self_eq_norm_sq]
          dsimp only [Y_sub, Y_norm] at hEq ⊢
          rw [hEq, coordinateToEuclidean_apply,
            EuclideanSpace.inner_toLp_toLp, star_trivial]
          simp only [dotProduct, Fin.sum_univ_three, otherHalfBandMap, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          nlinarith only [Real.cos_sq_add_sin_sq φm]
        have hρm_le : ρm < R_loc / 20 := by
          dsimp [ρm, r_in_ext, r_out_ext]
          have h1' : (7 / 24 : ℝ) * R_loc / C₂ ≤ (7 / 192 : ℝ) * R_loc := by
            have := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ (7 / 24 : ℝ) * R_loc) (by norm_num) hC₂
            linarith only [this]
          have h2' : 100 * s < R_loc / 16 := by
            have := div_le_div_of_nonneg_left hR_pos.le (by norm_num : (0 : ℝ) < 16) (by linarith only [hC₂] : (16 : ℝ) ≤ 2 * C₂)
            linarith only [hs_out, this]
          linarith only [h1', h2', hs_pos, hR_pos]
        have hle_sq : ρm ^ 2 + t ^ 2 < R_loc ^ 2 := by
          have ht2 : t ^ 2 ≤ (3 * ρm) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ht_abs 2
          nlinarith only [ht2, hρm_pos, hρm_le, hR_pos]
        have hgt_sq : R_loc ^ 2 < dist (coordinateToEuclidean (Y_sub q)) 0 ^ 2 :=
          sq_lt_sq' (by linarith only [dist_nonneg (x := coordinateToEuclidean (Y_sub q)) (y := 0), hR_pos]) h1
        linarith only [hdist_sq, hle_sq, hgt_sq])
      (fun x hx => by
        have hm := hdom_ext_g x hx
        have hρ_pos : 0 < x.1 := hr_in_ext_pos.trans_le hx.1.1
        refine ⟨⟨g.Ψ ((Real.log x.1 : ℂ) + (x.2 : ℂ) * I), hclV_sub (subset_closure (hΨ_in_V _ hm))⟩, hΨ_in_V _ hm, ?_⟩
        change L_norm (Y (g.Ψ ((Real.log x.1 : ℂ) + (x.2 : ℂ) * I)) - Y y) = _
        rw [hmg_norm.graph _ hm]
        have hexp_x : Complex.exp ((Real.log x.1 : ℂ) + (x.2 : ℂ) * I) = (x.1 : ℂ) * Complex.exp ((x.2 : ℂ) * I) := by
          rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hρ_pos]
        ext j; fin_cases j
        · simp [logarithmicGraph, otherHalfBandMap, hexp_x, Complex.exp_ofReal_mul_I_re]
        · simp [logarithmicGraph, otherHalfBandMap, hexp_x, Complex.exp_ofReal_mul_I_im]
        · simp [logarithmicGraph, otherHalfBandMap, u_pol])
      hLoc_sub hNV_sub_cont hNV_sub_unit
      (fun x hx q _ hYq => by
        have hm := hdom_ext_g x hx
        have hρ_pos : 0 < x.1 := hr_in_ext_pos.trans_le hx.1.1
        have hYg : Y_norm (g.Ψ ((Real.log x.1 : ℂ) + (x.2 : ℂ) * I)) = otherHalfBandMap (x.1, x.2, u_pol x) := by
          change L_norm (Y (g.Ψ ((Real.log x.1 : ℂ) + (x.2 : ℂ) * I)) - Y y) = _
          rw [hmg_norm.graph _ hm]
          have hexp_x : Complex.exp ((Real.log x.1 : ℂ) + (x.2 : ℂ) * I) = (x.1 : ℂ) * Complex.exp ((x.2 : ℂ) * I) := by
            rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hρ_pos]
          ext j; fin_cases j
          · simp [logarithmicGraph, otherHalfBandMap, hexp_x, Complex.exp_ofReal_mul_I_re]
          · simp [logarithmicGraph, otherHalfBandMap, hexp_x, Complex.exp_ofReal_mul_I_im]
          · simp [logarithmicGraph, otherHalfBandMap, u_pol]
        have hq_eq : q.1 = g.Ψ ((Real.log x.1 : ℂ) + (x.2 : ℂ) * I) :=
          hY_norm_emb.injective (hYq.trans hYg.symm)
        change 0 < N_V q.1 2; rw [hq_eq]; exact hNV_up_g _ hm)
      hNV_ne_E1_sub hβr_pos hH_le hVs_unit hVs_tilt
      (fun q hq => hVs_slab q.1 hq) hNonempty_sub
  -- Step 6: Lift `(Ψ₂, u₂_norm, u₂)` onto `M` and prove `injOn₂_ext` & `band_eq_ext`!
  let U_ext : Set ℂ := thinSlabOtherHalfUExt s R_loc C₂ g.α N
  let u₂_norm : ℂ → ℝ := fun w => g₂_pol (Real.exp w.re, w.im)
  let u₂ : ℂ → ℝ := if flipped then (fun w => -u₂_norm w) else u₂_norm
  have hU_ext_strip : ∀ w ∈ U_ext, (Real.exp w.re, w.im) ∈ otherHalfBandStrip r_in_ext r_out_ext φ_a φ_b := fun w hw =>
    ⟨⟨by rw [← Real.exp_log hr_in_ext_pos]; exact Real.exp_lt_exp.mpr hw.1,
      by rw [← Real.exp_log (hr_in_ext_pos.trans hr_ext_lt)]; exact Real.exp_lt_exp.mpr hw.2.1⟩,
     ⟨hw.2.2.1, hw.2.2.2⟩⟩
  have hBand_eq_M :
      otherHalfBandSpace r_in_ext r_out_ext φ_a φ_b u_pol ∩ Y_norm '' V =
      otherHalfStripGraph r_in_ext r_out_ext φ_a φ_b (fun x => u₂_norm ((Real.log x.1 : ℂ) + (x.2 : ℂ) * I)) := by
    have himg_eq : Y_sub '' V_sub = Y_norm '' V := by
      ext P; constructor
      · rintro ⟨q, hq, rfl⟩; exact ⟨q.1, hq, rfl⟩
      · rintro ⟨q, hq, rfl⟩; exact ⟨⟨q, hclV_sub (subset_closure hq)⟩, hq, rfl⟩
    rw [← himg_eq, hBand_eq_sub]
    ext P; constructor <;> rintro ⟨x, hx, rfl⟩ <;> refine ⟨x, hx, ?_⟩
    · have hρ : 0 < x.1 := hr_in_ext_pos.trans hx.1.1
      simp [u₂_norm, Real.exp_log hρ]
    · have hρ : 0 < x.1 := hr_in_ext_pos.trans hx.1.1
      simp [u₂_norm, Real.exp_log hρ]
  have hΨ₂_ex : ∀ w ∈ U_ext, ∃ q ∈ V, Y_norm q = logarithmicGraph u₂_norm w := by
    intro w hw
    have hst := hU_ext_strip w hw
    have hmem : otherHalfBandMap (Real.exp w.re, w.im, g₂_pol (Real.exp w.re, w.im)) ∈
        otherHalfBandSpace r_in_ext r_out_ext φ_a φ_b u_pol ∩ Y_norm '' V := by
      rw [hBand_eq_M]
      refine ⟨(Real.exp w.re, w.im), hst, ?_⟩
      simp [u₂_norm, Real.log_exp]
    obtain ⟨q, hqV, hYq⟩ := hmem.2
    refine ⟨q, hqV, hYq.trans ?_⟩
    ext j; fin_cases j
    · simp [otherHalfBandMap, logarithmicGraph, Complex.exp_re]
    · simp [otherHalfBandMap, logarithmicGraph, Complex.exp_im]
    · simp [otherHalfBandMap, logarithmicGraph, u₂_norm]
  let Ψ₂ : ℂ → M := fun w => if hw : w ∈ U_ext then Classical.choose (hΨ₂_ex w hw) else y
  have hΨ₂_in_V : ∀ w ∈ U_ext, Ψ₂ w ∈ V := fun w hw => by
    simp only [Ψ₂, hw, ↓reduceDIte]; exact (Classical.choose_spec (hΨ₂_ex w hw)).1
  have hΨ₂_graph : ∀ w ∈ U_ext, Y_norm (Ψ₂ w) = logarithmicGraph u₂_norm w := fun w hw => by
    simp only [Ψ₂, hw, ↓reduceDIte]; exact (Classical.choose_spec (hΨ₂_ex w hw)).2
  have hΨ₂_cont : ContinuousOn Ψ₂ U_ext := by
    have hu₂_cont : ContinuousOn u₂_norm U_ext :=
      hg₂_cont.comp ((Real.continuous_exp.comp Complex.continuous_re).prodMk Complex.continuous_im).continuousOn
        hU_ext_strip
    have hlog_cont : ContinuousOn (logarithmicGraph u₂_norm) U_ext := by
      rw [continuousOn_pi]; intro i; fin_cases i
      · exact (Complex.continuous_re.comp Complex.continuous_exp).continuousOn
      · exact (Complex.continuous_im.comp Complex.continuous_exp).continuousOn
      · exact hu₂_cont
    rw [hY_norm_emb.isEmbedding.continuousOn_iff]
    exact hlog_cont.congr hΨ₂_graph
  have hΨ₂_down : ∀ w ∈ U_ext, N_V (Ψ₂ w) 2 < 0 := by
    intro w hw
    have hst := hU_ext_strip w hw
    have hq_sub : (⟨Ψ₂ w, hclV_sub (subset_closure (hΨ₂_in_V w hw))⟩ : M_c) ∈ V_sub := hΨ₂_in_V w hw
    have hYq : Y_sub ⟨Ψ₂ w, hclV_sub (subset_closure (hΨ₂_in_V w hw))⟩ =
        otherHalfBandMap (Real.exp w.re, w.im, g₂_pol (Real.exp w.re, w.im)) := by
      change Y_norm (Ψ₂ w) = _
      rw [hΨ₂_graph w hw]
      ext j; fin_cases j
      · simp [otherHalfBandMap, logarithmicGraph, Complex.exp_re]
      · simp [otherHalfBandMap, logarithmicGraph, Complex.exp_im]
      · simp [otherHalfBandMap, logarithmicGraph, u₂_norm]
    exact hg₂_neg_sub _ hst _ hq_sub hYq
  have hΨ₂_between : ∀ w ∈ U_ext, u_norm (w + logarithmicGraphStep) < u₂_norm w ∧ u₂_norm w < u_norm w := by
    intro w hw
    have hb := hg₂_between _ (hU_ext_strip w hw)
    have heq1 : (Real.log (Real.exp w.re) : ℂ) + (w.im : ℂ) * I = w := by
      rw [Real.log_exp]; exact Complex.re_add_im w
    have heq2 : (Real.log (Real.exp w.re) : ℂ) + ((w.im + 2 * Real.pi : ℝ) : ℂ) * I =
        w + logarithmicGraphStep := by
      rw [Real.log_exp]; simp [logarithmicGraphStep]; linear_combination Complex.re_add_im w
    dsimp only [u_pol] at hb
    rw [heq1, heq2] at hb
    exact hb
  have hU_ext_sub_g : ∀ w ∈ U_ext,
      w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N ∧
      w + logarithmicGraphStep ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N := by
    intro w hw
    have hst := hU_ext_strip w hw
    have hm1 := hdom_ext_g (Real.exp w.re, w.im) ⟨Ioo_subset_Icc_self hst.1, ⟨hst.2.1.le, by linarith only [hst.2.2, Real.pi_pos]⟩⟩
    have hm2 := hdom_ext_g (Real.exp w.re, w.im + 2 * Real.pi) ⟨Ioo_subset_Icc_self hst.1, ⟨by linarith only [hst.2.1, Real.pi_pos], by linarith only [hst.2.2]⟩⟩
    have heq1 : (Real.log (Real.exp w.re) : ℂ) + (w.im : ℂ) * I = w := by
      rw [Real.log_exp]; exact Complex.re_add_im w
    have heq2 : (Real.log (Real.exp w.re) : ℂ) + ((w.im + 2 * Real.pi : ℝ) : ℂ) * I =
        w + logarithmicGraphStep := by
      rw [Real.log_exp]; simp [logarithmicGraphStep]; linear_combination Complex.re_add_im w
    exact ⟨heq1 ▸ hm1, heq2 ▸ hm2⟩
  have hinjOn₂_ext : InjOn Ψ₂ U_ext := by
    have hiter_decr : ∀ (n : ℕ) (w : ℂ), w ∈ U_ext → w + (n : ℝ) • logarithmicGraphStep ∈ U_ext →
        (n = 0 ∨ u_norm (w + (n : ℝ) • logarithmicGraphStep) ≤ u_norm (w + logarithmicGraphStep)) := by
      intro n
      induction n with
      | zero => intro _ _ _; exact Or.inl rfl
      | succ k ih =>
        intro w hw hwk; right
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp
        · have hprev_in : w + (k : ℝ) • logarithmicGraphStep ∈ U_ext := by
            have hk1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
            have hre1 : (w + (k : ℝ) • logarithmicGraphStep).re = w.re := by simp [logarithmicGraphStep]
            have him1 : (w + (k : ℝ) • logarithmicGraphStep).im = w.im + (k : ℝ) * (2 * Real.pi) := by
              simp [logarithmicGraphStep]
            have him2 : (w + ((k + 1 : ℕ) : ℝ) • logarithmicGraphStep).im = w.im + ((k : ℝ) + 1) * (2 * Real.pi) := by
              rw [hk1]; simp [logarithmicGraphStep]
            refine ⟨by rw [hre1]; exact hw.1, by rw [hre1]; exact hw.2.1,
              by rw [him1]; have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
                 nlinarith only [hw.2.2.1, this, Real.pi_pos],
              by have hlt := hwk.2.2.2; rw [him2] at hlt; rw [him1]; linarith only [hlt, Real.pi_pos]⟩
          have hstep := hsep_norm _ (hU_ext_sub_g _ hprev_in).1 (hU_ext_sub_g _ hprev_in).2
          have heq : w + (k : ℝ) • logarithmicGraphStep + logarithmicGraphStep =
              w + ((k + 1 : ℕ) : ℝ) • logarithmicGraphStep := by
            push_cast; simp [add_smul, add_assoc]
          rw [heq] at hstep
          rcases ih w hw hprev_in with h0 | hle
          · omega
          · exact hstep.le.trans hle
    intro w₁ hw₁ w₂ hw₂ hEq
    have hgr : logarithmicGraph u₂_norm w₁ = logarithmicGraph u₂_norm w₂ := by
      rw [← hΨ₂_graph w₁ hw₁, ← hΨ₂_graph w₂ hw₂, hEq]
    have hexp : Complex.exp w₁ = Complex.exp w₂ := Complex.ext
      (by simpa [logarithmicGraph] using congrArg (fun P : Fin 3 → ℝ => P 0) hgr)
      (by simpa [logarithmicGraph] using congrArg (fun P : Fin 3 → ℝ => P 1) hgr)
    have hu_eq : u₂_norm w₁ = u₂_norm w₂ := by
      simpa [logarithmicGraph] using congrArg (fun P : Fin 3 → ℝ => P 2) hgr
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
    have hk0 : k = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · let n : ℕ := (-k).toNat
        have hn_pos : 0 < n := by omega
        have hn_eq : (n : ℝ) = -(k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ -k by omega)
        have hw₂_eq : w₂ = w₁ + (n : ℝ) • logarithmicGraphStep := by
          simp only [logarithmicGraphStep, Complex.real_smul, hn_eq]; push_cast; linear_combination -hk
        rcases hiter_decr n w₁ hw₁ (hw₂_eq ▸ hw₂) with h0 | hle
        · omega
        · rw [← hw₂_eq] at hle
          linarith only [(hΨ₂_between w₁ hw₁).1, (hΨ₂_between w₂ hw₂).2, hle, hu_eq]
      · let n : ℕ := k.toNat
        have hn_pos : 0 < n := by omega
        have hn_eq : (n : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ k by omega)
        have hw₁_eq : w₁ = w₂ + (n : ℝ) • logarithmicGraphStep := by
          simp only [logarithmicGraphStep, Complex.real_smul, hn_eq]; linear_combination hk
        rcases hiter_decr n w₂ hw₂ (hw₁_eq ▸ hw₁) with h0 | hle
        · omega
        · rw [← hw₁_eq] at hle
          linarith only [(hΨ₂_between w₂ hw₂).1, (hΨ₂_between w₁ hw₁).2, hle, hu_eq]
    subst hk0; simpa using hk
  exact ⟨{
    L_norm := L_norm
    u_norm := u_norm
    flipped := flipped
    L_orth := hL_orth
    choice := hchoice
    mg_norm := hmg_norm
    sep_norm := hsep_norm
    N_V := N_V
    NV_cont := hNV_cont
    NV_unit := hNV_unit
    NV_up_g := hNV_up_g
    height_s := hheight_s
    height_3s := hheight_3s
    height_3ρ := hheight_3ρ
    height_cone := hheight_cone
    g_in_B2s := hg_in_B2s
    Ψ₂ := Ψ₂
    u₂ := u₂
    u₂_norm := u₂_norm
    α₂ := α₂
    α₂_eq := rfl
    u₂_norm_eq := ⟨fun hf => by simp [u₂, hf], fun ht => by ext w; simp [u₂, ht]⟩
    Ψ₂_in_V_ext := hΨ₂_in_V
    Ψ₂_cont_ext := hΨ₂_cont
    Ψ₂_graph_ext := hΨ₂_graph
    Ψ₂_down_ext := hΨ₂_down
    Ψ₂_between_ext := hΨ₂_between
    injOn₂_ext := hinjOn₂_ext
    band_eq_ext := hBand_eq_M
    q_hit_ex := ⟨q_hit, hq_hit_V, hq_hit_B2, hq_hit_band⟩
  }⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.thinSlab_propII13_other_half_sheet
