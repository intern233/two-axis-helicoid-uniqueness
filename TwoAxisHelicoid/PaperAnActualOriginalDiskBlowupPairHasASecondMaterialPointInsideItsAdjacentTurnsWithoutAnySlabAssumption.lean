import TwoAxisHelicoid.PaperSignedOrderingAndInnerHeightBoundsDoNotRequireTheWholeOriginalDiskToLieInAThinSlab
import TwoAxisHelicoid.ThinSlabPropII13OtherHalfSheet
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Metric Matrix Topology Filter Function InnerProductSpace Manifold
open scoped Matrix RealInnerProductSpace ContDiff Manifold ENNReal
local notation "𝔼" => EuclideanSpace ℝ (Fin 3)
/-- The sphere-crossing argument of CM IV applies before the later
whole-disk thin-slab assumption: the actual core itself meets the band
between two turns of its chosen marked graph. -/
theorem each_actual_pair_graph_on_an_arbitrary_original_disk_contains_a_second_material_point_between_consecutive_turns_at_its_inner_scale
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀)
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₁ C₂ C₃ C₀ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s)
    (hB:dist (coordinateToEuclidean (Y y)) 0+R_loc<2*r)
    (hN : 24 ≤ N) (hε_pos : 0 < ε) (hε_milli : ε ≤ 1 / 1000)
    (hNε : 2 * Real.pi * (N : ℝ) * ε ≤ 1 / 100)
    (hC₂ : 8 ≤ C₂) (hC₀ : 100 ≤ C₀)
    (hscale : 8 * C₂ * C₀ * s < R_loc)
    (g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃) :
    ∃(L_norm:(Fin 3→ℝ)≃L[ℝ](Fin 3→ℝ))(u_norm:ℂ→ℝ)(flipped:Bool),
      (∀a b,L_norm a ⬝ᵥ L_norm b=a ⬝ᵥ b) ∧
      ((flipped=false ∧ L_norm=g.T ∧ u_norm=g.u) ∨ (flipped=true ∧ L_norm=g.T.trans utsMgHeightFlip ∧ u_norm=fun w=> -g.u w)) ∧
      AlmostFlatMultigraph (fun q=>Y q-Y y) (surfaceCurvatureScale Y) L_norm g.Ψ u_norm (s/4) (R_loc/(2*C₂)) g.α N ε ∧
      (∀w∈almostFlatLogRegion (s/4) (R_loc/(2*C₂)) g.α N,w+logarithmicGraphStep∈almostFlatLogRegion (s/4) (R_loc/(2*C₂)) g.α N →u_norm (w+logarithmicGraphStep)<u_norm w) ∧
      (∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N,
        (3/4:ℝ)*s ≤ Real.exp w.re → |u_norm w| ≤ 3*Real.exp w.re) ∧
      ∃ q_hit ∈ V, q_hit∈thinSlabExtrinsicBallComponent Y V y (2*s) ∧
        L_norm (Y q_hit-Y y)∈otherHalfBandSpace ((4/5:ℝ)*s) (3*s) (g.α+Real.pi)
          (g.α+Real.pi+2*Real.pi*((N-2:ℕ):ℝ)) (fun x=>u_norm ((Real.log x.1:ℂ)+(x.2:ℂ)*I)):=by
  classical
  have hs_pos:0<s:=hp.s_pos
  have hC₂_pos:0<C₂:=by linarith
  have hs_out:100*s<R_loc/(2*C₂):=by
    rw [lt_div_iff₀ (by positivity : (0:ℝ)<2*C₂)]
    have e:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC₀ (by positivity:0≤8*C₂)) hs_pos.le
    nlinarith only [e,hscale,mul_pos hC₂_pos hs_pos]
  have h4s_lt:4*s<R_loc:=by
    rw [lt_div_iff₀ (by positivity : (0:ℝ)<2*C₂)] at hs_out
    nlinarith only [hs_out,mul_le_mul_of_nonneg_right hC₂ hs_pos.le,hs_pos]
  obtain ⟨L_norm,u_norm,flipped,hL_orth,hchoice,hmg_norm,hsep_norm,_,hheight_3s,hheight_3ρ⟩:=
    the_graph_of_any_true_disk_blowup_pair_has_ordered_turns_and_small_inner_height_without_global_slab_thickness d hp hN hε_pos hε_milli hNε hC₂ hC₀ hscale g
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
  refine ⟨L_norm,u_norm,flipped,hL_orth,hchoice,hmg_norm,hsep_norm,hheight_3ρ,?_⟩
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
        dsimp only [Y_norm]
        rw [hmg_norm.graph _ hm]
        have hexp_x : Complex.exp ((Real.log x.1 : ℂ) + (x.2 : ℂ) * I) = (x.1 : ℂ) * Complex.exp ((x.2 : ℂ) * I) := by
          rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hρ_pos]
        ext j; fin_cases j
        · simp [logarithmicGraph, otherHalfBandMap, hexp_x, Complex.exp_ofReal_mul_I_re]
        · simp [logarithmicGraph, otherHalfBandMap, hexp_x, Complex.exp_ofReal_mul_I_im]
        · simp [logarithmicGraph, otherHalfBandMap, u_pol])
      hp.memV (by simp [Y_norm]; linarith only [ht₁_ge, hs_pos])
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


end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.each_actual_pair_graph_on_an_arbitrary_original_disk_contains_a_second_material_point_between_consecutive_turns_at_its_inner_scale
