import TwoAxisHelicoid.PaperAnActualOriginalDiskBlowupPairHasASecondMaterialPointInsideItsAdjacentTurnsWithoutAnySlabAssumption
import TwoAxisHelicoid.CM1ThmIII24OfPropIII11
import TwoAxisHelicoid.CM1PropIII11
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Metric Matrix Topology Filter Function InnerProductSpace Manifold
open scoped Matrix RealInnerProductSpace ContDiff Manifold ENNReal
local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-- One genuine material component of the complement of the chosen graph
continues from its curvature-scale anchor through a macroscopic polar strip.
The containing disk need not be thin in any fixed ambient direction. -/
structure GenuineInterleavingMaterialSheet
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ} (d : ThinSlabVerticalDisk M Y V r β₀)
    {y : M} {s R : ℝ} {N : ℕ} {ε C₂ C₃ : ℝ} (g : ThinSlabPairGraph d y s R N ε C₂ C₃) where
  frame : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)
  firstHeight : ℂ → ℝ
  frameOrthogonal : ∀ a b, frame a ⬝ᵥ frame b = a ⬝ᵥ b
  frameChoice : (frame = g.T ∧ firstHeight = g.u) ∨
    (frame = g.T.trans utsMgHeightFlip ∧ firstHeight = fun w => -g.u w)
  firstGraph : AlmostFlatMultigraph (fun q => Y q - Y y) (surfaceCurvatureScale Y)
    frame g.Ψ firstHeight (s/4) (R/(2*C₂)) g.α N ε
  anchor : M
  anchorDisk : anchor ∈ V
  anchorNear : anchor ∈ thinSlabExtrinsicBallComponent Y V y (2*s)
  secondHeight : ℝ × ℝ → ℝ
  graphData :
    let rin := (3/4:ℝ)*s
    let rout := (7/24:ℝ)*R/C₂
    let low := g.α+Real.pi/2
    let high := g.α + 2*Real.pi*((N-1:ℕ):ℝ)-Real.pi/2
    let u : ℝ×ℝ→ℝ := fun x => firstHeight ((Real.log x.1 : ℂ)+(x.2:ℂ)*I)
    let Z : M → Fin 3 → ℝ := fun q => frame (Y q - Y y)
    let space := otherHalfBandSpace rin rout low high u ∩ Z '' V
    Z anchor ∈ space ∧ ContinuousOn secondHeight (otherHalfBandStrip rin rout low high) ∧
      (∀ x ∈ otherHalfBandStrip rin rout low high,
        u (x.1,x.2+2*Real.pi) < secondHeight x ∧ secondHeight x < u x) ∧
      connectedComponentIn space (Z anchor) = otherHalfStripGraph rin rout low high secondHeight

theorem universal_controls_for_a_second_anchored_material_sheet_on_arbitrary_original_disks :
    ∃ C_min ε_max : ℝ, 8 ≤ C_min ∧ 0 < ε_max ∧
    ∀ {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
      {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
      (d : ThinSlabVerticalDisk M Y V r β₀) {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
      (_ : ThinSlabPairIII11 d C₁ 8 y s),
      0 < R_loc → dist (coordinateToEuclidean (Y y)) 0 + R_loc < 2*r →
      24 ≤ N → 0 < ε → ε ≤ 1/1000 → ε ≤ ε_max → 2*Real.pi*(N:ℝ)*ε ≤ 1/100 →
      C_min ≤ C₂ → 8*C₂*100*s < R_loc → ∀ g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃,
      Nonempty (GenuineInterleavingMaterialSheet d g) := by
  classical
  obtain ⟨d₁,d₂,hd₁,hd₂_pos,_,hIII24⟩ := cm1_theorem_III_2_4_of_propIII11 cm1_prop_III_1_1
  refine ⟨thinSlabPropII13C2Min d₁,d₂/100,thinSlabPropII13C2Min_ge_eight d₁,by positivity,?_⟩
  intro M _ _ _ _ Y V r β₀ d y s R_loc N ε C₁ C₂ C₃ hp hR_pos hB hN hε_pos hε_milli hε_d₂ hNε hC₂_min hscale g
  have hs_pos := hp.s_pos
  have hC₂ : 8 ≤ C₂ := (thinSlabPropII13C2Min_ge_eight d₁).trans hC₂_min
  have hd₁_C₂ : 2*d₁ ≤ C₂ := (le_max_right _ _).trans hC₂_min
  have hC₂_pos : 0 < C₂ := by linarith
  have hs_out : 100*s < R_loc/(2*C₂) := by
    rw [lt_div_iff₀ (by positivity : (0:ℝ)<2*C₂)]
    nlinarith only [hscale,mul_pos hC₂_pos hs_pos]
  obtain ⟨L_norm,u_norm,_,hL_orth,hchoice,hmg_norm,hsep_norm,hheight_3ρ,q_hit,hq_hit_V,hq_hit_B2,hq_hit_band⟩ :=
    each_actual_pair_graph_on_an_arbitrary_original_disk_contains_a_second_material_point_between_consecutive_turns_at_its_inner_scale d hp hB hN hε_pos hε_milli hNε hC₂ (le_refl 100) hscale g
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
  have hdist_fr : ∀ q ∈ frontier V, R_loc < dist (coordinateToEuclidean (Y_norm q)) 0 := by
    intro q hq
    have hsph : dist (coordinateToEuclidean (Y q)) 0 = 2 * r := mem_sphere.mp (d.frontierOnSphere q hq)
    have htri := dist_triangle (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) 0
    have heq : dist (coordinateToEuclidean (Y_norm q)) 0 =
        dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) := by
      rw [dist_zero_right, orthogonal_coord_norm_eq hL_orth, map_sub, dist_eq_norm]
    rw [heq]; linarith only [hsph, htri, hB]
  have hmg_id : AlmostFlatMultigraph Y_norm (surfaceCurvatureScale Y_norm)
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) g.Ψ u_norm (s / 4) (R_loc / (2 * C₂)) g.α N ε :=
    { orthogonal := fun _ _ => rfl
      continuous := hmg_norm.continuous
      graph := hmg_norm.graph
      smooth := hmg_norm.smooth
      minimal := hmg_norm.minimal
      gradient := hmg_norm.gradient
      curvature := fun w hw => by
        have hfun : Y_norm = fun q => (-L_norm (Y y)) + L_norm (Y q) := by
          funext q; change L_norm (Y q - Y y) = _; rw [map_sub]; abel
        rw [hfun, thinSlab_surfaceCurvatureScale_orthogonal_affine L_norm hL_orth]
        exact hmg_norm.curvature w hw }
  obtain ⟨H,hH⟩ := d.closedDisk
  let r_in_ext : ℝ := (3 / 4 : ℝ) * s
  let r_out_ext : ℝ := (7 / 24 : ℝ) * R_loc / C₂
  let φ_a : ℝ := g.α + Real.pi / 2
  let φ_b : ℝ := g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ) - Real.pi / 2
  let u_pol : ℝ × ℝ → ℝ := fun x => u_norm ((Real.log x.1 : ℂ) + (x.2 : ℂ) * I)
  let α₂ : ℝ := g.α + Real.pi
  have hr_in_ext_pos : 0 < r_in_ext := by dsimp [r_in_ext]; positivity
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
  have hloc := thinSlab_local_horiz_graph_of_cm1_thmIII24 hY_norm_emb hY_norm_reg hY_norm_min
      d.openV H hH hNV_unit (by positivity) hmg_id hΨ_in_V hsep_norm
      hr_in_ext_pos hmargin_in hmargin_out hmargin_lo hmargin_hi
      hd₁ hd₂_pos hIII24 hε_pos hε_d₂ hε_milli
      (fun ρ hρ φ hφ q hq_fr => by
        have hdist_R := hdist_fr q hq_fr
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
        have htri := dist_triangle (coordinateToEuclidean (Y_norm q)) (coordinateToEuclidean ![0, 0, z_mid]) 0
        have hcoeff : (d₁ / 5 + 3) * ρ < R_loc := by
          have h1 : d₁ / 5 + 3 ≤ (1 / 2 : ℝ) * C₂ := by linarith only [hd₁_C₂, hC₂]
          have h2 : (d₁ / 5 + 3) * ρ ≤ ((1 / 2 : ℝ) * C₂) * ((7 / 24 : ℝ) * R_loc / C₂) :=
            mul_le_mul h1 hρ.2.le hρ_pos.le (by positivity)
          have h3 : ((1 / 2 : ℝ) * C₂) * ((7 / 24 : ℝ) * R_loc / C₂) = (7 / 48 : ℝ) * R_loc := by
            field_simp [hC₂_pos.ne']; ring
          linarith only [h2, h3, hR_pos]
        change (d₁ / 5) * ρ ≤ dist (coordinateToEuclidean (Y_norm q)) (coordinateToEuclidean ![0, 0, z_mid])
        change R_loc < dist (coordinateToEuclidean (Y_norm q)) 0 at hdist_R
        linarith only [htri, hdist_R, hnorm_z, hz_le, hcoeff])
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
  have hhit : Y_norm q_hit ∈ otherHalfBandSpace r_in_ext r_out_ext φ_a φ_b u_pol ∩ Y_norm '' V := by
    refine ⟨?_,q_hit,hq_hit_V,rfl⟩
    obtain ⟨⟨ρ_h, φ_h, z_h⟩, ⟨hρ_h, hφ_h, hlo_h, hhi_h⟩, hEq_h⟩ := hq_hit_band
    have hN2 : ((N - 2 : ℕ) : ℝ) + 1 = ((N - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N - 1)
    refine ⟨(ρ_h, φ_h, z_h), ⟨⟨by dsimp [r_in_ext]; linarith only [hρ_h.1, hs_pos],
      by dsimp [r_out_ext]
         have h1 : (7 / 24 : ℝ) * R_loc / C₂ = (7 / 12 : ℝ) * (R_loc / (2 * C₂)) := by ring
         linarith only [hρ_h.2, hs_out, hs_pos, h1]⟩,
      ⟨by dsimp [φ_a, α₂] at hφ_h ⊢; linarith only [hφ_h.1, Real.pi_pos],
       by dsimp [φ_b, α₂] at hφ_h ⊢; nlinarith only [hφ_h.2, hN2, Real.pi_pos]⟩,
      hlo_h, hhi_h⟩, hEq_h⟩
  obtain ⟨v,hv,hbetween,hcomp⟩ :=
    otherHalf_propII13a_component_graph hY_norm_emb hB_ext (fun x hx => by
      have hm := hdom_ext_g x ⟨Ioo_subset_Icc_self hx.1,Ioo_subset_Icc_self hx.2⟩
      have hρ_pos : 0 < x.1 := hr_in_ext_pos.trans hx.1.1
      refine ⟨g.Ψ _, hΨ_in_V _ hm, ?_, otherHalf_locallyInjectiveAt_of_nonvertical_normal
        (hNV_unit _ (hΨ_in_V _ hm)) (hNV_up_g _ hm).ne'⟩
      dsimp only [Y_norm]
      rw [hmg_norm.graph _ hm]
      have he : Complex.exp ((Real.log x.1 : ℂ) + (x.2 : ℂ) * I) = (x.1 : ℂ) * Complex.exp ((x.2 : ℂ) * I) := by
        rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hρ_pos]
      ext j; fin_cases j
      · simp [logarithmicGraph, otherHalfBandMap, he, Complex.exp_ofReal_mul_I_re]
      · simp [logarithmicGraph, otherHalfBandMap, he, Complex.exp_ofReal_mul_I_im]
      · simp [logarithmicGraph, otherHalfBandMap, u_pol]) hloc.1 _ hhit
  refine ⟨⟨L_norm,u_norm,hL_orth,?_,hmg_norm,q_hit,hq_hit_V,hq_hit_B2,v,hhit,hv,hbetween,hcomp⟩⟩
  exact hchoice.imp And.right And.right
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.universal_controls_for_a_second_anchored_material_sheet_on_arbitrary_original_disks

