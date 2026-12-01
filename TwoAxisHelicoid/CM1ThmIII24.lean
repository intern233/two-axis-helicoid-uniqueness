import TwoAxisHelicoid.CM1SpacerCorII31
import TwoAxisHelicoid.CM1SpacerThmII021
import TwoAxisHelicoid.CM1ThmIII24Package
import TwoAxisHelicoid.CM1ThmIII24SlabNBA
import TwoAxisHelicoid.CM1Thm03Prep

/-!
# Node H2 Master Assembly: CM I Theorem III.2.4 (`CM1TheoremIII24Statement`)

Assembles all non-circular components of Colding–Minicozzi I Theorem III.2.4 (Ann. of Math. 160
(2004), p. 64):
- `TwoAxisHelicoid.CM1SpacerCorII31` (Node H5, unconditional `CM1CorII31Step`)
- `TwoAxisHelicoid.CM1SpacerThmII021` (Node H4, unconditional `(3/2)^k` exhaustion `cm1_spacer_thmII021_decreasing`)
- `TwoAxisHelicoid.CM1ThmIII24Aux` (slab bound, `K ⊆ K_cyl`, radial-lift injectivity, 1D IVT barrier contradiction)
- `TwoAxisHelicoid.CM1ThmIII24Bridge` (shifted generic transverse nested disks `U_loc ⊆ U_S ⊆ U` + global-avoid pushoff)
- `TwoAxisHelicoid.CM1ThmIII24Package` (global-avoid `ctx : CM1SpacerDiskContext M` avoiding all of `Y '' M`)
- `TwoAxisHelicoid.CM1ThmIII24SlabNBA` (non-circular `(NBA)` discharge on `U_S` from thin-slab `CM1PropI016Slab`)

into `cm1_theorem_III_2_4_of_inputs : ... → CM1TheoremIII24Statement`, parametrized cleanly over
the two remaining non-circular thin-slab inputs (`CM1PropIII11` and `CM1PropI016Slab`).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Function Filter Metric Topology InnerProductSpace Manifold
open scoped Topology ContDiff Manifold RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ## 1. Helper: restricting `(N₁ + 8)` sheets to `(N₁ + 6)` sheets & picking inward direction `θ_c` -/

private lemma cm1_thmIII24_pick_inward_angle {z₀ : ℂ} (hz₀ : z₀ ≠ 0) (α_out : ℝ) :
    ∃ θ_c : ℝ,
      Complex.exp ((θ_c : ℂ) * I) = -(z₀ / (‖z₀‖ : ℂ)) ∧
      α_out + Real.pi / 2 < θ_c ∧ θ_c + Real.pi / 2 < α_out + 4 * Real.pi := by
  set θ₀ : ℝ := Complex.arg (-z₀)
  set k : ℤ := ⌈(α_out + Real.pi - θ₀) / (2 * Real.pi)⌉
  set θ_c : ℝ := θ₀ + (k : ℝ) * (2 * Real.pi)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hk_lo : (α_out + Real.pi - θ₀) / (2 * Real.pi) ≤ (k : ℝ) := Int.le_ceil _
  have hk_hi : (k : ℝ) < (α_out + Real.pi - θ₀) / (2 * Real.pi) + 1 := Int.ceil_lt_add_one _
  have h1 := (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hk_lo
  have h2 : (k : ℝ) * (2 * Real.pi) < α_out + 3 * Real.pi - θ₀ := by
    have hlt : (k : ℝ) - 1 < (α_out + Real.pi - θ₀) / (2 * Real.pi) := by linarith only [hk_hi]
    have hmul := (lt_div_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hlt
    linarith only [hmul]
  refine ⟨θ_c, ?_, by dsimp [θ_c]; linarith only [h1, hpi], by dsimp [θ_c]; linarith only [h2, hpi]⟩
  have hnorm_pos : 0 < ‖z₀‖ := norm_pos_iff.mpr hz₀
  have hnorm_ne : (‖z₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
  have hpolar := Complex.norm_mul_exp_arg_mul_I (-z₀)
  rw [norm_neg] at hpolar
  have hexp0 : Complex.exp ((θ₀ : ℂ) * I) = -(z₀ / (‖z₀‖ : ℂ)) := by
    apply mul_left_cancel₀ hnorm_ne
    calc (‖z₀‖ : ℂ) * Complex.exp ((θ₀ : ℂ) * I) = -z₀ := hpolar
      _ = (‖z₀‖ : ℂ) * -(z₀ / (‖z₀‖ : ℂ)) := by field_simp [hnorm_ne]
  have hper : Complex.exp ((θ_c : ℂ) * I) = Complex.exp ((θ₀ : ℂ) * I) := by
    dsimp [θ_c]
    rw [show ((θ₀ + (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I =
        (θ₀ : ℂ) * I + (k : ℂ) * (2 * Real.pi * I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  exact hper.trans hexp0

private lemma cm1_thmIII24_restrict_turns {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} {Ψ_g : ℂ → M} {u_g : ℂ → ℝ} {r_in r_out ε : ℝ} {N₁ : ℕ}
    (hmg : AlmostFlatMultigraph Y (surfaceCurvatureScale Y)
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_g u_g r_in r_out (-Real.pi) (N₁ + 8) ε) :
    AlmostFlatMultigraph Y (surfaceCurvatureScale Y)
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_g u_g r_in r_out (-Real.pi) (N₁ + 6) ε := by
  have hsub : almostFlatLogRegion r_in r_out (-Real.pi) (N₁ + 6) ⊆
      almostFlatLogRegion r_in r_out (-Real.pi) (N₁ + 8) := fun w hw => by
    have h68 : ((N₁ + 6 : ℕ) : ℝ) ≤ ((N₁ + 8 : ℕ) : ℝ) := by exact_mod_cast (show N₁ + 6 ≤ N₁ + 8 by omega)
    exact ⟨hw.1, hw.2.1, hw.2.2.1, by nlinarith only [hw.2.2.2, h68, Real.pi_pos]⟩
  exact
    { orthogonal := hmg.orthogonal
      continuous := hmg.continuous.mono hsub
      graph := fun w hw => hmg.graph w (hsub hw)
      smooth := fun w hw => hmg.smooth w (hsub hw)
      minimal := fun w hw => hmg.minimal w (hsub hw)
      gradient := fun w hw => hmg.gradient w (hsub hw)
      curvature := fun w hw => hmg.curvature w (hsub hw) }

/-! ## 1b. Vertical reflection `z ↦ -z` reducing increasing spirals to decreasing spirals -/

private lemma cm1_thmIII24_flip_vertical_data
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {U U_S U_loc : Set M} {pstar : M} {r₀ d₂ R_S r_g_in r_g_out ε_g : ℝ}
    {y₀ : ℂ} {N_init : ℕ} {σ₁ σ₂ : ℂ → M} {u₁ u₂ u_g : ℂ → ℝ} {Ψ_g : ℂ → M}
    (embedded : IsClosedEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (hσ₁_cont : ContinuousOn σ₁ (ball y₀ (3 * r₀)))
    (hσ₂_cont : ContinuousOn σ₂ (ball y₀ (3 * r₀)))
    (hσ_spec : ∀ w ∈ ball y₀ (3 * r₀),
      σ₁ w ∈ U ∧ σ₂ w ∈ U ∧ Y (σ₁ w) = euclideanGraph u₁ w ∧ Y (σ₂ w) = euclideanGraph u₂ w ∧
      u₁ w < u₂ w ∧ ContDiffAt ℝ ∞ u₁ w ∧ ContDiffAt ℝ ∞ u₂ w ∧
      ‖fderiv ℝ u₁ w‖ ≤ d₂ ∧ ‖fderiv ℝ u₂ w‖ ≤ d₂)
    (hjoin : ∃ p₁ ∈ σ₁ '' ball y₀ (3 * r₀), ∃ p₂ ∈ σ₂ '' ball y₀ (3 * r₀),
      JoinedIn (U ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (0 : 𝔼) (3 * r₀)) p₁ p₂)
    (hu_bd : ∀ w ∈ ball y₀ (3 * r₀), |u₁ w| < 7 * d₂ * r₀ ∧ |u₂ w| < 7 * d₂ * r₀)
    (hp_rad : ‖spatialGraphProjection 0 1 (Y pstar) - y₀‖ < (3 / 2 : ℝ) * r₀)
    (hp_lo : u₁ (spatialGraphProjection 0 1 (Y pstar)) < Y pstar 2)
    (hp_hi : Y pstar 2 < u₂ (spatialGraphProjection 0 1 (Y pstar)))
    (hYsh_emb : IsClosedEmbedding (fun m => Y m - Y pstar))
    (hYsh_reg : ∀ q, RegularImmersionChart (fun m => Y m - Y pstar) (chartAt ℂ q))
    (hYsh_min : ∀ q, coordinateMeanCurvature ((fun m => Y m - Y pstar) ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (hRS_trans : ∀ q : M, dist (coordinateToEuclidean (Y q - Y pstar)) (0 : 𝔼) = R_S →
      ∃ b : M, q ∈ (chartAt ℂ b).source ∧ ∃ v : ℂ,
        ⟪coordinateToEuclidean (fderiv ℝ ((fun m => Y m - Y pstar) ∘ (chartAt ℂ b).symm) ((chartAt ℂ b) q) v),
          (0 : 𝔼) - coordinateToEuclidean (Y q - Y pstar)⟫ ≠ 0)
    (hUS_maps : MapsTo (coordinateToEuclidean ∘ fun m => Y m - Y pstar) U_S (ball (0 : 𝔼) R_S))
    (hUS_fr : ∀ q ∈ frontier U_S, coordinateToEuclidean (Y q - Y pstar) ∈ sphere (0 : 𝔼) R_S)
    (hUloc_props : ∀ m ∈ U_loc,
      ‖spatialGraphProjection 0 1 (Y m) - y₀‖ < 3 * r₀ ∧
      u₁ (spatialGraphProjection 0 1 (Y m)) < Y m 2 ∧
      Y m 2 < u₂ (spatialGraphProjection 0 1 (Y m)) ∧
      |(Y m - Y pstar) 2| < 14 * d₂ * r₀)
    (hmg_8 : AlmostFlatMultigraph (fun m => Y m - Y pstar) (surfaceCurvatureScale (fun m => Y m - Y pstar))
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_g u_g r_g_in r_g_out (-Real.pi) (N_init + 8) ε_g)
    (hinc_8 : ∀ w ∈ almostFlatLogRegion r_g_in r_g_out (-Real.pi) (N_init + 8),
      w + logarithmicGraphStep ∈ almostFlatLogRegion r_g_in r_g_out (-Real.pi) (N_init + 8) →
      u_g w < u_g (w + logarithmicGraphStep)) :
    ∃ (Y_f : M → Fin 3 → ℝ) (σ₁' σ₂' : ℂ → M) (u₁' u₂' u_g' : ℂ → ℝ),
      IsClosedEmbedding Y_f ∧
      (∀ q, RegularImmersionChart Y_f (chartAt ℂ q)) ∧
      (∀ q, coordinateMeanCurvature (Y_f ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0) ∧
      ContinuousOn σ₁' (ball y₀ (3 * r₀)) ∧
      ContinuousOn σ₂' (ball y₀ (3 * r₀)) ∧
      (∀ w ∈ ball y₀ (3 * r₀),
        σ₁' w ∈ U ∧ σ₂' w ∈ U ∧ Y_f (σ₁' w) = euclideanGraph u₁' w ∧ Y_f (σ₂' w) = euclideanGraph u₂' w ∧
        u₁' w < u₂' w ∧ ContDiffAt ℝ ∞ u₁' w ∧ ContDiffAt ℝ ∞ u₂' w ∧
        ‖fderiv ℝ u₁' w‖ ≤ d₂ ∧ ‖fderiv ℝ u₂' w‖ ≤ d₂) ∧
      (∃ p₁ ∈ σ₁' '' ball y₀ (3 * r₀), ∃ p₂ ∈ σ₂' '' ball y₀ (3 * r₀),
        JoinedIn (U ∩ (coordinateToEuclidean ∘ Y_f) ⁻¹' ball (0 : 𝔼) (3 * r₀)) p₁ p₂) ∧
      (∀ w ∈ ball y₀ (3 * r₀), |u₁' w| < 7 * d₂ * r₀ ∧ |u₂' w| < 7 * d₂ * r₀) ∧
      ‖spatialGraphProjection 0 1 (Y_f pstar) - y₀‖ < (3 / 2 : ℝ) * r₀ ∧
      u₁' (spatialGraphProjection 0 1 (Y_f pstar)) < Y_f pstar 2 ∧
      Y_f pstar 2 < u₂' (spatialGraphProjection 0 1 (Y_f pstar)) ∧
      IsClosedEmbedding (fun m => Y_f m - Y_f pstar) ∧
      (∀ q, RegularImmersionChart (fun m => Y_f m - Y_f pstar) (chartAt ℂ q)) ∧
      (∀ q, coordinateMeanCurvature ((fun m => Y_f m - Y_f pstar) ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0) ∧
      (∀ q : M, dist (coordinateToEuclidean (Y_f q - Y_f pstar)) (0 : 𝔼) = R_S →
        ∃ b : M, q ∈ (chartAt ℂ b).source ∧ ∃ v : ℂ,
          ⟪coordinateToEuclidean (fderiv ℝ ((fun m => Y_f m - Y_f pstar) ∘ (chartAt ℂ b).symm) ((chartAt ℂ b) q) v),
            (0 : 𝔼) - coordinateToEuclidean (Y_f q - Y_f pstar)⟫ ≠ 0) ∧
      MapsTo (coordinateToEuclidean ∘ fun m => Y_f m - Y_f pstar) U_S (ball (0 : 𝔼) R_S) ∧
      (∀ q ∈ frontier U_S, coordinateToEuclidean (Y_f q - Y_f pstar) ∈ sphere (0 : 𝔼) R_S) ∧
      (∀ m ∈ U_loc,
        ‖spatialGraphProjection 0 1 (Y_f m) - y₀‖ < 3 * r₀ ∧
        u₁' (spatialGraphProjection 0 1 (Y_f m)) < Y_f m 2 ∧
        Y_f m 2 < u₂' (spatialGraphProjection 0 1 (Y_f m)) ∧
        |(Y_f m - Y_f pstar) 2| < 14 * d₂ * r₀) ∧
      AlmostFlatMultigraph (fun m => Y_f m - Y_f pstar) (surfaceCurvatureScale (fun m => Y_f m - Y_f pstar))
        (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_g u_g' r_g_in r_g_out (-Real.pi) (N_init + 8) ε_g ∧
      (∀ w ∈ almostFlatLogRegion r_g_in r_g_out (-Real.pi) (N_init + 8),
        w + logarithmicGraphStep ∈ almostFlatLogRegion r_g_in r_g_out (-Real.pi) (N_init + 8) →
        u_g' (w + logarithmicGraphStep) < u_g' w) := by
  let Lf := cm1VerticalFlipCLE
  let Y_f : M → Fin 3 → ℝ := fun m => (0 : Fin 3 → ℝ) + Lf (Y m)
  obtain ⟨hYf_emb, hYf_reg, hYf_min, hYf_dist, _⟩ :=
    cm1_orthogonal_affine_preserves_minimal_surface embedded regular minimal Lf
      cm1VerticalFlipCLE_orthogonal (0 : Fin 3 → ℝ)
  have hYshf_pt : ∀ m, Y_f m - Y_f pstar = (0 : Fin 3 → ℝ) + Lf (Y m - Y pstar) := fun m => by
    simp only [Y_f, zero_add, map_sub]
  have hYshf_eq : (fun m => Y_f m - Y_f pstar) = fun m => (0 : Fin 3 → ℝ) + Lf (Y m - Y pstar) :=
    funext hYshf_pt
  obtain ⟨hYshf_emb, hYshf_reg, hYshf_min, hYshf_dist, hYshf_trans⟩ :=
    cm1_orthogonal_affine_preserves_minimal_surface hYsh_emb hYsh_reg hYsh_min Lf
      cm1VerticalFlipCLE_orthogonal (0 : Fin 3 → ℝ)
  have hκ_shf : ∀ m, surfaceCurvatureScale (fun q => Y_f q - Y_f pstar) m =
      surfaceCurvatureScale (fun q => Y q - Y pstar) m := fun m => by
    rw [hYshf_eq]; exact cm1_thm03_curvatureScale_orthogonal_affine Lf cm1VerticalFlipCLE_orthogonal 0 m
  have hX0f : coordinateToEuclidean ((0 : Fin 3 → ℝ) + Lf (0 : Fin 3 → ℝ)) = (0 : 𝔼) := by simp [Lf]
  have hπ_f : ∀ m, spatialGraphProjection 0 1 (Y_f m) = spatialGraphProjection 0 1 (Y m) := fun m => by
    apply Complex.ext <;> simp [Y_f, Lf, cm1VerticalFlipCLE, spatialGraphProjection]
  have hz_f : ∀ m, Y_f m 2 = -(Y m 2) := fun m => by simp [Y_f, Lf, cm1VerticalFlipCLE]
  refine ⟨Y_f, σ₂, σ₁, fun w => -u₂ w, fun w => -u₁ w, fun w => -u_g w,
    hYf_emb, hYf_reg, hYf_min, hσ₂_cont, hσ₁_cont, ?_, ?_,
    fun w hw => ⟨by rw [abs_neg]; exact (hu_bd w hw).2, by rw [abs_neg]; exact (hu_bd w hw).1⟩,
    by rw [hπ_f]; exact hp_rad, by rw [hπ_f, hz_f]; linarith only [hp_hi],
    by rw [hπ_f, hz_f]; linarith only [hp_lo],
    by rw [hYshf_eq]; exact hYshf_emb, by rw [hYshf_eq]; exact hYshf_reg,
    by rw [hYshf_eq]; exact hYshf_min, ?_, ?_, ?_, ?_, ?_,
    fun w hw hw' => by linarith only [hinc_8 w hw hw']⟩
  · intro w hw
    have hs := hσ_spec w hw
    have hfd1 : fderiv ℝ (fun z => -u₁ z) w = -fderiv ℝ u₁ w :=
      (hs.2.2.2.2.2.1.differentiableAt (by simp)).hasFDerivAt.neg.fderiv
    have hfd2 : fderiv ℝ (fun z => -u₂ z) w = -fderiv ℝ u₂ w :=
      (hs.2.2.2.2.2.2.1.differentiableAt (by simp)).hasFDerivAt.neg.fderiv
    refine ⟨hs.2.1, hs.1, ?_, ?_, by linarith only [hs.2.2.2.2.1],
      hs.2.2.2.2.2.2.1.neg, hs.2.2.2.2.2.1.neg,
      by rw [hfd2, norm_neg]; exact hs.2.2.2.2.2.2.2.2,
      by rw [hfd1, norm_neg]; exact hs.2.2.2.2.2.2.2.1⟩
    · rw [show Y_f (σ₂ w) = Lf (Y (σ₂ w)) from zero_add _, hs.2.2.2.1]
      ext j; fin_cases j <;> simp [Lf, cm1VerticalFlipCLE, euclideanGraph]
    · rw [show Y_f (σ₁ w) = Lf (Y (σ₁ w)) from zero_add _, hs.2.2.1]
      ext j; fin_cases j <;> simp [Lf, cm1VerticalFlipCLE, euclideanGraph]
  · obtain ⟨p₁, hp₁, p₂, hp₂, hj⟩ := hjoin
    refine ⟨p₂, hp₂, p₁, hp₁, hj.symm.mono fun m hm => ⟨hm.1, ?_⟩⟩
    change dist (coordinateToEuclidean ((0 : Fin 3 → ℝ) + Lf (Y m))) (0 : 𝔼) < 3 * r₀
    rw [← hX0f, hYf_dist]; simpa [mem_ball] using hm.2
  · intro m hm
    rw [hYshf_eq, hYshf_pt m]; rw [hYshf_pt m, ← hX0f] at hm
    obtain ⟨b, hb, v, hv⟩ := hYshf_trans (0 : Fin 3 → ℝ) R_S
      (fun q hq => by simpa only [map_zero] using hRS_trans q (by simpa only [map_zero] using hq)) m hm
    exact ⟨b, hb, v, by rwa [hX0f] at hv⟩
  · intro m hm
    change dist (coordinateToEuclidean (Y_f m - Y_f pstar)) (0 : 𝔼) < R_S
    rw [hYshf_pt m, ← hX0f, hYshf_dist]; simpa [mem_ball] using hUS_maps hm
  · intro m hm
    change dist (coordinateToEuclidean (Y_f m - Y_f pstar)) (0 : 𝔼) = R_S
    rw [hYshf_pt m, ← hX0f, hYshf_dist]; simpa [mem_sphere] using hUS_fr m hm
  · intro m hm
    have hp := hUloc_props m hm
    rw [hπ_f, hz_f]
    refine ⟨hp.1, by linarith only [hp.2.2.1], by linarith only [hp.2.1], ?_⟩
    have h2 : (Y_f m - Y_f pstar) 2 = -((Y m - Y pstar) 2) := by
      simp only [Pi.sub_apply, hz_f]; ring
    rw [h2, abs_neg]; exact hp.2.2.2
  · exact
      { orthogonal := fun _ _ => rfl
        continuous := hmg_8.continuous
        graph := fun w hw => by
          have hgr : Y (Ψ_g w) - Y pstar = logarithmicGraph u_g w := hmg_8.graph w hw
          change Y_f (Ψ_g w) - Y_f pstar = logarithmicGraph (fun z => -u_g z) w
          rw [hYshf_pt (Ψ_g w), zero_add, hgr]
          ext j; fin_cases j <;> simp [Lf, cm1VerticalFlipCLE, logarithmicGraph]
        smooth := fun w hw => (hmg_8.smooth w hw).neg
        minimal := fun w hw => by
          have h1 := cm1_logarithmicGraph_minimal_shift_flip (u := u_g) (θ := 0) (flip := true) (w := w)
            (by simpa using hmg_8.minimal w hw)
          simpa [cm1SignVal] using h1
        gradient := fun w hw => by
          have hfd : fderiv ℝ (fun z => -u_g z) w = -fderiv ℝ u_g w :=
            ((hmg_8.smooth w hw).differentiableAt (by simp)).hasFDerivAt.neg.fderiv
          rw [hfd]; simpa [neg_sq] using hmg_8.gradient w hw
        curvature := fun w hw => by rw [hκ_shf]; exact hmg_8.curvature w hw }

/-! ## 2. Master assembly `cm1_theorem_III_2_4_of_inputs` -/

/-- **CM I Theorem III.2.4 (Node H2 Master Assembly)**:
given the two non-circular thin-slab inputs (`CM1PropIII11` and `CM1PropI016Slab`), unconditionally
proves `CM1TheoremIII24Statement` using Nodes H5 (`cm1_spacer_corII31_step`) and H4
(`cm1_spacer_thmII021_decreasing`). -/
theorem cm1_theorem_III_2_4_of_inputs
    (hPropIII11 : ∀ (N : ℕ), 1 ≤ N → ∀ (ω_r ε : ℝ), 1 < ω_r → 0 < ε →
      ∃ (δ c_in : ℝ), 0 < δ ∧ 0 < c_in ∧
        ∀ {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
          [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ},
          IsClosedEmbedding Y →
          (∀ q, RegularImmersionChart Y (chartAt ℂ q)) →
          (∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0) →
          ∀ {U : Set M} {pstar : M} {R : ℝ},
            IsOpen U → 0 < R → pstar ∈ U → Y pstar = 0 →
            (∃ D : closedBall (0 : ℂ) 1 ≃ₜ closure U, ∀ z, z.1 ∈ ball (0 : ℂ) 1 ↔ (D z).1 ∈ U) →
            MapsTo (coordinateToEuclidean ∘ Y) U (ball (0 : 𝔼) R) →
            (∀ q ∈ frontier U, coordinateToEuclidean (Y q) ∈ sphere (0 : 𝔼) R) →
            (∀ q ∈ U, |Y q 2| ≤ δ * R) →
            ¬ Function.Injective
                (fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y) ∘ (chartAt ℂ pstar).symm)
                  ((chartAt ℂ pstar) pstar)) →
            ∃ (r_in r_out : ℝ) (Ψ_g : ℂ → M) (u_g : ℂ → ℝ),
              c_in * R ≤ r_in ∧ ω_r * r_in ≤ r_out ∧ r_out ≤ (18 / 100 : ℝ) * R ∧
              AlmostFlatMultigraph Y (surfaceCurvatureScale Y)
                (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_g u_g r_in r_out (-Real.pi) N ε ∧
              (∀ w ∈ almostFlatLogRegion r_in r_out (-Real.pi) N, Ψ_g w ∈ U) ∧
              InjOn Ψ_g (almostFlatLogRegion r_in r_out (-Real.pi) N) ∧
              ((∀ w ∈ almostFlatLogRegion r_in r_out (-Real.pi) N,
                w + logarithmicGraphStep ∈ almostFlatLogRegion r_in r_out (-Real.pi) N →
                u_g (w + logarithmicGraphStep) < u_g w) ∨
               (∀ w ∈ almostFlatLogRegion r_in r_out (-Real.pi) N,
                w + logarithmicGraphStep ∈ almostFlatLogRegion r_in r_out (-Real.pi) N →
                u_g w < u_g (w + logarithmicGraphStep))))
    (hSlab_exist :
      ∃ (d₁_s d₂_s β_s : ℝ), 8 ≤ d₁_s ∧ 0 < d₂_s ∧ d₂_s ≤ 1 ∧ 0 < β_s ∧
        ∀ (M' : Type) [TopologicalSpace M'] [T2Space M'] [ChartedSpace ℂ M']
          [IsManifold 𝓘(ℝ,ℂ) ∞ M'] (Y' : M' → Fin 3 → ℝ),
          IsClosedEmbedding Y' →
          (∀ q, RegularImmersionChart Y' (chartAt ℂ q)) →
          (∀ q, coordinateMeanCurvature (Y' ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0) →
          ∀ (U : Set M') (r₀ : ℝ) (y₀ : ℂ),
            IsOpen U → 0 < r₀ → ‖y₀‖ = 5 * r₀ →
            (∃ D : closedBall (0 : ℂ) 1 ≃ₜ closure U, ∀ z, z.1 ∈ ball (0 : ℂ) 1 ↔ (D z).1 ∈ U) →
            (∀ q ∈ frontier U, d₁_s * r₀ ≤ dist (coordinateToEuclidean (Y' q)) 0) →
            (∀ q ∈ U, |Y' q 2| ≤ β_s * r₀) →
            ∀ (σ₁ σ₂ : ℂ → M') (v₁ v₂ : ℂ → ℝ),
              ContinuousOn σ₁ (ball y₀ (3 * r₀)) → ContinuousOn σ₂ (ball y₀ (3 * r₀)) →
              (∀ w ∈ ball y₀ (3 * r₀),
                Y' (σ₁ w) = euclideanGraph v₁ w ∧ Y' (σ₂ w) = euclideanGraph v₂ w ∧
                v₁ w < v₂ w ∧
                ContDiffAt ℝ ∞ v₁ w ∧ ContDiffAt ℝ ∞ v₂ w ∧
                ‖fderiv ℝ v₁ w‖ ≤ d₂_s ∧ ‖fderiv ℝ v₂ w‖ ≤ d₂_s) →
              (∃ w₁ ∈ ball y₀ (3 * r₀),
                dist (coordinateToEuclidean (Y' (σ₁ w₁))) (coordinateToEuclidean ![y₀.re, y₀.im, 0]) < d₂_s * r₀) →
              (∃ w₂ ∈ ball y₀ (3 * r₀),
                dist (coordinateToEuclidean (Y' (σ₂ w₂))) (coordinateToEuclidean ![y₀.re, y₀.im, 0]) < d₂_s * r₀) →
              (∃ p₁ ∈ σ₁ '' ball y₀ (3 * r₀), ∃ p₂ ∈ σ₂ '' ball y₀ (3 * r₀),
                JoinedIn ((coordinateToEuclidean ∘ Y') ⁻¹' ball (0 : 𝔼) (3 * r₀)) p₁ p₂) →
              ∀ q ∈ U,
                dist (coordinateToEuclidean (Y' q)) (coordinateToEuclidean ![y₀.re, y₀.im, 0]) < r₀ →
                v₁ (spatialGraphProjection 0 1 (Y' q)) < Y' q 2 →
                Y' q 2 < v₂ (spatialGraphProjection 0 1 (Y' q)) →
                let K := connectedComponentIn
                  (U ∩ (coordinateToEuclidean ∘ Y') ⁻¹'
                    ball (coordinateToEuclidean ![y₀.re, y₀.im, 0]) r₀) q
                InjOn (spatialGraphProjection 0 1 ∘ Y') K ∧
                ∀ p ∈ K, Function.Injective
                  (fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y') ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p))) :
    CM1TheoremIII24Statement := by
  -- 1. Universal constant selection (ZERO circularity!)
  obtain ⟨d₁_s, d₂_s, β_s, hd₁_s, hd₂_s_pos, _, hβ_s_pos, hSlab⟩ := hSlab_exist
  obtain ⟨N_init, Ω₁_out, Ω₀_init, ε_init, hN_ge2, hΩ₁_gt12, hΩ₀_gt4, hε_init_pos, _, hThmII021⟩ :=
    cm1_spacer_thmII021_decreasing cm1_spacer_corII31_step (τ := 1 / 1000) (by norm_num)
      (N_out := 2) (by norm_num)
  have hN_ge1 : 1 ≤ N_init := by omega
  have hCs_ge1 : 1 ≤ otherHalfCs := by
    unfold otherHalfCs; have hC := universalStableCurvatureConstant_ge_one; linarith only [hC]
  set K_rad : ℝ := 5 * (2 * Ω₀_init + 1) * 24 * (otherHalfCs + 1)
  have hK_rad_gt1 : 1 < K_rad := by
    dsimp [K_rad]; nlinarith only [hΩ₀_gt4, hCs_ge1]
  set ω_g : ℝ := K_rad * d₁_s
  have hω_g_gt1 : 1 < ω_g := by dsimp [ω_g]; nlinarith only [hK_rad_gt1, hd₁_s]
  have hWall_pos : 0 < cm1PropI016WallGradMax ε_init := cm1PropI016WallGradMax_pos hε_init_pos
  have hEpsS_pos : 0 < otherHalfEpsS := by unfold otherHalfEpsS; norm_num
  set ε_g : ℝ := min (cm1PropI016WallGradMax ε_init) (min otherHalfEpsS (min (d₂_s / 100) (1 / 1000 : ℝ)))
  have hε_g_pos : 0 < ε_g := lt_min hWall_pos (lt_min hEpsS_pos (lt_min (by positivity) (by norm_num)))
  have hε_g_wall : ε_g ≤ cm1PropI016WallGradMax ε_init := min_le_left _ _
  have hε_g_epsS : ε_g ≤ otherHalfEpsS := (min_le_right _ _).trans (min_le_left _ _)
  have hε_g_d2s : ε_g ≤ d₂_s / 100 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨δ_III11, c_in, hδ_III11_pos, hc_in_pos, hIII11⟩ :=
    hPropIII11 (N_init + 8) (by omega) ω_g ε_g hω_g_gt1 hε_g_pos
  set d₁ : ℝ := max 20 (16 * Ω₁_out + 10)
  set d₂ : ℝ := min (1 / 280 : ℝ) (min ((11 / 140 : ℝ) * δ_III11)
    (min ((3 / 14 : ℝ) * c_in) ((3 / 140 : ℝ) * β_s * c_in)))
  have hd₁_ge20 : 20 ≤ d₁ := le_max_left _ _
  have hd₁_ge8 : 8 ≤ d₁ := by linarith only [hd₁_ge20]
  have hd₂_pos : 0 < d₂ :=
    lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hd₂_le_280 : d₂ ≤ 1 / 280 := min_le_left _ _
  have hd₂_le_tenth : d₂ ≤ 1 / 10 := hd₂_le_280.trans (by norm_num)
  have hd₂_le_one : d₂ ≤ 1 := hd₂_le_tenth.trans (by norm_num)
  have hd₂_le_δ : d₂ ≤ (11 / 140 : ℝ) * δ_III11 := (min_le_right _ _).trans (min_le_left _ _)
  have hd₂_le_cin : d₂ ≤ (3 / 14 : ℝ) * c_in := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hd₂_le_βcin : d₂ ≤ (3 / 140 : ℝ) * β_s * c_in := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨d₁, d₂, hd₁_ge8, hd₂_pos, hd₂_le_one, ?_⟩
  -- 2. Main quantified proof of `CM1TheoremIII24Statement`
  intro M _ _ _ _ Y embedded regular minimal U r₀ y₀ hU_open hr₀ hy₀ hU_disk hU_fr
    σ₁ σ₂ u₁ u₂ hσ₁_cont hσ₂_cont hσ_spec hmeet₁ hmeet₂ hjoin q hqU hq_dist hq_lo hq_hi
  -- Step 1: Slab confinement & `K ⊆ K_cyl`
  obtain ⟨hu_bd, _, hK_sub_Kcyl, _⟩ :=
    cm1_thmIII24_slab_and_component embedded regular hU_open hr₀ hd₂_pos hd₂_le_tenth
      hσ₁_cont hσ₂_cont
      (fun w hw =>
        let hs := hσ_spec w hw
        ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1,
         hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2⟩)
      hmeet₁ hmeet₂ hqU hq_dist hq_lo hq_hi
  -- Step 2: Prove NO point `pstar ∈ K_cyl` has a vertical tangent plane!
  set S_cyl : Set M := {p ∈ U | ‖spatialGraphProjection 0 1 (Y p) - y₀‖ < (3 / 2 : ℝ) * r₀ ∧
    u₁ (spatialGraphProjection 0 1 (Y p)) < Y p 2 ∧ Y p 2 < u₂ (spatialGraphProjection 0 1 (Y p))}
  set K_cyl : Set M := connectedComponentIn S_cyl q
  have hKcyl_nonvert : ∀ pstar ∈ K_cyl, Function.Injective
      (fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y) ∘ (chartAt ℂ pstar).symm) ((chartAt ℂ pstar) pstar)) := by
    intro pstar hp_Kcyl
    by_contra hp_vert
    have hp_S : pstar ∈ S_cyl := connectedComponentIn_subset S_cyl q hp_Kcyl
    obtain ⟨hpU, hp_rad, hp_lo, hp_hi⟩ := hp_S
    -- Step 2a: Shift to `Y_sh m = Y m - Y pstar` and extract generic nested disks `U_loc ⊆ U_S ⊆ U`!
    let Y_sh : M → Fin 3 → ℝ := fun m => Y m - Y pstar
    obtain ⟨hYsh_emb, hYsh_reg, hYsh_min, hYsh_p0, hYsh_fd,
        R_S, U_S, hRS_Ioo, hRS_trans, hUS_open, _, _, _, hUS_maps, hUS_fr, hUS_disk,
        R_loc, U_loc, hRloc_Ioo, hUloc_open, hp_Uloc, hUloc_cl_sub, _, hUloc_maps, hUloc_fr, hUloc_disk,
        hUloc_props, _⟩ :=
      cm1_thmIII24_shifted_generic_disks embedded regular minimal hU_open hU_disk
        hd₁_ge20 hd₂_pos hd₂_le_tenth hr₀ hy₀ hU_fr hσ₁_cont hσ₂_cont hσ_spec hu_bd hpU hp_rad hp_lo hp_hi
    have hRS_pos : 0 < R_S := lt_trans (by nlinarith only [hd₁_ge20, hr₀]) hRS_Ioo.1
    have hRloc_pos : 0 < R_loc := lt_trans (by positivity) hRloc_Ioo.1
    have hUloc_sub_US : U_loc ⊆ U_S := subset_closure.trans hUloc_cl_sub
    -- Step 2b: Apply `CM1PropIII11` to `U_loc` to get the initial `(N_init + 8)`-valued multigraph `(Ψ_g, u_g)`!
    have hUloc_δ : ∀ m ∈ U_loc, |Y_sh m 2| ≤ δ_III11 * R_loc := fun m hm => by
      have h1 := (hUloc_props m hm).2.2.2
      have h2 : 14 * d₂ * r₀ ≤ (11 / 10 : ℝ) * δ_III11 * r₀ := by nlinarith only [hd₂_le_δ, hr₀]
      have h3 : (11 / 10 : ℝ) * δ_III11 * r₀ < δ_III11 * R_loc := by
        nlinarith only [hRloc_Ioo.1, hδ_III11_pos]
      linarith only [h1, h2, h3]
    have hp_vert_sh : ¬ Function.Injective
        (fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y_sh) ∘ (chartAt ℂ pstar).symm) ((chartAt ℂ pstar) pstar)) := by
      rw [hYsh_fd pstar]; exact hp_vert
    obtain ⟨r_g_in, r_g_out, Ψ_g, u_g, hrg_lo, hrg_ω, hrg_hi, hmg_8, hΨ_loc, hΨ_inj, hmono_8⟩ :=
      hIII11 hYsh_emb hYsh_reg hYsh_min hUloc_open hRloc_pos hp_Uloc hYsh_p0
        hUloc_disk hUloc_maps hUloc_fr hUloc_δ hp_vert_sh
    have hrg_pos : 0 < r_g_in := lt_of_lt_of_le (by positivity) hrg_lo
    -- Reduce both chiralities (`hdec_8 ∨ hinc_8`) to the decreasing case via vertical reflection `z ↦ -z`!
    suffices h_of_dec :
        ∀ (Y : M → Fin 3 → ℝ) (σ₁ σ₂ : ℂ → M) (u₁ u₂ u_g : ℂ → ℝ),
          IsClosedEmbedding Y →
          (∀ q, RegularImmersionChart Y (chartAt ℂ q)) →
          (∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0) →
          ContinuousOn σ₁ (ball y₀ (3 * r₀)) →
          ContinuousOn σ₂ (ball y₀ (3 * r₀)) →
          (∀ w ∈ ball y₀ (3 * r₀),
            σ₁ w ∈ U ∧ σ₂ w ∈ U ∧ Y (σ₁ w) = euclideanGraph u₁ w ∧ Y (σ₂ w) = euclideanGraph u₂ w ∧
            u₁ w < u₂ w ∧ ContDiffAt ℝ ∞ u₁ w ∧ ContDiffAt ℝ ∞ u₂ w ∧
            ‖fderiv ℝ u₁ w‖ ≤ d₂ ∧ ‖fderiv ℝ u₂ w‖ ≤ d₂) →
          (∃ p₁ ∈ σ₁ '' ball y₀ (3 * r₀), ∃ p₂ ∈ σ₂ '' ball y₀ (3 * r₀),
            JoinedIn (U ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (0 : 𝔼) (3 * r₀)) p₁ p₂) →
          (∀ w ∈ ball y₀ (3 * r₀), |u₁ w| < 7 * d₂ * r₀ ∧ |u₂ w| < 7 * d₂ * r₀) →
          ‖spatialGraphProjection 0 1 (Y pstar) - y₀‖ < (3 / 2 : ℝ) * r₀ →
          u₁ (spatialGraphProjection 0 1 (Y pstar)) < Y pstar 2 →
          Y pstar 2 < u₂ (spatialGraphProjection 0 1 (Y pstar)) →
          IsClosedEmbedding (fun m => Y m - Y pstar) →
          (∀ q, RegularImmersionChart (fun m => Y m - Y pstar) (chartAt ℂ q)) →
          (∀ q, coordinateMeanCurvature ((fun m => Y m - Y pstar) ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0) →
          (∀ q : M, dist (coordinateToEuclidean (Y q - Y pstar)) (0 : 𝔼) = R_S →
            ∃ b : M, q ∈ (chartAt ℂ b).source ∧ ∃ v : ℂ,
              ⟪coordinateToEuclidean (fderiv ℝ ((fun m => Y m - Y pstar) ∘ (chartAt ℂ b).symm) ((chartAt ℂ b) q) v),
                (0 : 𝔼) - coordinateToEuclidean (Y q - Y pstar)⟫ ≠ 0) →
          MapsTo (coordinateToEuclidean ∘ fun m => Y m - Y pstar) U_S (ball (0 : 𝔼) R_S) →
          (∀ q ∈ frontier U_S, coordinateToEuclidean (Y q - Y pstar) ∈ sphere (0 : 𝔼) R_S) →
          (∀ m ∈ U_loc,
            ‖spatialGraphProjection 0 1 (Y m) - y₀‖ < 3 * r₀ ∧
            u₁ (spatialGraphProjection 0 1 (Y m)) < Y m 2 ∧
            Y m 2 < u₂ (spatialGraphProjection 0 1 (Y m)) ∧
            |(Y m - Y pstar) 2| < 14 * d₂ * r₀) →
          AlmostFlatMultigraph (fun m => Y m - Y pstar) (surfaceCurvatureScale (fun m => Y m - Y pstar))
            (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_g u_g r_g_in r_g_out (-Real.pi) (N_init + 8) ε_g →
          (∀ w ∈ almostFlatLogRegion r_g_in r_g_out (-Real.pi) (N_init + 8),
            w + logarithmicGraphStep ∈ almostFlatLogRegion r_g_in r_g_out (-Real.pi) (N_init + 8) →
            u_g (w + logarithmicGraphStep) < u_g w) →
          False by
      rcases hmono_8 with hdec_8 | hinc_8
      · exact h_of_dec Y σ₁ σ₂ u₁ u₂ u_g embedded regular minimal hσ₁_cont hσ₂_cont hσ_spec
          hjoin hu_bd hp_rad hp_lo hp_hi hYsh_emb hYsh_reg hYsh_min hRS_trans hUS_maps hUS_fr
          hUloc_props hmg_8 hdec_8
      · obtain ⟨Y_f, σ₁', σ₂', u₁', u₂', u_g', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
            h12, h13, h14, h15, h16, h17, h18, h19, h20⟩ :=
          cm1_thmIII24_flip_vertical_data embedded regular minimal hσ₁_cont hσ₂_cont hσ_spec
            hjoin hu_bd hp_rad hp_lo hp_hi hYsh_emb hYsh_reg hYsh_min hRS_trans hUS_maps hUS_fr
            hUloc_props hmg_8 hinc_8
        exact h_of_dec Y_f σ₁' σ₂' u₁' u₂' u_g' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
          h12 h13 h14 h15 h16 h17 h18 h19 h20
    intro Y σ₁ σ₂ u₁ u₂ u_g embedded regular minimal hσ₁_cont hσ₂_cont hσ_spec hjoin hu_bd
      hp_rad hp_lo hp_hi hYsh_emb hYsh_reg hYsh_min hRS_trans hUS_maps hUS_fr hUloc_props hmg_8 hdec_8
    let Y_sh : M → Fin 3 → ℝ := fun m => Y m - Y pstar
    -- Step 2c: Define all radial slots between `r_g_in` and `r_g_out`
    set r₀_nba : ℝ := 3 * r_g_in
    set r_box : ℝ := (otherHalfCs + 1) * r₀_nba
    set x_P : ℝ := 2 * r_box
    set r₁ : ℝ := 4 * x_P
    set r₂ : ℝ := (2 * Ω₀_init + 1) * r₁
    set r_out_nba : ℝ := 3 * r₂
    set M_u : ℝ := 14 * d₂ * r₀
    set R_F : ℝ := (d₁ - 10) * r₀
    have hMu_pos : 0 < M_u := by positivity
    have hK_rgin_lt : K_rad * r_g_in < r₀ / d₁_s := by
      have h1 : K_rad * d₁_s * r_g_in ≤ r_g_out := by
        dsimp [ω_g] at hrg_ω; exact hrg_ω
      have h2 : r_g_out < (22 / 100 : ℝ) * r₀ := by nlinarith only [hrg_hi, hRloc_Ioo.2, hr₀]
      have h3 : (K_rad * r_g_in) * d₁_s < r₀ := by linarith only [h1, h2, hr₀]
      exact (lt_div_iff₀ (by linarith only [hd₁_s] : 0 < d₁_s)).mpr h3
    have hr_out_eq : r_out_nba = (3 / 5 : ℝ) * (K_rad * r_g_in) := by
      dsimp [r_out_nba, r₂, r₁, x_P, r_box, r₀_nba, K_rad]; ring
    have hr_out_lt_d1s : r_out_nba < r₀ / d₁_s := by
      rw [hr_out_eq]; have hpos : 0 < K_rad * r_g_in := by positivity
      linarith only [hK_rgin_lt, hpos]
    have hrout_margin : (8 / 5 : ℝ) * r_out_nba < r_g_out := by
      have h1 : (8 / 5 : ℝ) * r_out_nba = (24 / 25 : ℝ) * (K_rad * r_g_in) := by rw [hr_out_eq]; ring
      have h2 : K_rad * r_g_in < K_rad * d₁_s * r_g_in := by
        have hpos : 0 < K_rad * r_g_in := by positivity
        nlinarith only [hd₁_s, hpos]
      dsimp [ω_g] at hrg_ω
      have hpos : 0 < K_rad * r_g_in := by positivity
      linarith only [h1, h2, hrg_ω, hpos]
    have hr_out_lt_rg : r_out_nba < r_g_out := by
      have hpos : 0 < r_out_nba := by
        dsimp [r_out_nba, r₂, r₁, x_P, r_box, r₀_nba]
        have h1 : 0 < otherHalfCs + 1 := by linarith only [hCs_ge1]
        have h2 : 0 < 2 * Ω₀_init + 1 := by linarith only [hΩ₀_gt4]
        positivity
      linarith only [hrout_margin, hpos]
    have hu_g_slab : ∀ w ∈ almostFlatLogRegion r_g_in r_g_out (-Real.pi) (N_init + 8), |u_g w| ≤ M_u := by
      intro w hw
      have hgr : Y_sh (Ψ_g w) = logarithmicGraph u_g w := hmg_8.graph w hw
      have h2 : Y_sh (Ψ_g w) 2 = u_g w := by rw [hgr]; rfl
      rw [← h2]; exact (hUloc_props (Ψ_g w) (hΨ_loc w hw)).2.2.2.le
    have hMu_le_r0nba : M_u ≤ r₀_nba := by
      have h1 : M_u ≤ 3 * c_in * r₀ := by dsimp [M_u]; nlinarith only [hd₂_le_cin, hr₀]
      have h2 : 3 * c_in * r₀ < 3 * c_in * R_loc := by nlinarith only [hRloc_Ioo.1, hc_in_pos, hr₀]
      dsimp [r₀_nba]; linarith only [h1, h2, hrg_lo]
    -- Step 2d: Discharge `hNBA_between` on `U_S` via `cm1_thmIII24_nba_of_slab` (ZERO circularity!)
    have hUS_fr_loc : ∀ m ∈ frontier U_S, (12 / 10 : ℝ) * r₀ < dist (coordinateToEuclidean (Y m - Y pstar)) (0 : 𝔼) := by
      intro m hm
      have hs := mem_sphere.mp (hUS_fr m hm)
      rw [hs]; nlinarith only [hRS_Ioo.1, hd₁_ge20, hr₀]
    have hSlab_rad : (6 / 5 : ℝ) * r_out_nba + 28 * d₂ * r₀ < (11 / 10 : ℝ) * r₀ := by
      have h1 : r_out_nba < r₀ / 8 := hr_out_lt_d1s.trans_le (div_le_div_of_nonneg_left hr₀.le (by norm_num) hd₁_s)
      have h2 : 28 * d₂ * r₀ ≤ (1 / 10 : ℝ) * r₀ := by nlinarith only [hd₂_le_280, hr₀]
      linarith only [h1, h2, hr₀]
    have hSlab_fr : (d₁_s / 5 : ℝ) * r_out_nba + 14 * d₂ * r₀ ≤ (11 / 10 : ℝ) * r₀ := by
      have h1 : d₁_s * r_out_nba < r₀ := by
        have hlt := (lt_div_iff₀ (by linarith only [hd₁_s] : 0 < d₁_s)).mp hr_out_lt_d1s
        rwa [mul_comm] at hlt
      have h1' : (d₁_s / 5 : ℝ) * r_out_nba < (1 / 5 : ℝ) * r₀ := by linarith only [h1]
      have h2 : 14 * d₂ * r₀ ≤ (1 / 20 : ℝ) * r₀ := by nlinarith only [hd₂_le_280, hr₀]
      linarith only [h1', h2, hr₀]
    have hSlab_beta : 28 * d₂ * r₀ ≤ β_s * (r₀_nba / 5) := by
      have h1 : 28 * d₂ * r₀ ≤ (3 / 5 : ℝ) * β_s * c_in * r₀ := by nlinarith only [hd₂_le_βcin, hr₀]
      have h2 : c_in * r₀ < c_in * R_loc := by nlinarith only [hRloc_Ioo.1, hc_in_pos, hr₀]
      have h3 : (3 / 5 : ℝ) * β_s * c_in * r₀ < (3 / 5 : ℝ) * β_s * r_g_in := by
        have hcr : c_in * r₀ < r_g_in := h2.trans_le hrg_lo
        nlinarith only [hcr, hβ_s_pos]
      have h4 : β_s * (r₀_nba / 5) = (3 / 5 : ℝ) * β_s * r_g_in := by dsimp [r₀_nba]; ring
      linarith only [h1, h3, h4]
    have hNBA_U_S := cm1_thmIII24_nba_of_slab embedded regular minimal hr₀ hd₂_pos
      hσ₁_cont hσ₂_cont
      (fun w hw => let hs := hσ_spec w hw; ⟨hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1⟩)
      hu_bd hp_rad hp_lo hp_hi hUS_open hUS_disk hUS_fr_loc hN_ge1 hrg_pos hε_g_pos hε_g_epsS
      hmg_8 (fun w hw => hUloc_sub_US (hΨ_loc w hw))
      (fun w hw => ⟨(hUloc_props _ (hΨ_loc w hw)).2.1, (hUloc_props _ (hΨ_loc w hw)).2.2.1, hu_g_slab w hw⟩)
      hΨ_inj hdec_8
      (r₀_nba := r₀_nba) (r_box := r_box) (x_P := x_P) (r_out_nba := r_out_nba)
      (by dsimp [r₀_nba]; linarith only [hrg_pos])
      (by dsimp [r_box, r₀_nba]; nlinarith only [hrg_pos])
      (by dsimp [x_P, r_box, r₀_nba]; nlinarith only [hCs_ge1, hrg_pos])
      hrout_margin (fun w hw => (hu_g_slab w hw).trans hMu_le_r0nba)
      hd₁_s hd₂_s_pos hβ_s_pos hε_g_d2s hSlab_rad hSlab_fr hSlab_beta hSlab
    -- Step 2e: Build global-avoid F6 spacer-disk package on `M` (avoiding ALL of `Y_sh '' M`!)
    have hmg_6 := cm1_thmIII24_restrict_turns hmg_8
    have hsub68 : almostFlatLogRegion r_g_in r_g_out (-Real.pi) (N_init + 6) ⊆
        almostFlatLogRegion r_g_in r_g_out (-Real.pi) (N_init + 8) := fun w hw => by
      have h68 : ((N_init + 6 : ℕ) : ℝ) ≤ ((N_init + 8 : ℕ) : ℝ) := by exact_mod_cast (show N_init + 6 ≤ N_init + 8 by omega)
      exact ⟨hw.1, hw.2.1, hw.2.2.1, by nlinarith only [hw.2.2.2, h68, Real.pi_pos]⟩
    have hr₁_pos : 0 < r₁ := by dsimp [r₁, x_P, r_box, r₀_nba]; nlinarith only [hCs_ge1, hrg_pos]
    have hRF_pos : 0 < R_F := by dsimp [R_F]; nlinarith only [hd₁_ge20, hr₀]
    have hRF_lt_RS : R_F < R_S := by dsimp [R_F]; linarith only [hRS_Ioo.1, hr₀]
    have hRF_gt192 : 16 * Ω₁_out * r₀ ≤ R_F := by
      have h1 : 16 * Ω₁_out + 10 ≤ d₁ := le_max_right _ _
      dsimp [R_F]; nlinarith only [h1, hr₀]
    have hRF_box : (8 * r₂ / 3) ^ 2 + (3 * M_u) ^ 2 < R_F ^ 2 := by
      have h1 : 8 * r₂ / 3 < r₀ := by
        have hr2_lt : r₂ < r_out_nba := by dsimp [r_out_nba]; nlinarith only [hr₁_pos, hΩ₀_gt4]
        have hr_lt : r_out_nba < r₀ / 8 := hr_out_lt_d1s.trans_le (div_le_div_of_nonneg_left hr₀.le (by norm_num) hd₁_s)
        dsimp [r_out_nba] at hr_lt; linarith only [hr_lt, hr₀]
      have h2 : 3 * M_u < r₀ := by dsimp [M_u]; nlinarith only [hd₂_le_280, hr₀]
      have h3 : 10 * r₀ < R_F := by nlinarith only [hRF_gt192, hΩ₁_gt12, hr₀]
      have hr2_pos : 0 < r₂ := by dsimp [r₂]; nlinarith only [hr₁_pos, hΩ₀_gt4]
      nlinarith only [h1, h2, h3, hr2_pos, hMu_pos, hr₀]
    have hr_out_pos : 0 < r_out_nba := by dsimp [r_out_nba, r₂]; nlinarith only [hr₁_pos, hΩ₀_gt4]
    have hmg_6_nba : AlmostFlatMultigraph Y_sh (surfaceCurvatureScale Y_sh)
        (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_g u_g r_g_in r_out_nba (-Real.pi) (N_init + 6) ε_g := by
      have hsub : almostFlatLogRegion r_g_in r_out_nba (-Real.pi) (N_init + 6) ⊆
          almostFlatLogRegion r_g_in r_g_out (-Real.pi) (N_init + 6) := fun w hw =>
        ⟨hw.1, hw.2.1.trans (Real.log_lt_log hr_out_pos hr_out_lt_rg),
          hw.2.2.1, hw.2.2.2⟩
      exact
        { orthogonal := hmg_6.orthogonal
          continuous := hmg_6.continuous.mono hsub
          graph := fun w hw => hmg_6.graph w (hsub hw)
          smooth := fun w hw => hmg_6.smooth w (hsub hw)
          minimal := fun w hw => hmg_6.minimal w (hsub hw)
          gradient := fun w hw => hmg_6.gradient w (hsub hw)
          curvature := fun w hw => hmg_6.curvature w (hsub hw) }
    have hsub_nba8 : almostFlatLogRegion r_g_in r_out_nba (-Real.pi) (N_init + 6) ⊆
        almostFlatLogRegion r_g_in r_g_out (-Real.pi) (N_init + 8) := fun w hw =>
      hsub68 ⟨hw.1, hw.2.1.trans (Real.log_lt_log hr_out_pos hr_out_lt_rg), hw.2.2.1, hw.2.2.2⟩
    obtain ⟨ctx, Ψ_Γ, u_Γ, hctx_Y, hctx_Rf, hctx_aslab, hmg_Γ, _, _, hsand_Γ, hdec_Γ, hpres_Γ, hη_Γ⟩ :=
      cm1_thmIII24_global_avoid_spacer_package hYsh_emb hYsh_reg hYsh_min hRS_pos hRS_trans
        hUS_open hUS_disk hUS_maps hUS_fr hN_ge1 hrg_pos hMu_pos hε_init_pos hε_g_pos hε_g_wall
        hmg_6_nba (fun w hw => hUloc_sub_US (hΨ_loc w (hsub_nba8 hw)))
        (fun w hw hw' => hdec_8 w (hsub_nba8 hw) (hsub_nba8 hw'))
        (fun w hw => hu_g_slab w (hsub_nba8 hw))
        (r_box := r_box) (x_P := x_P) (r₁ := r₁) (r₂ := r₂) (R_F := R_F)
        (by dsimp [r_box, r₀_nba]; nlinarith only [hCs_ge1, hrg_pos])
        (by dsimp [x_P, r_box, r₀_nba]; nlinarith only [hCs_ge1, hrg_pos])
        (by dsimp [r₁, x_P, r_box, r₀_nba]; nlinarith only [hCs_ge1, hrg_pos])
        (by dsimp [r₂]; nlinarith only [hr₁_pos, hΩ₀_gt4])
        (by dsimp [r_out_nba, r₂]; nlinarith only [hr₁_pos, hΩ₀_gt4])
        hRF_pos hRF_lt_RS hRF_box hNBA_U_S
    -- Step 2f: Exhaust `(Ψ_Γ, u_Γ)` out to `ctx.Rf / Ω₁_out ≥ 15 * r₀` via Node H4 (`cm1_spacer_thmII021_decreasing`)!
    have hRout_ge15 : 15 * r₀ ≤ ctx.Rf / Ω₁_out := by
      rw [hctx_Rf, le_div_iff₀ (by linarith only [hΩ₁_gt12] : 0 < Ω₁_out)]
      nlinarith only [hRF_gt192, hΩ₁_gt12, hr₀]
    have hr₂_le_Rout : r₂ ≤ ctx.Rf / Ω₁_out := by
      have hr2_lt : r₂ < r₀ := by
        have hr_lt : r_out_nba < r₀ / 8 := hr_out_lt_d1s.trans_le (div_le_div_of_nonneg_left hr₀.le (by norm_num) hd₁_s)
        dsimp [r_out_nba] at hr_lt; linarith only [hr_lt, hr₀]
      linarith only [hr2_lt, hRout_ge15, hr₀]
    have hht_Γ : ∀ w ∈ almostFlatLogRegion r₁ r₂ (5 * Real.pi) N_init,
        |u_Γ w| ≤ r₁ / 2 + ε_init * Real.exp w.re := by
      intro w hw
      have hwg1 : w ∈ almostFlatLogRegion r_g_in r_g_out (-Real.pi) (N_init + 8) :=
        hsub_nba8 ⟨(Real.log_lt_log hrg_pos (by dsimp [r₁, x_P, r_box, r₀_nba]; nlinarith only [hCs_ge1, hrg_pos])).trans hw.1,
          hw.2.1.trans (Real.log_lt_log (by dsimp [r₂]; nlinarith only [hr₁_pos, hΩ₀_gt4])
            (by dsimp [r_out_nba, r₂]; nlinarith only [hr₁_pos, hΩ₀_gt4])),
          by linarith only [hw.2.2.1, Real.pi_pos],
          by have h6 : ((N_init + 6 : ℕ) : ℝ) = (N_init : ℝ) + 6 := by push_cast; ring
             rw [h6]; linarith only [hw.2.2.2, Real.pi_pos]⟩
      have hwg2 : w + logarithmicGraphStep ∈ almostFlatLogRegion r_g_in r_g_out (-Real.pi) (N_init + 8) :=
        hsub_nba8 ⟨by simpa [logarithmicGraphStep] using (Real.log_lt_log hrg_pos (by dsimp [r₁, x_P, r_box, r₀_nba]; nlinarith only [hCs_ge1, hrg_pos])).trans hw.1,
          by simpa [logarithmicGraphStep] using hw.2.1.trans (Real.log_lt_log (by dsimp [r₂]; nlinarith only [hr₁_pos, hΩ₀_gt4])
            (by dsimp [r_out_nba, r₂]; nlinarith only [hr₁_pos, hΩ₀_gt4])),
          by simp [logarithmicGraphStep]; linarith only [hw.2.2.1, Real.pi_pos],
          by simp [logarithmicGraphStep]; linarith only [hw.2.2.2, Real.pi_pos]⟩
      have h1 := abs_le.mp (hu_g_slab w hwg1)
      have h2 := abs_le.mp (hu_g_slab (w + logarithmicGraphStep) hwg2)
      have hsand := hsand_Γ w hw
      have hu_abs : |u_Γ w| ≤ M_u := abs_le.mpr ⟨by linarith only [h2.1, hsand.1], by linarith only [h1.2, hsand.2]⟩
      have hMu_half : M_u ≤ r₁ / 2 := by
        have h1' : r₀_nba < r₁ / 2 := by dsimp [r₁, x_P, r_box, r₀_nba]; nlinarith only [hCs_ge1, hrg_pos]
        linarith only [hMu_le_r0nba, h1']
      have hexp_pos : 0 ≤ ε_init * Real.exp w.re := by positivity
      linarith only [hu_abs, hMu_half, hexp_pos]
    obtain ⟨α_out, Ψ_out, u_out, hα_lo, hα_hi, hmg_out, hagree_out, _, _, _⟩ :=
      hThmII021 ctx hr₁_pos le_rfl (by dsimp [r₂]; nlinarith only [hr₁_pos])
        hr₂_le_Rout (by linarith only [hctx_aslab]) hmg_Γ hdec_Γ hht_Γ hpres_Γ hη_Γ
    -- Step 2g: Derive `False` via `cm1_thmIII24_barrier_graph_contradiction`!
    set z₀ : ℂ := spatialGraphProjection 0 1 (Y pstar)
    have hz₀_near : ‖z₀ - y₀‖ < (16 / 10 : ℝ) * r₀ := by linarith only [hp_rad, hr₀]
    have hz₀_ne : z₀ ≠ 0 := by
      intro hz0
      rw [hz0, zero_sub, norm_neg, hy₀] at hp_rad; linarith only [hp_rad, hr₀]
    obtain ⟨θ_c, hθc_dir, hθc_lo, hθc_hi⟩ := cm1_thmIII24_pick_inward_angle hz₀_ne α_out
    have hband_sub : cm1LogBand r₁ (ctx.Rf / Ω₁_out) (θ_c - Real.pi / 2) (θ_c + Real.pi / 2) ⊆
        almostFlatLogRegion r₁ (ctx.Rf / Ω₁_out) α_out 2 := fun w hw => by
      have h2pi : 2 * Real.pi * ((2 : ℕ) : ℝ) = 4 * Real.pi := by push_cast; ring
      exact ⟨hw.1, hw.2.1, by linarith only [hθc_lo, hw.2.2.1], by rw [h2pi]; linarith only [hθc_hi, hw.2.2.2]⟩
    let F : ℂ → Fin 3 → ℝ := fun z => surfaceCartesianEquiv (ctx.Q z : 𝔼) + Y pstar
    have hF_avoid : ∀ z ∈ ball (0 : ℂ) 1, ∀ m ∈ U, F z ≠ Y m := fun z hz m _ hEq => by
      have h1 : surfaceCartesianEquiv (ctx.Q z : 𝔼) = ctx.Y m := by
        rw [hctx_Y]; ext j
        have := congrFun hEq j; simp only [F, Pi.add_apply, Pi.sub_apply] at this ⊢; linarith only [this]
      exact ctx.avoid m z hz h1
    set r_s : ℝ := (r₁ + r₂) / 2
    have hr₁_lt_rs : r₁ < r_s := by dsimp [r_s, r₂]; nlinarith only [hr₁_pos, hΩ₀_gt4]
    have hrs_lt_r₂ : r_s < r₂ := by dsimp [r_s, r₂]; nlinarith only [hr₁_pos, hΩ₀_gt4]
    have hrs_pos : 0 < r_s := hr₁_pos.trans hr₁_lt_rs
    set z_start : ℂ := z₀ + (r_s : ℂ) * Complex.exp ((θ_c : ℂ) * I)
    have hzs_sub : z_start - z₀ = (r_s : ℂ) * Complex.exp ((θ_c : ℂ) * I) := by dsimp [z_start]; ring
    have hzs_norm : ‖z_start - z₀‖ = r_s := by
      rw [hzs_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrs_pos.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hzs_rot : (z_start - z₀) * Complex.exp (-((θ_c : ℂ) * I)) = (r_s : ℂ) := by
      rw [hzs_sub, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
    have hzs_log : cm1SectorLog θ_c (z_start - z₀) = (Real.log r_s : ℂ) + (θ_c : ℂ) * I := by
      unfold cm1SectorLog; rw [hzs_rot, ← Complex.ofReal_log hrs_pos.le]
    have hws_in_out : (Real.log r_s : ℂ) + (θ_c : ℂ) * I ∈ almostFlatLogRegion r₁ r₂ α_out 2 :=
      ⟨by simp [Real.log_lt_log hr₁_pos hr₁_lt_rs], by simp [Real.log_lt_log hrs_pos hrs_lt_r₂],
        by simp; linarith only [hθc_lo, Real.pi_pos], by simp; linarith only [hθc_hi, Real.pi_pos]⟩
    have hws_in_Γ : (Real.log r_s : ℂ) + (θ_c : ℂ) * I ∈ almostFlatLogRegion r₁ r₂ (5 * Real.pi) N_init :=
      ⟨hws_in_out.1, hws_in_out.2.1, by linarith only [hα_lo, hws_in_out.2.2.1],
        by linarith only [hα_hi, hws_in_out.2.2.2]⟩
    have hθc_Γ_lo : 5 * Real.pi < θ_c := by simpa using hws_in_Γ.2.2.1
    have hθc_Γ_hi : θ_c < 5 * Real.pi + 2 * Real.pi * (N_init : ℝ) := by simpa using hws_in_Γ.2.2.2
    have hws_in_8 : (Real.log r_s : ℂ) + (θ_c : ℂ) * I ∈ almostFlatLogRegion r_g_in r_g_out (-Real.pi) (N_init + 8) :=
      hsub_nba8 ⟨(Real.log_lt_log hrg_pos (by dsimp [r₁, x_P, r_box, r₀_nba]; nlinarith only [hCs_ge1, hrg_pos])).trans hws_in_Γ.1,
        hws_in_Γ.2.1.trans (Real.log_lt_log (by dsimp [r₂]; nlinarith only [hr₁_pos, hΩ₀_gt4])
          (by dsimp [r_out_nba, r₂]; nlinarith only [hr₁_pos, hΩ₀_gt4])),
        by linarith only [hws_in_Γ.2.2.1, Real.pi_pos],
        by have h6 : ((N_init + 6 : ℕ) : ℝ) = (N_init : ℝ) + 6 := by push_cast; ring
           rw [h6]; linarith only [hws_in_Γ.2.2.2, Real.pi_pos]⟩
    have hws2_in_8 : (Real.log r_s : ℂ) + (θ_c : ℂ) * I + logarithmicGraphStep ∈
        almostFlatLogRegion r_g_in r_g_out (-Real.pi) (N_init + 8) :=
      hsub_nba8 ⟨by simpa [logarithmicGraphStep] using (Real.log_lt_log hrg_pos (by dsimp [r₁, x_P, r_box, r₀_nba]; nlinarith only [hCs_ge1, hrg_pos])).trans hws_in_Γ.1,
        by simpa [logarithmicGraphStep] using hws_in_Γ.2.1.trans (Real.log_lt_log (by dsimp [r₂]; nlinarith only [hr₁_pos, hΩ₀_gt4])
          (by dsimp [r_out_nba, r₂]; nlinarith only [hr₁_pos, hΩ₀_gt4])),
        by simp [logarithmicGraphStep]; linarith only [hθc_Γ_lo, Real.pi_pos],
        by simp [logarithmicGraphStep]; linarith only [hθc_Γ_hi, Real.pi_pos]⟩
    have hzs_bet : u₁ z_start < u_out (cm1SectorLog θ_c (z_start - z₀)) + Y pstar 2 ∧
        u_out (cm1SectorLog θ_c (z_start - z₀)) + Y pstar 2 < u₂ z_start := by
      rw [hzs_log, (hagree_out _ hws_in_out).2]
      have hsand := hsand_Γ _ hws_in_Γ
      have hgr1 : Y_sh (Ψ_g ((Real.log r_s : ℂ) + (θ_c : ℂ) * I)) = logarithmicGraph u_g ((Real.log r_s : ℂ) + (θ_c : ℂ) * I) :=
        hmg_8.graph _ hws_in_8
      have hgr2 : Y_sh (Ψ_g ((Real.log r_s : ℂ) + (θ_c : ℂ) * I + logarithmicGraphStep)) =
          logarithmicGraph u_g ((Real.log r_s : ℂ) + (θ_c : ℂ) * I + logarithmicGraphStep) :=
        hmg_8.graph _ hws2_in_8
      have hexp1 : Complex.exp ((Real.log r_s : ℂ) + (θ_c : ℂ) * I) = z_start - z₀ := by
        rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hrs_pos, ← hzs_sub]
      have hexp2 : Complex.exp ((Real.log r_s : ℂ) + (θ_c : ℂ) * I + logarithmicGraphStep) = z_start - z₀ := by
        rw [Complex.exp_add, show Complex.exp logarithmicGraphStep = 1 by simp [logarithmicGraphStep], mul_one, hexp1]
      have hπ1 : spatialGraphProjection 0 1 (Y (Ψ_g ((Real.log r_s : ℂ) + (θ_c : ℂ) * I))) = z_start := by
        have h1 : spatialGraphProjection 0 1 (Y_sh (Ψ_g ((Real.log r_s : ℂ) + (θ_c : ℂ) * I))) = z_start - z₀ := by
          rw [hgr1, ← hexp1]; apply Complex.ext <;> simp [spatialGraphProjection, logarithmicGraph, Complex.equivRealProdCLM_symm_apply]
        have hsub : spatialGraphProjection 0 1 (Y_sh (Ψ_g ((Real.log r_s : ℂ) + (θ_c : ℂ) * I))) =
            spatialGraphProjection 0 1 (Y (Ψ_g ((Real.log r_s : ℂ) + (θ_c : ℂ) * I))) - z₀ := map_sub _ _ _
        rw [hsub] at h1; exact sub_left_inj.mp h1
      have hπ2 : spatialGraphProjection 0 1 (Y (Ψ_g ((Real.log r_s : ℂ) + (θ_c : ℂ) * I + logarithmicGraphStep))) = z_start := by
        have h1 : spatialGraphProjection 0 1 (Y_sh (Ψ_g ((Real.log r_s : ℂ) + (θ_c : ℂ) * I + logarithmicGraphStep))) = z_start - z₀ := by
          rw [hgr2, ← hexp2]; apply Complex.ext <;> simp [spatialGraphProjection, logarithmicGraph, Complex.equivRealProdCLM_symm_apply]
        have hsub : spatialGraphProjection 0 1 (Y_sh (Ψ_g ((Real.log r_s : ℂ) + (θ_c : ℂ) * I + logarithmicGraphStep))) =
            spatialGraphProjection 0 1 (Y (Ψ_g ((Real.log r_s : ℂ) + (θ_c : ℂ) * I + logarithmicGraphStep))) - z₀ := map_sub _ _ _
        rw [hsub] at h1; exact sub_left_inj.mp h1
      have hb1 := (hUloc_props _ (hΨ_loc _ hws2_in_8)).2.1
      have hb2 := (hUloc_props _ (hΨ_loc _ hws_in_8)).2.2.1
      rw [hπ2] at hb1; rw [hπ1] at hb2
      have hY2_1 : Y (Ψ_g ((Real.log r_s : ℂ) + (θ_c : ℂ) * I)) 2 - Y pstar 2 = u_g ((Real.log r_s : ℂ) + (θ_c : ℂ) * I) :=
        congrFun hgr1 2
      have hY2_2 : Y (Ψ_g ((Real.log r_s : ℂ) + (θ_c : ℂ) * I + logarithmicGraphStep)) 2 - Y pstar 2 =
          u_g ((Real.log r_s : ℂ) + (θ_c : ℂ) * I + logarithmicGraphStep) :=
        congrFun hgr2 2
      exact ⟨by linarith only [hb1, hY2_2, hsand.1], by linarith only [hb2, hY2_1, hsand.2]⟩
    have hr₁_lt_02 : r₁ < (2 / 10 : ℝ) * r₀ := by
      have hr_lt : r_out_nba < r₀ / 8 := hr_out_lt_d1s.trans_le (div_le_div_of_nonneg_left hr₀.le (by norm_num) hd₁_s)
      have h1 : r₁ < r_out_nba := by dsimp [r_out_nba, r₂]; nlinarith only [hr₁_pos, hΩ₀_gt4]
      linarith only [h1, hr_lt, hr₀]
    have hzs_in_B3 : z_start ∈ ball y₀ (3 * r₀) := by
      rw [mem_ball, dist_eq_norm]
      have htri := norm_add_le (z_start - z₀) (z₀ - y₀)
      rw [sub_add_sub_cancel, hzs_norm] at htri
      have hr2_lt : r₂ < r₀ := by
        have hr_lt : r_out_nba < r₀ / 8 := hr_out_lt_d1s.trans_le (div_le_div_of_nonneg_left hr₀.le (by norm_num) hd₁_s)
        dsimp [r_out_nba] at hr_lt; linarith only [hr_lt, hr₀]
      linarith only [htri, hrs_lt_r₂, hr2_lt, hp_rad, hr₀]
    obtain ⟨p₁, hp₁, p₂, hp₂, hjoin_p⟩ := hjoin
    exact cm1_thmIII24_barrier_graph_contradiction embedded hr₀ hy₀
      (fun w hw => let hs := hσ_spec w hw; ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1⟩)
      hp₁ hp₂ hjoin_p
      hF_avoid hz₀_near hr₁_pos hr₁_lt_02 hRout_ge15 hθc_dir
      (Ψ_d := fun w => (Ψ_out w : ℂ)) (u_d := fun w => u_out w + Y pstar 2)
      (fun w _ => barrierRegularLocus_inside ctx.Q (Ψ_out w).2)
      (fun w hw => by
        have hgr : regularLocusCartesian ctx.Q (Ψ_out w) = logarithmicGraph u_out w := hmg_out.graph w (hband_sub hw)
        dsimp only [F]; change regularLocusCartesian ctx.Q (Ψ_out w) + Y pstar = _
        rw [hgr]; ext j; fin_cases j <;>
          simp [logarithmicGraph, z₀, spatialGraphProjection, Complex.equivRealProdCLM_symm_apply] <;> ring)
      (fun w hw => ((hmg_out.smooth w (hband_sub hw)).add contDiffAt_const).continuousAt.continuousWithinAt)
      hzs_in_B3 (by rw [hzs_norm]; linarith only [hrs_lt_r₂, hr₂_le_Rout])
      (by rw [hzs_rot, ofReal_re]; exact hr₁_lt_rs) hzs_bet
  -- Step 3: Non-verticality on `K_cyl` implies `InjOn (π ∘ Y) K_cyl`, hence `InjOn (π ∘ Y) K`!
  have hU_comp : IsCompact (closure U) := by
    obtain ⟨D_U, _⟩ := hU_disk
    have hc : IsCompact (univ : Set (closedBall (0 : ℂ) 1)) :=
      isCompact_iff_isCompact_univ.mp (isCompact_closedBall (0 : ℂ) 1)
    have himg : IsCompact (Subtype.val '' (D_U '' (univ : Set (closedBall (0 : ℂ) 1)))) :=
      (hc.image D_U.continuous).image continuous_subtype_val
    have heq : Subtype.val '' (D_U '' (univ : Set (closedBall (0 : ℂ) 1))) = closure U := by
      ext m; constructor
      · rintro ⟨⟨_, hm⟩, _, rfl⟩; exact hm
      · intro hm; exact ⟨⟨m, hm⟩, ⟨D_U.symm ⟨m, hm⟩, trivial, D_U.apply_symm_apply _⟩, rfl⟩
    rwa [heq] at himg
  have hKcyl_inj := cm1_thmIII24_nonvertical_implies_inj embedded regular hU_open hU_comp
    hd₁_ge8 hd₂_pos hd₂_le_tenth hr₀ hy₀ hU_fr hσ₁_cont hσ₂_cont hσ_spec
    hmeet₁ hmeet₂ hqU hq_dist hq_lo hq_hi hKcyl_nonvert
  exact ⟨hKcyl_inj.mono hK_sub_Kcyl, fun p hp => hKcyl_nonvert p (hK_sub_Kcyl hp)⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm1_theorem_III_2_4_of_inputs
