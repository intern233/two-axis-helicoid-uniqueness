import TwoAxisHelicoid.CM1ThmIII24Aux
import TwoAxisHelicoid.CM1PropI016
import TwoAxisHelicoid.MinimalSurfaceGenericRadii

/-!
# Node H2 Bridge: Shifted Generic Disks & Global-Avoid Pushoff Package for CM I Theorem III.2.4

Provides two unconditional geometric bridges for `CM1TheoremIII24Statement`:

1. `cm1_thmIII24_shifted_generic_disks`: from any vertical point `p* ∈ K_cyl` under the hypotheses
   of `CM1TheoremIII24Statement` (`d₁ ≥ 20`, `0 < d₂ ≤ 1 / 10`), translates `Y` to `Y_sh m = Y m - Y p*`
   and extracts via `thin_slab_transverse_subball_closed_disk_generic`:
   * a global generic transverse closed sub-disk `U_S ⊆ U` at `R_S ∈ ((d₁ - 9) * r₀, (d₁ - 8) * r₀)`
     (with global transversality for ALL `q : M`);
   * a local generic transverse closed sub-disk `U_loc ⊆ U_S` at `R_loc ∈ ((11/10) * r₀, (12/10) * r₀)`
     confined strictly between `u₁` and `u₂` and inside the razor-thin slab `|Y_sh m 2| < 14 * d₂ * r₀`
     (`≤ 14 * d₂ * r₀` on `closure U_loc`).
2. `cm1_thmIII24_global_avoid_pushoff_disk`: global-avoid counterpart (`S_disk = range (X)`) of
   `cm1_pushoff_disk_with_escape_and_channel`, producing an unconditionally immersed F6 Morrey disk
   `Q` avoiding ALL of `Y '' M` (not only `U_S`, so avoiding `σ₁`, `σ₂`, and `γ_conn` even if they
   lie in another component of `U ∩ B_{R_S}`).
3. `cm1_thmIII24_global_avoid_spacer_package`: packages (2) + `cm1_prop_I016_initial_multigraph` into
   a `ctx : CM1SpacerDiskContext M` avoiding ALL of `Y '' M`, ready for `CM1SpacerThmII021`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Function Filter MeasureTheory Metric Topology Manifold Bundle InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
  DifferentialGeometry.Topology
open scoped Topology ContDiff Manifold TwoAxisHelicoid.PlateauOperators RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ## 1. Shifted generic transverse sub-disk `U_S` and local thin-slab sub-disk `U_loc` -/

/-- Translates `Y` by `Y p*` and extracts both the large generic transverse sub-disk `U_S ⊆ U`
at `R_S ∈ ((d₁ - 9) * r₀, (d₁ - 8) * r₀)` and the local thin-slab sub-disk `U_loc ⊆ U_S` at
`R_loc ∈ ((11 / 10) * r₀, (12 / 10) * r₀)` trapped strictly between `u₁` and `u₂`. -/
theorem cm1_thmIII24_shifted_generic_disks
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (embedded : IsClosedEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {U : Set M} (hU_open : IsOpen U)
    (hU_disk : ∃ D : closedBall (0 : ℂ) 1 ≃ₜ closure U, ∀ z, z.1 ∈ ball (0 : ℂ) 1 ↔ (D z).1 ∈ U)
    {d₁ d₂ r₀ : ℝ} (hd₁ : 20 ≤ d₁) (_hd₂ : 0 < d₂) (hd₂_le : d₂ ≤ 1 / 10) (hr₀ : 0 < r₀)
    {y₀ : ℂ} (hy₀ : ‖y₀‖ = 5 * r₀)
    (hU_fr : ∀ q ∈ frontier U, d₁ * r₀ ≤ dist (coordinateToEuclidean (Y q)) 0)
    {σ₁ σ₂ : ℂ → M} {u₁ u₂ : ℂ → ℝ}
    (hσ₁_cont : ContinuousOn σ₁ (ball y₀ (3 * r₀)))
    (hσ₂_cont : ContinuousOn σ₂ (ball y₀ (3 * r₀)))
    (hσ_spec : ∀ w ∈ ball y₀ (3 * r₀),
      σ₁ w ∈ U ∧ σ₂ w ∈ U ∧
      Y (σ₁ w) = euclideanGraph u₁ w ∧ Y (σ₂ w) = euclideanGraph u₂ w ∧
      u₁ w < u₂ w ∧
      ContDiffAt ℝ ∞ u₁ w ∧ ContDiffAt ℝ ∞ u₂ w ∧
      ‖fderiv ℝ u₁ w‖ ≤ d₂ ∧ ‖fderiv ℝ u₂ w‖ ≤ d₂)
    (hu_bd : ∀ w ∈ ball y₀ (3 * r₀), |u₁ w| < 7 * d₂ * r₀ ∧ |u₂ w| < 7 * d₂ * r₀)
    {pstar : M} (hpU : pstar ∈ U)
    (hp_rad : ‖spatialGraphProjection 0 1 (Y pstar) - y₀‖ < (3 / 2 : ℝ) * r₀)
    (hp_lo : u₁ (spatialGraphProjection 0 1 (Y pstar)) < Y pstar 2)
    (hp_hi : Y pstar 2 < u₂ (spatialGraphProjection 0 1 (Y pstar))) :
    let Y_sh : M → Fin 3 → ℝ := fun m => Y m - Y pstar
    IsClosedEmbedding Y_sh ∧
    (∀ q, RegularImmersionChart Y_sh (chartAt ℂ q)) ∧
    (∀ q, coordinateMeanCurvature (Y_sh ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0) ∧
    Y_sh pstar = 0 ∧
    (∀ q, fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y_sh) ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) =
      fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y) ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)) ∧
    ∃ (R_S : ℝ) (U_S : Set M),
      R_S ∈ Ioo ((d₁ - 9) * r₀) ((d₁ - 8) * r₀) ∧
      (∀ q : M, dist (coordinateToEuclidean (Y_sh q)) (0 : 𝔼) = R_S →
        ∃ b : M, q ∈ (chartAt ℂ b).source ∧ ∃ v : ℂ,
          ⟪coordinateToEuclidean (fderiv ℝ (Y_sh ∘ (chartAt ℂ b).symm) ((chartAt ℂ b) q) v),
            (0 : 𝔼) - coordinateToEuclidean (Y_sh q)⟫ ≠ 0) ∧
      IsOpen U_S ∧ pstar ∈ U_S ∧ closure U_S ⊆ U ∧ IsCompact (closure U_S) ∧
      MapsTo (coordinateToEuclidean ∘ Y_sh) U_S (ball (0 : 𝔼) R_S) ∧
      (∀ q ∈ frontier U_S, coordinateToEuclidean (Y_sh q) ∈ sphere (0 : 𝔼) R_S) ∧
      (∃ D_S : closedBall (0 : ℂ) 1 ≃ₜ closure U_S, ∀ z, z.1 ∈ ball (0 : ℂ) 1 ↔ (D_S z).1 ∈ U_S) ∧
      ∃ (R_loc : ℝ) (U_loc : Set M),
        R_loc ∈ Ioo ((11 / 10 : ℝ) * r₀) ((12 / 10 : ℝ) * r₀) ∧
        IsOpen U_loc ∧ pstar ∈ U_loc ∧ closure U_loc ⊆ U_S ∧ IsCompact (closure U_loc) ∧
        MapsTo (coordinateToEuclidean ∘ Y_sh) U_loc (ball (0 : 𝔼) R_loc) ∧
        (∀ q ∈ frontier U_loc, coordinateToEuclidean (Y_sh q) ∈ sphere (0 : 𝔼) R_loc) ∧
        (∃ D_loc : closedBall (0 : ℂ) 1 ≃ₜ closure U_loc,
          ∀ z, z.1 ∈ ball (0 : ℂ) 1 ↔ (D_loc z).1 ∈ U_loc) ∧
        (∀ m ∈ U_loc,
          ‖spatialGraphProjection 0 1 (Y m) - y₀‖ < 3 * r₀ ∧
          u₁ (spatialGraphProjection 0 1 (Y m)) < Y m 2 ∧
          Y m 2 < u₂ (spatialGraphProjection 0 1 (Y m)) ∧
          |Y_sh m 2| < 14 * d₂ * r₀) ∧
        (∀ m ∈ closure U_loc, |Y_sh m 2| ≤ 14 * d₂ * r₀) := by
  intro Y_sh
  have instSC : SecondCountableTopology M := embedded.isEmbedding.secondCountableTopology
  have instLC : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace ℂ M
  -- 1. Basic invariance of `Y_sh m = Y m - Y pstar`
  have hYsh_dil : Y_sh = fun q => (1 : ℝ) • (Y q - Y pstar) := by funext q; simp [Y_sh]
  have hYsh_emb : IsClosedEmbedding Y_sh := (Homeomorph.subRight (Y pstar)).isClosedEmbedding.comp embedded
  have hYsh_reg : ∀ q, RegularImmersionChart Y_sh (chartAt ℂ q) := fun q => by
    rw [hYsh_dil]; exact regular_chart_positive_dilation (regular q) zero_lt_one (Y pstar)
  have hYsh_min : ∀ q, coordinateMeanCurvature (Y_sh ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0 := fun q => by
    have hcomp : Y_sh ∘ (chartAt ℂ q).symm = fun w => (1 : ℝ) • ((Y ∘ (chartAt ℂ q).symm) w - Y pstar) := by
      funext w; simp [Y_sh]
    rw [hcomp]; exact coordinate_minimal_dilation_translation one_ne_zero (Y pstar) (minimal q)
  have hYsh_p0 : Y_sh pstar = 0 := sub_self _
  have hYsh_fd : ∀ q, fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y_sh) ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) =
      fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y) ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) := fun q => by
    have hfun : (spatialGraphProjection 0 1 ∘ Y_sh) ∘ (chartAt ℂ q).symm =
        fun w => ((spatialGraphProjection 0 1 ∘ Y) ∘ (chartAt ℂ q).symm) w - spatialGraphProjection 0 1 (Y pstar) := by
      funext w; change spatialGraphProjection 0 1 (Y ((chartAt ℂ q).symm w) - Y pstar) = _; rw [map_sub]; rfl
    rw [hfun, fderiv_sub_const]
  -- 2. Bound `‖coordinateToEuclidean (Y pstar)‖ < 7 * r₀`
  have hp_in_ball3 : spatialGraphProjection 0 1 (Y pstar) ∈ ball y₀ (3 * r₀) := by
    rw [mem_ball, dist_eq_norm]; linarith only [hp_rad, hr₀]
  have hp_z_abs : |Y pstar 2| < 7 * d₂ * r₀ := by
    have hb := hu_bd _ hp_in_ball3
    rw [abs_lt]; constructor
    · linarith only [(abs_lt.mp hb.1).1, hp_lo]
    · linarith only [(abs_lt.mp hb.2).2, hp_hi]
  have hp_norm_lt7 : ‖coordinateToEuclidean (Y pstar)‖ < 7 * r₀ := by
    have hproj_norm : ‖spatialGraphProjection 0 1 (Y pstar)‖ < (13 / 2 : ℝ) * r₀ := by
      have htri := norm_add_le (spatialGraphProjection 0 1 (Y pstar) - y₀) y₀
      rw [sub_add_cancel, hy₀] at htri; linarith only [htri, hp_rad]
    have hsq : ‖coordinateToEuclidean (Y pstar)‖ ^ 2 =
        ‖spatialGraphProjection 0 1 (Y pstar)‖ ^ 2 + (Y pstar 2) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, coordinateToEuclidean_apply, EuclideanSpace.inner_toLp_toLp,
        star_trivial, Complex.sq_norm, Complex.normSq_apply]
      have hre : (spatialGraphProjection 0 1 (Y pstar)).re = Y pstar 0 := by
        simp [spatialGraphProjection, Complex.equivRealProdCLM_symm_apply]
      have him : (spatialGraphProjection 0 1 (Y pstar)).im = Y pstar 1 := by
        simp [spatialGraphProjection, Complex.equivRealProdCLM_symm_apply]
      simp only [dotProduct, Fin.sum_univ_three, hre, him]
      ring
    have hz_small : |Y pstar 2| < (7 / 10 : ℝ) * r₀ := by nlinarith only [hp_z_abs, hd₂_le, hr₀]
    have hsq_lt : ‖coordinateToEuclidean (Y pstar)‖ ^ 2 < (7 * r₀) ^ 2 := by
      rw [hsq, ← sq_abs (Y pstar 2)]
      nlinarith only [hproj_norm, hz_small, norm_nonneg (spatialGraphProjection 0 1 (Y pstar)),
        abs_nonneg (Y pstar 2), hr₀]
    nlinarith only [hsq_lt, norm_nonneg (coordinateToEuclidean (Y pstar)), hr₀]
  -- 3. Large generic transverse sub-disk `U_S` at `R_S ∈ ((d₁ - 9) * r₀, (d₁ - 8) * r₀)`
  obtain ⟨D_U, hDU⟩ := hU_disk
  have hfr_sh : ∀ q ∈ frontier U, (d₁ - 8) * r₀ < dist (coordinateToEuclidean (Y_sh q)) (0 : 𝔼) := by
    intro q hq
    have h1 := hU_fr q hq
    rw [dist_zero_right] at h1 ⊢
    have htri := norm_add_le (coordinateToEuclidean (Y_sh q)) (coordinateToEuclidean (Y pstar))
    have hsum : coordinateToEuclidean (Y_sh q) + coordinateToEuclidean (Y pstar) =
        coordinateToEuclidean (Y q) := by
      rw [← map_add]; congr 1; ext j; simp [Y_sh]
    rw [hsum] at htri; linarith only [h1, htri, hp_norm_lt7, hr₀]
  obtain ⟨R_S, hRS_Ioo, hRS_trans, hRS_comp⟩ :=
    @thin_slab_transverse_subball_closed_disk_generic M _ _ instSC _ Y_sh
      hYsh_emb.continuous hYsh_reg hYsh_min U hU_open D_U hDU (0 : 𝔼)
      ((d₁ - 9) * r₀) ((d₁ - 8) * r₀) (by nlinarith only [hd₁, hr₀]) (by linarith only [hr₀]) hfr_sh
  have hRS_pos : 0 < R_S := lt_trans (by nlinarith only [hd₁, hr₀]) hRS_Ioo.1
  have hp_ball_S : coordinateToEuclidean (Y_sh pstar) ∈ ball (0 : 𝔼) R_S := by
    rw [hYsh_p0, map_zero]; exact mem_ball_self hRS_pos
  set U_S : Set M := connectedComponentIn (U ∩ (coordinateToEuclidean ∘ Y_sh) ⁻¹' ball (0 : 𝔼) R_S) pstar
  obtain ⟨hUS_open, hp_US, hUS_cl_sub, hUS_comp, hUS_maps, hUS_fr, ⟨D_S, hDS⟩⟩ :=
    hRS_comp pstar hpU hp_ball_S
  -- 4. Local generic transverse thin-slab sub-disk `U_loc ⊆ U_S` at `R_loc ∈ ((11/10) r₀, (12/10) r₀)`
  have hfr_loc : ∀ q ∈ frontier U_S, (12 / 10 : ℝ) * r₀ < dist (coordinateToEuclidean (Y_sh q)) (0 : 𝔼) := by
    intro q hq
    have hs := mem_sphere.mp (hUS_fr q hq)
    rw [hs]; nlinarith only [hRS_Ioo.1, hd₁, hr₀]
  obtain ⟨R_loc, hRloc_Ioo, _, hRloc_comp⟩ :=
    @thin_slab_transverse_subball_closed_disk_generic M _ _ instSC _ Y_sh
      hYsh_emb.continuous hYsh_reg hYsh_min U_S hUS_open D_S hDS (0 : 𝔼)
      ((11 / 10 : ℝ) * r₀) ((12 / 10 : ℝ) * r₀) (by positivity) (by linarith only [hr₀]) hfr_loc
  have hRloc_pos : 0 < R_loc := lt_trans (by positivity) hRloc_Ioo.1
  have hp_ball_loc : coordinateToEuclidean (Y_sh pstar) ∈ ball (0 : 𝔼) R_loc := by
    rw [hYsh_p0, map_zero]; exact mem_ball_self hRloc_pos
  set U_loc : Set M := connectedComponentIn (U_S ∩ (coordinateToEuclidean ∘ Y_sh) ⁻¹' ball (0 : 𝔼) R_loc) pstar
  obtain ⟨hUloc_open, hp_Uloc, hUloc_cl_sub, hUloc_comp, hUloc_maps, hUloc_fr, ⟨D_loc, hDloc⟩⟩ :=
    hRloc_comp pstar hp_US hp_ball_loc
  -- 5. Confine `U_loc` strictly between `u₁` and `u₂` (hence `|Y_sh m 2| < 14 * d₂ * r₀`)
  have hUloc_rad : ∀ m ∈ U_loc, ‖spatialGraphProjection 0 1 (Y m) - y₀‖ < 3 * r₀ := by
    intro m hm
    have hball : ‖coordinateToEuclidean (Y_sh m)‖ < R_loc := by
      simpa [mem_ball, dist_zero_right] using hUloc_maps hm
    have hproj : ‖spatialGraphProjection 0 1 (Y m) - spatialGraphProjection 0 1 (Y pstar)‖ ≤
        ‖coordinateToEuclidean (Y_sh m)‖ := by
      have h1 := horizontal_complex_projection_norm_le (Y_sh m)
      have heq : spatialGraphProjection 0 1 (Y_sh m) =
          spatialGraphProjection 0 1 (Y m) - spatialGraphProjection 0 1 (Y pstar) := map_sub _ _ _
      rwa [heq] at h1
    have htri := norm_add_le (spatialGraphProjection 0 1 (Y m) - spatialGraphProjection 0 1 (Y pstar))
      (spatialGraphProjection 0 1 (Y pstar) - y₀)
    rw [sub_add_sub_cancel] at htri
    linarith only [htri, hproj, hball, hRloc_Ioo.2, hp_rad, hr₀]
  have hS1_open : IsOpen (σ₁ '' ball y₀ (3 * r₀)) :=
    thinSlab_smooth_graph_image_isOpen embedded regular hσ₁_cont
      (fun w hw => ⟨(hσ_spec w hw).2.2.1, (hσ_spec w hw).2.2.2.2.2.1⟩)
  have hS2_open : IsOpen (σ₂ '' ball y₀ (3 * r₀)) :=
    thinSlab_smooth_graph_image_isOpen embedded regular hσ₂_cont
      (fun w hw => ⟨(hσ_spec w hw).2.2.2.1, (hσ_spec w hw).2.2.2.2.2.2.1⟩)
  have hUloc_conn : IsPreconnected U_loc := isPreconnected_connectedComponentIn
  have hUloc_no_hit : ∀ (σ : ℂ → M) (u : ℂ → ℝ),
      IsOpen (σ '' ball y₀ (3 * r₀)) →
      (∀ w ∈ ball y₀ (3 * r₀), Y (σ w) = euclideanGraph u w ∧ ContDiffAt ℝ ∞ u w) →
      Y pstar 2 ≠ u (spatialGraphProjection 0 1 (Y pstar)) →
      ∀ m ∈ U_loc, Y m 2 ≠ u (spatialGraphProjection 0 1 (Y m)) := by
    intro σ u hS_open hspec hp_ne m hm heq
    have hmw : spatialGraphProjection 0 1 (Y m) ∈ ball y₀ (3 * r₀) := by
      rw [mem_ball, dist_eq_norm]; exact hUloc_rad m hm
    have hm_eq : m = σ (spatialGraphProjection 0 1 (Y m)) := embedded.injective (by
      rw [(hspec _ hmw).1]; ext j; fin_cases j
      · simp [euclideanGraph, spatialGraphProjection, Complex.equivRealProdCLM_symm_apply]
      · simp [euclideanGraph, spatialGraphProjection, Complex.equivRealProdCLM_symm_apply]
      · simpa [euclideanGraph] using heq)
    have hV_open : IsOpen (U_loc \ (σ '' ball y₀ (3 * r₀))) := by
      rw [isOpen_iff_forall_mem_open]
      intro x hx
      have hxw : spatialGraphProjection 0 1 (Y x) ∈ ball y₀ (3 * r₀) := by
        rw [mem_ball, dist_eq_norm]; exact hUloc_rad x hx.1
      have hne_x : Y x 2 ≠ u (spatialGraphProjection 0 1 (Y x)) := fun heqx => hx.2
        ⟨spatialGraphProjection 0 1 (Y x), hxw, (embedded.injective (by
          rw [(hspec _ hxw).1]; ext j; fin_cases j
          · simp [euclideanGraph, spatialGraphProjection, Complex.equivRealProdCLM_symm_apply]
          · simp [euclideanGraph, spatialGraphProjection, Complex.equivRealProdCLM_symm_apply]
          · simpa [euclideanGraph] using heqx)).symm⟩
      have hπY_c : Continuous (spatialGraphProjection 0 1 ∘ Y) :=
        (spatialGraphProjection 0 1).continuous.comp embedded.continuous
      have hY2_c : Continuous (fun z : M => Y z 2) := (continuous_apply 2).comp embedded.continuous
      have hu_c : ContinuousOn u (ball y₀ (3 * r₀)) := fun z hz => (hspec z hz).2.continuousAt.continuousWithinAt
      have hu_at : ContinuousAt (fun z => u (spatialGraphProjection 0 1 (Y z))) x :=
        (hu_c.continuousAt (isOpen_ball.mem_nhds hxw)).comp (f := spatialGraphProjection 0 1 ∘ Y) hπY_c.continuousAt
      have hne_nhds : {z : M | Y z 2 ≠ u (spatialGraphProjection 0 1 (Y z))} ∈ 𝓝 x :=
        (isClosed_diagonal.isOpen_compl.mem_nhds hne_x) |> (hY2_c.continuousAt.prodMk hu_at).preimage_mem_nhds
      have hnhds := Filter.inter_mem (hUloc_open.mem_nhds hx.1) hne_nhds
      obtain ⟨O, hO_sub, hO_open, hxO⟩ := _root_.mem_nhds_iff.mp hnhds
      refine ⟨O, fun z hz => ⟨(hO_sub hz).1, ?_⟩, hO_open, hxO⟩
      rintro ⟨w, hw, rfl⟩
      have h1 : Y (σ w) 2 = u w := by rw [(hspec w hw).1]; rfl
      have h2 : spatialGraphProjection 0 1 (Y (σ w)) = w := by
        rw [(hspec w hw).1]; apply Complex.ext <;>
          simp [euclideanGraph, spatialGraphProjection, Complex.equivRealProdCLM_symm_apply]
      exact (hO_sub hz).2 (by rw [h2]; exact h1)
    have hp_in_V : pstar ∈ U_loc \ (σ '' ball y₀ (3 * r₀)) := ⟨hp_Uloc, by
      rintro ⟨w, hw, heqw⟩
      have h1 : Y (σ w) 2 = u w := by rw [(hspec w hw).1]; rfl
      have h2 : spatialGraphProjection 0 1 (Y (σ w)) = w := by
        rw [(hspec w hw).1]; apply Complex.ext <;>
          simp [euclideanGraph, spatialGraphProjection, Complex.equivRealProdCLM_symm_apply]
      rw [heqw] at h1 h2; exact hp_ne (by rw [h2]; exact h1)⟩
    obtain ⟨z, _, hz1, hz2⟩ := hUloc_conn (σ '' ball y₀ (3 * r₀)) (U_loc \ (σ '' ball y₀ (3 * r₀)))
      hS_open hV_open (fun x hx => by by_cases h : x ∈ σ '' ball y₀ (3 * r₀); exact Or.inl h; exact Or.inr ⟨hx, h⟩)
      ⟨m, hm, ⟨spatialGraphProjection 0 1 (Y m), hmw, hm_eq.symm⟩⟩ ⟨pstar, hp_Uloc, hp_in_V⟩
    exact hz2.2 hz1
  have hUloc_disj1 : ∀ m ∈ U_loc, Y m 2 ≠ u₁ (spatialGraphProjection 0 1 (Y m)) :=
    hUloc_no_hit σ₁ u₁ hS1_open (fun w hw => ⟨(hσ_spec w hw).2.2.1, (hσ_spec w hw).2.2.2.2.2.1⟩) (ne_of_gt hp_lo)
  have hUloc_disj2 : ∀ m ∈ U_loc, Y m 2 ≠ u₂ (spatialGraphProjection 0 1 (Y m)) :=
    hUloc_no_hit σ₂ u₂ hS2_open (fun w hw => ⟨(hσ_spec w hw).2.2.2.1, (hσ_spec w hw).2.2.2.2.2.2.1⟩) (ne_of_lt hp_hi)
  have hUloc_bet : ∀ m ∈ U_loc,
      u₁ (spatialGraphProjection 0 1 (Y m)) < Y m 2 ∧ Y m 2 < u₂ (spatialGraphProjection 0 1 (Y m)) := by
    have hπY_c : Continuous (spatialGraphProjection 0 1 ∘ Y) :=
      (spatialGraphProjection 0 1).continuous.comp embedded.continuous
    have hY2_c : Continuous (fun z : M => Y z 2) := (continuous_apply 2).comp embedded.continuous
    have hu1_c : ContinuousOn u₁ (ball y₀ (3 * r₀)) := fun z hz => (hσ_spec z hz).2.2.2.2.2.1.continuousAt.continuousWithinAt
    have hu2_c : ContinuousOn u₂ (ball y₀ (3 * r₀)) := fun z hz => (hσ_spec z hz).2.2.2.2.2.2.1.continuousAt.continuousWithinAt
    let f1 : M → ℝ := fun z => Y z 2 - u₁ (spatialGraphProjection 0 1 (Y z))
    let f2 : M → ℝ := fun z => u₂ (spatialGraphProjection 0 1 (Y z)) - Y z 2
    have hf1_c : ContinuousOn f1 U_loc := fun z hz =>
      (hY2_c.continuousAt.sub ((hu1_c.continuousAt (isOpen_ball.mem_nhds
        (by rw [mem_ball, dist_eq_norm]; exact hUloc_rad z hz))).comp
        (f := spatialGraphProjection 0 1 ∘ Y) hπY_c.continuousAt)).continuousWithinAt
    have hf2_c : ContinuousOn f2 U_loc := fun z hz =>
      (((hu2_c.continuousAt (isOpen_ball.mem_nhds
        (by rw [mem_ball, dist_eq_norm]; exact hUloc_rad z hz))).comp
        (f := spatialGraphProjection 0 1 ∘ Y) hπY_c.continuousAt).sub hY2_c.continuousAt).continuousWithinAt
    intro m hm
    constructor
    · by_contra hle; push Not at hle
      have hlt : f1 m < 0 := lt_of_le_of_ne (sub_nonpos.mpr hle) (sub_ne_zero.mpr (hUloc_disj1 m hm))
      have h0_mem : (0 : ℝ) ∈ f1 '' U_loc :=
        (hUloc_conn.image f1 hf1_c).Icc_subset ⟨m, hm, rfl⟩ ⟨pstar, hp_Uloc, rfl⟩ ⟨hlt.le, by dsimp [f1]; linarith only [hp_lo]⟩
      obtain ⟨z, hz, hz0⟩ := h0_mem
      exact hUloc_disj1 z hz (sub_eq_zero.mp hz0)
    · by_contra hle; push Not at hle
      have hlt : f2 m < 0 := lt_of_le_of_ne (sub_nonpos.mpr hle) (sub_ne_zero.mpr (hUloc_disj2 m hm).symm)
      have h0_mem : (0 : ℝ) ∈ f2 '' U_loc :=
        (hUloc_conn.image f2 hf2_c).Icc_subset ⟨m, hm, rfl⟩ ⟨pstar, hp_Uloc, rfl⟩ ⟨hlt.le, by dsimp [f2]; linarith only [hp_hi]⟩
      obtain ⟨z, hz, hz0⟩ := h0_mem
      exact hUloc_disj2 z hz (sub_eq_zero.mp hz0).symm
  have hUloc_slab : ∀ m ∈ U_loc, |Y_sh m 2| < 14 * d₂ * r₀ := fun m hm => by
    have hmw : spatialGraphProjection 0 1 (Y m) ∈ ball y₀ (3 * r₀) := by
      rw [mem_ball, dist_eq_norm]; exact hUloc_rad m hm
    have hb := hu_bd _ hmw
    have hbet := hUloc_bet m hm
    have hm_abs : |Y m 2| < 7 * d₂ * r₀ := by
      rw [abs_lt]; exact ⟨by linarith only [(abs_lt.mp hb.1).1, hbet.1], by linarith only [(abs_lt.mp hb.2).2, hbet.2]⟩
    change |Y m 2 - Y pstar 2| < 14 * d₂ * r₀
    have htri := abs_sub (Y m 2) (Y pstar 2)
    linarith only [htri, hm_abs, hp_z_abs]
  have hUloc_cl_slab : ∀ m ∈ closure U_loc, |Y_sh m 2| ≤ 14 * d₂ * r₀ := by
    have hclosed : IsClosed {m : M | |Y_sh m 2| ≤ 14 * d₂ * r₀} :=
      isClosed_le ((continuous_apply 2).comp hYsh_emb.continuous).abs continuous_const
    exact closure_minimal (fun m hm => (hUloc_slab m hm).le) hclosed
  exact ⟨hYsh_emb, hYsh_reg, hYsh_min, hYsh_p0, hYsh_fd,
    R_S, U_S, hRS_Ioo, hRS_trans, hUS_open, hp_US, hUS_cl_sub, hUS_comp, hUS_maps, hUS_fr, ⟨D_S, hDS⟩,
    R_loc, U_loc, hRloc_Ioo, hUloc_open, hp_Uloc, hUloc_cl_sub, hUloc_comp, hUloc_maps, hUloc_fr, ⟨D_loc, hDloc⟩,
    fun m hm => ⟨hUloc_rad m hm, (hUloc_bet m hm).1, (hUloc_bet m hm).2, hUloc_slab m hm⟩,
    hUloc_cl_slab⟩

/-! ## 2. Global-avoid F6 push-off disk & spacer package (`S_disk = range X`) -/

private lemma cm1_thmIII24_periodic_shift_int {f : ℝ → ℝ} (hper : ∀ t, f (t + 1) = f t + 1)
    (t : ℝ) (k : ℤ) : f (t + (k : ℝ)) = f t + (k : ℝ) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    push_cast at ih ⊢
    rw [show t + ((n : ℝ) + 1) = (t + (n : ℝ)) + 1 by ring, hper, ih]; ring
  | pred n ih =>
    push_cast at ih ⊢
    have h1 := hper (t - (n : ℝ) - 1)
    have h2 : t - (n : ℝ) - 1 + 1 = t + (-(n : ℝ)) := by ring
    rw [h2] at h1
    have h3 : t + (-(n : ℝ) - 1) = t - (n : ℝ) - 1 := by ring
    rw [h3]; linarith

private lemma cm1_thmIII24_periodic_shift_surj {f : ℝ → ℝ} (hcont : Continuous f)
    (hper : ∀ t, f (t + 1) = f t + 1) (y : ℝ) : ∃ a : ℝ, f a = y := by
  let k : ℤ := ⌊y - f 0⌋
  have hk_le : f (k : ℝ) ≤ y := by
    have h1 := cm1_thmIII24_periodic_shift_int hper 0 k
    rw [zero_add] at h1; linarith [Int.floor_le (y - f 0)]
  have hk_ge : y ≤ f ((k : ℝ) + 1) := by
    have h1 := cm1_thmIII24_periodic_shift_int hper 0 (k + 1)
    rw [zero_add] at h1; push_cast at h1; linarith [Int.lt_floor_add_one (y - f 0)]
  obtain ⟨a, -, ha⟩ := intermediate_value_Icc (by linarith : (k : ℝ) ≤ (k : ℝ) + 1)
    hcont.continuousOn ⟨hk_le, hk_ge⟩
  exact ⟨a, ha⟩

private lemma cm1_thmIII24_sphere_trav {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) (a : ℝ) :
    ∃ t ∈ Ico a (a + 1), (complexCircleTraversal t : ℂ) = z := by
  let t₀ : ℝ := Complex.arg z / (2 * Real.pi)
  let k : ℤ := ⌊t₀ - a⌋
  refine ⟨t₀ - (k : ℝ), ⟨by linarith [Int.floor_le (t₀ - a)], by linarith [Int.lt_floor_add_one (t₀ - a)]⟩, ?_⟩
  change circleMap 0 1 (2 * Real.pi * (t₀ - (k : ℝ))) = z
  simp only [circleMap, zero_add, Complex.ofReal_one, one_mul]
  have hexp_eq : ((2 * Real.pi * (t₀ - (k : ℝ)) : ℝ) : ℂ) * I =
      ((Complex.arg z : ℂ) * I) - ((k : ℂ) * (2 * Real.pi * I)) := by
    have ht0 : 2 * Real.pi * t₀ = Complex.arg z := mul_div_cancel₀ _ (by positivity)
    have hmul : 2 * Real.pi * (t₀ - (k : ℝ)) = Complex.arg z - (k : ℝ) * (2 * Real.pi) := by linarith
    rw [hmul]; push_cast; ring
  rw [hexp_eq, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]
  have hpolar := Complex.norm_mul_exp_arg_mul_I z
  rwa [mem_sphere_zero_iff_norm.mp hz, Complex.ofReal_one, one_mul] at hpolar

private theorem cm1_thmIII24_monotone_lift_reparam
    {σ : C(loopCircle, loopCircle)} (hσ : IsWeaklyMonotoneOnce σ)
    {t_far t₀ t₁ : ℝ} (ht_far : 0 < t_far) (ht_far0 : t_far < t₀) (ht01 : t₀ < t₁) (ht1 : t₁ < 1) :
    ∃ (ψ : ℝ → ℝ) (τ₀ τ₁ sign : ℝ) (Near : Set ℂ),
      (∀ t : ℝ, (ψ t : loopCircle) = σ (t : loopCircle)) ∧
      τ₀ < τ₁ ∧ τ₁ < τ₀ + 1 ∧ (sign = 1 ∨ sign = -1) ∧
      Near ⊆ sphere (0 : ℂ) 1 ∧ IsPreconnected Near ∧
      (complexCircleTraversal τ₁ : ℂ) ∈ Near ∧
      (∀ t ∈ Icc τ₀ τ₁, ∃ u ∈ Icc t₀ t₁, (ψ t : loopCircle) = (u : loopCircle)) ∧
      (∀ t ∈ Icc τ₁ (τ₀ + 1), ∃ u ∈ Icc t₁ (t₀ + 1), (ψ t : loopCircle) = (u : loopCircle)) ∧
      (sign = 1 → (ψ τ₀ : loopCircle) = (t₀ : loopCircle) ∧ (ψ τ₁ : loopCircle) = (t₁ : loopCircle)) ∧
      (sign = -1 → (ψ τ₀ : loopCircle) = (t₁ : loopCircle) ∧ (ψ τ₁ : loopCircle) = (t₀ : loopCircle)) ∧
      (∀ z ∈ Near, ∃ t : ℝ, (complexCircleTraversal t : ℂ) = z ∧
        ∃ u ∈ Icc t_far 1, (ψ t : loopCircle) = (u : loopCircle)) ∧
      (∀ z ∈ sphere (0 : ℂ) 1, z ∉ Near → ∃ t : ℝ, (complexCircleTraversal t : ℂ) = z ∧
        ∃ u ∈ Icc 0 t_far, (ψ t : loopCircle) = (u : loopCircle)) := by
  obtain ⟨ψ, hψc, hψσ, hψdir⟩ := hσ
  rcases hψdir with ⟨hmono, hper⟩ | ⟨hanti, hper⟩
  · obtain ⟨s_far, hsfar⟩ := cm1_thmIII24_periodic_shift_surj hψc hper t_far
    have hsfar1 : ψ (s_far + 1) = t_far + 1 := by rw [hper, hsfar]
    obtain ⟨τ₀, hτ0_mem, hτ0⟩ := intermediate_value_Icc (by linarith : s_far ≤ s_far + 1)
      hψc.continuousOn (show t₀ ∈ Icc (ψ s_far) (ψ (s_far + 1)) by rw [hsfar, hsfar1]; exact ⟨by linarith, by linarith⟩)
    obtain ⟨τ₁, hτ1_mem, hτ1⟩ := intermediate_value_Icc hτ0_mem.2
      hψc.continuousOn (show t₁ ∈ Icc (ψ τ₀) (ψ (s_far + 1)) by rw [hτ0, hsfar1]; exact ⟨by linarith, by linarith⟩)
    obtain ⟨s_end, hsend_mem, hsend⟩ := intermediate_value_Icc hτ1_mem.2
      hψc.continuousOn (show (1 : ℝ) ∈ Icc (ψ τ₁) (ψ (s_far + 1)) by rw [hτ1, hsfar1]; exact ⟨by linarith, by linarith⟩)
    have hlt_far0 : s_far < τ₀ := lt_of_le_of_ne hτ0_mem.1 fun h => by rw [← h, hsfar] at hτ0; linarith
    have hlt_01 : τ₀ < τ₁ := lt_of_le_of_ne hτ1_mem.1 fun h => by rw [← h, hτ0] at hτ1; linarith
    have hlt_1end : τ₁ < s_end := lt_of_le_of_ne hsend_mem.1 fun h => by rw [← h, hτ1] at hsend; linarith
    have hlt_end1 : s_end < s_far + 1 := lt_of_le_of_ne hsend_mem.2 fun h => by rw [h, hsfar1] at hsend; linarith
    let Near : Set ℂ := (fun s : ℝ => (complexCircleTraversal s : ℂ)) '' Icc s_far s_end
    refine ⟨ψ, τ₀, τ₁, 1, Near, hψσ, hlt_01, by linarith, Or.inl rfl,
      by rintro _ ⟨s, -, rfl⟩; exact (complexCircleTraversal s).2,
      isPreconnected_Icc.image _ (continuous_subtype_val.comp complexCircleTraversal_continuous).continuousOn,
      ⟨τ₁, ⟨by linarith, hlt_1end.le⟩, rfl⟩,
      fun t ht => ⟨ψ t, ⟨hτ0 ▸ hmono ht.1, hτ1 ▸ hmono ht.2⟩, rfl⟩,
      fun t ht => ⟨ψ t, ⟨hτ1 ▸ hmono ht.1, by have := hmono ht.2; rwa [hper, hτ0] at this⟩, rfl⟩,
      fun _ => ⟨by rw [hτ0], by rw [hτ1]⟩, fun h => by norm_num at h,
      by rintro z ⟨t, ht, rfl⟩; exact ⟨t, rfl, ψ t, ⟨hsfar ▸ hmono ht.1, hsend ▸ hmono ht.2⟩, rfl⟩,
      fun z hz hzNot => by
        obtain ⟨t, ht, htz⟩ := cm1_thmIII24_sphere_trav hz s_far
        have ht_gt : s_end < t := by by_contra hle; push Not at hle; exact hzNot ⟨t, ⟨ht.1, hle⟩, htz⟩
        have hlo : 1 ≤ ψ t := hsend ▸ hmono ht_gt.le
        have hhi : ψ t ≤ t_far + 1 := hsfar1 ▸ hmono ht.2.le
        have hsub : (((ψ t - 1 : ℝ) : loopCircle)) = (ψ t : loopCircle) := by
          have h := AddCircle.coe_add_period (1 : ℝ) (ψ t - 1); rw [sub_add_cancel] at h; exact h.symm
        exact ⟨t, htz, ψ t - 1, ⟨by linarith, by linarith⟩, hsub.symm⟩⟩
  · let g : ℝ → ℝ := fun t => -ψ t
    have hgc : Continuous g := hψc.neg
    have hgper : ∀ t, g (t + 1) = g t + 1 := fun t => by dsimp only [g]; rw [hper]; ring
    obtain ⟨s_end, hsend_g⟩ := cm1_thmIII24_periodic_shift_surj hgc hgper (-1)
    have hsend : ψ s_end = 1 := by dsimp only [g] at hsend_g; linarith
    have hsend1 : ψ (s_end + 1) = 0 := by rw [hper, hsend]; ring
    obtain ⟨τ₀, hτ0_mem, hτ0_g⟩ := intermediate_value_Icc (by linarith : s_end ≤ s_end + 1)
      hgc.continuousOn (show (-t₁ : ℝ) ∈ Icc (g s_end) (g (s_end + 1)) by
        dsimp only [g]; rw [hsend, hsend1]; exact ⟨by linarith, by linarith⟩)
    have hτ0 : ψ τ₀ = t₁ := by dsimp only [g] at hτ0_g; linarith
    obtain ⟨τ₁, hτ1_mem, hτ1_g⟩ := intermediate_value_Icc hτ0_mem.2
      hgc.continuousOn (show (-t₀ : ℝ) ∈ Icc (g τ₀) (g (s_end + 1)) by
        dsimp only [g]; rw [hτ0, hsend1]; exact ⟨by linarith, by linarith⟩)
    have hτ1 : ψ τ₁ = t₀ := by dsimp only [g] at hτ1_g; linarith
    obtain ⟨s_far, hsfar_mem, hsfar_g⟩ := intermediate_value_Icc hτ1_mem.2
      hgc.continuousOn (show (-t_far : ℝ) ∈ Icc (g τ₁) (g (s_end + 1)) by
        dsimp only [g]; rw [hτ1, hsend1]; exact ⟨by linarith, by linarith⟩)
    have hsfar : ψ s_far = t_far := by dsimp only [g] at hsfar_g; linarith
    have hlt_end0 : s_end < τ₀ := lt_of_le_of_ne hτ0_mem.1 fun h => by rw [← h, hsend] at hτ0; linarith
    have hlt_01 : τ₀ < τ₁ := lt_of_le_of_ne hτ1_mem.1 fun h => by rw [← h, hτ0] at hτ1; linarith
    have hlt_1far : τ₁ < s_far := lt_of_le_of_ne hsfar_mem.1 fun h => by rw [← h, hτ1] at hsfar; linarith
    have hlt_far1 : s_far < s_end + 1 := lt_of_le_of_ne hsfar_mem.2 fun h => by rw [h, hsend1] at hsfar; linarith
    let Near : Set ℂ := (fun s : ℝ => (complexCircleTraversal s : ℂ)) '' Icc s_end s_far
    refine ⟨ψ, τ₀, τ₁, -1, Near, hψσ, hlt_01, by linarith, Or.inr rfl,
      by rintro _ ⟨s, -, rfl⟩; exact (complexCircleTraversal s).2,
      isPreconnected_Icc.image _ (continuous_subtype_val.comp complexCircleTraversal_continuous).continuousOn,
      ⟨τ₁, ⟨by linarith, hlt_1far.le⟩, rfl⟩,
      fun t ht => ⟨ψ t, ⟨hτ1 ▸ hanti ht.2, hτ0 ▸ hanti ht.1⟩, rfl⟩,
      fun t ht => ⟨ψ t + 1, ⟨by have := hanti ht.2; rw [hper, hτ0] at this; linarith, by linarith [hτ1 ▸ hanti ht.1]⟩,
        (AddCircle.coe_add_period (1 : ℝ) (ψ t)).symm⟩,
      fun h => by norm_num at h, fun _ => ⟨by rw [hτ0], by rw [hτ1]⟩,
      by rintro z ⟨t, ht, rfl⟩; exact ⟨t, rfl, ψ t, ⟨hsfar ▸ hanti ht.2, hsend ▸ hanti ht.1⟩, rfl⟩,
      fun z hz hzNot => by
        obtain ⟨t, ht, htz⟩ := cm1_thmIII24_sphere_trav hz s_end
        have ht_gt : s_far < t := by by_contra hle; push Not at hle; exact hzNot ⟨t, ⟨ht.1, hle⟩, htz⟩
        exact ⟨t, htz, ψ t, ⟨hsend1 ▸ hanti ht.2.le, hsfar ▸ hanti ht_gt.le⟩, rfl⟩⟩

private theorem cm1_thmIII24_channel_bounds
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} {U : Set M} {Ψ_g : ℂ → M} {u_g : ℂ → ℝ}
    {r_in r_out ε_g M_u r_box x_P ρ ρ_plus r₀_II H : ℝ} {N₁ : ℕ}
    (hr_in : 0 < r_in) (hMu : 0 < M_u)
    (hr_box : r_in < r_box) (hx_P : r_box < x_P) (hρ : x_P < ρ)
    (hρ_plus : ρ < ρ_plus) (hr₀_II : ρ_plus < r₀_II) (hr_out : r₀_II < r_out)
    (hH : 2 * M_u < H)
    (hmg : AlmostFlatMultigraph Y (surfaceCurvatureScale Y)
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_g u_g r_in r_out (-Real.pi) (N₁ + 6) ε_g)
    (hΨ_U : ∀ w ∈ almostFlatLogRegion r_in r_out (-Real.pi) (N₁ + 6), Ψ_g w ∈ U)
    (hdec : ∀ w ∈ almostFlatLogRegion r_in r_out (-Real.pi) (N₁ + 6),
      w + logarithmicGraphStep ∈ almostFlatLogRegion r_in r_out (-Real.pi) (N₁ + 6) →
      u_g (w + logarithmicGraphStep) < u_g w)
    (hu_bdd : ∀ w ∈ almostFlatLogRegion r_in r_out (-Real.pi) (N₁ + 6), |u_g w| ≤ M_u)
    {p : 𝔼} (hp_avoid : ∀ m ∈ U, p ≠ coordinateToEuclidean (Y m))
    (hg0 : max (‖spatialGraphProjection 0 1 (surfaceCartesianEquiv p)‖ - ρ)
      (|surfaceCartesianEquiv p 2| - H) = 0)
    (hhf0 : surfaceCartesianEquiv p 2 -
      cm1SpanningHeight u_g (6 * Real.pi) r_box ρ_plus
        (spatialGraphProjection 0 1 (surfaceCartesianEquiv p)) = 0) :
    ‖spatialGraphProjection 0 1 (surfaceCartesianEquiv p)‖ = ρ ∧
    Complex.arg (spatialGraphProjection 0 1 (surfaceCartesianEquiv p)) ∈ Ioo (-Real.pi) Real.pi ∧
    u_g ((Real.log ρ : ℂ) +
      ((8 * Real.pi + Complex.arg (spatialGraphProjection 0 1 (surfaceCartesianEquiv p)) : ℝ) : ℂ) * I) <
      surfaceCartesianEquiv p 2 ∧
    surfaceCartesianEquiv p 2 <
      u_g ((Real.log ρ : ℂ) +
        ((6 * Real.pi + Complex.arg (spatialGraphProjection 0 1 (surfaceCartesianEquiv p)) : ℝ) : ℂ) * I) := by
  set x : Fin 3 → ℝ := surfaceCartesianEquiv p
  have hN1_cast : ((N₁ + 6 : ℕ) : ℝ) = (N₁ : ℝ) + 6 := by push_cast; ring
  have hFc2_eq : x 2 = cm1SpanningHeight u_g (6 * Real.pi) r_box ρ_plus (spatialGraphProjection 0 1 x) :=
    sub_eq_zero.mp hhf0
  have hFc2_le : |x 2| ≤ M_u := by
    rw [hFc2_eq]
    refine cm1SpanningHeight_abs_le (by linarith : 0 < r_box) (by linarith : r_box ≤ ρ_plus) hMu.le ?_ _
    intro z hz
    exact hu_bdd z ⟨(Real.log_lt_log hr_in hr_box).trans_le hz.1,
      hz.2.1.trans_lt (Real.log_lt_log (by linarith) (hr₀_II.trans hr_out)),
      by linarith [hz.2.2.1, Real.pi_pos], by rw [hN1_cast]; nlinarith [hz.2.2.2, Real.pi_pos]⟩
  have hnorm_Fc : ‖spatialGraphProjection 0 1 x‖ = ρ := by
    have hltH : |x 2| - H < 0 := by linarith
    rcases max_choice (‖spatialGraphProjection 0 1 x‖ - ρ) (|x 2| - H) with h1 | h2
    · rw [h1] at hg0; linarith
    · rw [h2] at hg0; linarith
  have hlog_lo : Real.log r_in < Real.log ρ := Real.log_lt_log hr_in (by linarith)
  have hlog_hi : Real.log ρ < Real.log r_out := Real.log_lt_log (by linarith) (by linarith)
  have harg_ne_pi : Complex.arg (spatialGraphProjection 0 1 x) ≠ Real.pi := by
    intro harg
    have hEqAnn := cm1SpanningHeight_eq_annulus (u := u_g) (θ₀ := 6 * Real.pi) (r₀ := r_box) (ρ := ρ_plus)
      (by linarith : 0 < r_box) (by rw [hnorm_Fc]; linarith) (by rw [hnorm_Fc]; linarith)
    rw [hEqAnn] at hFc2_eq; unfold cm1SpanningAnnulus at hFc2_eq; dsimp only at hFc2_eq
    have ht1_val : (Complex.arg (spatialGraphProjection 0 1 x) + Real.pi) / (2 * Real.pi) = 1 := by
      rw [harg]; field_simp [Real.pi_pos.ne']; ring
    rw [ht1_val, sub_self, zero_mul, one_mul, zero_add, hnorm_Fc, harg] at hFc2_eq
    let w_bad : ℂ := (Real.log ρ : ℂ) + ((6 * Real.pi + Real.pi : ℝ) : ℂ) * I
    have hwbad_R : w_bad ∈ almostFlatLogRegion r_in r_out (-Real.pi) (N₁ + 6) :=
      ⟨by simp [w_bad, hlog_lo], by simp [w_bad, hlog_hi],
        by simp [w_bad]; linarith [Real.pi_pos], by simp [w_bad, hN1_cast]; nlinarith [Real.pi_pos]⟩
    have hY_bad : Y (Ψ_g w_bad) = x := by
      have hgr : Y (Ψ_g w_bad) = logarithmicGraph u_g w_bad := by simpa using hmg.graph w_bad hwbad_R
      rw [hgr]
      have hexp : Complex.exp w_bad = spatialGraphProjection 0 1 x := by
        have hpolar := Complex.norm_mul_exp_arg_mul_I (spatialGraphProjection 0 1 x)
        rw [hnorm_Fc, harg] at hpolar; rw [← hpolar]
        dsimp only [w_bad]
        rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (by linarith : 0 < ρ)]
        congr 1
        have h6 : ((6 * Real.pi + Real.pi : ℝ) : ℂ) * I =
            (Real.pi : ℂ) * I + ((3 : ℕ) : ℂ) * (2 * Real.pi * I) := by push_cast; ring
        rw [h6, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
      ext i; fin_cases i
      · exact congrArg Complex.re hexp
      · exact congrArg Complex.im hexp
      · exact hFc2_eq.symm
    exact hp_avoid (Ψ_g w_bad) (hΨ_U w_bad hwbad_R) (by rw [hY_bad]; exact (surfaceEuclidean_toCartesian p).symm)
  have harg_Ioo : Complex.arg (spatialGraphProjection 0 1 x) ∈ Ioo (-Real.pi) Real.pi :=
    ⟨Complex.neg_pi_lt_arg _, lt_of_le_of_ne (Complex.arg_le_pi _) harg_ne_pi⟩
  have hEqAnn := cm1SpanningHeight_eq_annulus (u := u_g) (θ₀ := 6 * Real.pi) (r₀ := r_box) (ρ := ρ_plus)
    (by linarith : 0 < r_box) (by rw [hnorm_Fc]; linarith) (by rw [hnorm_Fc]; linarith)
  rw [hEqAnn] at hFc2_eq; unfold cm1SpanningAnnulus at hFc2_eq; dsimp only at hFc2_eq; rw [hnorm_Fc] at hFc2_eq
  set αs := Complex.arg (spatialGraphProjection 0 1 x)
  set t := (αs + Real.pi) / (2 * Real.pi)
  have ht_pos : 0 < t := div_pos (by linarith [harg_Ioo.1]) (by positivity)
  have ht_lt1 : t < 1 := (div_lt_one (by positivity)).mpr (by linarith [harg_Ioo.2])
  let w_hi : ℂ := (Real.log ρ : ℂ) + ((6 * Real.pi + αs : ℝ) : ℂ) * I
  have hw_hi_R : w_hi ∈ almostFlatLogRegion r_in r_out (-Real.pi) (N₁ + 6) :=
    ⟨by simp [w_hi, hlog_lo], by simp [w_hi, hlog_hi],
      by simp [w_hi]; linarith [harg_Ioo.1, Real.pi_pos], by simp [w_hi, hN1_cast]; nlinarith [harg_Ioo.2, Real.pi_pos]⟩
  have hw_step : w_hi + logarithmicGraphStep = (Real.log ρ : ℂ) + ((8 * Real.pi + αs : ℝ) : ℂ) * I := by
    dsimp only [w_hi, logarithmicGraphStep]; push_cast; ring
  have hw_lo_R : w_hi + logarithmicGraphStep ∈ almostFlatLogRegion r_in r_out (-Real.pi) (N₁ + 6) := by
    rw [hw_step]; exact ⟨by simp [hlog_lo], by simp [hlog_hi],
      by simp; linarith [harg_Ioo.1, Real.pi_pos], by simp [hN1_cast]; nlinarith [harg_Ioo.2, Real.pi_pos]⟩
  have hlt := hdec w_hi hw_hi_R hw_lo_R; rw [hw_step] at hlt
  have heq68 : (6 * Real.pi + 2 * Real.pi + αs : ℝ) = 8 * Real.pi + αs := by ring
  rw [heq68] at hFc2_eq
  exact ⟨hnorm_Fc, harg_Ioo, by rw [hFc2_eq]; nlinarith, by rw [hFc2_eq]; nlinarith⟩

/-- **Global-avoid F6 Morrey push-off disk**: identical to `cm1_pushoff_disk_with_escape_and_channel`,
except `S_disk := range (coordinateToEuclidean ∘ Y)` so that `Q(closedBall 0 1)` avoids **ALL**
of `Y '' M` (not just `U`). -/
theorem cm1_thmIII24_global_avoid_pushoff_disk
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (embedded : IsClosedEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {R_S : ℝ} (hR_S : 0 < R_S)
    (transverse : ∀ q : M, dist (coordinateToEuclidean (Y q)) (0 : 𝔼) = R_S → ∃ a : M,
      q ∈ (chartAt ℂ a).source ∧ ∃ v : ℂ,
        ⟪coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ a).symm) ((chartAt ℂ a) q) v),
          (0 : 𝔼) - coordinateToEuclidean (Y q)⟫ ≠ 0)
    {U : Set M} (hUopen : IsOpen U)
    (hUdisk : ∃ D_U : closedBall (0 : ℂ) 1 ≃ₜ closure U, ∀ z, z.1 ∈ ball (0 : ℂ) 1 ↔ (D_U z).1 ∈ U)
    (hUmaps : MapsTo (coordinateToEuclidean ∘ Y) U (ball (0 : 𝔼) R_S))
    (hUfr : ∀ q ∈ frontier U, coordinateToEuclidean (Y q) ∈ sphere (0 : 𝔼) R_S)
    {Ψ_g : ℂ → M} {u_g : ℂ → ℝ} {r_in r_out ε_g M_u : ℝ} {N₁ : ℕ}
    (hN₁ : 1 ≤ N₁) (hr_in : 0 < r_in) (hMu : 0 < M_u)
    (hmg : AlmostFlatMultigraph Y (surfaceCurvatureScale Y)
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_g u_g r_in r_out (-Real.pi) (N₁ + 6) ε_g)
    (hΨ_U : ∀ w ∈ almostFlatLogRegion r_in r_out (-Real.pi) (N₁ + 6), Ψ_g w ∈ U)
    (hdec : ∀ w ∈ almostFlatLogRegion r_in r_out (-Real.pi) (N₁ + 6),
      w + logarithmicGraphStep ∈ almostFlatLogRegion r_in r_out (-Real.pi) (N₁ + 6) →
      u_g (w + logarithmicGraphStep) < u_g w)
    (hu_bdd : ∀ w ∈ almostFlatLogRegion r_in r_out (-Real.pi) (N₁ + 6), |u_g w| ≤ M_u)
    {r_box x_P ρ ρ_plus r₀_II R_F H η a_slab : ℝ}
    (hr_box : r_in < r_box) (hx_P : r_box < x_P) (hρ : x_P < ρ)
    (hρ_plus : ρ < ρ_plus) (hr₀_II : ρ_plus < r₀_II) (hr_out : r₀_II < r_out)
    (hR_F_pos : 0 < R_F) (hR_F_lt : R_F < R_S)
    (hH : 2 * M_u < H) (hη : 0 < η)
    (ha_slab : x_P < a_slab)
    (hR_F_box : r₀_II ^ 2 + (H + η) ^ 2 < R_F ^ 2)
    (hNBA :
      let y_t := Ψ_g ((Real.log x_P : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * I)
      let y_b := Ψ_g ((Real.log x_P : ℂ) + ((2 * ((N₁ + 5 : ℕ) : ℝ) * Real.pi : ℝ) : ℂ) * I)
      let N_x := {m ∈ closure U | Y m 0 = x_P}
      ∀ q ∈ connectedComponentIn N_x y_t ∪ connectedComponentIn N_x y_b,
        ‖spatialGraphProjection 0 1 (Y q)‖ ≤ ρ_plus → |Y q 2| ≤ H + η →
        Y q 2 ≠ cm1SpanningHeight u_g (6 * Real.pi) r_box ρ_plus (spatialGraphProjection 0 1 (Y q)))
    {S_av : Set 𝔼} (hSav_closed : IsClosed S_av)
    (hSav_ball : ∀ y ∈ S_av, ‖y‖ < R_F)
    (hSav_Kin : Disjoint S_av ((coordinateToEuclidean ∘ Y) '' cm1PushoffInnerStrip Ψ_g r_box x_P N₁))
    (hSav_nodal :
      let y_t := Ψ_g ((Real.log x_P : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * I)
      let y_b := Ψ_g ((Real.log x_P : ℂ) + ((2 * ((N₁ + 5 : ℕ) : ℝ) * Real.pi : ℝ) : ℂ) * I)
      let N_x := {m ∈ closure U | Y m 0 = x_P}
      Disjoint S_av ((coordinateToEuclidean ∘ Y) '' (connectedComponentIn N_x y_t ∪ connectedComponentIn N_x y_b))) :
    let S_all : Set 𝔼 := range (coordinateToEuclidean ∘ Y)
    ∃ (Ω : Set 𝔼) (ℓ : ℝ), 0 < ℓ ∧
      ∃ (h : IsTubeRegionBarrier S_all Ω (0 : 𝔼) R_S (6 * ℓ)
          (tubeBarrier Ω S_all (0 : 𝔼) R_S (3 * ℓ)))
        (γU : freeLoop h.positive) (q : C(closedDisk, h.positive)) (Q : ℂ → h.positive),
        IsSmoothEmbeddedLoop (E := 𝔼) γU ∧
        IsMorreyDisk (canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼)) h.smooth
          h.positive h.mem_positive) γU q ∧
        SmoothDiskExtension (E := 𝔼) q Q ∧
        (∀ z ∈ closedBall (0 : ℂ) 1,
          tubeBarrier Ω S_all (0 : 𝔼) R_S (3 * ℓ) (Q z) = 1) ∧
        (∀ z ∈ ball (0 : ℂ) 1, HarmonicAt (fun w => (Q w : 𝔼)) z) ∧
        (barrierRegularLocus Q : Set ℂ) = ball (0 : ℂ) 1 ∧
        (∀ z ∈ closedBall (0 : ℂ) 1, (Q z : 𝔼) ∈ ball (0 : 𝔼) R_S) ∧
        (∀ z ∈ closedBall (0 : ℂ) 1, ∀ m : M, (Q z : 𝔼) ≠ coordinateToEuclidean (Y m)) ∧
        (∀ θ : loopCircle, (γU θ : 𝔼) ∉ S_av) ∧
        let F : ℂ → Fin 3 → ℝ := fun z => surfaceCartesianEquiv (Q z : 𝔼)
        ∃ (Near : Set ℂ) (c : ℂ) (τ_end : ℝ),
          Near ⊆ sphere (0 : ℂ) 1 ∧ IsPreconnected Near ∧
          (∀ z ∈ Near, |F z 0| ≤ a_slab) ∧
          (∀ z ∈ sphere (0 : ℂ) 1, z ∉ Near → R_F ≤ ‖(Q z : 𝔼)‖) ∧
          c ∈ ball (0 : ℂ) 1 ∧
          ‖spatialGraphProjection 0 1 (F c)‖ = ρ ∧
          Complex.arg (spatialGraphProjection 0 1 (F c)) ∈ Ioo (-Real.pi) Real.pi ∧
          u_g ((Real.log ρ : ℂ) + ((8 * Real.pi + Complex.arg (spatialGraphProjection 0 1 (F c)) : ℝ) : ℂ) * I) < F c 2 ∧
          F c 2 < u_g ((Real.log ρ : ℂ) + ((6 * Real.pi + Complex.arg (spatialGraphProjection 0 1 (F c)) : ℝ) : ℂ) * I) ∧
          (complexCircleTraversal τ_end : ℂ) ∈ Near ∧
          JoinedIn {z | z ∈ closedBall (0 : ℂ) 1 ∧ ‖spatialGraphProjection 0 1 (F z)‖ < r₀_II ∧
            |F z 2| < H + η} c (complexCircleTraversal τ_end) ∧
          param_disk_recov_escape F Near r₀_II c := by
  classical
  intro S_all
  let g : (Fin 3 → ℝ) → ℝ := fun x => max (‖spatialGraphProjection 0 1 x‖ - ρ) (|x 2| - H)
  let hf : (Fin 3 → ℝ) → ℝ := fun x =>
    x 2 - cm1SpanningHeight u_g (6 * Real.pi) r_box ρ_plus (spatialGraphProjection 0 1 x)
  have hg_cont : Continuous g :=
    ((spatialGraphProjection 0 1).continuous.norm.sub continuous_const).max
      ((continuous_apply 2).abs.sub continuous_const)
  have hhf_cont : Continuous hf := by
    refine (continuous_apply 2).sub ?_
    refine (cm1SpanningHeight_continuous (by linarith : 0 < r_box) (by linarith : r_box ≤ ρ_plus) ?_).comp
      (spatialGraphProjection 0 1).continuous
    intro z hz
    have hN1_cast : ((N₁ + 6 : ℕ) : ℝ) = (N₁ : ℝ) + 6 := by push_cast; ring
    have hzR : z ∈ almostFlatLogRegion r_in r_out (-Real.pi) (N₁ + 6) :=
      ⟨(Real.log_lt_log hr_in hr_box).trans_le hz.1,
        hz.2.1.trans_lt (Real.log_lt_log (by linarith) (hr₀_II.trans hr_out)),
        by linarith [hz.2.2.1, Real.pi_pos],
        by rw [hN1_cast]; nlinarith [hz.2.2.2, Real.pi_pos]⟩
    exact (hmg.smooth z hzR).continuousAt.continuousWithinAt
  obtain ⟨φ, n, t_far, t₀, t₁, δ_g, δ_sign, δ_hf, δ_av, δ_rad, δ_slab,
      htfar_pos, htfar_t0, ht01, ht1_lt1,
      hδg_pos, hδsign_pos, hδhf_pos, hδav_pos, hδrad_pos, hδslab_pos,
      hφ_sm, hn_sm, hφ_surf, hφ_ball, hφ_inj, hφ_imm,
      hφ_in, hφ_t0, hφ_t1, hφ_out, hφ_slab, hφ_far, hφ_av⟩ :=
    cm1_pushoff_four_region_loop embedded regular minimal hR_S hUopen hUdisk hUmaps hUfr
      hN₁ hr_in hMu hmg hΨ_U hdec hu_bdd hr_box hx_P hρ hρ_plus hr₀_II hr_out hR_F_pos hR_F_lt hH hη
      ha_slab hR_F_box hNBA hSav_closed hSav_ball hSav_Kin hSav_nodal
  obtain ⟨m₀, hm₀_U, hm₀_eq, hm₀_norm⟩ := hφ_surf 0 (mem_closedBall_self zero_le_one)
  have hS_closed : IsClosed S_all := tube_surface_isClosed embedded
  obtain ⟨Ω, hΩ_open, hΩ_sub, hΩ_clopen, hΩ_side⟩ :=
    cm1_disk_isolated_auto_side_component embedded regular hS_closed subset_rfl (hUmaps hm₀_U) hm₀_norm
  have hside0 : ∀ᶠ s in 𝓝[>] (0 : ℝ), φ 0 + s • n 0 ∈ Ω := by rwa [hm₀_eq]
  have hφ_surfS : ∀ z ∈ closedBall (0 : ℂ) 1, ∃ m : M, φ z = coordinateToEuclidean (Y m) ∧
      φ z ∈ S_all ∧ TubeUnitNormalAt Y m (n z) := fun z hz => by
    obtain ⟨m, _, h1, h2⟩ := hφ_surf z hz
    exact ⟨m, h1, ⟨m, h1.symm⟩, h2⟩
  obtain ⟨ℓ₀, hℓ₀_pos, hpush_fam⟩ :=
    cm1_disk_isolated_TI_pushoff_with_escape_path embedded regular minimal hR_S transverse
      zero_lt_one hS_closed subset_rfl
      (fun _ _ _ => Filter.EventuallyEq.rfl) (fun _ _ _ => Filter.Eventually.of_forall fun _ => Iff.rfl)
      hΩ_open hΩ_sub hΩ_clopen hφ_sm hn_sm hφ_surfS hφ_ball hφ_inj hφ_imm hside0
  -- Choose `ℓ` small enough to preserve all strict margins on `γU = (φ + 3 ℓ n)|_{∂D}`.
  obtain ⟨ε_p, hεp_pos, hεp_g, hεp_sign, hεp_hf⟩ :
      ∃ ε_p : ℝ, 0 < ε_p ∧ ε_p ≤ δ_g / 2 ∧ ε_p ≤ δ_sign / 2 ∧ ε_p ≤ δ_hf / 2 :=
    ⟨min (min (δ_g / 2) (δ_sign / 2)) (δ_hf / 2),
      lt_min (lt_min (by positivity) (by positivity)) (by positivity),
      (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _),
      min_le_right _ _⟩
  have huc_g := (isCompact_closedBall (0 : 𝔼) R_S).uniformContinuousOn_of_continuous
    (hg_cont.comp surfaceCartesianEquiv.continuous).continuousOn
  have huc_hf := (isCompact_closedBall (0 : 𝔼) R_S).uniformContinuousOn_of_continuous
    (hhf_cont.comp surfaceCartesianEquiv.continuous).continuousOn
  obtain ⟨δ_ug, hδug_pos, hδug⟩ := Metric.uniformContinuousOn_iff.mp huc_g ε_p hεp_pos
  obtain ⟨δ_uhf, hδuhf_pos, hδuhf⟩ := Metric.uniformContinuousOn_iff.mp huc_hf ε_p hεp_pos
  let ℓ : ℝ := min (ℓ₀ / 2) (min (δ_ug / 4) (min (δ_uhf / 4) (min (δ_av / 4)
    (min (δ_rad / 4) (min (δ_slab / 4) (min ((ρ_plus - ρ) / 4) (η / 4)))))))
  have hℓ_pos : 0 < ℓ := lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity)
    (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by linarith) (by positivity)))))))
  have hℓ_lt0 : ℓ < ℓ₀ := (min_le_left _ _).trans_lt (by linarith)
  have h3ℓ_ug : 3 * ℓ < δ_ug := by have h : ℓ ≤ δ_ug / 4 := (min_le_right _ _).trans (min_le_left _ _); linarith
  have h3ℓ_uhf : 3 * ℓ < δ_uhf := by
    have h : ℓ ≤ δ_uhf / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)); linarith
  have h3ℓ_av : 3 * ℓ < δ_av := by
    have h : ℓ ≤ δ_av / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))); linarith
  have h3ℓ_rad : 3 * ℓ < δ_rad := by
    have h : ℓ ≤ δ_rad / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))); linarith
  have h3ℓ_slab : 3 * ℓ < δ_slab := by
    have h : ℓ ≤ δ_slab / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))); linarith
  have h3ℓ_ρ : 3 * ℓ < ρ_plus - ρ := by
    have h : ℓ ≤ (ρ_plus - ρ) / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))); linarith
  have h3ℓ_η : 3 * ℓ < η := by
    have h : ℓ ≤ η / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))); linarith
  obtain ⟨h, γU, hγ_sm, hγ_eq, _, q, Q, hq, hQ, hcore, hharm, hinΩB, hReg, hescape⟩ :=
    hpush_fam ℓ hℓ_pos hℓ_lt0
  let F : ℂ → Fin 3 → ℝ := fun z => surfaceCartesianEquiv (Q z : 𝔼)
  have hQ_avoid_all : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ m : M, (Q z : 𝔼) ≠ coordinateToEuclidean (Y m) :=
    fun z hz m heq => (hΩ_sub (hinΩB z hz).1).2 ⟨m, heq.symm⟩
  have hγ_dist : ∀ u : ℝ, dist (γU (u : loopCircle) : 𝔼) (φ (complexCircleTraversal u)) = 3 * ℓ := fun u => by
    have h1 := hγ_eq u
    have htrav : (complexCircleTraversal u : ℂ) = circleMap 0 1 (2 * Real.pi * u) := rfl
    rw [htrav, h1, dist_eq_norm, add_sub_cancel_left, norm_smul]
    obtain ⟨_, _, _, hn⟩ := hφ_surf _ (sphere_subset_closedBall (complexCircleTraversal u).2)
    rw [htrav] at hn; rw [hn.1, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hγ_notSav : ∀ θ : loopCircle, (γU θ : 𝔼) ∉ S_av := fun θ hmem => by
    obtain ⟨u, rfl⟩ := Quotient.exists_rep θ
    have h1 := hφ_av (complexCircleTraversal u) (complexCircleTraversal u).2 _ hmem
    have h2 := hγ_dist u; rw [dist_comm] at h2; linarith
  -- Reparametrize boundary trace via `cm1_thmIII24_monotone_lift_reparam`
  obtain ⟨σ, hσ, htr⟩ := hq.trace
  obtain ⟨ψ, τ₀, τ₁, sign, Near, hψσ, hτ01, hτ10, hsign_cases, hNear_sub, hNear_conn, hτ1_Near,
      hIcc_in, hIcc_out, hsign1, hsignm1, hNear_u, hFar_u⟩ :=
    cm1_thmIII24_monotone_lift_reparam hσ htfar_pos htfar_t0 ht01 ht1_lt1
  have hQ_trav : ∀ t : ℝ, (Q (complexCircleTraversal t) : 𝔼) = (γU (ψ t : loopCircle) : 𝔼) := fun t => by
    have h1 : (Q (diskBoundary (t : loopCircle) : ℂ) : 𝔼) = (q (diskBoundary (t : loopCircle)) : 𝔼) :=
      congrArg Subtype.val (hQ.1 (diskBoundary (t : loopCircle)))
    have h2 : (q (diskBoundary (t : loopCircle)) : 𝔼) = (γU (σ (t : loopCircle)) : 𝔼) :=
      congrArg (fun f : freeLoop h.positive => (f (t : loopCircle) : 𝔼)) htr
    have hbd : (diskBoundary (t : loopCircle) : ℂ) = (complexCircleTraversal t : ℂ) := by
      rw [diskBoundary_coe]; simp [complexCircleTraversal, circleMap]
    rw [← hbd, h1, h2, hψσ t]
  have hγ_ball : ∀ u : ℝ, (γU (u : loopCircle) : 𝔼) ∈ closedBall (0 : 𝔼) R_S := fun u => by
    obtain ⟨ψ', hψ'c, hψ'σ, hψ'dir⟩ := hσ
    have hsurj : ∃ s : ℝ, (ψ' s : loopCircle) = (u : loopCircle) := by
      rcases hψ'dir with ⟨-, hper⟩ | ⟨-, hper⟩
      · obtain ⟨s, hs⟩ := cm1_thmIII24_periodic_shift_surj hψ'c hper u; exact ⟨s, by rw [hs]⟩
      · obtain ⟨s, hs⟩ := cm1_thmIII24_periodic_shift_surj hψ'c.neg
          (fun t => by change -(ψ' (t + 1)) = -(ψ' t) + 1; rw [hper]; ring) (-u)
        have hsu : ψ' s = u := by change -(ψ' s) = -u at hs; linarith
        exact ⟨s, by rw [hsu]⟩
    obtain ⟨s, hs⟩ := hsurj
    have heq : (γU (u : loopCircle) : 𝔼) = (Q (complexCircleTraversal s) : 𝔼) := by
      have h1 : (Q (diskBoundary (s : loopCircle) : ℂ) : 𝔼) = (q (diskBoundary (s : loopCircle)) : 𝔼) :=
        congrArg Subtype.val (hQ.1 (diskBoundary (s : loopCircle)))
      have h2 : (q (diskBoundary (s : loopCircle)) : 𝔼) = (γU (σ (s : loopCircle)) : 𝔼) :=
        congrArg (fun f : freeLoop h.positive => (f (s : loopCircle) : 𝔼)) htr
      have hbd : (diskBoundary (s : loopCircle) : ℂ) = (complexCircleTraversal s : ℂ) := by
        rw [diskBoundary_coe]; simp [complexCircleTraversal, circleMap]
      rw [← hs, hψ'σ s, ← h2, ← h1, hbd]
    rw [heq]; exact ball_subset_closedBall (hinΩB _ (sphere_subset_closedBall (complexCircleTraversal s).2)).2
  -- Verify `Near`, `Far`, and `(P_side)` conditions for `(g, sign * hf, Rplus)`
  have hcoord_lip : ∀ (x y : 𝔼) (i : Fin 3), |surfaceCartesianEquiv x i - surfaceCartesianEquiv y i| ≤ dist x y := fun x y i => by
    have h := PiLp.norm_apply_le (x - y) i; rwa [← dist_eq_norm, Real.norm_eq_abs] at h
  have hproj_lip : ∀ x y : 𝔼,
      ‖spatialGraphProjection 0 1 (surfaceCartesianEquiv x) -
        spatialGraphProjection 0 1 (surfaceCartesianEquiv y)‖ ≤ dist x y := fun x y => by
    have hsq : ‖spatialGraphProjection 0 1 (surfaceCartesianEquiv x) -
        spatialGraphProjection 0 1 (surfaceCartesianEquiv y)‖ ^ 2 ≤ dist x y ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, dist_eq_norm, EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, Complex.sub_re, Complex.sub_im, spatialGraphProjection]
      change (x.ofLp 0 - y.ofLp 0) * (x.ofLp 0 - y.ofLp 0) + (x.ofLp 1 - y.ofLp 1) * (x.ofLp 1 - y.ofLp 1) ≤
        (x.ofLp 0 - y.ofLp 0) ^ 2 + (x.ofLp 1 - y.ofLp 1) ^ 2 + (x.ofLp 2 - y.ofLp 2) ^ 2
      nlinarith only
    nlinarith only [hsq, norm_nonneg (spatialGraphProjection 0 1 (surfaceCartesianEquiv x) -
      spatialGraphProjection 0 1 (surfaceCartesianEquiv y)), dist_nonneg (x := x) (y := y)]
  have hNear_slab : ∀ z ∈ Near, |F z 0| ≤ a_slab := fun z hz => by
    obtain ⟨t, rfl, u, hu, hψu⟩ := hNear_u z hz
    have hQeq : (Q (complexCircleTraversal t) : 𝔼) = (γU (u : loopCircle) : 𝔼) := by rw [hQ_trav t, hψu]
    have h1 := hφ_slab u hu
    have h2 := hcoord_lip (γU (u : loopCircle) : 𝔼) (φ (complexCircleTraversal u)) 0
    rw [hγ_dist u] at h2; dsimp only [F]; rw [hQeq]
    have htri := abs_sub_abs_le_abs_sub (surfaceCartesianEquiv (γU (u : loopCircle) : 𝔼) 0)
      (surfaceCartesianEquiv (φ (complexCircleTraversal u)) 0)
    linarith
  have hFar_big : ∀ z ∈ sphere (0 : ℂ) 1, z ∉ Near → R_F ≤ ‖(Q z : 𝔼)‖ := fun z hz hzNot => by
    obtain ⟨t, rfl, u, hu, hψu⟩ := hFar_u z hz hzNot
    have hQeq : (Q (complexCircleTraversal t) : 𝔼) = (γU (u : loopCircle) : 𝔼) := by rw [hQ_trav t, hψu]
    have h1 := hφ_far u hu
    have h2 : ‖φ (complexCircleTraversal u)‖ - ‖(γU (u : loopCircle) : 𝔼)‖ ≤ 3 * ℓ := by
      have := norm_sub_norm_le (φ (complexCircleTraversal u)) (γU (u : loopCircle) : 𝔼)
      rw [← dist_eq_norm, dist_comm, hγ_dist u] at this; exact this
    rw [hQeq]; linarith
  let hf_s : (Fin 3 → ℝ) → ℝ := fun x => sign * hf x
  have hhfs_cont : Continuous hf_s := continuous_const.mul hhf_cont
  let Rplus : Set (Fin 3 → ℝ) := {x | ‖spatialGraphProjection 0 1 x‖ < r₀_II ∧ |x 2| < H + η}
  have hRplus_open : IsOpen Rplus :=
    (isOpen_lt (spatialGraphProjection 0 1).continuous.norm continuous_const).inter
      (isOpen_lt (continuous_apply 2).abs continuous_const)
  have hg_sub_Rplus : ∀ x, g x ≤ 0 → x ∈ Rplus := fun x hx => by
    have h1 : ‖spatialGraphProjection 0 1 x‖ - ρ ≤ 0 := (le_max_left _ _).trans hx
    have h2 : |x 2| - H ≤ 0 := (le_max_right _ _).trans hx
    exact ⟨by linarith, by linarith⟩
  have hg_close : ∀ u : ℝ,
      |g (surfaceCartesianEquiv (γU (u : loopCircle) : 𝔼)) -
        g (surfaceCartesianEquiv (φ (complexCircleTraversal u)))| < δ_g / 2 := fun u => by
    have h1 := hδug _ (hγ_ball u) _ (ball_subset_closedBall (hφ_ball _ (sphere_subset_closedBall (complexCircleTraversal u).2)))
      (by rw [hγ_dist u]; exact h3ℓ_ug)
    rw [Real.dist_eq] at h1; exact h1.trans_le hεp_g
  have hhf_close_sign : ∀ u : ℝ,
      |hf (surfaceCartesianEquiv (γU (u : loopCircle) : 𝔼)) -
        hf (surfaceCartesianEquiv (φ (complexCircleTraversal u)))| < δ_sign / 2 := fun u => by
    have h1 := hδuhf _ (hγ_ball u) _ (ball_subset_closedBall (hφ_ball _ (sphere_subset_closedBall (complexCircleTraversal u).2)))
      (by rw [hγ_dist u]; exact h3ℓ_uhf)
    rw [Real.dist_eq] at h1; exact h1.trans_le hεp_sign
  have hhf_close_hf : ∀ u : ℝ,
      |hf (surfaceCartesianEquiv (γU (u : loopCircle) : 𝔼)) -
        hf (surfaceCartesianEquiv (φ (complexCircleTraversal u)))| < δ_hf / 2 := fun u => by
    have h1 := hδuhf _ (hγ_ball u) _ (ball_subset_closedBall (hφ_ball _ (sphere_subset_closedBall (complexCircleTraversal u).2)))
      (by rw [hγ_dist u]; exact h3ℓ_uhf)
    rw [Real.dist_eq] at h1; exact h1.trans_le hεp_hf
  have hP_in_strict : ∀ t ∈ Icc τ₀ τ₁, g (F (complexCircleTraversal t)) < 0 := fun t ht => by
    obtain ⟨u, hu, hψu⟩ := hIcc_in t ht
    have hQeq : (Q (complexCircleTraversal t) : 𝔼) = (γU (u : loopCircle) : 𝔼) := by rw [hQ_trav t, hψu]
    dsimp only [F]; rw [hQeq]; linarith [hφ_in u hu, (abs_lt.mp (hg_close u)).2]
  have hRplus_near : ∀ z ∈ sphere (0 : ℂ) 1, F z ∈ Rplus → z ∈ Near := fun z hz hR => by
    by_contra hzNot
    have hbig := hFar_big z hz hzNot
    have hsq : ‖(Q z : 𝔼)‖ ^ 2 < R_F ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      have hp : (F z 0) ^ 2 + (F z 1) ^ 2 = ‖spatialGraphProjection 0 1 (F z)‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [spatialGraphProjection, sq]
      have h1 : ‖spatialGraphProjection 0 1 (F z)‖ ^ 2 ≤ r₀_II ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hR.1.le 2
      have h2 : (F z 2) ^ 2 ≤ (H + η) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hR.2.le 2
      change (F z 0) ^ 2 + (F z 1) ^ 2 + (F z 2) ^ 2 < R_F ^ 2
      nlinarith only [hp, h1, h2, hR_F_box]
    nlinarith only [hbig, hsq, hR_F_pos]
  have hP_out : ∀ t ∈ Icc τ₁ (τ₀ + 1), g (F (complexCircleTraversal t)) ≤ 0 →
      hf_s (F (complexCircleTraversal t)) ≠ 0 := by
    intro t ht hg_le
    obtain ⟨u, hu, hψu⟩ := hIcc_out t ht
    have hQeq : (Q (complexCircleTraversal t) : 𝔼) = (γU (u : loopCircle) : 𝔼) := by rw [hQ_trav t, hψu]
    dsimp only [F] at hg_le ⊢; rw [hQeq] at hg_le ⊢
    have hp_x : ‖spatialGraphProjection 0 1 (surfaceCartesianEquiv (γU (u : loopCircle) : 𝔼))‖ ≤ ρ := by
      have := (le_max_left _ _).trans hg_le; linarith
    have hz_x : |surfaceCartesianEquiv (γU (u : loopCircle) : 𝔼) 2| ≤ H := by
      have := (le_max_right _ _).trans hg_le; linarith
    have hp_y : ‖spatialGraphProjection 0 1 (surfaceCartesianEquiv (φ (complexCircleTraversal u)))‖ ≤ ρ_plus := by
      have h1 := hproj_lip (γU (u : loopCircle) : 𝔼) (φ (complexCircleTraversal u))
      rw [hγ_dist u] at h1
      have h2 := norm_sub_norm_le
        (spatialGraphProjection 0 1 (surfaceCartesianEquiv (φ (complexCircleTraversal u))))
        (spatialGraphProjection 0 1 (surfaceCartesianEquiv (γU (u : loopCircle) : 𝔼)))
      rw [norm_sub_rev] at h2; linarith
    have hz_y : |surfaceCartesianEquiv (φ (complexCircleTraversal u)) 2| ≤ H + η := by
      have h1 := hcoord_lip (γU (u : loopCircle) : 𝔼) (φ (complexCircleTraversal u)) 2
      rw [hγ_dist u] at h1
      have h2 := abs_sub_abs_le_abs_sub (surfaceCartesianEquiv (φ (complexCircleTraversal u)) 2)
        (surfaceCartesianEquiv (γU (u : loopCircle) : 𝔼) 2)
      rw [abs_sub_comm] at h2; linarith
    rcases hφ_out u hu with hfar_y | hhf_y
    · exfalso
      have hsq : ‖φ (complexCircleTraversal u)‖ ^ 2 < R_F ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
        have hp_sq : (surfaceCartesianEquiv (φ (complexCircleTraversal u)) 0) ^ 2 +
            (surfaceCartesianEquiv (φ (complexCircleTraversal u)) 1) ^ 2 =
            ‖spatialGraphProjection 0 1 (surfaceCartesianEquiv (φ (complexCircleTraversal u)))‖ ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; simp [spatialGraphProjection, sq]
        have h1 : ‖spatialGraphProjection 0 1 (surfaceCartesianEquiv (φ (complexCircleTraversal u)))‖ ^ 2 ≤ r₀_II ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
        have h2 : (surfaceCartesianEquiv (φ (complexCircleTraversal u)) 2) ^ 2 ≤ (H + η) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hz_y 2
        change (surfaceCartesianEquiv (φ (complexCircleTraversal u)) 0) ^ 2 +
          (surfaceCartesianEquiv (φ (complexCircleTraversal u)) 1) ^ 2 +
          (surfaceCartesianEquiv (φ (complexCircleTraversal u)) 2) ^ 2 < R_F ^ 2
        nlinarith only [hp_sq, h1, h2, hR_F_box]
      nlinarith only [hfar_y, hsq, hδrad_pos, hR_F_pos]
    · have hbig := hhf_y ⟨hp_y, hz_y⟩
      have hcl := hhf_close_hf u
      have hnz : hf (surfaceCartesianEquiv (γU (u : loopCircle) : 𝔼)) ≠ 0 := fun h0 => by
        rw [h0, zero_sub, abs_neg] at hcl; linarith
      dsimp only [hf_s]
      exact mul_ne_zero (by rcases hsign_cases with rfl | rfl <;> norm_num) hnz
  have hP_up : 0 < hf_s (F (complexCircleTraversal τ₁)) := by
    dsimp only [hf_s, F]
    rcases hsign_cases with rfl | rfl
    · rw [one_mul, hQ_trav τ₁, (hsign1 rfl).2]; linarith [(abs_lt.mp (hhf_close_sign t₁)).1, hφ_t1]
    · rw [hQ_trav τ₁, (hsignm1 rfl).2]; linarith [(abs_lt.mp (hhf_close_sign t₀)).2, hφ_t0]
  have hP_down : hf_s (F (complexCircleTraversal τ₀)) < 0 := by
    dsimp only [hf_s, F]
    rcases hsign_cases with rfl | rfl
    · rw [one_mul, hQ_trav τ₀, (hsign1 rfl).1]; linarith [(abs_lt.mp (hhf_close_sign t₀)).2, hφ_t0]
    · rw [hQ_trav τ₀, (hsignm1 rfl).1]; linarith [(abs_lt.mp (hhf_close_sign t₁)).1, hφ_t1]
  obtain ⟨c, hc_ball, hgc0, hhfsc0, hjoin, hrecov⟩ :=
    hescape hg_cont hhfs_cont hRplus_open hg_sub_Rplus hτ01 hτ10
      (fun t ht => (hP_in_strict t ht).le) (fun t ht h0 => absurd h0 (hP_in_strict t ht).ne)
      hP_out hP_up hP_down (fun _ hx => hx.1.le) hRplus_near
  have hhfc0 : hf (F c) = 0 := by
    dsimp only [hf_s] at hhfsc0
    exact (mul_eq_zero.mp hhfsc0).resolve_left (by rcases hsign_cases with rfl | rfl <;> norm_num)
  obtain ⟨hnorm_Fc, harg_Ioo, hsand_lo, hsand_hi⟩ :=
    cm1_thmIII24_channel_bounds hr_in hMu hr_box hx_P hρ hρ_plus hr₀_II hr_out hH
      hmg hΨ_U hdec hu_bdd (fun m _ => hQ_avoid_all c (ball_subset_closedBall hc_ball) m) hgc0 hhfc0
  exact ⟨Ω, ℓ, hℓ_pos, h, γU, q, Q, hγ_sm, hq, hQ, hcore, hharm, hReg,
    fun z hz => (hinΩB z hz).2, hQ_avoid_all, hγ_notSav,
    Near, c, τ₁, hNear_sub, hNear_conn, hNear_slab, hFar_big, hc_ball, hnorm_Fc, harg_Ioo,
    hsand_lo, hsand_hi, hτ1_Near, hjoin, hrecov⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm1_thmIII24_shifted_generic_disks
#print axioms TwoAxisHelicoid.cm1_thmIII24_global_avoid_pushoff_disk
