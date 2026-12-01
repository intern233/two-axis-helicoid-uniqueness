import TwoAxisHelicoid.ThinSlabPropII13DiskRad
import TwoAxisHelicoid.PStarTopology

/-!
# Thin-slab CM IV Prop II.1.3 generic outer disk, boundary spiral arcs, and crosscut engine

Constructs the generic transverse outer disk `D = Σ_{y, R_out}` (`R_out ∈ (R_loc/(4 C₂) - s, R_loc/(4 C₂) - s/2)`),
the two disjoint boundary spiral arcs `τ₁, τ₂ : Icc → S¹` via `thinSlab_sphere_radial_graph_arc`,
and the reusable crosscut theorem `thinSlab_disk_cut_at_angles` splitting `D` along any pair of
radial rays `(t₁, t₂)` + core arc in `Σ_{y, 2 * s}`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Metric Matrix Topology Filter Function InnerProductSpace Manifold
open scoped Matrix RealInnerProductSpace ContDiff Manifold ENNReal

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ## 1. Generic outer disk and boundary spiral-arc bundle -/

/-- Generic outer disk `D = Σ_{y, R_out}` with closed-disk homeomorphism `H_D`, boundary circle
homeomorphism `eC`, radial sphere-exit graphs `rStar₁, rStar₂`, and midpoint separator `F_mid`. -/
structure ThinSlabDiskBaseData
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀)
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₂ C₃ : ℝ}
    (g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃)
    (ds : ThinSlabDoubleSpiralData d g) where
  R_out : ℝ
  R_out_mem : R_out ∈ Ioo (R_loc / (4 * C₂) - s) (R_loc / (4 * C₂) - s / 2)
  D : Set M
  D_eq : D = thinSlabExtrinsicBallComponent Y V y R_out
  D_open : IsOpen D
  y_in_D : y ∈ D
  D_cl_sub_V : closure D ⊆ V
  D_compact : IsCompact (closure D)
  D_maps : MapsTo (coordinateToEuclidean ∘ Y) D (ball (coordinateToEuclidean (Y y)) R_out)
  D_fr_sphere : ∀ q ∈ frontier D, dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) = R_out
  H_D : closedBall (0 : ℂ) 1 ≃ₜ closure D
  H_D_ball : ∀ z : closedBall (0 : ℂ) 1, z.1 ∈ ball (0 : ℂ) 1 ↔ (H_D z).1 ∈ D
  eC : sphere (0 : ℂ) 1 ≃ₜ frontier D
  eC_val : ∀ z : sphere (0 : ℂ) 1, (eC z).1 = (H_D ⟨z.1, sphere_subset_closedBall z.2⟩).1
  rStar₁ : ℝ → ℝ
  rStar₂ : ℝ → ℝ
  rStar₁_cont : ContinuousOn rStar₁ (Icc (g.α + Real.pi) (g.α + 2 * Real.pi * (N : ℝ) - Real.pi))
  rStar₂_cont : ContinuousOn rStar₂ (Icc (ds.α₂ + Real.pi / 2)
    (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi / 2))
  rStar₁_spec : ∀ θ ∈ Icc (g.α + Real.pi) (g.α + 2 * Real.pi * (N : ℝ) - Real.pi),
    rStar₁ θ ∈ Ioc ((4 / 5 : ℝ) * s) R_out ∧ rStar₁ θ < R_loc / (3 * C₂) ∧
    rStar₁ θ ^ 2 + ds.u_norm ((Real.log (rStar₁ θ) : ℂ) + (θ : ℂ) * I) ^ 2 = R_out ^ 2
  rStar₂_spec : ∀ θ ∈ Icc (ds.α₂ + Real.pi / 2) (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi / 2),
    rStar₂ θ ∈ Ioc ((4 / 5 : ℝ) * s) R_out ∧ rStar₂ θ < R_loc / (4 * C₂) - s / 4 ∧
    rStar₂ θ ^ 2 + ds.u₂_norm ((Real.log (rStar₂ θ) : ℂ) + (θ : ℂ) * I) ^ 2 = R_out ^ 2
  rStar₁_lt_iff : ∀ θ ∈ Icc (g.α + Real.pi) (g.α + 2 * Real.pi * (N : ℝ) - Real.pi),
    ∀ ρ ∈ Icc ((4 / 5 : ℝ) * s) (R_loc / (3 * C₂)),
      ρ ^ 2 + ds.u_norm ((Real.log ρ : ℂ) + (θ : ℂ) * I) ^ 2 < R_out ^ 2 ↔ ρ < rStar₁ θ
  rStar₂_lt_iff : ∀ θ ∈ Icc (ds.α₂ + Real.pi / 2) (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi / 2),
    ∀ ρ ∈ Icc ((4 / 5 : ℝ) * s) (R_loc / (4 * C₂) - s / 4),
      ρ ^ 2 + ds.u₂_norm ((Real.log ρ : ℂ) + (θ : ℂ) * I) ^ 2 < R_out ^ 2 ↔ ρ < rStar₂ θ
  g_ray_in_D : ∀ θ ∈ Icc (g.α + Real.pi) (g.α + 2 * Real.pi * (N : ℝ) - Real.pi),
    ∀ ρ ∈ Ico ((4 / 5 : ℝ) * s) (rStar₁ θ), g.Ψ ((Real.log ρ : ℂ) + (θ : ℂ) * I) ∈ D
  Ψ₂_ray_in_D : ∀ θ ∈ Icc (ds.α₂ + Real.pi / 2) (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi / 2),
    ∀ ρ ∈ Ico ((4 / 5 : ℝ) * s) (rStar₂ θ), ds.Ψ₂ ((Real.log ρ : ℂ) + (θ : ℂ) * I) ∈ D
  g_end_fr : ∀ θ ∈ Icc (g.α + Real.pi) (g.α + 2 * Real.pi * (N : ℝ) - Real.pi),
    g.Ψ ((Real.log (rStar₁ θ) : ℂ) + (θ : ℂ) * I) ∈ frontier D
  Ψ₂_end_fr : ∀ θ ∈ Icc (ds.α₂ + Real.pi / 2) (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi / 2),
    ds.Ψ₂ ((Real.log (rStar₂ θ) : ℂ) + (θ : ℂ) * I) ∈ frontier D
  τ₁ : ℝ → sphere (0 : ℂ) 1
  τ₂ : ℝ → sphere (0 : ℂ) 1
  τ₁_eq : ∀ θ ∈ Icc (g.α + Real.pi) (g.α + 2 * Real.pi * (N : ℝ) - Real.pi),
    (eC (τ₁ θ)).1 = g.Ψ ((Real.log (rStar₁ θ) : ℂ) + (θ : ℂ) * I)
  τ₂_eq : ∀ θ ∈ Icc (ds.α₂ + Real.pi / 2) (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi / 2),
    (eC (τ₂ θ)).1 = ds.Ψ₂ ((Real.log (rStar₂ θ) : ℂ) + (θ : ℂ) * I)
  τ₁_cont : ContinuousOn τ₁ (Icc (g.α + Real.pi) (g.α + 2 * Real.pi * (N : ℝ) - Real.pi))
  τ₂_cont : ContinuousOn τ₂ (Icc (ds.α₂ + Real.pi / 2) (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi / 2))
  τ₁_inj : InjOn τ₁ (Icc (g.α + Real.pi) (g.α + 2 * Real.pi * (N : ℝ) - Real.pi))
  τ₂_inj : InjOn τ₂ (Icc (ds.α₂ + Real.pi / 2) (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi / 2))
  τ_disj : Disjoint
    (τ₁ '' Icc (g.α + Real.pi) (g.α + 2 * Real.pi * (N : ℝ) - Real.pi))
    (τ₂ '' Icc (ds.α₂ + Real.pi / 2) (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi / 2))
  F_mid : sphere (0 : ℂ) 1 → ℝ
  F_mid_def : ∀ z : sphere (0 : ℂ) 1,
    F_mid z = ds.L_norm (Y (eC z).1 - Y y) 2 -
      thinSlabCappedSep Y ds.L_norm y ds.u_norm s (R_loc / (4 * C₂))
        (g.α + 2 * Real.pi * ((N / 2 : ℕ) : ℝ)) (eC z).1
  F_mid_cont : Continuous F_mid
  F_mid_pos₁ : 0 < F_mid (τ₁ (g.α + Real.pi))
  F_mid_pos₂ : 0 < F_mid (τ₂ (ds.α₂ + Real.pi / 2))
  F_mid_neg₁ : F_mid (τ₁ (g.α + 2 * Real.pi * (N : ℝ) - Real.pi)) < 0
  F_mid_neg₂ : F_mid (τ₂ (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi / 2)) < 0
  F_mid_zero : ∀ z : sphere (0 : ℂ) 1, F_mid z = 0 →
    z ∈ τ₁ '' Icc (g.α + Real.pi) (g.α + 2 * Real.pi * (N : ℝ) - Real.pi) ∪
        τ₂ '' Icc (ds.α₂ + Real.pi / 2) (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi / 2)

/-! ## 2. Constructing `ThinSlabDiskBaseData` -/

/-- Builds `ThinSlabDiskBaseData d g ds` for any double-spiral package `ds`. -/
theorem thinSlab_propII13_disk_base
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀)
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s)
    (hR_pos : 0 < R_loc) (hB : dist (coordinateToEuclidean (Y y)) 0 + R_loc < 2 * r)
    (hN : 24 ≤ N) (hε_pos : 0 < ε) (hε_milli : ε ≤ 1 / 1000)
    (hC₂ : 8 ≤ C₂) (hscale : 8 * C₂ * thinSlabPropII13C0 * s < R_loc)
    (g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃)
    (ds : ThinSlabDoubleSpiralData d g) :
    Nonempty (ThinSlabDiskBaseData d g ds) := by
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
  have hN24 : (24 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have instSC_M : SecondCountableTopology M :=
    IsEmbedding.secondCountableTopology d.closedEmbedding.isEmbedding
  obtain ⟨H_V, hH_V⟩ := d.closedDisk
  have haway : ∀ q ∈ frontier V, R_loc / (4 * C₂) - s / 2 <
      dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) := by
    intro q hq
    have hfr : dist (coordinateToEuclidean (Y q)) 0 = 2 * r := mem_sphere.mp (d.frontierOnSphere q hq)
    have htri := dist_triangle (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) 0
    have hR4_lt : R_loc / (4 * C₂) < R_loc := by
      have := div_le_div_of_nonneg_left hR_pos.le (by norm_num : (0 : ℝ) < 32) (by linarith only [hC₂] : (32 : ℝ) ≤ 4 * C₂)
      linarith only [this, hR_pos]
    linarith only [hfr, htri, hB, hR4_lt, hs_pos]
  obtain ⟨R_out, hR_out_mem, hcomp_all⟩ := @pstar_T1_generic_ball_components_are_disks M _ _ instSC_M _ Y
    d.closedEmbedding.continuous d.regular d.minimal _ d.openV H_V hH_V
    (coordinateToEuclidean (Y y)) (R_loc / (4 * C₂) - s) (R_loc / (4 * C₂) - s / 2)
    (by linarith only [hs_out4, hs_pos]) (by linarith only [hs_pos]) haway
  have hR_out_pos : 0 < R_out := by linarith only [hR_out_mem.1, hs_out4, hs_pos]
  have hR_out_gt48 : 48 * s < R_out := by linarith only [hR_out_mem.1, hs_out4, hs_pos]
  obtain ⟨hD_open_raw, hy_D, hD_cl_V, hD_comp, hD_maps, hD_fr_raw, ⟨H_D, hH_D⟩, -⟩ :=
    hcomp_all y hp.memV (mem_ball_self hR_out_pos)
  set D : Set M := thinSlabExtrinsicBallComponent Y V y R_out
  have hD_open : IsOpen D := hD_open_raw
  have hD_fr : ∀ q ∈ frontier D, dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) = R_out :=
    fun q hq => mem_sphere.mp (hD_fr_raw q hq)
  -- Boundary homeomorphism `eC : sphere 0 1 ≃ₜ frontier D` strictly tied to `H_D`.
  have hfr_iff : ∀ z : closedBall (0 : ℂ) 1, z.1 ∈ sphere (0 : ℂ) 1 ↔ (H_D z).1 ∈ frontier D := by
    intro z
    have hnotball : z.1 ∈ sphere (0 : ℂ) 1 ↔ z.1 ∉ ball (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm, mem_ball_zero_iff, not_lt]
      exact ⟨fun h => h.ge, fun h => le_antisymm (mem_closedBall_zero_iff.mp z.2) h⟩
    rw [hnotball, frontier, hD_open.interior_eq]
    exact ⟨fun h => ⟨(H_D z).2, fun hU => h ((hH_D z).mpr hU)⟩, fun h hb => h.2 ((hH_D z).mp hb)⟩
  let eC : sphere (0 : ℂ) 1 ≃ₜ frontier D :=
    { toFun := fun z => ⟨(H_D ⟨z.1, sphere_subset_closedBall z.2⟩).1, (hfr_iff ⟨z.1, sphere_subset_closedBall z.2⟩).mp z.2⟩
      invFun := fun x => ⟨(H_D.symm ⟨x.1, frontier_subset_closure x.2⟩).1,
        (hfr_iff (H_D.symm ⟨x.1, frontier_subset_closure x.2⟩)).mpr (by rw [Homeomorph.apply_symm_apply]; exact x.2)⟩
      left_inv := fun z => Subtype.ext (by
        change (H_D.symm ⟨(H_D ⟨z.1, sphere_subset_closedBall z.2⟩).1, _⟩).1 = z.1
        rw [Subtype.coe_eta, Homeomorph.symm_apply_apply])
      right_inv := fun x => Subtype.ext (by
        change (H_D ⟨(H_D.symm ⟨x.1, frontier_subset_closure x.2⟩).1, _⟩).1 = x.1
        rw [Subtype.coe_eta, Homeomorph.apply_symm_apply])
      continuous_toFun := Continuous.subtype_mk
        (continuous_subtype_val.comp (H_D.continuous.comp (continuous_inclusion sphere_subset_closedBall))) _
      continuous_invFun := Continuous.subtype_mk
        (continuous_subtype_val.comp (H_D.symm.continuous.comp (continuous_inclusion frontier_subset_closure))) _ }
  -- Tight height bounds and `dist² = ρ² + u²` for `g.Ψ` and `ds.Ψ₂`.
  have htight := thinSlab_doubleSpiral_tight_height hp hε_pos hε_milli hN hC₂ hscale ds
  have hdist_sq₁ : ∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N,
      dist (coordinateToEuclidean (Y (g.Ψ w))) (coordinateToEuclidean (Y y)) ^ 2 =
        Real.exp w.re ^ 2 + ds.u_norm w ^ 2 := by
    intro w hw
    have hd : dist (coordinateToEuclidean (Y (g.Ψ w))) (coordinateToEuclidean (Y y)) =
        ‖coordinateToEuclidean (ds.L_norm (Y (g.Ψ w) - Y y))‖ := by
      rw [orthogonal_coord_norm_eq ds.L_orth, map_sub, dist_eq_norm]
    rw [hd, ← real_inner_self_eq_norm_sq, ds.mg_norm.graph w hw, coordinateToEuclidean_apply,
      EuclideanSpace.inner_toLp_toLp, star_trivial]
    simp only [dotProduct, Fin.sum_univ_three, logarithmicGraph, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have h1 : (Complex.exp w).re ^ 2 + (Complex.exp w).im ^ 2 = Real.exp w.re ^ 2 := by
      have h2 : (Complex.exp w).re ^ 2 + (Complex.exp w).im ^ 2 = ‖Complex.exp w‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [h2, Complex.norm_exp]
    nlinarith only [h1]
  have hdist_sq₂ : ∀ w ∈ thinSlabOtherHalfUExt s R_loc C₂ g.α N,
      dist (coordinateToEuclidean (Y (ds.Ψ₂ w))) (coordinateToEuclidean (Y y)) ^ 2 =
        Real.exp w.re ^ 2 + ds.u₂_norm w ^ 2 := by
    intro w hw
    have hd : dist (coordinateToEuclidean (Y (ds.Ψ₂ w))) (coordinateToEuclidean (Y y)) =
        ‖coordinateToEuclidean (ds.L_norm (Y (ds.Ψ₂ w) - Y y))‖ := by
      rw [orthogonal_coord_norm_eq ds.L_orth, map_sub, dist_eq_norm]
    rw [hd, ← real_inner_self_eq_norm_sq, ds.Ψ₂_graph_ext w hw, coordinateToEuclidean_apply,
      EuclideanSpace.inner_toLp_toLp, star_trivial]
    simp only [dotProduct, Fin.sum_univ_three, logarithmicGraph, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have h1 : (Complex.exp w).re ^ 2 + (Complex.exp w).im ^ 2 = Real.exp w.re ^ 2 := by
      have h2 : (Complex.exp w).re ^ 2 + (Complex.exp w).im ^ 2 = ‖Complex.exp w‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [h2, Complex.norm_exp]
    nlinarith only [h1]
  -- Construct `rStar₁` on `[g.α + π, g.α + 2π N - π]`.
  let θ₁_a := g.α + Real.pi
  let θ₁_b := g.α + 2 * Real.pi * (N : ℝ) - Real.pi
  have hR3_lt2 : R_loc / (3 * C₂) < R_loc / (2 * C₂) := by
    have hpos : 0 < R_loc / C₂ := div_pos hR_pos hC₂_pos
    have h1 : R_loc / (3 * C₂) = (1 / 3 : ℝ) * (R_loc / C₂) := by ring
    have h2 : R_loc / (2 * C₂) = (1 / 2 : ℝ) * (R_loc / C₂) := by ring
    linarith only [hpos, h1, h2]
  have hdom₁ : ∀ p ∈ Icc ((4 / 5 : ℝ) * s) (R_loc / (3 * C₂)) ×ˢ Icc θ₁_a θ₁_b,
      (Real.log p.1 : ℂ) + (p.2 : ℂ) * I ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N := by
    intro p hp'
    have hρp : 0 < p.1 := by linarith only [hp'.1.1, hs_pos]
    exact ⟨by simp; exact Real.log_lt_log (by positivity) (by linarith only [hp'.1.1, hs_pos]),
           by simp; exact Real.log_lt_log hρp (hp'.1.2.trans_lt hR3_lt2),
           by simp; dsimp [θ₁_a] at hp'; linarith only [hp'.2.1, Real.pi_pos],
           by simp; dsimp [θ₁_b] at hp'; linarith only [hp'.2.2, Real.pi_pos]⟩
  have hmg₁_self : AlmostFlatMultigraph (fun q => Y q - Y y) (surfaceCurvatureScale (fun q => Y q - Y y))
      ds.L_norm g.Ψ ds.u_norm (s / 4) (R_loc / (2 * C₂)) g.α N ε :=
    { orthogonal := ds.mg_norm.orthogonal
      continuous := ds.mg_norm.continuous
      graph := ds.mg_norm.graph
      smooth := ds.mg_norm.smooth
      minimal := ds.mg_norm.minimal
      gradient := ds.mg_norm.gradient
      curvature := fun w hw => by
        have hcurv := ds.mg_norm.curvature w hw
        have heq : (fun q => Y q - Y y) = fun q => (-Y y) + (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) (Y q) := by
          funext q; simp [sub_eq_add_neg, add_comm]
        rw [heq, thinSlab_surfaceCurvatureScale_orthogonal_affine _ (fun _ _ => rfl) (-Y y)]
        exact hcurv }
  obtain ⟨rStar₁, hr₁_cont, hr₁_spec, hr₁_iff⟩ := thinSlab_build_rStar₁ hp hR_pos hN hε_pos hε_milli hC₂ hscale ds hR_out_mem
  -- Construct `rStar₂` on `[ds.α₂ + π/2, ds.α₂ + 2π(N - 2) - π/2]`.
  let θ₂_a := ds.α₂ + Real.pi / 2
  let θ₂_b := ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi / 2
  let r_hi₂ := R_loc / (4 * C₂) - s / 4
  have hr_hi₂_lt : r_hi₂ < R_loc / (4 * C₂) := by dsimp [r_hi₂]; linarith only [hs_pos]
  have hR_out_lt₂ : R_out < r_hi₂ := by dsimp [r_hi₂]; linarith only [hR_out_mem.2, hs_pos]
  have hdom₂ : ∀ p ∈ Icc ((4 / 5 : ℝ) * s) r_hi₂ ×ˢ Icc θ₂_a θ₂_b,
      (Real.log p.1 : ℂ) + (p.2 : ℂ) * I ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) ds.α₂ (N - 2) := by
    intro p hp'
    have hρp : 0 < p.1 := by linarith only [hp'.1.1, hs_pos]
    exact ⟨by simp; exact Real.log_lt_log (by positivity) (by linarith only [hp'.1.1, hs_pos]),
           by simp; exact Real.log_lt_log hρp (hp'.1.2.trans_lt hr_hi₂_lt),
           by simp; dsimp [θ₂_a] at hp'; linarith only [hp'.2.1, Real.pi_pos],
           by simp; dsimp [θ₂_b] at hp'; linarith only [hp'.2.2, Real.pi_pos]⟩
  have hreg₂_sub_ext : ∀ w ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) ds.α₂ (N - 2),
      w ∈ thinSlabOtherHalfUExt s R_loc C₂ g.α N := by
    intro w hw
    have hα₂ := ds.α₂_eq
    have h1 : R_loc / (4 * C₂) < (7 / 24 : ℝ) * R_loc / C₂ := by
      have hpos : 0 < R_loc / (4 * C₂) := by linarith only [hs_out4, hs_pos]
      linarith only [hpos, show (7 / 24 : ℝ) * R_loc / C₂ = (7 / 6 : ℝ) * (R_loc / (4 * C₂)) by ring]
    exact ⟨(Real.log_lt_log (by positivity) (by linarith only [hs_pos])).trans hw.1,
           hw.2.1.trans (Real.log_lt_log (by linarith only [hs_out4, hs_pos]) h1),
           by rw [hα₂] at hw; linarith only [hw.2.2.1, Real.pi_pos],
           by rw [hα₂] at hw; nlinarith only [hw.2.2.2, hN2, Real.pi_pos]⟩
  have hmg₂_norm_self : AlmostFlatMultigraph (fun q => Y q - Y y) (surfaceCurvatureScale (fun q => Y q - Y y))
      ds.L_norm ds.Ψ₂ ds.u₂_norm (3 * s / 4) (R_loc / (4 * C₂)) ds.α₂ (N - 2) (1 / 1000) := by
    have hbase : AlmostFlatMultigraph (fun q => Y q - Y y) (surfaceCurvatureScale Y) ds.L_norm
        ds.Ψ₂ ds.u₂_norm (3 * s / 4) (R_loc / (4 * C₂)) ds.α₂ (N - 2) (1 / 1000) := by
      rcases ds.choice with ⟨hff, hL, _⟩ | ⟨hft, hL, _⟩
      · rw [hL, ds.u₂_norm_eq.1 hff]; exact ds.mg₂
      · rw [hL, ds.u₂_norm_eq.2 hft]; exact almostFlatMultigraph_flip_sign ds.mg₂
    refine ⟨hbase.orthogonal, hbase.continuous, hbase.graph, hbase.smooth, hbase.minimal, hbase.gradient, ?_⟩
    intro w hw
    have hcurv := hbase.curvature w hw
    have heq : (fun q => Y q - Y y) = fun q => (-Y y) + (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) (Y q) := by
      funext q; simp [sub_eq_add_neg, add_comm]
    rw [heq, thinSlab_surfaceCurvatureScale_orthogonal_affine _ (fun _ _ => rfl) (-Y y)]
    exact hcurv
  have htight₂ : ∀ ρ ∈ Icc ((4 / 5 : ℝ) * s) r_hi₂, ∀ θ ∈ Icc θ₂_a θ₂_b,
      |ds.u₂_norm ((Real.log ρ : ℂ) + (θ : ℂ) * I)| ≤ (175 / 100 : ℝ) * s + (1 / 1000 : ℝ) * |ρ - s| := by
    intro ρ hρ θ hθ
    have hρp : 0 < ρ := by linarith only [hρ.1, hs_pos]
    have h := htight.2 _ (hreg₂_sub_ext _ (hdom₂ (ρ, θ) ⟨hρ, hθ⟩))
    have hre : ((Real.log ρ : ℂ) + (θ : ℂ) * I).re = Real.log ρ := by simp
    rw [hre, Real.exp_log hρp] at h; exact h
  have hN2_ge22 : (22 : ℝ) ≤ ((N - 2 : ℕ) : ℝ) := by exact_mod_cast (show 22 ≤ N - 2 by omega)
  obtain ⟨rStar₂, hr₂_cont, hr₂_spec, hr₂_iff⟩ := thinSlab_build_rStar₂ hp hN hε_pos hε_milli hC₂ hscale ds hR_out_mem
  -- Prove radial rays lie in `D` for `ρ < rStar` and land on `frontier D` at `rStar`.
  have hB2_sub_D : thinSlabExtrinsicBallComponent Y V y (2 * s) ⊆ D :=
    connectedComponentIn_mono y (inter_subset_inter_right V
      (preimage_mono (ball_subset_ball (by linarith only [hR_out_gt48, hs_pos]))))
  have hg_ray_D : ∀ θ ∈ Icc θ₁_a θ₁_b, ∀ ρ ∈ Ico ((4 / 5 : ℝ) * s) (rStar₁ θ),
      g.Ψ ((Real.log ρ : ℂ) + (θ : ℂ) * I) ∈ D := by
    intro θ hθ ρ hρ
    let seg : ℝ → M := fun r => g.Ψ ((Real.log r : ℂ) + (θ : ℂ) * I)
    have hseg_cont : ContinuousOn seg (Icc ((4 / 5 : ℝ) * s) ρ) := by
      refine ds.mg_norm.continuous.comp (fun r hr => ?_) (fun r hr => hdom₁ (r, θ)
        ⟨⟨hr.1, hr.2.trans (hρ.2.le.trans (hr₁_spec θ hθ).2.1.le)⟩, hθ⟩)
      have hrp : 0 < r := by linarith only [hr.1, hs_pos]
      exact ((Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log hrp.ne')).add
        continuousAt_const).continuousWithinAt
    have hseg_sub : seg '' Icc ((4 / 5 : ℝ) * s) ρ ⊆
        V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (coordinateToEuclidean (Y y)) R_out := by
      rintro _ ⟨r, hr, rfl⟩
      have hrp : 0 < r := by linarith only [hr.1, hs_pos]
      have hw := hdom₁ (r, θ) ⟨⟨hr.1, hr.2.trans (hρ.2.le.trans (hr₁_spec θ hθ).2.1.le)⟩, hθ⟩
      refine ⟨(connectedComponentIn_subset _ _ (g.mapsTo_comp _ hw)).1, mem_ball.mpr ?_⟩
      have hsq := hdist_sq₁ _ hw
      have hre : ((Real.log r : ℂ) + (θ : ℂ) * I).re = Real.log r := by simp
      rw [hre, Real.exp_log hrp] at hsq
      have hlt_sq := (hr₁_iff θ hθ r ⟨hr.1, hr.2.trans (hρ.2.le.trans (hr₁_spec θ hθ).2.1.le)⟩).mpr (hr.2.trans_lt hρ.2)
      change dist (coordinateToEuclidean (Y (seg r))) (coordinateToEuclidean (Y y)) < R_out
      dsimp only [seg]; rw [← hsq] at hlt_sq
      nlinarith only [hlt_sq, dist_nonneg (x := coordinateToEuclidean (Y (g.Ψ ((Real.log r : ℂ) + (θ : ℂ) * I))))
        (y := coordinateToEuclidean (Y y)), hR_out_pos]
    have hbase : seg ((4 / 5 : ℝ) * s) ∈ D := hB2_sub_D (ds.g_in_B2s θ
      ⟨by dsimp [θ₁_a] at hθ; linarith only [hθ.1, Real.pi_pos],
       by dsimp [θ₁_b] at hθ; linarith only [hθ.2, Real.pi_pos]⟩)
    have hcomp_eq := (connectedComponentIn_eq hbase).symm
    change seg ρ ∈ D; dsimp only [D]; unfold thinSlabExtrinsicBallComponent; rw [← hcomp_eq]
    exact (isPreconnected_Icc.image seg hseg_cont).subset_connectedComponentIn
      ⟨(4 / 5 : ℝ) * s, left_mem_Icc.mpr hρ.1, rfl⟩ hseg_sub ⟨ρ, right_mem_Icc.mpr hρ.1, rfl⟩
  have hΨ₂_ray_D : ∀ θ ∈ Icc θ₂_a θ₂_b, ∀ ρ ∈ Ico ((4 / 5 : ℝ) * s) (rStar₂ θ),
      ds.Ψ₂ ((Real.log ρ : ℂ) + (θ : ℂ) * I) ∈ D := by
    intro θ hθ ρ hρ
    let seg : ℝ → M := fun r => ds.Ψ₂ ((Real.log r : ℂ) + (θ : ℂ) * I)
    have hseg_cont : ContinuousOn seg (Icc ((4 / 5 : ℝ) * s) ρ) := by
      refine hmg₂_norm_self.continuous.comp (fun r hr => ?_) (fun r hr => hdom₂ (r, θ)
        ⟨⟨hr.1, hr.2.trans (hρ.2.le.trans (hr₂_spec θ hθ).2.1.le)⟩, hθ⟩)
      have hrp : 0 < r := by linarith only [hr.1, hs_pos]
      exact ((Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log hrp.ne')).add
        continuousAt_const).continuousWithinAt
    have hseg_sub : seg '' Icc ((4 / 5 : ℝ) * s) ρ ⊆
        V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (coordinateToEuclidean (Y y)) R_out := by
      rintro _ ⟨r, hr, rfl⟩
      have hrp : 0 < r := by linarith only [hr.1, hs_pos]
      have hw := hdom₂ (r, θ) ⟨⟨hr.1, hr.2.trans (hρ.2.le.trans (hr₂_spec θ hθ).2.1.le)⟩, hθ⟩
      refine ⟨ds.Ψ₂_in_V_ext _ (hreg₂_sub_ext _ hw), mem_ball.mpr ?_⟩
      have hsq := hdist_sq₂ _ (hreg₂_sub_ext _ hw)
      have hre : ((Real.log r : ℂ) + (θ : ℂ) * I).re = Real.log r := by simp
      rw [hre, Real.exp_log hrp] at hsq
      have hlt_sq := (hr₂_iff θ hθ r ⟨hr.1, hr.2.trans (hρ.2.le.trans (hr₂_spec θ hθ).2.1.le)⟩).mpr (hr.2.trans_lt hρ.2)
      change dist (coordinateToEuclidean (Y (seg r))) (coordinateToEuclidean (Y y)) < R_out
      dsimp only [seg]; rw [← hsq] at hlt_sq
      nlinarith only [hlt_sq, dist_nonneg (x := coordinateToEuclidean (Y (ds.Ψ₂ ((Real.log r : ℂ) + (θ : ℂ) * I))))
        (y := coordinateToEuclidean (Y y)), hR_out_pos]
    have hbase : seg ((4 / 5 : ℝ) * s) ∈ D := hB2_sub_D (ds.Ψ₂_in_B2s θ
      ⟨by dsimp [θ₂_a] at hθ; linarith only [hθ.1, Real.pi_pos],
       by dsimp [θ₂_b] at hθ; linarith only [hθ.2, Real.pi_pos]⟩)
    have hcomp_eq := (connectedComponentIn_eq hbase).symm
    change seg ρ ∈ D; dsimp only [D]; unfold thinSlabExtrinsicBallComponent; rw [← hcomp_eq]
    exact (isPreconnected_Icc.image seg hseg_cont).subset_connectedComponentIn
      ⟨(4 / 5 : ℝ) * s, left_mem_Icc.mpr hρ.1, rfl⟩ hseg_sub ⟨ρ, right_mem_Icc.mpr hρ.1, rfl⟩
  have hg_end_fr : ∀ θ ∈ Icc θ₁_a θ₁_b, g.Ψ ((Real.log (rStar₁ θ) : ℂ) + (θ : ℂ) * I) ∈ frontier D := by
    intro θ hθ
    have hrs := hr₁_spec θ hθ
    have hcl : g.Ψ ((Real.log (rStar₁ θ) : ℂ) + (θ : ℂ) * I) ∈ closure D := by
      let seg : ℝ → M := fun r => g.Ψ ((Real.log r : ℂ) + (θ : ℂ) * I)
      have hcont : ContinuousOn seg (Icc ((4 / 5 : ℝ) * s) (rStar₁ θ)) :=
        ds.mg_norm.continuous.comp (fun r hr =>
          ((Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log (by linarith only [hr.1, hs_pos] : 0 < r).ne')).add
            continuousAt_const).continuousWithinAt)
          (fun r hr => hdom₁ (r, θ) ⟨⟨hr.1, hr.2.trans hrs.2.1.le⟩, hθ⟩)
      have him := image_closure_subset_closure_image
        (f := fun x : Icc ((4 / 5 : ℝ) * s) (rStar₁ θ) => seg x.1)
        (s := {x : Icc ((4 / 5 : ℝ) * s) (rStar₁ θ) | x.1 < rStar₁ θ})
        (continuousOn_iff_continuous_domRestrict.mp hcont)
      have hr_in : (⟨rStar₁ θ, right_mem_Icc.mpr hrs.1.1.le⟩ : Icc ((4 / 5 : ℝ) * s) (rStar₁ θ)) ∈
          closure {x : Icc ((4 / 5 : ℝ) * s) (rStar₁ θ) | x.1 < rStar₁ θ} := by
        rw [Metric.mem_closure_iff]; intro δ hδ
        let r' := max ((4 / 5 : ℝ) * s) (rStar₁ θ - δ / 2)
        refine ⟨⟨r', ⟨le_max_left _ _, max_le hrs.1.1.le (by linarith only [hδ])⟩⟩,
          max_lt hrs.1.1 (by linarith only [hδ]), ?_⟩
        change |rStar₁ θ - r'| < δ
        rw [abs_of_nonneg (sub_nonneg.mpr (max_le hrs.1.1.le (by linarith only [hδ])))]
        linarith only [le_max_right ((4 / 5 : ℝ) * s) (rStar₁ θ - δ / 2), hδ]
      exact closure_mono (by rintro _ ⟨x, hx, rfl⟩; exact hg_ray_D θ hθ x.1 ⟨x.2.1, hx⟩) (him ⟨_, hr_in, rfl⟩)
    refine ⟨hcl, fun hint => ?_⟩
    have hD_mem : g.Ψ ((Real.log (rStar₁ θ) : ℂ) + (θ : ℂ) * I) ∈ D := hD_open.interior_eq ▸ hint
    have hlt : dist (coordinateToEuclidean (Y (g.Ψ ((Real.log (rStar₁ θ) : ℂ) + (θ : ℂ) * I))))
        (coordinateToEuclidean (Y y)) < R_out := mem_ball.mp (hD_maps hD_mem)
    have hsq := hdist_sq₁ _ (hdom₁ (rStar₁ θ, θ) ⟨⟨hrs.1.1.le, hrs.2.1.le⟩, hθ⟩)
    have hre : ((Real.log (rStar₁ θ) : ℂ) + (θ : ℂ) * I).re = Real.log (rStar₁ θ) := by simp
    rw [hre, Real.exp_log (by linarith only [hrs.1.1, hs_pos]), hrs.2.2] at hsq
    nlinarith only [hsq, hlt, dist_nonneg (x := coordinateToEuclidean (Y (g.Ψ ((Real.log (rStar₁ θ) : ℂ) + (θ : ℂ) * I))))
      (y := coordinateToEuclidean (Y y)), hR_out_pos]
  have hΨ₂_end_fr : ∀ θ ∈ Icc θ₂_a θ₂_b, ds.Ψ₂ ((Real.log (rStar₂ θ) : ℂ) + (θ : ℂ) * I) ∈ frontier D := by
    intro θ hθ
    have hrs := hr₂_spec θ hθ
    have hcl : ds.Ψ₂ ((Real.log (rStar₂ θ) : ℂ) + (θ : ℂ) * I) ∈ closure D := by
      let seg : ℝ → M := fun r => ds.Ψ₂ ((Real.log r : ℂ) + (θ : ℂ) * I)
      have hcont : ContinuousOn seg (Icc ((4 / 5 : ℝ) * s) (rStar₂ θ)) :=
        hmg₂_norm_self.continuous.comp (fun r hr =>
          ((Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log (by linarith only [hr.1, hs_pos] : 0 < r).ne')).add
            continuousAt_const).continuousWithinAt)
          (fun r hr => hdom₂ (r, θ) ⟨⟨hr.1, hr.2.trans hrs.2.1.le⟩, hθ⟩)
      have him := image_closure_subset_closure_image
        (f := fun x : Icc ((4 / 5 : ℝ) * s) (rStar₂ θ) => seg x.1)
        (s := {x : Icc ((4 / 5 : ℝ) * s) (rStar₂ θ) | x.1 < rStar₂ θ})
        (continuousOn_iff_continuous_domRestrict.mp hcont)
      have hr_in : (⟨rStar₂ θ, right_mem_Icc.mpr hrs.1.1.le⟩ : Icc ((4 / 5 : ℝ) * s) (rStar₂ θ)) ∈
          closure {x : Icc ((4 / 5 : ℝ) * s) (rStar₂ θ) | x.1 < rStar₂ θ} := by
        rw [Metric.mem_closure_iff]; intro δ hδ
        let r' := max ((4 / 5 : ℝ) * s) (rStar₂ θ - δ / 2)
        refine ⟨⟨r', ⟨le_max_left _ _, max_le hrs.1.1.le (by linarith only [hδ])⟩⟩,
          max_lt hrs.1.1 (by linarith only [hδ]), ?_⟩
        change |rStar₂ θ - r'| < δ
        rw [abs_of_nonneg (sub_nonneg.mpr (max_le hrs.1.1.le (by linarith only [hδ])))]
        linarith only [le_max_right ((4 / 5 : ℝ) * s) (rStar₂ θ - δ / 2), hδ]
      exact closure_mono (by rintro _ ⟨x, hx, rfl⟩; exact hΨ₂_ray_D θ hθ x.1 ⟨x.2.1, hx⟩) (him ⟨_, hr_in, rfl⟩)
    refine ⟨hcl, fun hint => ?_⟩
    have hD_mem : ds.Ψ₂ ((Real.log (rStar₂ θ) : ℂ) + (θ : ℂ) * I) ∈ D := hD_open.interior_eq ▸ hint
    have hlt : dist (coordinateToEuclidean (Y (ds.Ψ₂ ((Real.log (rStar₂ θ) : ℂ) + (θ : ℂ) * I))))
        (coordinateToEuclidean (Y y)) < R_out := mem_ball.mp (hD_maps hD_mem)
    have hsq := hdist_sq₂ _ (hreg₂_sub_ext _ (hdom₂ (rStar₂ θ, θ) ⟨⟨hrs.1.1.le, hrs.2.1.le⟩, hθ⟩))
    have hre : ((Real.log (rStar₂ θ) : ℂ) + (θ : ℂ) * I).re = Real.log (rStar₂ θ) := by simp
    rw [hre, Real.exp_log (by linarith only [hrs.1.1, hs_pos]), hrs.2.2] at hsq
    nlinarith only [hsq, hlt, dist_nonneg (x := coordinateToEuclidean (Y (ds.Ψ₂ ((Real.log (rStar₂ θ) : ℂ) + (θ : ℂ) * I))))
      (y := coordinateToEuclidean (Y y)), hR_out_pos]
  -- Define boundary circle arcs `τ₁, τ₂` and midpoint separator `F_mid`.
  let τ₁ : ℝ → sphere (0 : ℂ) 1 := fun θ =>
    if hθ : θ ∈ Icc θ₁_a θ₁_b then eC.symm ⟨g.Ψ ((Real.log (rStar₁ θ) : ℂ) + (θ : ℂ) * I), hg_end_fr θ hθ⟩
    else ⟨1, by simp⟩
  let τ₂ : ℝ → sphere (0 : ℂ) 1 := fun θ =>
    if hθ : θ ∈ Icc θ₂_a θ₂_b then eC.symm ⟨ds.Ψ₂ ((Real.log (rStar₂ θ) : ℂ) + (θ : ℂ) * I), hΨ₂_end_fr θ hθ⟩
    else ⟨1, by simp⟩
  have hτ₁_eq : ∀ θ ∈ Icc θ₁_a θ₁_b, (eC (τ₁ θ)).1 = g.Ψ ((Real.log (rStar₁ θ) : ℂ) + (θ : ℂ) * I) := fun θ hθ => by
    simp only [τ₁, hθ, ↓reduceDIte, Homeomorph.apply_symm_apply]
  have hτ₂_eq : ∀ θ ∈ Icc θ₂_a θ₂_b, (eC (τ₂ θ)).1 = ds.Ψ₂ ((Real.log (rStar₂ θ) : ℂ) + (θ : ℂ) * I) := fun θ hθ => by
    simp only [τ₂, hθ, ↓reduceDIte, Homeomorph.apply_symm_apply]
  have hτ₁_cont : ContinuousOn τ₁ (Icc θ₁_a θ₁_b) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let f : Icc θ₁_a θ₁_b → frontier D := fun x => ⟨g.Ψ ((Real.log (rStar₁ x.1) : ℂ) + (x.1 : ℂ) * I), hg_end_fr x.1 x.2⟩
    have hf : Continuous f := Continuous.subtype_mk (by
      have hc : ContinuousOn (fun θ => g.Ψ ((Real.log (rStar₁ θ) : ℂ) + (θ : ℂ) * I)) (Icc θ₁_a θ₁_b) :=
        ds.mg_norm.continuous.comp (fun θ hθ =>
          ((Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
            ((Real.continuousAt_log (by linarith only [(hr₁_spec θ hθ).1.1, hs_pos] : 0 < rStar₁ θ).ne').comp_continuousWithinAt
              (hr₁_cont θ hθ))).add (Complex.continuous_ofReal.mul continuous_const).continuousWithinAt))
          (fun θ hθ => hdom₁ (rStar₁ θ, θ) ⟨⟨(hr₁_spec θ hθ).1.1.le, (hr₁_spec θ hθ).2.1.le⟩, hθ⟩)
      exact continuousOn_iff_continuous_domRestrict.mp hc) _
    exact (eC.symm.continuous.comp hf).congr fun x => by
      change eC.symm (f x) = τ₁ x.1
      simp only [τ₁, f, x.2, ↓reduceDIte]
  have hτ₂_cont : ContinuousOn τ₂ (Icc θ₂_a θ₂_b) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let f : Icc θ₂_a θ₂_b → frontier D := fun x => ⟨ds.Ψ₂ ((Real.log (rStar₂ x.1) : ℂ) + (x.1 : ℂ) * I), hΨ₂_end_fr x.1 x.2⟩
    have hf : Continuous f := Continuous.subtype_mk (by
      have hc : ContinuousOn (fun θ => ds.Ψ₂ ((Real.log (rStar₂ θ) : ℂ) + (θ : ℂ) * I)) (Icc θ₂_a θ₂_b) :=
        hmg₂_norm_self.continuous.comp (fun θ hθ =>
          ((Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
            ((Real.continuousAt_log (by linarith only [(hr₂_spec θ hθ).1.1, hs_pos] : 0 < rStar₂ θ).ne').comp_continuousWithinAt
              (hr₂_cont θ hθ))).add (Complex.continuous_ofReal.mul continuous_const).continuousWithinAt))
          (fun θ hθ => hdom₂ (rStar₂ θ, θ) ⟨⟨(hr₂_spec θ hθ).1.1.le, (hr₂_spec θ hθ).2.1.le⟩, hθ⟩)
      exact continuousOn_iff_continuous_domRestrict.mp hc) _
    exact (eC.symm.continuous.comp hf).congr fun x => by
      change eC.symm (f x) = τ₂ x.1
      simp only [τ₂, f, x.2, ↓reduceDIte]
  have hτ₁_inj : InjOn τ₁ (Icc θ₁_a θ₁_b) := fun a ha b hb hEq => by
    have hM : g.Ψ ((Real.log (rStar₁ a) : ℂ) + (a : ℂ) * I) = g.Ψ ((Real.log (rStar₁ b) : ℂ) + (b : ℂ) * I) := by
      rw [← hτ₁_eq a ha, ← hτ₁_eq b hb, hEq]
    have hw := g.injOn (hdom₁ (rStar₁ a, a) ⟨⟨(hr₁_spec a ha).1.1.le, (hr₁_spec a ha).2.1.le⟩, ha⟩)
      (hdom₁ (rStar₁ b, b) ⟨⟨(hr₁_spec b hb).1.1.le, (hr₁_spec b hb).2.1.le⟩, hb⟩) hM
    simpa using congrArg Complex.im hw
  have hτ₂_inj : InjOn τ₂ (Icc θ₂_a θ₂_b) := fun a ha b hb hEq => by
    have hM : ds.Ψ₂ ((Real.log (rStar₂ a) : ℂ) + (a : ℂ) * I) = ds.Ψ₂ ((Real.log (rStar₂ b) : ℂ) + (b : ℂ) * I) := by
      rw [← hτ₂_eq a ha, ← hτ₂_eq b hb, hEq]
    have hw := ds.injOn₂ (hdom₂ (rStar₂ a, a) ⟨⟨(hr₂_spec a ha).1.1.le, (hr₂_spec a ha).2.1.le⟩, ha⟩)
      (hdom₂ (rStar₂ b, b) ⟨⟨(hr₂_spec b hb).1.1.le, (hr₂_spec b hb).2.1.le⟩, hb⟩) hM
    simpa using congrArg Complex.im hw
  have hτ_disj : Disjoint (τ₁ '' Icc θ₁_a θ₁_b) (τ₂ '' Icc θ₂_a θ₂_b) := by
    rw [disjoint_left]; rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hEq⟩
    have hM : g.Ψ ((Real.log (rStar₁ a) : ℂ) + (a : ℂ) * I) = ds.Ψ₂ ((Real.log (rStar₂ b) : ℂ) + (b : ℂ) * I) := by
      rw [← hτ₁_eq a ha, ← hτ₂_eq b hb, hEq]
    exact disjoint_left.mp ds.disjoint_graphs
      ⟨_, hdom₁ (rStar₁ a, a) ⟨⟨(hr₁_spec a ha).1.1.le, (hr₁_spec a ha).2.1.le⟩, ha⟩, rfl⟩
      ⟨_, hdom₂ (rStar₂ b, b) ⟨⟨(hr₂_spec b hb).1.1.le, (hr₂_spec b hb).2.1.le⟩, hb⟩, hM.symm⟩
  -- Midpoint separator `F_mid` at `θ_mid = g.α + 2π * (N / 2)`.
  set θ_mid := g.α + 2 * Real.pi * ((N / 2 : ℕ) : ℝ)
  have hNhalf_lo : (12 : ℝ) ≤ ((N / 2 : ℕ) : ℝ) := by exact_mod_cast (show 12 ≤ N / 2 by omega)
  have hNhalf_hi : ((N / 2 : ℕ) : ℝ) + 4 ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (show N / 2 + 4 ≤ N - 1 by omega)
  let h_mid := thinSlabCappedSep Y ds.L_norm y ds.u_norm s (R_loc / (4 * C₂)) θ_mid
  have hmid_cont : Continuous h_mid := thinSlab_cappedSep_continuous hp hC₂ hscale ds
    (by dsimp [θ_mid]; nlinarith only [hNhalf_lo, Real.pi_pos])
    (by dsimp [θ_mid]; nlinarith only [hNhalf_hi, hN1, Real.pi_pos])
  have hmid_prop := thinSlab_cappedSep_properties hp hN hC₂ hscale ds (θ₀ := θ_mid)
    (by dsimp [θ_mid]; nlinarith only [hNhalf_lo, Real.pi_pos])
    (by dsimp [θ_mid]; nlinarith only [hNhalf_hi, Real.pi_pos])
  let F_mid : sphere (0 : ℂ) 1 → ℝ := fun z => ds.L_norm (Y (eC z).1 - Y y) 2 - h_mid (eC z).1
  have hF_cont : Continuous F_mid :=
    (((continuous_apply 2).comp (ds.L_norm.continuous.comp (d.closedEmbedding.continuous.sub continuous_const))).sub hmid_cont).comp
      (continuous_subtype_val.comp eC.continuous)
  have hr₁_ge_s : ∀ θ ∈ Icc θ₁_a θ₁_b, s ≤ rStar₁ θ := fun θ hθ => by
    have hrs := hr₁_spec θ hθ
    by_contra hlt; push Not at hlt
    have hu := htight.1 (rStar₁ θ) ⟨by linarith only [hrs.1.1, hs_pos], hrs.2.1.trans hR3_lt2⟩ θ
      ⟨by dsimp [θ₁_a] at hθ; linarith only [hθ.1, Real.pi_pos],
       by dsimp [θ₁_b] at hθ; linarith only [hθ.2, Real.pi_pos]⟩
    have habs : |rStar₁ θ - s| ≤ s := abs_le.mpr ⟨by linarith only [hrs.1.1, hs_pos], by linarith only [hlt, hs_pos]⟩
    have hu_sq : ds.u_norm ((Real.log (rStar₁ θ) : ℂ) + (θ : ℂ) * I) ^ 2 ≤ (2 * s) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by linarith only [hu, habs, hs_pos]) 2
    nlinarith only [hrs.2.2, hu_sq, hlt, hrs.1.1, hR_out_gt48, hs_pos]
  have hr₂_ge_s : ∀ θ ∈ Icc θ₂_a θ₂_b, s ≤ rStar₂ θ := fun θ hθ => by
    have hrs := hr₂_spec θ hθ
    by_contra hlt; push Not at hlt
    have hu := htight₂ (rStar₂ θ) ⟨hrs.1.1.le, hrs.2.1.le⟩ θ hθ
    have habs : |rStar₂ θ - s| ≤ s := abs_le.mpr ⟨by linarith only [hrs.1.1, hs_pos], by linarith only [hlt, hs_pos]⟩
    have hu_sq : ds.u₂_norm ((Real.log (rStar₂ θ) : ℂ) + (θ : ℂ) * I) ^ 2 ≤ (2 * s) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by linarith only [hu, habs, hs_pos]) 2
    nlinarith only [hrs.2.2, hu_sq, hlt, hrs.1.1, hR_out_gt48, hs_pos]
  have hθ₁_le : θ₁_a ≤ θ₁_b := by dsimp [θ₁_a, θ₁_b]; nlinarith only [hN24, Real.pi_pos]
  have hθ₂_le : θ₂_a ≤ θ₂_b := by dsimp [θ₂_a, θ₂_b]; nlinarith only [hN2_ge22, Real.pi_pos]
  have hF_pos₁ : 0 < F_mid (τ₁ θ₁_a) := by
    have hm := left_mem_Icc.mpr hθ₁_le
    have hord := (hmid_prop.2.1 (rStar₁ θ₁_a) ⟨hr₁_ge_s θ₁_a hm, (hr₁_spec θ₁_a hm).1.2.trans (by linarith only [hR_out_mem.2, hs_pos])⟩
      θ₁_a ⟨by dsimp [θ₁_a]; linarith only [Real.pi_pos], by dsimp [θ₁_a]; nlinarith only [hN24, Real.pi_pos]⟩).2
      (by dsimp [θ₁_a, θ_mid]; nlinarith only [hNhalf_lo, Real.pi_pos])
    dsimp only [F_mid]; rw [hτ₁_eq θ₁_a hm, ds.mg_norm.graph _ (hdom₁ (rStar₁ θ₁_a, θ₁_a) ⟨⟨(hr₁_spec θ₁_a hm).1.1.le, (hr₁_spec θ₁_a hm).2.1.le⟩, hm⟩)]
    simp only [logarithmicGraph, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    linarith only [hord]
  have hF_neg₁ : F_mid (τ₁ θ₁_b) < 0 := by
    have hm := right_mem_Icc.mpr hθ₁_le
    have hord := (hmid_prop.2.1 (rStar₁ θ₁_b) ⟨hr₁_ge_s θ₁_b hm, (hr₁_spec θ₁_b hm).1.2.trans (by linarith only [hR_out_mem.2, hs_pos])⟩
      θ₁_b ⟨by dsimp [θ₁_b]; nlinarith only [hN24, Real.pi_pos], by dsimp [θ₁_b]; linarith only [Real.pi_pos]⟩).1
      (by dsimp [θ₁_b, θ_mid]; nlinarith only [hNhalf_hi, hN1, Real.pi_pos])
    dsimp only [F_mid]; rw [hτ₁_eq θ₁_b hm, ds.mg_norm.graph _ (hdom₁ (rStar₁ θ₁_b, θ₁_b) ⟨⟨(hr₁_spec θ₁_b hm).1.1.le, (hr₁_spec θ₁_b hm).2.1.le⟩, hm⟩)]
    simp only [logarithmicGraph, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    linarith only [hord]
  have hF_pos₂ : 0 < F_mid (τ₂ θ₂_a) := by
    have hm := left_mem_Icc.mpr hθ₂_le
    have hα₂ := ds.α₂_eq
    have hord := (hmid_prop.2.2 (rStar₂ θ₂_a) ⟨hr₂_ge_s θ₂_a hm, (hr₂_spec θ₂_a hm).1.2.trans (by linarith only [hR_out_mem.2, hs_pos])⟩
      θ₂_a ⟨by dsimp [θ₂_a]; linarith only [Real.pi_pos], by dsimp [θ₂_a]; nlinarith only [hN2_ge22, Real.pi_pos]⟩).2
      (by dsimp [θ₂_a, θ_mid]; rw [hα₂]; nlinarith only [hNhalf_lo, Real.pi_pos])
    dsimp only [F_mid]; rw [hτ₂_eq θ₂_a hm, ds.Ψ₂_graph_ext _ (hreg₂_sub_ext _ (hdom₂ (rStar₂ θ₂_a, θ₂_a) ⟨⟨(hr₂_spec θ₂_a hm).1.1.le, (hr₂_spec θ₂_a hm).2.1.le⟩, hm⟩))]
    simp only [logarithmicGraph, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    linarith only [hord]
  have hF_neg₂ : F_mid (τ₂ θ₂_b) < 0 := by
    have hm := right_mem_Icc.mpr hθ₂_le
    have hα₂ := ds.α₂_eq
    have hord := (hmid_prop.2.2 (rStar₂ θ₂_b) ⟨hr₂_ge_s θ₂_b hm, (hr₂_spec θ₂_b hm).1.2.trans (by linarith only [hR_out_mem.2, hs_pos])⟩
      θ₂_b ⟨by dsimp [θ₂_b]; nlinarith only [hN2_ge22, Real.pi_pos], by dsimp [θ₂_b]; linarith only [Real.pi_pos]⟩).1
      (by dsimp [θ₂_b, θ_mid]; rw [hα₂]; nlinarith only [hNhalf_hi, hN2, Real.pi_pos])
    dsimp only [F_mid]; rw [hτ₂_eq θ₂_b hm, ds.Ψ₂_graph_ext _ (hreg₂_sub_ext _ (hdom₂ (rStar₂ θ₂_b, θ₂_b) ⟨⟨(hr₂_spec θ₂_b hm).1.1.le, (hr₂_spec θ₂_b hm).2.1.le⟩, hm⟩))]
    simp only [logarithmicGraph, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    linarith only [hord]
  have hF_zero : ∀ z : sphere (0 : ℂ) 1, F_mid z = 0 → z ∈ τ₁ '' Icc θ₁_a θ₁_b ∪ τ₂ '' Icc θ₂_a θ₂_b := by
    intro z h0
    have hqV : (eC z).1 ∈ V := hD_cl_V (frontier_subset_closure (eC z).2)
    have hqd : dist (coordinateToEuclidean (Y (eC z).1)) (coordinateToEuclidean (Y y)) = R_out := hD_fr _ (eC z).2
    obtain ⟨ρ, hρ, hq1 | ⟨θ, hθ, hq2⟩⟩ := hmid_prop.1 (eC z).1 hqV
      (by rw [hqd]; linarith only [hR_out_gt48, hs_pos])
      (by rw [hqd]; linarith only [hR_out_mem.2, hs_pos]) (sub_eq_zero.mp h0)
    · left
      have hθm : θ_mid + 2 * Real.pi ∈ Icc θ₁_a θ₁_b :=
        ⟨by dsimp [θ_mid, θ₁_a]; nlinarith only [hNhalf_lo, Real.pi_pos],
         by dsimp [θ_mid, θ₁_b]; nlinarith only [hNhalf_hi, hN1, Real.pi_pos]⟩
      have hρ_mem : ρ ∈ Icc ((4 / 5 : ℝ) * s) (R_loc / (3 * C₂)) :=
        ⟨by linarith only [hρ.1, hs_pos], hρ.2.le.trans (by
          have hpos : 0 < R_loc / C₂ := div_pos hR_pos hC₂_pos
          linarith only [hpos, show R_loc / (4 * C₂) = (1 / 4 : ℝ) * (R_loc / C₂) by ring,
            show R_loc / (3 * C₂) = (1 / 3 : ℝ) * (R_loc / C₂) by ring])⟩
      have hsq := hdist_sq₁ _ (hdom₁ (ρ, θ_mid + 2 * Real.pi) ⟨hρ_mem, hθm⟩)
      have hre : ((Real.log ρ : ℂ) + ((θ_mid + 2 * Real.pi : ℝ) : ℂ) * I).re = Real.log ρ := by simp
      rw [hre, Real.exp_log (hs_pos.trans hρ.1), ← hq1, hqd] at hsq
      have hρ_eq : ρ = rStar₁ (θ_mid + 2 * Real.pi) := by
        rcases lt_trichotomy ρ (rStar₁ (θ_mid + 2 * Real.pi)) with hlt | heq | hgt
        · exact absurd ((hr₁_iff _ hθm ρ hρ_mem).mpr hlt) (by linarith only [hsq])
        · exact heq
        · exfalso
          have hsm := thinSlab_radial_strict_mono_sq hmg₁_self hε_pos.le hε_milli (θ := θ_mid + 2 * Real.pi)
            (by linarith only [(hr₁_spec _ hθm).1.1, hs_pos])
            (fun r hr => hdom₁ (r, θ_mid + 2 * Real.pi) ⟨⟨(hr₁_spec _ hθm).1.1.le.trans hr.1, hr.2.trans hρ_mem.2⟩, hθm⟩)
            (fun r hr => by
              have hrp : 0 < r := by linarith only [hr.1, (hr₁_spec _ hθm).1.1, hs_pos]
              have hu := ds.height_3ρ _ (hdom₁ (r, θ_mid + 2 * Real.pi)
                ⟨⟨(hr₁_spec _ hθm).1.1.le.trans hr.1.le, hr.2.le.trans hρ_mem.2⟩, hθm⟩)
                (by simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero,
                      Real.exp_log hrp]; linarith only [hr.1, (hr₁_spec _ hθm).1.1, hs_pos])
              simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero,
                Real.exp_log hrp] at hu
              linarith only [hu, hrp])
          have hlt' := hsm (left_mem_Icc.mpr hgt.le) (right_mem_Icc.mpr hgt.le) hgt
          have hspec := (hr₁_spec _ hθm).2.2
          dsimp only at hsq hlt' hspec; linarith only [hsq, hlt', hspec]
      refine ⟨θ_mid + 2 * Real.pi, hθm, eC.injective (Subtype.ext ?_)⟩
      rw [hτ₁_eq _ hθm, ← hρ_eq, hq1]
    · right
      have hα₂ := ds.α₂_eq
      have hθm : θ ∈ Icc θ₂_a θ₂_b :=
        ⟨by dsimp [θ₂_a, θ_mid] at hθ ⊢; rw [hα₂]; nlinarith only [hθ.1, hNhalf_lo, Real.pi_pos],
         by dsimp [θ₂_b, θ_mid] at hθ ⊢; rw [hα₂]; nlinarith only [hθ.2, hNhalf_hi, hN2, Real.pi_pos]⟩
      have hρ_le_rhi₂ : ρ ≤ r_hi₂ := by
        have hw_reg : (Real.log ρ : ℂ) + (θ : ℂ) * I ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) ds.α₂ (N - 2) :=
          ⟨by simp; exact Real.log_lt_log (by positivity) (by linarith only [hρ.1, hs_pos]),
           by simp; exact Real.log_lt_log (hs_pos.trans hρ.1) hρ.2,
           by simp; have h1 := hθm.1; dsimp [θ₂_a] at h1; linarith only [h1, Real.pi_pos],
           by simp; have h2 := hθm.2; dsimp [θ₂_b] at h2; linarith only [h2, Real.pi_pos]⟩
        have hsq := hdist_sq₂ _ (hreg₂_sub_ext _ hw_reg)
        have hre : ((Real.log ρ : ℂ) + (θ : ℂ) * I).re = Real.log ρ := by simp
        rw [hre, Real.exp_log (hs_pos.trans hρ.1), ← hq2, hqd] at hsq
        have hρ_le_R : ρ ≤ R_out := by nlinarith only [hsq, sq_nonneg (ds.u₂_norm ((Real.log ρ : ℂ) + (θ : ℂ) * I)), hs_pos.trans hρ.1, hR_out_pos]
        exact hρ_le_R.trans hR_out_lt₂.le
      have hρ_mem : ρ ∈ Icc ((4 / 5 : ℝ) * s) r_hi₂ := ⟨by linarith only [hρ.1, hs_pos], hρ_le_rhi₂⟩
      have hsq := hdist_sq₂ _ (hreg₂_sub_ext _ (hdom₂ (ρ, θ) ⟨hρ_mem, hθm⟩))
      have hre : ((Real.log ρ : ℂ) + (θ : ℂ) * I).re = Real.log ρ := by simp
      rw [hre, Real.exp_log (hs_pos.trans hρ.1), ← hq2, hqd] at hsq
      have hρ_eq : ρ = rStar₂ θ := by
        rcases lt_trichotomy ρ (rStar₂ θ) with hlt | heq | hgt
        · exact absurd ((hr₂_iff θ hθm ρ hρ_mem).mpr hlt) (by linarith only [hsq])
        · exact heq
        · exfalso
          have hsm := thinSlab_radial_strict_mono_sq hmg₂_norm_self (by norm_num) le_rfl (θ := θ)
            (by linarith only [(hr₂_spec θ hθm).1.1, hs_pos])
            (fun r hr => hdom₂ (r, θ) ⟨⟨(hr₂_spec θ hθm).1.1.le.trans hr.1, hr.2.trans hρ_mem.2⟩, hθm⟩)
            (fun r hr => by
              have hrp : 0 < r := by linarith only [hr.1, (hr₂_spec θ hθm).1.1, hs_pos]
              have hu := htight₂ r ⟨(hr₂_spec θ hθm).1.1.le.trans hr.1.le, hr.2.le.trans hρ_mem.2⟩ θ hθm
              have h1' : |r - s| ≤ r + s := abs_le.mpr ⟨by linarith only [hrp, hs_pos], by linarith only [hrp, hs_pos]⟩
              linarith only [hu, h1', hr.1, (hr₂_spec θ hθm).1.1, hs_pos])
          have hlt' := hsm (left_mem_Icc.mpr hgt.le) (right_mem_Icc.mpr hgt.le) hgt
          have hspec := (hr₂_spec θ hθm).2.2
          dsimp only at hsq hlt' hspec; linarith only [hsq, hlt', hspec]
      refine ⟨θ, hθm, eC.injective (Subtype.ext ?_)⟩
      rw [hτ₂_eq θ hθm, ← hρ_eq, hq2]
  exact ⟨{
    R_out := R_out, R_out_mem := hR_out_mem, D := D, D_eq := rfl, D_open := hD_open,
    y_in_D := hy_D, D_cl_sub_V := hD_cl_V, D_compact := hD_comp, D_maps := hD_maps,
    D_fr_sphere := hD_fr, H_D := H_D, H_D_ball := hH_D, eC := eC, eC_val := fun _ => rfl,
    rStar₁ := rStar₁, rStar₂ := rStar₂, rStar₁_cont := hr₁_cont, rStar₂_cont := hr₂_cont,
    rStar₁_spec := hr₁_spec, rStar₂_spec := hr₂_spec, rStar₁_lt_iff := hr₁_iff, rStar₂_lt_iff := hr₂_iff,
    g_ray_in_D := hg_ray_D, Ψ₂_ray_in_D := hΨ₂_ray_D, g_end_fr := hg_end_fr, Ψ₂_end_fr := hΨ₂_end_fr,
    τ₁ := τ₁, τ₂ := τ₂, τ₁_eq := hτ₁_eq, τ₂_eq := hτ₂_eq, τ₁_cont := hτ₁_cont, τ₂_cont := hτ₂_cont,
    τ₁_inj := hτ₁_inj, τ₂_inj := hτ₂_inj, τ_disj := hτ_disj, F_mid := F_mid, F_mid_def := fun _ => rfl,
    F_mid_cont := hF_cont, F_mid_pos₁ := hF_pos₁, F_mid_pos₂ := hF_pos₂,
    F_mid_neg₁ := hF_neg₁, F_mid_neg₂ := hF_neg₂, F_mid_zero := hF_zero
  }⟩


end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.thinSlab_propII13_disk_base
