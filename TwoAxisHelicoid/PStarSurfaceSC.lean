import TwoAxisHelicoid.PStarSurfaceEP
import TwoAxisHelicoid.PStarSurfaceUTS
import TwoAxisHelicoid.PStarSurfaceSturm
import TwoAxisHelicoid.ThinSlabConformalDisk

/-!
# Surface Bridge Module 4B-1: Convex-Midpoint Gluing, Buffer-Turn Dichotomy & Canonical SC Frame

Supplies the shared geometric infrastructure for both `PStarSurfaceSheetCount` (Module 4B-2) and
`PStarSurfaceWedgeSetup` (Module 3B-3B):

* `pstar_surface_convex_ball_glue`: given a smooth log-graph `(Φ_U, u_U)` on a convex open set
  `U ⊆ ℂ` and local smooth log-graphs `(Φ_w, u_w)` on `ball w δ` for every `w` in a convex subset
  `S_ctr ⊆ U` with `Φ_w w = Φ_U w`, the midpoint `m = (w₁ + w₂) / 2` forces exact cocycle agreement
  on every pairwise overlap `ball w₁ δ ∩ ball w₂ δ`, producing a globally glued `C^∞` minimal
  log-graph on `U ∪ ⋃_{w ∈ S_ctr} ball w δ`.
* `pstar_surface_pair_graph_height_le`: sharp height bound `|g.u w| ≤ 3 * s + ε * e^{w.re}` on
  all `N` turns of `g.Ψ` (and hence also on all `N - 2` turns of `oh.Ψ₂` via `oh.interleaved`).
* `pstar_surface_buffer_turn_dichotomy`: clopen dichotomy proving each buffer turn of `g.Ψ` or
  `oh.Ψ₂` on `(4 s, R_loc / (5 C₂))` is either contained in `oh.SigmaMinus` or disjoint from it.
* `pstar_surface_seam_buffer_in_SigmaMinus`: unconditionally extracts `B₁_bot ⊆ oh.SigmaMinus ∨
  B₁_top ⊆ oh.SigmaMinus` from a single call to `oh.bottom_seam_in_SigmaMinus` at `ρ = 16 s`.
* `pstar_surface_sc_normalize_frame`: orthogonal frame normalization `(T_sc, Ψ_g, u_g)` reducing
  all 4 (side × separation-sign) orientations to the single canonical case `(-2π N, 0)` with
  `sublinearSepSeparation u_g < 0`, top buffer turn `(-2π, 0) ⊆ oh.SigmaMinus`, intrinsic ball
  containment `ℬ̄_{ρ/8}(Ψ_g w) ⊆ oh.SigmaMinus` for `w.im ∈ (-1/2, 0)`, strict avoidance of
  `oh.Ehat` below `min u_g`, and transferred UTS separation decay on `u_g`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
section PStarSurfaceSC

open Set Function Bundle Manifold Complex Filter Metric MeasureTheory Topology Matrix
  InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Analysis
open scoped Manifold ContDiff Topology ENNReal Matrix RealInnerProductSpace

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-! ## 1. Convex-Midpoint Ball Gluing for Smooth Log-Graphs -/

/-- **Convex-Midpoint Gluing Theorem (`pstar_surface_convex_ball_glue`)**:
If `(Φ_U, u_U)` is a smooth minimal log-graph on a convex open set `U ⊆ ℂ`, `S_ctr ⊆ U` is convex,
and each `w ∈ S_ctr` carries a local smooth minimal log-graph `(Φ_w, u_w)` on `ball w δ` agreeing
with `Φ_U` at `w`, then all local graphs automatically agree on all overlaps and glue with
`(Φ_U, u_U)` to a single smooth minimal log-graph `(Φ_ext, u_ext)` on `U ∪ ⋃ w ∈ S_ctr, ball w δ`. -/
theorem pstar_surface_convex_ball_glue
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (embedded : IsEmbedding Y)
    (smoothY : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (q : M) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q w⟫ =
        g.inner q v w)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (y₀ : M) {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} (horth : ∀ a b, T a ⬝ᵥ T b = a ⬝ᵥ b)
    {U S_ctr : Set ℂ} {δ : ℝ} (hδ : 0 < δ)
    (openU : IsOpen U) (convU : Convex ℝ U) (hS_sub : S_ctr ⊆ U) (convS : Convex ℝ S_ctr)
    {Φ_U : ℂ → M} {u_U : ℂ → ℝ}
    (hgrU : ∀ z ∈ U, T (Y (Φ_U z) - Y y₀) = logarithmicGraph u_U z)
    (hmgU : SublinearSepMinimalGraph u_U U)
    (hloc : ∀ w ∈ S_ctr, ∃ (Φ_w : ℂ → M) (u_w : ℂ → ℝ),
      Φ_w w = Φ_U w ∧
      (∀ z ∈ ball w δ, T (Y (Φ_w z) - Y y₀) = logarithmicGraph u_w z) ∧
      SublinearSepMinimalGraph u_w (ball w δ)) :
    let U_ext : Set ℂ := U ∪ ⋃ w ∈ S_ctr, ball w δ
    ∃ (Φ_ext : ℂ → M) (u_ext : ℂ → ℝ),
      IsOpen U_ext ∧
      (∀ z ∈ U, Φ_ext z = Φ_U z ∧ u_ext z = u_U z) ∧
      (∀ z ∈ U_ext, T (Y (Φ_ext z) - Y y₀) = logarithmicGraph u_ext z) ∧
      SublinearSepMinimalGraph u_ext U_ext ∧
      (∀ w ∈ S_ctr, ∀ z ∈ ball w δ, ∃ (Φ_w : ℂ → M) (u_w : ℂ → ℝ),
        Φ_w w = Φ_U w ∧
        (∀ ζ ∈ ball w δ, T (Y (Φ_w ζ) - Y y₀) = logarithmicGraph u_w ζ) ∧
        SublinearSepMinimalGraph u_w (ball w δ) ∧
        Φ_ext z = Φ_w z ∧ u_ext z = u_w z) := by
  classical
  intro U_ext
  have hopen_ext : IsOpen U_ext := openU.union (isOpen_biUnion fun _ _ => isOpen_ball)
  -- Choose canonical local charts `(Φ_ch w, u_ch w)` for `w ∈ S_ctr`.
  have hloc_sub : ∀ w : S_ctr, ∃ p : (ℂ → M) × (ℂ → ℝ),
      p.1 w.1 = Φ_U w.1 ∧
      (∀ z ∈ ball w.1 δ, T (Y (p.1 z) - Y y₀) = logarithmicGraph p.2 z) ∧
      SublinearSepMinimalGraph p.2 (ball w.1 δ) := fun w => by
    obtain ⟨Φ_w, u_w, h1, h2, h3⟩ := hloc w.1 w.2; exact ⟨(Φ_w, u_w), h1, h2, h3⟩
  choose p_ch hp_eq hp_gr hp_mg using hloc_sub
  let Φ_ch : S_ctr → ℂ → M := fun w => (p_ch w).1
  let u_ch : S_ctr → ℂ → ℝ := fun w => (p_ch w).2
  -- Agreement of `(Φ_ch w, u_ch w)` with `(Φ_U, u_U)` on convex `U ∩ ball w.1 δ`.
  have hagree_U : ∀ (w : S_ctr) (z : ℂ), z ∈ U → z ∈ ball w.1 δ →
      Φ_ch w z = Φ_U z ∧ u_ch w z = u_U z := by
    intro w z hzU hzB
    have hdisj := pstar_surface_log_graph_unique_or_disjoint g embedded smoothY isometric regular y₀ horth
      (openU.inter isOpen_ball) (convU.inter (convex_ball w.1 δ)).isPreconnected
      (fun ζ hζ => (hp_mg w).smooth ζ hζ.2) (fun ζ hζ => hmgU.smooth ζ hζ.1)
      (fun ζ hζ => hp_gr w ζ hζ.2) (fun ζ hζ => hgrU ζ hζ.1)
    rcases hdisj with hall | hneq
    · exact hall z ⟨hzU, hzB⟩
    · exact absurd (hp_eq w) (hneq w.1 ⟨hS_sub w.2, mem_ball_self hδ⟩).1
  -- Pairwise cocycle agreement on `ball w₁.1 δ ∩ ball w₂.1 δ` via the midpoint `(w₁ + w₂) / 2 ∈ S_ctr`!
  have hagree_pair : ∀ (w₁ w₂ : S_ctr) (z : ℂ), z ∈ ball w₁.1 δ → z ∈ ball w₂.1 δ →
      Φ_ch w₁ z = Φ_ch w₂ z ∧ u_ch w₁ z = u_ch w₂ z := by
    intro w₁ w₂ z hz₁ hz₂
    let m : ℂ := (1 / 2 : ℝ) • w₁.1 + (1 / 2 : ℝ) • w₂.1
    have hm_S : m ∈ S_ctr := convS w₁.2 w₂.2 (by norm_num) (by norm_num) (by norm_num)
    have hdist12 : ‖w₁.1 - w₂.1‖ < 2 * δ := by
      have h1 : ‖w₁.1 - z‖ < δ := by rw [norm_sub_rev, ← dist_eq_norm]; exact mem_ball.mp hz₁
      have h2 : ‖z - w₂.1‖ < δ := by rw [← dist_eq_norm]; exact mem_ball.mp hz₂
      have htri := norm_sub_le_norm_sub_add_norm_sub w₁.1 z w₂.1
      linarith only [htri, h1, h2]
    have hm_B1 : m ∈ ball w₁.1 δ := by
      rw [mem_ball, dist_eq_norm]
      have hdiff : m - w₁.1 = (-(1 / 2 : ℝ)) • (w₁.1 - w₂.1) := by
        dsimp only [m]; module
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith only [hdist12]
    have hm_B2 : m ∈ ball w₂.1 δ := by
      rw [mem_ball, dist_eq_norm]
      have hdiff : m - w₂.1 = (1 / 2 : ℝ) • (w₁.1 - w₂.1) := by
        dsimp only [m]; module
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith only [hdist12]
    have hm_eq : Φ_ch w₁ m = Φ_ch w₂ m := by
      rw [(hagree_U w₁ m (hS_sub hm_S) hm_B1).1, (hagree_U w₂ m (hS_sub hm_S) hm_B2).1]
    have hdisj := pstar_surface_log_graph_unique_or_disjoint g embedded smoothY isometric regular y₀ horth
      (isOpen_ball.inter isOpen_ball) ((convex_ball w₁.1 δ).inter (convex_ball w₂.1 δ)).isPreconnected
      (fun ζ hζ => (hp_mg w₁).smooth ζ hζ.1) (fun ζ hζ => (hp_mg w₂).smooth ζ hζ.2)
      (fun ζ hζ => hp_gr w₁ ζ hζ.1) (fun ζ hζ => hp_gr w₂ ζ hζ.2)
    rcases hdisj with hall | hneq
    · exact hall z ⟨hz₁, hz₂⟩
    · exact absurd hm_eq (hneq m ⟨hm_B1, hm_B2⟩).1
  -- Define glued maps `(Φ_ext, u_ext)` on `ℂ`.
  let Φ_ext : ℂ → M := fun z =>
    if hz : ∃ w : S_ctr, z ∈ ball w.1 δ then Φ_ch hz.choose z else Φ_U z
  let u_ext : ℂ → ℝ := fun z =>
    if hz : ∃ w : S_ctr, z ∈ ball w.1 δ then u_ch hz.choose z else u_U z
  have hExt_ball : ∀ (w : S_ctr) (z : ℂ), z ∈ ball w.1 δ →
      Φ_ext z = Φ_ch w z ∧ u_ext z = u_ch w z := by
    intro w z hzB
    have hex : ∃ w' : S_ctr, z ∈ ball w'.1 δ := ⟨w, hzB⟩
    have hΦ : Φ_ext z = Φ_ch hex.choose z := by dsimp only [Φ_ext]; split_ifs; rfl
    have hu : u_ext z = u_ch hex.choose z := by dsimp only [u_ext]; split_ifs; rfl
    rw [hΦ, hu]
    exact hagree_pair hex.choose w z hex.choose_spec hzB
  have hExt_U : ∀ z ∈ U, Φ_ext z = Φ_U z ∧ u_ext z = u_U z := by
    intro z hzU
    by_cases hex : ∃ w : S_ctr, z ∈ ball w.1 δ
    · obtain ⟨w, hwB⟩ := hex
      rw [(hExt_ball w z hwB).1, (hExt_ball w z hwB).2]
      exact hagree_U w z hzU hwB
    · dsimp only [Φ_ext, u_ext]; simp only [hex, ↓reduceDIte, and_self]
  have hExt_gr : ∀ z ∈ U_ext, T (Y (Φ_ext z) - Y y₀) = logarithmicGraph u_ext z := by
    intro z hz
    rcases hz with hzU | hzB
    · have hu := (hExt_U z hzU).2
      rw [(hExt_U z hzU).1]
      simp only [logarithmicGraph, hu]
      exact hgrU z hzU
    · simp only [mem_iUnion] at hzB
      obtain ⟨w, hwS, hwB⟩ := hzB
      have hu := (hExt_ball ⟨w, hwS⟩ z hwB).2
      rw [(hExt_ball ⟨w, hwS⟩ z hwB).1]
      simp only [logarithmicGraph, hu]
      exact hp_gr ⟨w, hwS⟩ z hwB
  have hExt_mg : SublinearSepMinimalGraph u_ext U_ext := by
    have hev_eq : ∀ z ∈ U_ext, ∃ u_loc : ℂ → ℝ, u_ext =ᶠ[𝓝 z] u_loc ∧
        ContDiffAt ℝ ∞ u_loc z ∧ coordinateMeanCurvature (logarithmicGraph u_loc) z = 0 ∧
        fderiv ℝ u_loc z 1 ^ 2 + fderiv ℝ u_loc z I ^ 2 ≤ Real.exp (2 * z.re) / 4 := by
      intro z hz
      rcases hz with hzU | hzB
      · refine ⟨u_U, ?_, hmgU.smooth z hzU, hmgU.minimal z hzU, hmgU.gradient z hzU⟩
        filter_upwards [openU.mem_nhds hzU] with ζ hζ; exact (hExt_U ζ hζ).2
      · simp only [mem_iUnion] at hzB
        obtain ⟨w, hwS, hwB⟩ := hzB
        refine ⟨u_ch ⟨w, hwS⟩, ?_, (hp_mg ⟨w, hwS⟩).smooth z hwB, (hp_mg ⟨w, hwS⟩).minimal z hwB,
          (hp_mg ⟨w, hwS⟩).gradient z hwB⟩
        filter_upwards [isOpen_ball.mem_nhds hwB] with ζ hζ; exact (hExt_ball ⟨w, hwS⟩ ζ hζ).2
    refine ⟨?_, ?_, ?_⟩
    · intro z hz
      obtain ⟨u_loc, hev, hsm, -, -⟩ := hev_eq z hz
      exact hsm.congr_of_eventuallyEq hev
    · intro z hz
      obtain ⟨u_loc, hev, -, hmin, -⟩ := hev_eq z hz
      have hlog_ev : logarithmicGraph u_ext =ᶠ[𝓝 z] logarithmicGraph u_loc := by
        filter_upwards [hev] with ζ hζ; simp only [logarithmicGraph, hζ]
      rwa [coordinateMeanCurvature_congr hlog_ev]
    · intro z hz
      obtain ⟨u_loc, hev, -, -, hgrad⟩ := hev_eq z hz
      rwa [hev.fderiv_eq]
  refine ⟨Φ_ext, u_ext, hopen_ext, hExt_U, hExt_gr, hExt_mg, fun w hwS z hzB => ?_⟩
  exact ⟨Φ_ch ⟨w, hwS⟩, u_ch ⟨w, hwS⟩, hp_eq ⟨w, hwS⟩, hp_gr ⟨w, hwS⟩, hp_mg ⟨w, hwS⟩,
    (hExt_ball ⟨w, hwS⟩ z hzB).1, (hExt_ball ⟨w, hwS⟩ z hzB).2⟩

/-! ## 2. Height Bound on `g.Ψ` and `oh.Ψ₂`, Buffer-Turn Dichotomy, and Seam Contact -/

/-- Sharp height bound on `g.Ψ` (and hence on `oh.Ψ₂` via `oh.interleaved`):
`|g.u w| ≤ 3 * s + ε * e^{w.re}` everywhere on `g.Ψ`'s domain! -/
theorem pstar_surface_pair_graph_height_le
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀)
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₂ C₃ : ℝ}
    (g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃)
    (hs : 0 < s) (hε0 : 0 < ε) (hNε : 2 * Real.pi * (N : ℝ) * ε ≤ 1 / 100)
    (hscale : 4 * s < R_loc / (2 * C₂))
    {w : ℂ} (hw : w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N) :
    |g.u w| ≤ 3 * s + ε * Real.exp w.re := by
  obtain ⟨θ₀, hθ₀_lo, hθ₀_hi, hnear⟩ := g.near_center
  set w₀ : ℂ := (Real.log s : ℂ) + (θ₀ : ℂ) * I
  have hw₀_in : w₀ ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N := by
    refine ⟨?_, ?_, by simp [w₀]; exact hθ₀_lo, by simp [w₀]; exact hθ₀_hi⟩
    · simp only [w₀, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
      exact Real.log_lt_log (by positivity) (by linarith only [hs])
    · simp only [w₀, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
      exact Real.log_lt_log hs (by linarith only [hscale, hs])
  have hu₀_le : |g.u w₀| ≤ 2 * s := by
    have hnorm : ‖coordinateToEuclidean (g.T (Y (g.Ψ w₀) - Y y))‖ ≤ 2 * s := by
      rw [pstar_orth_norm_eq g.T g.mg.orthogonal, map_sub, ← dist_eq_norm, dist_comm]
      exact dist_le_of_thinSlabIntrinsicEDist_le d (by positivity) hnear
    rw [g.mg.graph w₀ hw₀_in] at hnorm
    have hsq : |g.u w₀| ^ 2 ≤ (2 * s) ^ 2 := by
      have h1 : |g.u w₀| ^ 2 ≤ ‖coordinateToEuclidean (logarithmicGraph g.u w₀)‖ ^ 2 := by
        rw [coordinateToEuclidean_apply, EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_three, logarithmicGraph, Real.norm_eq_abs, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        nlinarith only [sq_nonneg |(Complex.exp w₀).re|, sq_nonneg |(Complex.exp w₀).im|]
      exact h1.trans (pow_le_pow_left₀ (norm_nonneg _) hnorm 2)
    exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp hsq
  -- Bound `|fderiv g.u z v| ≤ ε * e^{z.re} * ‖v‖` on the whole log-region.
  have hdu_bd : ∀ z ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N, ∀ v : ℂ,
      |fderiv ℝ g.u z v| ≤ ε * Real.exp z.re * ‖v‖ := by
    intro z hz v
    have hgn : ‖utsMgGrad g.u z‖ ≤ ε * Real.exp z.re := by
      have hg := g.mg.gradient z hz
      have hsq : ‖utsMgGrad g.u z‖ ^ 2 ≤ (ε * Real.exp z.re) ^ 2 := by
        rw [uts_mg_grad_norm_sq, mul_pow, ← Real.exp_nat_mul]
        simpa [show (2 : ℕ) * z.re = 2 * z.re by ring] using hg
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    have hinner : fderiv ℝ g.u z v = ⟪utsMgGrad g.u z, v⟫ := by
      rw [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      have hex := real_linear_complex_expansion (fderiv ℝ g.u z) v
      simp only [smul_eq_mul] at hex; rw [hex]; simp [utsMgGrad]
    rw [hinner]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hgn (norm_nonneg _))
  -- Step 1: Angular change from `w₀ = log s + θ₀ I` to `w₁ = log s + w.im I`.
  set w₁ : ℂ := (Real.log s : ℂ) + (w.im : ℂ) * I
  have hseg_ang : ∀ τ ∈ Icc (0 : ℝ) 1,
      w₀ + (τ : ℂ) * (w₁ - w₀) ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N := fun τ hτ => by
    have hre : (w₀ + (τ : ℂ) * (w₁ - w₀)).re = Real.log s := by simp [w₀, w₁]
    have him : (w₀ + (τ : ℂ) * (w₁ - w₀)).im = (1 - τ) * θ₀ + τ * w.im := by simp [w₀, w₁]; ring
    refine ⟨by rw [hre]; exact Real.log_lt_log (by positivity) (by linarith only [hs]),
      by rw [hre]; exact Real.log_lt_log hs (by linarith only [hscale, hs]), ?_, ?_⟩
    · rw [him]
      rcases eq_or_lt_of_le hτ.1 with rfl | hτ0
      · linarith only [hθ₀_lo]
      · have h1 : (1 - τ) * g.α ≤ (1 - τ) * θ₀ :=
          mul_le_mul_of_nonneg_left hθ₀_lo.le (by linarith only [hτ.2])
        have h2 : τ * g.α < τ * w.im := mul_lt_mul_of_pos_left hw.2.2.1 hτ0
        linarith only [h1, h2]
    · rw [him]
      rcases eq_or_lt_of_le hτ.1 with rfl | hτ0
      · linarith only [hθ₀_hi]
      · have h1 : (1 - τ) * θ₀ ≤ (1 - τ) * (g.α + 2 * Real.pi * (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hθ₀_hi.le (by linarith only [hτ.2])
        have h2 : τ * w.im < τ * (g.α + 2 * Real.pi * (N : ℝ)) := mul_lt_mul_of_pos_left hw.2.2.2 hτ0
        linarith only [h1, h2]
  have hang_diff : |g.u w₁ - g.u w₀| ≤ (1 / 100 : ℝ) * s := by
    let f : ℝ → ℝ := fun τ => g.u (w₀ + (τ : ℂ) * (w₁ - w₀))
    have hd : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivAt f (fderiv ℝ g.u (w₀ + (τ : ℂ) * (w₁ - w₀)) (w₁ - w₀)) τ :=
      fun τ hτ => by
        have hlin : HasDerivAt (fun x : ℝ => w₀ + (x : ℂ) * (w₁ - w₀)) (w₁ - w₀) τ := by
          simpa using ((hasDerivAt_id τ).ofReal_comp.mul_const (w₁ - w₀)).const_add w₀
        exact ((g.mg.smooth _ (hseg_ang τ hτ)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt τ hlin
    have hbd : ∀ τ ∈ Icc (0 : ℝ) 1, ‖deriv f τ‖ ≤ (1 / 100 : ℝ) * s := fun τ hτ => by
      rw [(hd τ hτ).deriv, Real.norm_eq_abs]
      have hre : (w₀ + (τ : ℂ) * (w₁ - w₀)).re = Real.log s := by simp [w₀, w₁]
      have h1 := hdu_bd _ (hseg_ang τ hτ) (w₁ - w₀)
      rw [hre, Real.exp_log hs] at h1
      have hnorm : ‖w₁ - w₀‖ ≤ 2 * Real.pi * (N : ℝ) := by
        have hdiff : w₁ - w₀ = ((w.im - θ₀ : ℝ) : ℂ) * I := by
          apply Complex.ext <;> simp [w₀, w₁]
        rw [hdiff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
        exact abs_le.mpr ⟨by linarith only [hθ₀_hi, hw.2.2.1], by linarith only [hθ₀_lo, hw.2.2.2]⟩
      calc |fderiv ℝ g.u (w₀ + (τ : ℂ) * (w₁ - w₀)) (w₁ - w₀)|
          ≤ ε * s * ‖w₁ - w₀‖ := h1
        _ ≤ ε * s * (2 * Real.pi * (N : ℝ)) := mul_le_mul_of_nonneg_left hnorm (by positivity)
        _ = (2 * Real.pi * (N : ℝ) * ε) * s := by ring
        _ ≤ (1 / 100 : ℝ) * s := mul_le_mul_of_nonneg_right hNε hs.le
    have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
      (fun τ hτ => (hd τ hτ).differentiableAt) hbd (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    simpa [f] using hmvt
  -- Step 2: Radial change from `w₁ = log s + w.im I` to `w = w.re + w.im I`.
  have hrad_diff : |g.u w - g.u w₁| ≤ ε * (Real.exp w.re + s) := by
    let a : ℝ := min (Real.log s) w.re
    let b : ℝ := max (Real.log s) w.re
    have hab : a ≤ b := min_le_max
    have hseg_rad : ∀ x ∈ Icc a b, (x : ℂ) + (w.im : ℂ) * I ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N :=
      fun x hx => by
        have hlo : Real.log (s / 4) < a := lt_min (Real.log_lt_log (by positivity) (by linarith only [hs])) hw.1
        have hhi : b < Real.log (R_loc / (2 * C₂)) := max_lt (Real.log_lt_log hs (by linarith only [hscale, hs])) hw.2.1
        refine ⟨by simp; linarith only [hlo, hx.1], by simp; linarith only [hhi, hx.2],
          by simp; exact hw.2.2.1, by simp; exact hw.2.2.2⟩
    let fr : ℝ → ℝ := fun x => g.u ((x : ℂ) + (w.im : ℂ) * I)
    have hdr : ∀ x ∈ uIcc a b, HasDerivAt fr (fderiv ℝ g.u ((x : ℂ) + (w.im : ℂ) * I) 1) x := fun x hx => by
      rw [uIcc_of_le hab] at hx
      have hlin : HasDerivAt (fun t : ℝ => (t : ℂ) + (w.im : ℂ) * I) 1 x := by
        simpa using (hasDerivAt_id x).ofReal_comp.add_const ((w.im : ℂ) * I)
      exact ((g.mg.smooth _ (hseg_rad x hx)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x hlin
    have hcont : ContinuousOn (fun x : ℝ => fderiv ℝ g.u ((x : ℂ) + (w.im : ℂ) * I) 1) (Icc a b) := fun x hx => by
      have hfd := ((g.mg.smooth _ (hseg_rad x hx)).fderiv_right (m := (1 : ℕ∞)) (by simp)).continuousAt
      have hc : ContinuousAt (fun t : ℝ => (t : ℂ) + (w.im : ℂ) * I) x :=
        (Complex.continuous_ofReal.add continuous_const).continuousAt
      exact ((ContinuousAt.comp (g := fderiv ℝ g.u) (f := fun t : ℝ => (t : ℂ) + (w.im : ℂ) * I)
        hfd hc).clm_apply continuousAt_const).continuousWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hdr (hcont.intervalIntegrable_of_Icc hab)
    have hbound_ab : |fr b - fr a| ≤ ε * (Real.exp b - Real.exp a) := by
      rw [← hftc, ← Real.norm_eq_abs]
      calc ‖∫ x in a..b, fderiv ℝ g.u ((x : ℂ) + (w.im : ℂ) * I) 1‖
          ≤ ∫ x in a..b, ‖fderiv ℝ g.u ((x : ℂ) + (w.im : ℂ) * I) 1‖ :=
            intervalIntegral.norm_integral_le_integral_norm hab
        _ ≤ ∫ x in a..b, ε * Real.exp x :=
            intervalIntegral.integral_mono_on hab (hcont.norm.intervalIntegrable_of_Icc hab)
              ((continuous_const.mul Real.continuous_exp).intervalIntegrable _ _) fun x hx => by
                rw [Real.norm_eq_abs]
                have h1 := hdu_bd _ (hseg_rad x hx) 1
                simpa using h1
        _ = ε * (Real.exp b - Real.exp a) := by rw [intervalIntegral.integral_const_mul, integral_exp]
    have hdiff_eq : |g.u w - g.u w₁| = |fr b - fr a| := by
      have hw_eq : (w.re : ℂ) + (w.im : ℂ) * I = w := Complex.re_add_im w
      rcases le_total (Real.log s) w.re with hle | hge
      · have ha : a = Real.log s := min_eq_left hle
        have hb : b = w.re := max_eq_right hle
        rw [ha, hb]; dsimp only [fr, w₁]; rw [hw_eq]
      · have ha : a = w.re := min_eq_right hge
        have hb : b = Real.log s := max_eq_left hge
        rw [ha, hb, abs_sub_comm]; dsimp only [fr, w₁]; rw [hw_eq]
    have hexp_le : Real.exp b - Real.exp a ≤ Real.exp w.re + s := by
      rcases le_total (Real.log s) w.re with hle | hge
      · rw [show b = w.re from max_eq_right hle, show a = Real.log s from min_eq_left hle, Real.exp_log hs]
        linarith only [hs]
      · rw [show b = Real.log s from max_eq_left hge, show a = w.re from min_eq_right hge, Real.exp_log hs]
        linarith only [Real.exp_pos w.re]
    rw [hdiff_eq]
    exact hbound_ab.trans (mul_le_mul_of_nonneg_left hexp_le hε0.le)
  have htri1 : |g.u w| ≤ |g.u w - g.u w₁| + |g.u w₁ - g.u w₀| + |g.u w₀| := by
    have h1 := abs_sub_le (g.u w) (g.u w₁) 0
    have h2 := abs_sub_le (g.u w₁) (g.u w₀) 0
    simp only [sub_zero] at h1 h2; linarith only [h1, h2]
  have hε_le : ε ≤ 1 / 100 := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
      by_contra hlt; push Not at hlt
      have hN0_nat : N = 0 := by
        have : N < 1 := by exact_mod_cast hlt
        omega
      have hN0_r : (N : ℝ) = 0 := by exact_mod_cast hN0_nat
      have h1 := hw.2.2.1; have h2 := hw.2.2.2
      rw [hN0_r] at h2; linarith only [h1, h2]
    have h6 : 6 ≤ 2 * Real.pi * (N : ℝ) := by nlinarith only [hN1, Real.pi_gt_three]
    nlinarith only [hNε, h6, hε0]
  nlinarith only [htri1, hrad_diff, hang_diff, hu₀_le, hε_le, hs]

/-- **Buffer-turn clopen dichotomy (`pstar_surface_buffer_turn_dichotomy`)**:
Any connected open subset `B ⊆ V` disjoint from `oh.E ∪ closure(Σ_{y, 4 s})` (and in particular any
buffer turn of `g.Ψ` or `oh.Ψ₂` on `(4 s, R_loc / (5 C₂))`) is either completely contained in
`oh.SigmaMinus` or completely disjoint from `oh.SigmaMinus`! -/
theorem pstar_surface_buffer_turn_dichotomy
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀)
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₂ C₃ : ℝ}
    {g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃}
    (oh : ThinSlabOtherHalfData d g)
    {B : Set M} (hconn : IsPreconnected B)
    (hB_rad : ∀ q ∈ B, dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) < R_loc / (5 * C₂))
    (hB_disj_core : Disjoint B (closure (thinSlabExtrinsicBallComponent Y V y (4 * s))))
    (hB_disj_inner : Disjoint B (closure
      (g.Ψ '' almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (g.α + 2 * Real.pi) (N - 2) ∪
       oh.Ψ₂ '' almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) (oh.α₂ + 2 * Real.pi) (N - 4)))) :
    B ⊆ oh.SigmaMinus ∨ Disjoint B oh.SigmaMinus := by
  let S : Set B := (Subtype.val : B → M) ⁻¹' oh.SigmaMinus
  have hS_open : IsOpen S := oh.open_SigmaMinus.preimage continuous_subtype_val
  have hS_closed : IsClosed S := by
    rw [← closure_subset_iff_isClosed]
    intro x hx
    have hx_cl : x.1 ∈ closure oh.SigmaMinus := by
      rw [_root_.mem_closure_iff] at hx ⊢
      intro U hUo hxU
      obtain ⟨z, hzU, hzS⟩ := hx ((Subtype.val : B → M) ⁻¹' U) (hUo.preimage continuous_subtype_val) hxU
      exact ⟨z.1, hzU, hzS⟩
    by_contra hnot
    have hx_fr : x.1 ∈ frontier oh.SigmaMinus := ⟨hx_cl, by rwa [oh.open_SigmaMinus.interior_eq]⟩
    rcases oh.frontier_sub_core x.1 hx_fr (hB_rad x.1 x.2) with h_in | h_core
    · exact Set.disjoint_left.mp hB_disj_inner x.2 h_in
    · exact Set.disjoint_left.mp hB_disj_core x.2 h_core
  by_cases hne : S.Nonempty
  · have : PreconnectedSpace B := isPreconnected_iff_preconnectedSpace.mp hconn
    have hall : S = univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩ hne
    exact Or.inl fun q hq => by
      have : (⟨q, hq⟩ : B) ∈ S := hall ▸ mem_univ _
      exact this
  · exact Or.inr (Set.disjoint_left.mpr fun q hq hqS => hne ⟨⟨q, hq⟩, hqS⟩)

/-- **Unconditional Seam Buffer Contact (`pstar_surface_seam_buffer_in_SigmaMinus`)**:
From a single call to `oh.bottom_seam_in_SigmaMinus` at `ρ = 16 s` (immune to the sign of
`g.T ![0, 0, 1] 2`), either the bottom buffer turn `(g.α, g.α + 2π)` OR the top buffer turn
`(g.α + 2π (N - 1), g.α + 2π N)` of `g.Ψ` (on `(5 s, R_loc / (6 C₂))`) is contained in
`oh.SigmaMinus`! -/
theorem pstar_surface_seam_buffer_in_SigmaMinus
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀)
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₂ C₃ : ℝ}
    (g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃)
    (oh : ThinSlabOtherHalfData d g)
    (hN3 : 3 ≤ N) (hs : 0 < s) (hε0 : 0 < ε) (hε1000 : ε ≤ 1 / 1000)
    (hNε : 2 * Real.pi * (N : ℝ) * ε ≤ 1 / 100) (hC₂ : 8 ≤ C₂)
    (hRloc : 100 * C₂ * s < R_loc) :
    (∀ w ∈ almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) g.α 1, g.Ψ w ∈ oh.SigmaMinus) ∨
    (∀ w ∈ almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) (g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ)) 1,
      g.Ψ w ∈ oh.SigmaMinus) := by
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  have hRloc_pos : 0 < R_loc := by nlinarith only [hRloc, hC₂, hs]
  have h6_lt : 6 * s < R_loc / (5 * C₂) := by
    rw [lt_div_iff₀ (by positivity : 0 < 5 * C₂)]; nlinarith only [hRloc, hC₂, hs]
  have h4s_lt : 4 * s < R_loc / (2 * C₂) := by
    rw [lt_div_iff₀ (by positivity : 0 < 2 * C₂)]; nlinarith only [hRloc, hC₂, hs]
  obtain ⟨⟨w_b, hw_b_in, hw_b_re, -, q_b, ⟨hq_S, hq_not_cl⟩, hdist_b⟩, -⟩ :=
    oh.bottom_seam_in_SigmaMinus (6 * s) (by linarith only [hs]) h6_lt (s / 10) (by positivity)
  have hu_b : |g.u w_b| ≤ 3 * s + ε * (6 * s) := by
    have h1 := pstar_surface_pair_graph_height_le d g hs hε0 hNε h4s_lt hw_b_in
    rwa [hw_b_re, Real.exp_log (by positivity)] at h1
  have hwb_dist : 6 * s ≤ dist (coordinateToEuclidean (Y (g.Ψ w_b))) (coordinateToEuclidean (Y y)) ∧
      dist (coordinateToEuclidean (Y (g.Ψ w_b))) (coordinateToEuclidean (Y y)) ≤ 7 * s := by
    rw [dist_eq_norm, ← map_sub, ← pstar_orth_norm_eq g.T g.mg.orthogonal, g.mg.graph w_b hw_b_in]
    have hxy : (Complex.exp w_b).re ^ 2 + (Complex.exp w_b).im ^ 2 = (6 * s) ^ 2 := by
      have h1 : (Complex.exp w_b).re ^ 2 + (Complex.exp w_b).im ^ 2 = ‖Complex.exp w_b‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [h1, Complex.norm_exp, hw_b_re, Real.exp_log (by positivity)]
    have hnsq : ‖coordinateToEuclidean (logarithmicGraph g.u w_b)‖ ^ 2 = (6 * s) ^ 2 + g.u w_b ^ 2 := by
      rw [coordinateToEuclidean_apply, EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_three, logarithmicGraph, Real.norm_eq_abs, sq_abs,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      linarith only [hxy]
    have hu35 : |g.u w_b| ≤ (7 / 2 : ℝ) * s := by nlinarith only [hu_b, hε1000, hs]
    have husq : g.u w_b ^ 2 ≤ ((7 / 2 : ℝ) * s) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu35 2
    constructor
    · exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp (by nlinarith only [hnsq, sq_nonneg (g.u w_b)])
    · exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (by nlinarith only [hnsq, husq, hs])
  have hdist_ext : dist (coordinateToEuclidean (Y (g.Ψ w_b))) (coordinateToEuclidean (Y q_b)) ≤ s / 10 :=
    dist_le_of_thinSlabIntrinsicEDist_le d (by positivity) hdist_b.le
  have hqb_dist : 5 * s < dist (coordinateToEuclidean (Y q_b)) (coordinateToEuclidean (Y y)) ∧
      dist (coordinateToEuclidean (Y q_b)) (coordinateToEuclidean (Y y)) < 8 * s := by
    have htri1 := dist_triangle (coordinateToEuclidean (Y (g.Ψ w_b))) (coordinateToEuclidean (Y q_b))
      (coordinateToEuclidean (Y y))
    have htri2 := dist_triangle (coordinateToEuclidean (Y q_b)) (coordinateToEuclidean (Y (g.Ψ w_b)))
      (coordinateToEuclidean (Y y))
    rw [dist_comm (coordinateToEuclidean (Y q_b)) (coordinateToEuclidean (Y (g.Ψ w_b)))] at htri2
    exact ⟨by linarith only [hwb_dist.1, hdist_ext, htri1, hs],
      by linarith only [hwb_dist.2, hdist_ext, htri2, hs]⟩
  have hqb_not_Ehat : q_b ∉ oh.Ehat := by
    intro hE
    have hqb_lt : dist (coordinateToEuclidean (Y q_b)) (coordinateToEuclidean (Y y)) < R_loc / (5 * C₂) := by
      have : 8 * s < R_loc / (5 * C₂) := by
        rw [lt_div_iff₀ (by positivity : 0 < 5 * C₂)]; nlinarith only [hRloc, hC₂, hs]
      linarith only [hqb_dist.2, this]
    rcases oh.Ehat_annulus_sub_graphs q_b hE (by linarith only [hqb_dist.1, hs]) hqb_lt with h1 | h2
    · exact hq_not_cl (subset_closure (Or.inl h1))
    · exact hq_not_cl (subset_closure (Or.inr h2))
  -- Therefore `g.Ψ w_b ∈ oh.SigmaMinus` via `oh.intrinsic_ball_in_SigmaMinus` at `q_b`!
  have hwb_in_S : g.Ψ w_b ∈ oh.SigmaMinus := by
    have h32 : dist (coordinateToEuclidean (Y q_b)) (coordinateToEuclidean (Y y)) * 3 / 2 < R_loc / (5 * C₂) := by
      have : 12 * s < R_loc / (5 * C₂) := by
        rw [lt_div_iff₀ (by positivity : 0 < 5 * C₂)]; nlinarith only [hRloc, hC₂, hs]
      linarith only [hqb_dist.2, this]
    have hball := oh.intrinsic_ball_in_SigmaMinus q_b hq_S hqb_not_Ehat (by linarith only [hqb_dist.1, hs]) h32
    apply hball
    change thinSlabIntrinsicEDist d q_b (g.Ψ w_b) ≤ _
    rw [thinSlabIntrinsicEDist_comm]
    exact hdist_b.le.trans (ENNReal.ofReal_le_ofReal (by linarith only [hqb_dist.1, hs]))
  -- Since `g.Ψ w_b ∈ oh.SigmaMinus`, it cannot lie in `closure (g.Ψ '' S₁_inner) ⊆ closure oh.E`!
  have hwb_not_clE : g.Ψ w_b ∉ closure oh.E := fun hcl => by
    have hdisj : Disjoint oh.SigmaMinus (closure oh.E) :=
      oh.disjoint_E_SigmaMinus.symm.closure_right oh.open_SigmaMinus
    exact Set.disjoint_left.mp hdisj hwb_in_S hcl
  -- Helper: either `B_bot` or `B_top` satisfies all hypotheses of `pstar_surface_buffer_turn_dichotomy`.
  have hbuf_dich : ∀ (α_buf : ℝ),
      (α_buf = g.α ∨ α_buf = g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ)) →
      let R_buf := almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) α_buf 1
      (∀ w ∈ R_buf, g.Ψ w ∈ oh.SigmaMinus) ∨ Disjoint (g.Ψ '' R_buf) oh.SigmaMinus := by
    intro α_buf hα R_buf
    have hR_sub : R_buf ⊆ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N := fun w hw => by
      have h1 : Real.log (s / 4) < Real.log (5 * s) := Real.log_lt_log (by positivity) (by linarith only [hs])
      have h2 : Real.log (R_loc / (6 * C₂)) < Real.log (R_loc / (2 * C₂)) :=
        Real.log_lt_log (by positivity) (div_lt_div_of_pos_left (by nlinarith only [hRloc, hC₂, hs])
          (by positivity) (by linarith only [hC₂]))
      refine ⟨h1.trans hw.1, hw.2.1.trans h2, ?_, ?_⟩
      · rcases hα with rfl | rfl
        · exact hw.2.2.1
        · have : (0 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
          nlinarith only [hw.2.2.1, this, Real.pi_pos]
      · have hw_hi : w.im < α_buf + 2 * Real.pi := by simpa using hw.2.2.2
        rcases hα with rfl | rfl
        · have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
          nlinarith only [hw_hi, hN1, Real.pi_pos]
        · have hcast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N)
          nlinarith only [hw_hi, hcast, Real.pi_pos]
    have hR_conv : Convex ℝ R_buf := by
      intro z₁ hz₁ z₂ hz₂ a b ha hb hab
      simp only [R_buf, almostFlatLogRegion, Set.mem_ofPred_eq] at hz₁ hz₂ ⊢
      simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      have hlt_comb : ∀ {p q c : ℝ}, c < p → c < q → c < a * p + b * q := fun {p q c} hp hq => by
        rcases eq_or_lt_of_le ha with rfl | ha'
        · have hb1 : b = 1 := by linarith only [hab]
          rw [hb1]; linarith only [hq]
        · have h1 : a * c < a * p := mul_lt_mul_of_pos_left hp ha'
          have h2 : b * c ≤ b * q := mul_le_mul_of_nonneg_left hq.le hb
          have h3 : (a + b) * c = c := by rw [hab, one_mul]
          linarith only [h1, h2, h3]
      have hgt_comb : ∀ {p q c : ℝ}, p < c → q < c → a * p + b * q < c := fun {p q c} hp hq => by
        rcases eq_or_lt_of_le ha with rfl | ha'
        · have hb1 : b = 1 := by linarith only [hab]
          rw [hb1]; linarith only [hq]
        · have h1 : a * p < a * c := mul_lt_mul_of_pos_left hp ha'
          have h2 : b * q ≤ b * c := mul_le_mul_of_nonneg_left hq.le hb
          have h3 : (a + b) * c = c := by rw [hab, one_mul]
          linarith only [h1, h2, h3]
      exact ⟨hlt_comb hz₁.1 hz₂.1, hgt_comb hz₁.2.1 hz₂.2.1,
        hlt_comb hz₁.2.2.1 hz₂.2.2.1, hgt_comb hz₁.2.2.2 hz₂.2.2.2⟩
    have hΨ_cont : ContinuousOn g.Ψ R_buf := fun w hw => by
      have hopen_all : IsOpen (almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N) :=
        (isOpen_lt continuous_const Complex.continuous_re).inter
          ((isOpen_lt Complex.continuous_re continuous_const).inter
            ((isOpen_lt continuous_const Complex.continuous_im).inter
              (isOpen_lt Complex.continuous_im continuous_const)))
      have hY_eq : ∀ z ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N,
          Y (g.Ψ z) = Y y + g.T.symm (logarithmicGraph g.u z) := fun z hz => by
        have h1 := congrArg g.T.symm (g.mg.graph z hz); rw [g.T.symm_apply_apply] at h1; rw [← h1]; abel
      have hY_at : ContinuousAt (Y ∘ g.Ψ) w := by
        have hev : Y ∘ g.Ψ =ᶠ[𝓝 w] fun z => Y y + g.T.symm (logarithmicGraph g.u z) := by
          filter_upwards [hopen_all.mem_nhds (hR_sub hw)] with z hz; exact hY_eq z hz
        exact (continuousAt_const.add (g.T.symm.continuous.continuousAt.comp
          (logarithmicGraph_contDiffAt (g.mg.smooth w (hR_sub hw))).continuousAt)).congr hev.symm
      exact (d.closedEmbedding.isEmbedding.isInducing.continuousAt_iff.mpr hY_at).continuousWithinAt
    have hB_rad_both : ∀ w ∈ R_buf,
        5 * s < dist (coordinateToEuclidean (Y (g.Ψ w))) (coordinateToEuclidean (Y y)) ∧
        dist (coordinateToEuclidean (Y (g.Ψ w))) (coordinateToEuclidean (Y y)) < R_loc / (5 * C₂) := by
      intro w hw
      have hr_lo : 5 * s < Real.exp w.re := by
        rw [← Real.exp_log (by positivity : 0 < 5 * s)]; exact Real.exp_lt_exp.mpr hw.1
      have hr_hi : Real.exp w.re < R_loc / (6 * C₂) := by
        rw [← Real.exp_log (by positivity : 0 < R_loc / (6 * C₂))]; exact Real.exp_lt_exp.mpr hw.2.1
      have hu_w := pstar_surface_pair_graph_height_le d g hs hε0 hNε h4s_lt (hR_sub hw)
      have hu_le : |g.u w| ≤ (3 / 5 + 1 / 1000 : ℝ) * Real.exp w.re := by
        nlinarith only [hu_w, hr_lo, hε1000, Real.exp_pos w.re]
      rw [dist_eq_norm, ← map_sub, ← pstar_orth_norm_eq g.T g.mg.orthogonal, g.mg.graph w (hR_sub hw)]
      have hxy : (Complex.exp w).re ^ 2 + (Complex.exp w).im ^ 2 = Real.exp w.re ^ 2 := by
        have h1 : (Complex.exp w).re ^ 2 + (Complex.exp w).im ^ 2 = ‖Complex.exp w‖ ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; ring
        rw [h1, Complex.norm_exp]
      have hnsq : ‖coordinateToEuclidean (logarithmicGraph g.u w)‖ ^ 2 = Real.exp w.re ^ 2 + g.u w ^ 2 := by
        rw [coordinateToEuclidean_apply, EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_three, logarithmicGraph, Real.norm_eq_abs, sq_abs,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        linarith only [hxy]
      constructor
      · have hge : Real.exp w.re ≤ ‖coordinateToEuclidean (logarithmicGraph g.u w)‖ :=
          (sq_le_sq₀ (Real.exp_pos _).le (norm_nonneg _)).mp (by nlinarith only [hnsq, sq_nonneg (g.u w)])
        linarith only [hr_lo, hge]
      · have husq : g.u w ^ 2 ≤ ((61 / 100 : ℝ) * Real.exp w.re) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hu_le.trans (by nlinarith only [Real.exp_pos w.re])) 2
        have hle : ‖coordinateToEuclidean (logarithmicGraph g.u w)‖ ≤ (118 / 100 : ℝ) * Real.exp w.re :=
          (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (by nlinarith only [hnsq, husq, Real.exp_pos w.re])
        have hlt_frac : (118 / 100 : ℝ) * (R_loc / (6 * C₂)) < R_loc / (5 * C₂) := by
          have hR_pos : 0 < R_loc := by nlinarith only [hRloc, hC₂, hs]
          rw [show (118 / 100 : ℝ) * (R_loc / (6 * C₂)) = (118 / 600 : ℝ) * (R_loc / C₂) by ring,
            show R_loc / (5 * C₂) = (1 / 5 : ℝ) * (R_loc / C₂) by ring]
          exact mul_lt_mul_of_pos_right (by norm_num) (div_pos hR_pos hC₂_pos)
        nlinarith only [hle, hr_hi, hlt_frac]
    have hB_disj_core : Disjoint (g.Ψ '' R_buf) (closure (thinSlabExtrinsicBallComponent Y V y (4 * s))) := by
      rw [Set.disjoint_left]
      rintro q ⟨w, hw, rfl⟩ hcl
      have hle4 : dist (coordinateToEuclidean (Y (g.Ψ w))) (coordinateToEuclidean (Y y)) ≤ 4 * s := by
        have hsub : thinSlabExtrinsicBallComponent Y V y (4 * s) ⊆
            {p : M | dist (coordinateToEuclidean (Y p)) (coordinateToEuclidean (Y y)) ≤ 4 * s} :=
          fun p hp => (mem_ball.mp (connectedComponentIn_subset _ _ hp).2).le
        have hcl_s : IsClosed {p : M | dist (coordinateToEuclidean (Y p)) (coordinateToEuclidean (Y y)) ≤ 4 * s} :=
          isClosed_le ((coordinateToEuclidean.continuous.comp d.closedEmbedding.continuous).dist continuous_const)
            continuous_const
        exact closure_minimal hsub hcl_s hcl
      linarith only [(hB_rad_both w hw).1, hle4, hs]
    have hB_disj_inner : Disjoint (g.Ψ '' R_buf) (closure
        (g.Ψ '' almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (g.α + 2 * Real.pi) (N - 2) ∪
         oh.Ψ₂ '' almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) (oh.α₂ + 2 * Real.pi) (N - 4))) := by
      -- Since `g.Ψ '' R_buf` is open in `M` (via `PartialDiffeomorph` on `R_buf`), it is disjoint from the
      -- closure iff it is disjoint from the set itself!
      have hopen_R : IsOpen R_buf :=
        (isOpen_lt continuous_const Complex.continuous_re).inter
          ((isOpen_lt Complex.continuous_re continuous_const).inter
            ((isOpen_lt continuous_const Complex.continuous_im).inter
              (isOpen_lt Complex.continuous_im continuous_const)))
      obtain ⟨Φ_b, hΦcoe, hΦsrc, -, -, -⟩ :=
        pstar_surface_log_graph_partialDiffeomorph (pstarThinSlabSmoothMetric d)
          d.closedEmbedding.isEmbedding (pstar_thinSlab_smoothY d) (pstar_thinSlab_isometric d)
          d.regular y g.mg.orthogonal hopen_R (g.injOn.mono hR_sub)
          (fun w hw => g.mg.smooth w (hR_sub hw)) (fun w hw => g.mg.graph w (hR_sub hw))
      have hopen_img : IsOpen (g.Ψ '' R_buf) := by
        rw [← hΦcoe, ← hΦsrc, Φ_b.toPartialEquiv.image_source_eq_target]; exact Φ_b.open_target
      apply Disjoint.closure_right _ hopen_img
      rw [Set.disjoint_left]
      rintro q ⟨w, hw, rfl⟩ (⟨w₁, hw₁, heq₁⟩ | ⟨w₂, hw₂, heq₂⟩)
      · have hw₁_in : w₁ ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N :=
          ⟨hw₁.1, hw₁.2.1, by linarith only [hw₁.2.2.1, Real.pi_pos], by
            have hcast : ((N - 2 : ℕ) : ℝ) + 1 ≤ (N : ℝ) := by
              have : N - 2 + 1 ≤ N := by omega
              exact_mod_cast this
            nlinarith only [hw₁.2.2.2, hcast, Real.pi_pos]⟩
        have hweq : w₁ = w := g.injOn hw₁_in (hR_sub hw) heq₁
        rw [hweq] at hw₁
        rcases hα with rfl | rfl
        · have hw_hi : w.im < g.α + 2 * Real.pi := by simpa using hw.2.2.2
          linarith only [hw_hi, hw₁.2.2.1]
        · have hcast : ((N - 2 : ℕ) : ℝ) + 1 = ((N - 1 : ℕ) : ℝ) := by
            have : N - 2 + 1 = N - 1 := by omega
            exact_mod_cast this
          have h1 : g.α + 2 * Real.pi + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) =
              g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ) := by rw [← hcast]; ring
          linarith only [hw.2.2.1, hw₁.2.2.2, h1]
      · have hw₂_in : w₂ ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) oh.α₂ (N - 2) :=
          ⟨hw₂.1, hw₂.2.1, by linarith only [hw₂.2.2.1, Real.pi_pos], by
            have hcast : ((N - 4 : ℕ) : ℝ) + 1 ≤ ((N - 2 : ℕ) : ℝ) := by
              have : N - 4 + 1 ≤ N - 2 := by omega
              exact_mod_cast this
            nlinarith only [hw₂.2.2.2, hcast, Real.pi_pos]⟩
        exact Set.disjoint_left.mp oh.disjoint_graphs ⟨w, hR_sub hw, rfl⟩ ⟨w₂, hw₂_in, heq₂⟩
    have hres := pstar_surface_buffer_turn_dichotomy d oh (hR_conv.isPreconnected.image g.Ψ hΨ_cont)
      (fun q hq => by obtain ⟨w, hw, rfl⟩ := hq; exact (hB_rad_both w hw).2) hB_disj_core hB_disj_inner
    rcases hres with hsub | hdisj
    · exact Or.inl fun w hw => hsub ⟨w, hw, rfl⟩
    · exact Or.inr hdisj
  -- Now locate `w_b` inside either the bottom or top buffer turn!
  have hwb_re_in : Real.log (5 * s) < w_b.re ∧ w_b.re < Real.log (R_loc / (6 * C₂)) := by
    rw [hw_b_re]
    refine ⟨Real.log_lt_log (by positivity) (by linarith only [hs]),
      Real.log_lt_log (by positivity) ?_⟩
    rw [lt_div_iff₀ (by positivity : 0 < 6 * C₂)]; nlinarith only [hRloc, hC₂, hs]
  have hwb_im_buf : w_b.im < g.α + 2 * Real.pi ∨
      g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ) < w_b.im := by
    by_contra hmid; push Not at hmid
    -- `w_b` is in the closed inner angle range `[g.α + 2π, g.α + 2π (N - 1)]`, hence `g.Ψ w_b ∈ closure oh.E`!
    have hcl : g.Ψ w_b ∈ closure oh.E := by
      have hopen_all : IsOpen (almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N) :=
        (isOpen_lt continuous_const Complex.continuous_re).inter
          ((isOpen_lt Complex.continuous_re continuous_const).inter
            ((isOpen_lt continuous_const Complex.continuous_im).inter
              (isOpen_lt Complex.continuous_im continuous_const)))
      have hΨ_at : ContinuousAt g.Ψ w_b := by
        have hY_eq : ∀ z ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N,
            Y (g.Ψ z) = Y y + g.T.symm (logarithmicGraph g.u z) := fun z hz => by
          have h1 := congrArg g.T.symm (g.mg.graph z hz); rw [g.T.symm_apply_apply] at h1; rw [← h1]; abel
        have hY_at : ContinuousAt (Y ∘ g.Ψ) w_b := by
          have hev : Y ∘ g.Ψ =ᶠ[𝓝 w_b] fun z => Y y + g.T.symm (logarithmicGraph g.u z) := by
            filter_upwards [hopen_all.mem_nhds hw_b_in] with z hz; exact hY_eq z hz
          exact (continuousAt_const.add (g.T.symm.continuous.continuousAt.comp
            (logarithmicGraph_contDiffAt (g.mg.smooth w_b hw_b_in)).continuousAt)).congr hev.symm
        exact d.closedEmbedding.isEmbedding.isInducing.continuousAt_iff.mpr hY_at
      -- Approach `w_b` from inside `(g.α + 2π, g.α + 2π (N - 1))`.
      let θ_c : ℝ := g.α + 2 * Real.pi + Real.pi * ((N - 2 : ℕ) : ℝ)
      have hN2_pos : (0 : ℝ) < ((N - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - 2)
      have hcast : ((N - 2 : ℕ) : ℝ) + 1 = ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N - 2 + 1 = N - 1)
      let seq : ℕ → ℂ := fun n =>
        (w_b.re : ℂ) + (((1 - (1 / ((n : ℝ) + 2))) * w_b.im + (1 / ((n : ℝ) + 2)) * θ_c : ℝ) : ℂ) * I
      have hseq_lim : Tendsto seq atTop (𝓝 w_b) := by
        have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have him : Tendsto (fun n : ℕ => (1 - (1 / ((n : ℝ) + 2))) * w_b.im + (1 / ((n : ℝ) + 2)) * θ_c)
            atTop (𝓝 w_b.im) := by
          have h1 := (((tendsto_const_nhds (x := (1 : ℝ))).sub h0).mul_const w_b.im).add (h0.mul_const θ_c)
          simpa using h1
        have hcomp := (tendsto_const_nhds (x := (w_b.re : ℂ))).add
          ((Complex.continuous_ofReal.tendsto w_b.im |>.comp him).mul_const I)
        simpa [seq, Complex.re_add_im] using hcomp
      have hseq_E : ∀ n : ℕ, g.Ψ (seq n) ∈ oh.E := fun n => by
        apply oh.graph_sub_E
        have hinv_pos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
        have hinv_lt1 : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
        have hgap : (0 : ℝ) < (1 / ((n : ℝ) + 2)) * (Real.pi * ((N - 2 : ℕ) : ℝ)) := by positivity
        refine ⟨by simp [seq]; exact hw_b_in.1, by simp [seq]; exact hw_b_in.2.1, ?_, ?_⟩
        · simp only [seq, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
            Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]
          dsimp only [θ_c]
          nlinarith only [hmid.1, hinv_pos, hinv_lt1, hgap]
        · simp only [seq, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
            Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]
          have htop : g.α + 2 * Real.pi + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) =
              g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ) := by rw [← hcast]; ring
          dsimp only [θ_c]
          nlinarith only [hmid.2, hinv_pos, hinv_lt1, hgap, htop]
      exact mem_closure_of_tendsto (hΨ_at.tendsto.comp hseq_lim) (Eventually.of_forall hseq_E)
    exact hwb_not_clE hcl
  rcases hwb_im_buf with hbot | htop
  · rcases hbuf_dich g.α (Or.inl rfl) with hsub | hdisj
    · exact Or.inl hsub
    · exact absurd hwb_in_S (Set.disjoint_left.mp hdisj ⟨w_b, ⟨hwb_re_in.1, hwb_re_in.2, hw_b_in.2.2.1,
        by simpa using hbot⟩, rfl⟩)
  · rcases hbuf_dich (g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ)) (Or.inr rfl) with hsub | hdisj
    · exact Or.inr hsub
    · have hcast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N)
      have hw_hi : w_b.im < g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ) + 2 * Real.pi * ((1 : ℕ) : ℝ) := by
        have h1 := hw_b_in.2.2.2; push_cast; nlinarith only [h1, hcast, Real.pi_pos]
      exact absurd hwb_in_S (Set.disjoint_left.mp hdisj ⟨w_b, ⟨hwb_re_in.1, hwb_re_in.2, htop, hw_hi⟩, rfl⟩)

/-! ## 3. Canonical Orthogonal Frame Normalization for Lemma SC -/

/-- Orthogonal horizontal reflection `![v 0, -v 1, v 2]`, mapping `exp(x + θ I) ↦ exp(x - θ I)`. -/
def pstarReflY : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
  (show (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) from
    { toFun := fun v => ![v 0, -v 1, v 2]
      invFun := fun v => ![v 0, -v 1, v 2]
      left_inv := fun v => by ext i; fin_cases i <;> simp
      right_inv := fun v => by ext i; fin_cases i <;> simp
      map_add' := fun v w => by ext i; fin_cases i <;> simp; ring
      map_smul' := fun c v => by ext i; fin_cases i <;> simp }).toContinuousLinearEquiv

/-- Orthogonal vertical reflection `![v 0, v 1, -v 2]`, flipping graph height `u ↦ -u`. -/
def pstarReflZ : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
  (show (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) from
    { toFun := fun v => ![v 0, v 1, -v 2]
      invFun := fun v => ![v 0, v 1, -v 2]
      left_inv := fun v => by ext i; fin_cases i <;> simp
      right_inv := fun v => by ext i; fin_cases i <;> simp
      map_add' := fun v w => by ext i; fin_cases i <;> simp; ring
      map_smul' := fun c v => by ext i; fin_cases i <;> simp }).toContinuousLinearEquiv

private theorem pstarReflY_orth (v w : Fin 3 → ℝ) : pstarReflY v ⬝ᵥ pstarReflY w = v ⬝ᵥ w := by
  simp only [pstarReflY, LinearEquiv.coe_toContinuousLinearEquiv', LinearEquiv.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

private theorem pstarReflZ_orth (v w : Fin 3 → ℝ) : pstarReflZ v ⬝ᵥ pstarReflZ w = v ⬝ᵥ w := by
  simp only [pstarReflZ, LinearEquiv.coe_toContinuousLinearEquiv', LinearEquiv.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- **Canonical SC Frame Normalization (`pstar_surface_sc_normalize_frame`)**:
Rotates and (if needed) reflects `g.T` to an orthogonal frame `T_sc` so that `g.Ψ` is
reparametrized as `(Ψ_g, u_g)` on `Ω_g := almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (-2π N) N`
(i.e. angles `(-2π N, 0)`) with:
1. `T_sc (Y (Ψ_g w) - Y y) = logarithmicGraph u_g w` and `SublinearSepMinimalGraph u_g Ω_g` (slope `≤ ε`),
2. `sublinearSepSeparation u_g w < 0` everywhere on `(-2π N, -2π)`,
3. The top buffer turn `(5 s, R_loc / (6 C₂)) × (-2π, 0)` maps into `oh.SigmaMinus`,
4. Any point `q ∈ M` with `2 s < |q - y| < R_loc / (5 C₂)` lying strictly below the bottom sheet
   `u_g(w)` (meaning `T_sc (Y q - Y y) = logarithmicGraph u_q w` with `u_q w < u_g (w.re + φ₀ I)`
   for some `φ₀ ∈ (-2π, 0)` with `exp (w.re + φ₀ I) = exp w`) satisfies `q ∉ oh.Ehat`!
5. UTS separation decay at `(x, -2π)` (transferred from `θ_mid` via `pstar_surface_harnack_sep_transfer`). -/
theorem pstar_surface_sc_normalize_frame
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀)
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₂ C₃ : ℝ}
    (g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃)
    (oh : ThinSlabOtherHalfData d g)
    (hN : 2 * utsGrowthSheets + 24 ≤ (N : ℝ))
    (hs : 0 < s) (hε0 : 0 < ε) (hε1000 : ε ≤ 1 / 1000)
    (htiny : ε ^ 2 * utsMgTinyConstant ≤ 1 / 2)
    (hNε : 2 * Real.pi * (N : ℝ) * ε ≤ 1 / 100) (hC₂ : 8 ≤ C₂)
    (hRloc : 100 * C₂ * s < R_loc) :
    let Ω_g := almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (-(2 * Real.pi * (N : ℝ))) N
    ∃ (T_sc : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (Ψ_g : ℂ → M) (u_g : ℂ → ℝ),
      (∀ a b, T_sc a ⬝ᵥ T_sc b = a ⬝ᵥ b) ∧
      InjOn Ψ_g Ω_g ∧
      (∀ w ∈ Ω_g, Ψ_g w ∈ V) ∧
      (∀ w ∈ Ω_g, T_sc (Y (Ψ_g w) - Y y) = logarithmicGraph u_g w) ∧
      (∀ w ∈ Ω_g, ContDiffAt ℝ ∞ u_g w) ∧
      (∀ w ∈ Ω_g, ‖utsMgSlope u_g w‖ ≤ ε) ∧
      SublinearSepMinimalGraph u_g Ω_g ∧
      (∀ w ∈ Ω_g, |u_g w| ≤ 3 * s + ε * Real.exp w.re) ∧
      (∀ w ∈ Ω_g, surfaceCurvatureScale Y (Ψ_g w) ≤ ε / Real.exp w.re) ∧
      (∀ w ∈ Ω_g, w + logarithmicGraphStep ∈ Ω_g → sublinearSepSeparation u_g w < 0) ∧
      (∀ w ∈ almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) (-(2 * Real.pi)) 1,
        Ψ_g w ∈ oh.SigmaMinus) ∧
      (∀ (q : M) (w : ℂ) (h_q : ℝ),
        2 * s < dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) →
        dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) < R_loc / (5 * C₂) →
        Real.log (s / 4) < w.re → w.re < Real.log (R_loc / (2 * C₂)) →
        T_sc (Y q - Y y) = ![(Complex.exp w).re, (Complex.exp w).im, h_q] →
        (∃ φ₀ : ℝ, -(2 * Real.pi) < φ₀ ∧ φ₀ < 0 ∧
          Complex.exp ((w.re : ℂ) + (φ₀ : ℂ) * I) = Complex.exp w ∧
          h_q < u_g ((w.re : ℂ) + (φ₀ : ℂ) * I)) →
        q ∉ oh.Ehat) ∧
      (∀ {R₀ : ℝ} {k : ℕ}, 0 < R₀ →
        Real.log R₀ + 4 ≤ Real.log (2 ^ (k + 1) * R₀) →
        s / 4 ≤ Real.exp (-(utsGrowthSheets + 1)) * R₀ →
        Real.exp (utsGrowthSheets + 1) * (2 ^ k * R₀) ≤ R_loc / (2 * C₂) →
        ∀ x : ℝ, Real.log R₀ + 2 ≤ x → x ≤ Real.log (2 ^ (k + 1) * R₀) - 2 →
          -sublinearSepSeparation u_g ((x : ℂ) + (-(3 * Real.pi) : ℂ) * I) ≤
            minimalGraphSeparationHarnackConstant ^ (64 * N + 8) *
              (pstarUTSConst * ε *
                (Real.sqrt (Real.exp x / (2 ^ (k + 1) * R₀)) + Real.sqrt (R₀ / Real.exp x)) *
                Real.exp x)) ∧
      (∃ θ₀ : ℝ, -(2 * Real.pi * (N : ℝ)) < θ₀ ∧ θ₀ < 0 ∧
        thinSlabIntrinsicEDist d y (Ψ_g ((Real.log s : ℂ) + (θ₀ : ℂ) * I)) ≤ ENNReal.ofReal (2 * s)) := by
  intro Ω_g
  have hpi := Real.pi_pos
  have hN3 : 3 ≤ N := by
    have : (3 : ℝ) ≤ (N : ℝ) := by linarith only [hN, utsGrowthSheets_gt_ten]
    exact_mod_cast this
  have hN_ge10 : 10 ≤ N := by
    have : (10 : ℝ) ≤ (N : ℝ) := by linarith only [hN, utsGrowthSheets_gt_ten]
    exact_mod_cast this
  have h4s_lt : 4 * s < R_loc / (2 * C₂) := by
    rw [lt_div_iff₀ (by positivity : 0 < 2 * C₂)]; nlinarith only [hRloc, hC₂, hs]
  -- Step 1: Pick horizontal transformation `(T₁, map_w)` placing the `SigmaMinus` buffer turn at `(-2π, 0)`.
  have hseam := pstar_surface_seam_buffer_in_SigmaMinus d g oh hN3 hs hε0 hε1000 hNε hC₂ hRloc
  have hstep1 : ∃ (T₁ : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (Ψ₁ : ℂ → M) (u₁ : ℂ → ℝ)
      (w_of : ℂ → ℂ) (θ_ref : ℝ),
      (∀ a b, T₁ a ⬝ᵥ T₁ b = a ⬝ᵥ b) ∧
      (∀ w, Ψ₁ w = g.Ψ (w_of w)) ∧
      (∀ w, u₁ w = g.u (w_of w)) ∧
      (∀ w, (w_of w).re = w.re) ∧
      (∀ w ∈ Ω_g, w_of w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N) ∧
      (∀ w, T₁ (Y (Ψ₁ w) - Y y) = logarithmicGraph u₁ w ↔
        g.T (Y (g.Ψ (w_of w)) - Y y) = logarithmicGraph g.u (w_of w)) ∧
      (∀ q : M, T₁ (Y q - Y y) 2 = g.T (Y q - Y y) 2) ∧
      (∀ w₁ w₂, (w_of w₁ = w_of w₂ ↔ w₁ = w₂)) ∧
      (∀ q w h_q, T₁ (Y q - Y y) = ![(Complex.exp w).re, (Complex.exp w).im, h_q] →
        g.T (Y q - Y y) = ![(Complex.exp (w_of w)).re, (Complex.exp (w_of w)).im, h_q]) ∧
      (∀ w, ContDiffAt ℝ ∞ w_of w ∧ fderiv ℝ w_of w 1 = 1 ∧
        (fderiv ℝ w_of w I = I ∨ fderiv ℝ w_of w I = -I)) ∧
      (∀ w₁ ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N,
        ∃ w ∈ Ω_g, w_of w = w₁) ∧
      (∀ w₁ w₂, Complex.exp (w_of w₁) = Complex.exp (w_of w₂) ↔ Complex.exp w₁ = Complex.exp w₂) ∧
      (∀ w ∈ almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) (-(2 * Real.pi)) 1,
        Ψ₁ w ∈ oh.SigmaMinus) ∧
      (-(2 * Real.pi * (N : ℝ)) + 2 * Real.pi < θ_ref ∧ θ_ref < -(4 * Real.pi)) ∧
      (∀ x : ℝ, |sublinearSepSeparation u₁ ((x : ℂ) + (θ_ref : ℂ) * I)| =
        |sublinearSepSeparation g.u ((x : ℂ) + ((pstarMidAngle g.α N - Real.pi) : ℂ) * I)|) := by
    have hmid := pstar_midAngle_margins (α := g.α) (N := N) hN
    have hN_ge10_r : (10 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge10
    rcases hseam with hbot | htop
    · -- Bottom buffer `(g.α, g.α + 2π) ⊆ SigmaMinus`: reflect `y ↦ -y` and rotate by `-(g.α)`.
      let T₁ : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) := g.T.trans (pstarReflY.trans (pstarHorizRot (-g.α)))
      let w_of : ℂ → ℂ := fun w => star w + (g.α : ℂ) * I
      let θ_ref : ℝ := g.α - (pstarMidAngle g.α N + Real.pi)
      refine ⟨T₁, fun w => g.Ψ (w_of w), fun w => g.u (w_of w), w_of, θ_ref,
        ?_, fun _ => rfl, fun _ => rfl, fun w => by simp [w_of],
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro a b
        change pstarHorizRot (-g.α) (pstarReflY (g.T a)) ⬝ᵥ pstarHorizRot (-g.α) (pstarReflY (g.T b)) = a ⬝ᵥ b
        rw [pstar_horiz_rot_orth, pstarReflY_orth, g.mg.orthogonal]
      · intro w hw
        refine ⟨by simp [w_of]; exact hw.1, by simp [w_of]; exact hw.2.1, ?_, ?_⟩
        · simp only [w_of, Complex.add_im, Complex.star_def, Complex.conj_im, Complex.mul_im,
            Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.I_re, mul_one, mul_zero, add_zero]
          have hhi : w.im < 0 := by linarith only [hw.2.2.2]
          linarith only [hhi]
        · simp only [w_of, Complex.add_im, Complex.star_def, Complex.conj_im, Complex.mul_im,
            Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.I_re, mul_one, mul_zero, add_zero]
          linarith only [hw.2.2.1]
      · intro w
        have hrel : ∀ v : Fin 3 → ℝ, T₁ v = ![(Complex.exp w).re, (Complex.exp w).im, g.u (w_of w)] ↔
            g.T v = ![(Complex.exp (w_of w)).re, (Complex.exp (w_of w)).im, g.u (w_of w)] := by
          intro v
          have hexp_map : pstarHorizRot (-g.α) (pstarReflY ![(Complex.exp (w_of w)).re,
              (Complex.exp (w_of w)).im, g.u (w_of w)]) =
              ![(Complex.exp w).re, (Complex.exp w).im, g.u (w_of w)] := by
            rw [pstar_horiz_rot_apply]
            ext i; fin_cases i
            · simp only [Fin.zero_eta, pstarReflY, LinearEquiv.coe_toContinuousLinearEquiv', LinearEquiv.coe_mk,
                LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
                w_of, Complex.exp_add, Complex.mul_re,
                Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
                Complex.star_def, Complex.exp_conj, Complex.conj_re, Complex.conj_im,
                Real.cos_neg, Real.sin_neg]
              linear_combination (Complex.exp w).re * Real.cos_sq_add_sin_sq g.α
            · simp only [Fin.mk_one, pstarReflY, LinearEquiv.coe_toContinuousLinearEquiv', LinearEquiv.coe_mk,
                LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
                w_of, Complex.exp_add, Complex.mul_re,
                Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
                Complex.star_def, Complex.exp_conj, Complex.conj_re, Complex.conj_im,
                Real.cos_neg, Real.sin_neg]
              linear_combination (Complex.exp w).im * Real.cos_sq_add_sin_sq g.α
            · simp [pstarReflY]
          constructor
          · intro h
            have h1 : pstarHorizRot (-g.α) (pstarReflY (g.T v)) =
                pstarHorizRot (-g.α) (pstarReflY ![(Complex.exp (w_of w)).re,
                  (Complex.exp (w_of w)).im, g.u (w_of w)]) := h.trans hexp_map.symm
            exact pstarReflY.injective ((pstarHorizRot (-g.α)).injective h1)
          · intro h; change pstarHorizRot (-g.α) (pstarReflY (g.T v)) = _; rw [h]; exact hexp_map
        exact hrel (Y (g.Ψ (w_of w)) - Y y)
      · intro q
        change pstarHorizRot (-g.α) (pstarReflY (g.T (Y q - Y y))) 2 = g.T (Y q - Y y) 2
        rw [pstar_horiz_rot_apply]; simp [pstarReflY]
      · intro w₁ w₂
        constructor
        · intro h
          have h1 : star w₁ = star w₂ := by
            dsimp only [w_of] at h; exact add_right_cancel h
          simpa using congrArg star h1
        · intro h; rw [h]
      · intro q w h_q hT1
        have hexp_map : pstarHorizRot (-g.α) (pstarReflY ![(Complex.exp (w_of w)).re,
            (Complex.exp (w_of w)).im, h_q]) =
            ![(Complex.exp w).re, (Complex.exp w).im, h_q] := by
          rw [pstar_horiz_rot_apply]
          ext i; fin_cases i
          · simp only [Fin.zero_eta, pstarReflY, LinearEquiv.coe_toContinuousLinearEquiv', LinearEquiv.coe_mk,
              LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
              w_of, Complex.exp_add, Complex.mul_re,
              Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
              Complex.star_def, Complex.exp_conj, Complex.conj_re, Complex.conj_im,
              Real.cos_neg, Real.sin_neg]
            linear_combination (Complex.exp w).re * Real.cos_sq_add_sin_sq g.α
          · simp only [Fin.mk_one, pstarReflY, LinearEquiv.coe_toContinuousLinearEquiv', LinearEquiv.coe_mk,
              LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
              w_of, Complex.exp_add, Complex.mul_re,
              Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
              Complex.star_def, Complex.exp_conj, Complex.conj_re, Complex.conj_im,
              Real.cos_neg, Real.sin_neg]
            linear_combination (Complex.exp w).im * Real.cos_sq_add_sin_sq g.α
          · simp [pstarReflY]
        exact pstarReflY.injective ((pstarHorizRot (-g.α)).injective (hT1.trans hexp_map.symm))
      · intro w
        have hfd : HasFDerivAt w_of Complex.conjCLE.toContinuousLinearMap w :=
          Complex.conjCLE.hasFDerivAt.add_const ((g.α : ℂ) * I)
        refine ⟨Complex.conjCLE.contDiff.contDiffAt.add contDiffAt_const,
          by rw [hfd.fderiv]; simp, Or.inr (by rw [hfd.fderiv]; simp)⟩
      · intro w₁ hw₁
        refine ⟨star (w₁ - (g.α : ℂ) * I), ⟨by simp; exact hw₁.1, by simp; exact hw₁.2.1, ?_, ?_⟩, ?_⟩
        · simp only [Complex.star_def, Complex.conj_im, Complex.sub_im, Complex.mul_im,
            Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.I_re, mul_one, mul_zero, add_zero]
          linarith only [hw₁.2.2.2]
        · simp only [Complex.star_def, Complex.conj_im, Complex.sub_im, Complex.mul_im,
            Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.I_re, mul_one, mul_zero, add_zero]
          linarith only [hw₁.2.2.1]
        · dsimp only [w_of]; simp
      · intro w₁ w₂
        dsimp only [w_of]
        rw [Complex.exp_add, Complex.exp_add, mul_left_inj' (Complex.exp_ne_zero _),
          Complex.star_def, Complex.exp_conj, Complex.exp_conj]
        exact ⟨fun h => by simpa using congrArg (starRingEnd ℂ) h, fun h => by rw [h]⟩
      · intro w hw
        apply hbot
        refine ⟨by simp [w_of]; exact hw.1, by simp [w_of]; exact hw.2.1, ?_, ?_⟩
        · simp only [w_of, Complex.add_im, Complex.star_def, Complex.conj_im, Complex.mul_im,
            Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.I_re, mul_one, mul_zero, add_zero]
          have hhi : w.im < 0 := by have := hw.2.2.2; push_cast at this; linarith only [this]
          linarith only [hhi]
        · simp only [w_of, Complex.add_im, Complex.star_def, Complex.conj_im, Complex.mul_im,
            Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.I_re, mul_one, mul_zero, add_zero]
          push_cast; linarith only [hw.2.2.1]
      · dsimp only [θ_ref]
        exact ⟨by nlinarith only [hmid.2.1, hN_ge10_r, hpi], by nlinarith only [hmid.1, hN_ge10_r, hpi]⟩
      · intro x
        unfold sublinearSepSeparation
        dsimp only
        have h1 : w_of ((x : ℂ) + (θ_ref : ℂ) * I + logarithmicGraphStep) =
            (x : ℂ) + ((pstarMidAngle g.α N - Real.pi) : ℂ) * I := by
          apply Complex.ext <;> simp [w_of, θ_ref, logarithmicGraphStep]; ring
        have h2 : w_of ((x : ℂ) + (θ_ref : ℂ) * I) =
            (x : ℂ) + ((pstarMidAngle g.α N - Real.pi) : ℂ) * I + logarithmicGraphStep := by
          apply Complex.ext <;> simp [w_of, θ_ref, logarithmicGraphStep]; ring
        rw [h1, h2, abs_sub_comm]
    · -- Top buffer `(g.α + 2π(N-1), g.α + 2π N) ⊆ SigmaMinus`: pure rotation by `θ_top = g.α + 2π N`.
      let θ_top : ℝ := g.α + 2 * Real.pi * (N : ℝ)
      let T₁ : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) := g.T.trans (pstarHorizRot θ_top)
      let w_of : ℂ → ℂ := fun w => w + (θ_top : ℂ) * I
      let θ_ref : ℝ := (pstarMidAngle g.α N - Real.pi) - θ_top
      refine ⟨T₁, fun w => g.Ψ (w_of w), fun w => g.u (w_of w), w_of, θ_ref,
        ?_, fun _ => rfl, fun _ => rfl, fun w => by simp [w_of],
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro a b
        change pstarHorizRot θ_top (g.T a) ⬝ᵥ pstarHorizRot θ_top (g.T b) = a ⬝ᵥ b
        rw [pstar_horiz_rot_orth, g.mg.orthogonal]
      · intro w hw
        refine ⟨by simp [w_of]; exact hw.1, by simp [w_of]; exact hw.2.1, ?_, ?_⟩
        · simp only [w_of, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
            Complex.ofReal_im, Complex.I_re, mul_one, mul_zero, add_zero, θ_top]
          linarith only [hw.2.2.1]
        · simp only [w_of, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
            Complex.ofReal_im, Complex.I_re, mul_one, mul_zero, add_zero, θ_top]
          linarith only [hw.2.2.2]
      · intro w
        have hexp_map : ∀ h_q : ℝ, pstarHorizRot θ_top ![(Complex.exp (w_of w)).re,
            (Complex.exp (w_of w)).im, h_q] = ![(Complex.exp w).re, (Complex.exp w).im, h_q] := by
          intro h_q
          have h1 := pstar_log_graph_rotate (fun _ => h_q) θ_top w
          simpa [logarithmicGraph, w_of] using h1.symm
        constructor
        · intro h; exact (pstarHorizRot θ_top).injective (h.trans (hexp_map _).symm)
        · intro h; change pstarHorizRot θ_top (g.T _) = _; rw [h]; exact hexp_map _
      · intro q
        change pstarHorizRot θ_top (g.T (Y q - Y y)) 2 = g.T (Y q - Y y) 2
        rw [pstar_horiz_rot_apply]; rfl
      · intro w₁ w₂; constructor
        · intro h; dsimp only [w_of] at h; exact add_right_cancel h
        · intro h; rw [h]
      · intro q w h_q hT1
        have hexp_map : pstarHorizRot θ_top ![(Complex.exp (w_of w)).re,
            (Complex.exp (w_of w)).im, h_q] = ![(Complex.exp w).re, (Complex.exp w).im, h_q] := by
          have h1 := pstar_log_graph_rotate (fun _ => h_q) θ_top w
          simpa [logarithmicGraph, w_of] using h1.symm
        exact (pstarHorizRot θ_top).injective (hT1.trans hexp_map.symm)
      · intro w
        have hfd : HasFDerivAt w_of (ContinuousLinearMap.id ℝ ℂ) w :=
          (hasFDerivAt_id w).add_const ((θ_top : ℂ) * I)
        refine ⟨contDiffAt_id.add contDiffAt_const, by rw [hfd.fderiv]; simp,
          Or.inl (by rw [hfd.fderiv]; simp)⟩
      · intro w₁ hw₁
        refine ⟨w₁ - (θ_top : ℂ) * I, ⟨by simp; exact hw₁.1, by simp; exact hw₁.2.1, ?_, ?_⟩, ?_⟩
        · simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
            Complex.ofReal_im, Complex.I_re, mul_one, mul_zero, add_zero, θ_top]
          linarith only [hw₁.2.2.1]
        · simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
            Complex.ofReal_im, Complex.I_re, mul_one, mul_zero, add_zero, θ_top]
          linarith only [hw₁.2.2.2]
        · dsimp only [w_of]; ring
      · intro w₁ w₂
        dsimp only [w_of]
        rw [Complex.exp_add, Complex.exp_add, mul_left_inj' (Complex.exp_ne_zero _)]
      · intro w hw
        apply htop
        have hcast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N)
        have hhi : w.im < 0 := by have := hw.2.2.2; push_cast at this; linarith only [this]
        refine ⟨by simp [w_of]; exact hw.1, by simp [w_of]; exact hw.2.1, ?_, ?_⟩
        · simp only [w_of, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
            Complex.ofReal_im, Complex.I_re, mul_one, mul_zero, add_zero, θ_top]
          nlinarith only [hw.2.2.1, hcast, hpi]
        · simp only [w_of, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
            Complex.ofReal_im, Complex.I_re, mul_one, mul_zero, add_zero, θ_top]
          push_cast; nlinarith only [hhi, hcast, hpi]
      · dsimp only [θ_ref, θ_top]
        exact ⟨by nlinarith only [hmid.1, hN_ge10_r, hpi], by nlinarith only [hmid.2.1, hN_ge10_r, hpi]⟩
      · intro x
        unfold sublinearSepSeparation
        dsimp only
        have h1 : w_of ((x : ℂ) + (θ_ref : ℂ) * I + logarithmicGraphStep) =
            (x : ℂ) + ((pstarMidAngle g.α N - Real.pi) : ℂ) * I + logarithmicGraphStep := by
          apply Complex.ext <;> simp [w_of, θ_ref, logarithmicGraphStep]; ring
        have h2 : w_of ((x : ℂ) + (θ_ref : ℂ) * I) =
            (x : ℂ) + ((pstarMidAngle g.α N - Real.pi) : ℂ) * I := by
          apply Complex.ext <;> simp [w_of, θ_ref]
        rw [h1, h2]
  obtain ⟨T₁, Ψ₁, u₁, w_of, θ_ref, hT₁_orth, hΨ₁_eq, hu₁_eq, hwof_re, hwof_mem, hgr₁_iff, hT₁_z, hwof_inj,
    hT₁_inv, hwof_sm, hwof_surj, hwof_exp, hbuf₁, hθref_rng, hθref_sep⟩ := hstep1
  -- Properties of `(Ψ₁, u₁)` on `Ω_g`.
  have hΨ₁_gr : ∀ w ∈ Ω_g, T₁ (Y (Ψ₁ w) - Y y) = logarithmicGraph u₁ w := fun w hw =>
    (hgr₁_iff w).mpr (g.mg.graph (w_of w) (hwof_mem w hw))
  have hu₁_sm : ∀ w ∈ Ω_g, ContDiffAt ℝ ∞ u₁ w := fun w hw => by
    have : u₁ = g.u ∘ w_of := funext hu₁_eq
    rw [this]; exact (g.mg.smooth (w_of w) (hwof_mem w hw)).comp w (hwof_sm w).1
  have hu₁_grad_sq : ∀ w ∈ Ω_g, fderiv ℝ u₁ w 1 ^ 2 + fderiv ℝ u₁ w I ^ 2 ≤
      ε ^ 2 * Real.exp (2 * w.re) := fun w hw => by
    have h1 : u₁ = g.u ∘ w_of := funext hu₁_eq
    have hfd_eq : fderiv ℝ u₁ w = (fderiv ℝ g.u (w_of w)).comp (fderiv ℝ w_of w) := by
      rw [h1]
      exact (((g.mg.smooth (w_of w) (hwof_mem w hw)).differentiableAt (by simp)).hasFDerivAt.comp w
        ((hwof_sm w).1.differentiableAt (by simp)).hasFDerivAt).fderiv
    have h1_val : fderiv ℝ u₁ w 1 = fderiv ℝ g.u (w_of w) 1 := by
      rw [hfd_eq, ContinuousLinearMap.comp_apply, (hwof_sm w).2.1]
    have hI_sq : fderiv ℝ u₁ w I ^ 2 = fderiv ℝ g.u (w_of w) I ^ 2 := by
      rw [hfd_eq, ContinuousLinearMap.comp_apply]
      rcases (hwof_sm w).2.2 with hI | hI
      · rw [hI]
      · rw [hI]; simp
    rw [h1_val, hI_sq]
    have hg := g.mg.gradient (w_of w) (hwof_mem w hw)
    rwa [hwof_re w] at hg
  have hu₁_slope : ∀ w ∈ Ω_g, ‖utsMgSlope u₁ w‖ ≤ ε := fun w hw => by
    rw [uts_mg_slope_norm]
    have hgn : ‖utsMgGrad u₁ w‖ ≤ ε * Real.exp w.re := by
      have hsq : ‖utsMgGrad u₁ w‖ ^ 2 ≤ (ε * Real.exp w.re) ^ 2 := by
        rw [uts_mg_grad_norm_sq, mul_pow, ← Real.exp_nat_mul]
        simpa [show (2 : ℕ) * w.re = 2 * w.re by ring] using hu₁_grad_sq w hw
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    calc Real.exp (-w.re) * ‖utsMgGrad u₁ w‖
        ≤ Real.exp (-w.re) * (ε * Real.exp w.re) := mul_le_mul_of_nonneg_left hgn (Real.exp_pos _).le
      _ = ε * (Real.exp (-w.re) * Real.exp w.re) := by ring
      _ = ε := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hΨ₁_inj : InjOn Ψ₁ Ω_g := fun w₁ hw₁ w₂ hw₂ h => by
    rw [hΨ₁_eq, hΨ₁_eq] at h
    exact (hwof_inj w₁ w₂).mp (g.injOn (hwof_mem w₁ hw₁) (hwof_mem w₂ hw₂) h)
  have hΨ₁_V : ∀ w ∈ Ω_g, Ψ₁ w ∈ V := fun w hw => by
    rw [hΨ₁_eq w]; exact (connectedComponentIn_subset _ _ (g.mapsTo_comp (w_of w) (hwof_mem w hw))).1
  have hu₁_min : ∀ w ∈ Ω_g, coordinateMeanCurvature (logarithmicGraph u₁) w = 0 := fun w hw => by
    have hopen_Ω : IsOpen Ω_g :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        ((isOpen_lt Complex.continuous_re continuous_const).inter
          ((isOpen_lt continuous_const Complex.continuous_im).inter
            (isOpen_lt Complex.continuous_im continuous_const)))
    have hY_sm : ContDiffAt ℝ ∞ (Y ∘ Ψ₁) w := by
      have hev : Y ∘ Ψ₁ =ᶠ[𝓝 w] fun z => Y y + T₁.symm (logarithmicGraph u₁ z) := by
        filter_upwards [hopen_Ω.mem_nhds hw] with z hz
        have h1 := congrArg T₁.symm (hΨ₁_gr z hz); rw [T₁.symm_apply_apply] at h1
        change Y (Ψ₁ z) = _; rw [← h1]; abel
      exact (contDiffAt_const.add (T₁.symm.contDiff.contDiffAt.comp w
        (logarithmicGraph_contDiffAt (hu₁_sm w hw)))).congr_of_eventuallyEq hev
    have hmin1 := embedded_minimal_surface_parameter d.closedEmbedding.isEmbedding d.regular d.minimal hY_sm
    have hmin2 := coordinate_minimal_orthogonal_affine T₁ hT₁_orth (-T₁ (Y y)) hmin1
    have hev : (fun z => -T₁ (Y y) + T₁ ((Y ∘ Ψ₁) z)) =ᶠ[𝓝 w] logarithmicGraph u₁ := by
      filter_upwards [hopen_Ω.mem_nhds hw] with z hz
      have h1 : -T₁ (Y y) + T₁ (Y (Ψ₁ z)) = T₁ (Y (Ψ₁ z) - Y y) := by rw [map_sub]; abel
      rw [Function.comp_apply, h1, hΨ₁_gr z hz]
    rwa [coordinateMeanCurvature_congr hev] at hmin2
  have hu₁_sub : SublinearSepMinimalGraph u₁ Ω_g :=
    ⟨hu₁_sm, hu₁_min, fun w hw => (hu₁_grad_sq w hw).trans
      (mul_le_mul_of_nonneg_right (by nlinarith only [hε0, hε1000] : ε ^ 2 ≤ 1 / 4) (Real.exp_pos _).le) |>.trans_eq (by ring)⟩
  -- Step 2: Constant sign of `sublinearSepSeparation u₁` on `Ω_g` via `pstar_multigraph_constant_sep_sign`!
  have hΨ₁_cont : ContinuousOn Ψ₁ Ω_g :=
    (g.mg.continuous.comp (fun w _ => (hwof_sm w).1.continuousAt.continuousWithinAt) hwof_mem).congr
      (fun w _ => hΨ₁_eq w)
  have hmg₁ : AlmostFlatMultigraph (fun q => Y q - Y y) (surfaceCurvatureScale Y) T₁ Ψ₁ u₁
      (s / 4) (R_loc / (2 * C₂)) (-(2 * Real.pi * (N : ℝ))) N ε :=
    { orthogonal := hT₁_orth
      continuous := hΨ₁_cont
      smooth := hu₁_sm
      minimal := hu₁_min
      graph := hΨ₁_gr
      gradient := hu₁_grad_sq
      curvature := fun w hw => by
        rw [hΨ₁_eq w, ← hwof_re w]; exact g.mg.curvature (w_of w) (hwof_mem w hw) }
  have hXinj : Injective (fun q : M => Y q - Y y) := fun a b hab =>
    d.closedEmbedding.isEmbedding.injective (sub_left_inj.mp hab)
  have hsign := pstar_multigraph_constant_sep_sign hmg₁ hXinj hΨ₁_inj (by omega : 2 ≤ N)
  -- Helper: given a vertical flip `σ_z ∈ {1, -1}` making `sublinearSepSeparation (σ_z * u₁) < 0`, finish!
  have hfinish : ∀ (σ_z : ℝ) (T_sc : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)),
      (σ_z = 1 ∨ σ_z = -1) →
      (∀ a b, T_sc a ⬝ᵥ T_sc b = a ⬝ᵥ b) →
      (∀ v : Fin 3 → ℝ, T_sc v = ![T₁ v 0, T₁ v 1, σ_z * T₁ v 2]) →
      (∀ w ∈ Ω_g, w + logarithmicGraphStep ∈ Ω_g → sublinearSepSeparation (fun z => σ_z * u₁ z) w < 0) →
      ∃ (T_sc : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (Ψ_g : ℂ → M) (u_g : ℂ → ℝ),
        (∀ a b, T_sc a ⬝ᵥ T_sc b = a ⬝ᵥ b) ∧
        InjOn Ψ_g Ω_g ∧
        (∀ w ∈ Ω_g, Ψ_g w ∈ V) ∧
        (∀ w ∈ Ω_g, T_sc (Y (Ψ_g w) - Y y) = logarithmicGraph u_g w) ∧
        (∀ w ∈ Ω_g, ContDiffAt ℝ ∞ u_g w) ∧
        (∀ w ∈ Ω_g, ‖utsMgSlope u_g w‖ ≤ ε) ∧
        SublinearSepMinimalGraph u_g Ω_g ∧
        (∀ w ∈ Ω_g, |u_g w| ≤ 3 * s + ε * Real.exp w.re) ∧
        (∀ w ∈ Ω_g, surfaceCurvatureScale Y (Ψ_g w) ≤ ε / Real.exp w.re) ∧
        (∀ w ∈ Ω_g, w + logarithmicGraphStep ∈ Ω_g → sublinearSepSeparation u_g w < 0) ∧
        (∀ w ∈ almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) (-(2 * Real.pi)) 1,
          Ψ_g w ∈ oh.SigmaMinus) ∧
        (∀ (q : M) (w : ℂ) (h_q : ℝ),
          2 * s < dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) →
          dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) < R_loc / (5 * C₂) →
          Real.log (s / 4) < w.re → w.re < Real.log (R_loc / (2 * C₂)) →
          T_sc (Y q - Y y) = ![(Complex.exp w).re, (Complex.exp w).im, h_q] →
          (∃ φ₀ : ℝ, -(2 * Real.pi) < φ₀ ∧ φ₀ < 0 ∧
            Complex.exp ((w.re : ℂ) + (φ₀ : ℂ) * I) = Complex.exp w ∧
            h_q < u_g ((w.re : ℂ) + (φ₀ : ℂ) * I)) →
          q ∉ oh.Ehat) ∧
        (∀ {R₀ : ℝ} {k : ℕ}, 0 < R₀ →
          Real.log R₀ + 4 ≤ Real.log (2 ^ (k + 1) * R₀) →
          s / 4 ≤ Real.exp (-(utsGrowthSheets + 1)) * R₀ →
          Real.exp (utsGrowthSheets + 1) * (2 ^ k * R₀) ≤ R_loc / (2 * C₂) →
          ∀ x : ℝ, Real.log R₀ + 2 ≤ x → x ≤ Real.log (2 ^ (k + 1) * R₀) - 2 →
            -sublinearSepSeparation u_g ((x : ℂ) + (-(3 * Real.pi) : ℂ) * I) ≤
              minimalGraphSeparationHarnackConstant ^ (64 * N + 8) *
                (pstarUTSConst * ε *
                  (Real.sqrt (Real.exp x / (2 ^ (k + 1) * R₀)) + Real.sqrt (R₀ / Real.exp x)) *
                  Real.exp x)) ∧
        (∃ θ₀ : ℝ, -(2 * Real.pi * (N : ℝ)) < θ₀ ∧ θ₀ < 0 ∧
          thinSlabIntrinsicEDist d y (Ψ_g ((Real.log s : ℂ) + (θ₀ : ℂ) * I)) ≤ ENNReal.ofReal (2 * s)) := by
    intro σ_z T_sc hσz hTsc_orth hTsc_val hneg
    let u_g : ℂ → ℝ := fun z => σ_z * u₁ z
    have hσz_abs : |σ_z| = 1 := by rcases hσz with rfl | rfl <;> simp
    have hσz_sq : σ_z ^ 2 = 1 := by rcases hσz with rfl | rfl <;> norm_num
    have hgr_g : ∀ w ∈ Ω_g, T_sc (Y (Ψ₁ w) - Y y) = logarithmicGraph u_g w := fun w hw => by
      rw [hTsc_val, hΨ₁_gr w hw]; ext i; fin_cases i <;> rfl
    have hsm_g : ∀ w ∈ Ω_g, ContDiffAt ℝ ∞ u_g w := fun w hw =>
      contDiffAt_const.mul (hu₁_sm w hw)
    have hsub_g : SublinearSepMinimalGraph u_g Ω_g := by
      rcases hσz with rfl | rfl
      · simpa [u_g] using hu₁_sub
      · simpa [u_g] using uts_mg_flip_graph hu₁_sub
    have hsl_g : ∀ w ∈ Ω_g, ‖utsMgSlope u_g w‖ ≤ ε := fun w hw => by
      have hfd : fderiv ℝ u_g w = σ_z • fderiv ℝ u₁ w := by
        have : u_g = σ_z • u₁ := rfl
        rw [this]; exact (((hu₁_sm w hw).differentiableAt (by simp)).hasFDerivAt.const_smul σ_z).fderiv
      have hgn : ‖utsMgGrad u_g w‖ = ‖utsMgGrad u₁ w‖ := by
        have hsq : ‖utsMgGrad u_g w‖ ^ 2 = ‖utsMgGrad u₁ w‖ ^ 2 := by
          rw [uts_mg_grad_norm_sq, uts_mg_grad_norm_sq, hfd]
          simp only [_root_.smul_apply, smul_eq_mul]
          calc (σ_z * fderiv ℝ u₁ w 1) ^ 2 + (σ_z * fderiv ℝ u₁ w I) ^ 2
              = σ_z ^ 2 * (fderiv ℝ u₁ w 1 ^ 2 + fderiv ℝ u₁ w I ^ 2) := by ring
            _ = fderiv ℝ u₁ w 1 ^ 2 + fderiv ℝ u₁ w I ^ 2 := by rw [hσz_sq, one_mul]
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
      rw [uts_mg_slope_norm, hgn, ← uts_mg_slope_norm]; exact hu₁_slope w hw
    have hht_g : ∀ w ∈ Ω_g, |u_g w| ≤ 3 * s + ε * Real.exp w.re := fun w hw => by
      dsimp only [u_g]; rw [abs_mul, hσz_abs, one_mul, hu₁_eq w]
      have h1 := pstar_surface_pair_graph_height_le d g hs hε0 hNε h4s_lt (hwof_mem w hw)
      rwa [hwof_re w] at h1
    have hcurv_g : ∀ w ∈ Ω_g, surfaceCurvatureScale Y (Ψ₁ w) ≤ ε / Real.exp w.re := fun w hw => by
      have h1 := g.mg.curvature (w_of w) (hwof_mem w hw)
      rw [← hΨ₁_eq w, hwof_re w] at h1
      rw [le_div_iff₀ (Real.exp_pos _)]
      have hsq2 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
      have hnn : 0 ≤ surfaceCurvatureScale Y (Ψ₁ w) * Real.exp w.re :=
        mul_nonneg (surfaceCurvatureScale_nonnegative _ _) (Real.exp_pos _).le
      nlinarith only [h1, hsq2, hnn]
    -- Avoidance of `oh.Ehat` strictly below `u_g` on `(-2π, 0)`:
    have havoid : ∀ (q : M) (w : ℂ) (h_q : ℝ),
        2 * s < dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) →
        dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) < R_loc / (5 * C₂) →
        Real.log (s / 4) < w.re → w.re < Real.log (R_loc / (2 * C₂)) →
        T_sc (Y q - Y y) = ![(Complex.exp w).re, (Complex.exp w).im, h_q] →
        (∃ φ₀ : ℝ, -(2 * Real.pi) < φ₀ ∧ φ₀ < 0 ∧
          Complex.exp ((w.re : ℂ) + (φ₀ : ℂ) * I) = Complex.exp w ∧
          h_q < u_g ((w.re : ℂ) + (φ₀ : ℂ) * I)) →
        q ∉ oh.Ehat := by
      intro q w h_q hq_lo hq_hi hw_lo hw_hi hTq ⟨φ₀, hφ₀_lo, hφ₀_hi, hexp_φ₀, hlt_φ₀⟩ hq_Ehat
      -- `T₁ (Y q - Y y)` has horizontal part `exp w` and vertical part `σ_z * h_q`.
      have hT1_q : T₁ (Y q - Y y) = ![(Complex.exp w).re, (Complex.exp w).im, σ_z * h_q] := by
        have h0 := congrFun hTq 0; have h1 := congrFun hTq 1; have h2 := congrFun hTq 2
        rw [hTsc_val] at h0 h1 h2
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons] at h0 h1 h2
        ext i; fin_cases i
        · exact h0
        · exact h1
        · change T₁ (Y q - Y y) 2 = σ_z * h_q
          have : σ_z * (σ_z * T₁ (Y q - Y y) 2) = σ_z * h_q := congrArg (σ_z * ·) h2
          calc T₁ (Y q - Y y) 2 = σ_z ^ 2 * T₁ (Y q - Y y) 2 := by rw [hσz_sq, one_mul]
            _ = σ_z * (σ_z * T₁ (Y q - Y y) 2) := by ring
            _ = σ_z * h_q := this
      have hgT_q := hT₁_inv q w (σ_z * h_q) hT1_q
      -- Find `w₁ ∈ S₁_all` with `Complex.exp w₁ = Complex.exp (w_of w)` and `σ_z * g.u w₁ ≤ h_q`.
      have hex_w1 : ∃ w₁ ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N,
          Complex.exp w₁ = Complex.exp (w_of w) ∧ σ_z * g.u w₁ ≤ h_q := by
        rcases oh.Ehat_annulus_sub_graphs q hq_Ehat hq_lo hq_hi with ⟨w₁, hw₁, rfl⟩ | ⟨w₂, hw₂, rfl⟩
        · have hgr1 := g.mg.graph w₁ hw₁
          rw [hgT_q] at hgr1
          refine ⟨w₁, hw₁, ?_, ?_⟩
          · apply Complex.ext
            · exact (congrFun hgr1 0).symm
            · exact (congrFun hgr1 1).symm
          · have hu_eq : σ_z * h_q = g.u w₁ := congrFun hgr1 2
            have : σ_z * g.u w₁ = h_q := by
              rw [← hu_eq]; calc σ_z * (σ_z * h_q) = σ_z ^ 2 * h_q := by ring
                _ = h_q := by rw [hσz_sq, one_mul]
            exact this.le
        · have hgr2 := oh.mg₂.graph w₂ hw₂
          rw [hgT_q] at hgr2
          have hexp2 : Complex.exp w₂ = Complex.exp (w_of w) := by
            apply Complex.ext
            · exact (congrFun hgr2 0).symm
            · exact (congrFun hgr2 1).symm
          have hu2_eq : σ_z * h_q = oh.u₂ w₂ := congrFun hgr2 2
          obtain ⟨w_lo, hw_lo_in, w_hi, hw_hi_in, hexp_lo, hexp_hi, hlt_lo, hlt_hi⟩ := oh.interleaved w₂ hw₂
          rcases hσz with rfl | rfl
          · refine ⟨w_lo, hw_lo_in, hexp_lo.trans hexp2, ?_⟩
            simp only [one_mul] at hu2_eq ⊢; linarith only [hlt_lo, hu2_eq]
          · refine ⟨w_hi, hw_hi_in, hexp_hi.trans hexp2, ?_⟩
            linarith only [hlt_hi, hu2_eq]
      obtain ⟨w₁, hw₁_in, hexp_w1, hle_hq⟩ := hex_w1
      obtain ⟨w', hw'_in, hw'_eq⟩ := hwof_surj w₁ hw₁_in
      have hexp_w' : Complex.exp w' = Complex.exp ((w.re : ℂ) + (φ₀ : ℂ) * I) := by
        rw [hexp_φ₀, ← hwof_exp w' w, hw'_eq]; exact hexp_w1
      have hre_w' : w'.re = w.re := by
        have h1 : Real.exp w'.re = Real.exp w.re := by
          have := congrArg (fun z : ℂ => ‖z‖) hexp_w'
          simpa [Complex.norm_exp] using this
        exact Real.exp_injective h1
      have hdiff_exp : Complex.exp (((w.re : ℂ) + (φ₀ : ℂ) * I) - w') = 1 := by
        rw [Complex.exp_sub, hexp_w', div_self (Complex.exp_ne_zero _)]
      obtain ⟨k_int, hk_int⟩ := Complex.exp_eq_one_iff.mp hdiff_exp
      have him_eq : φ₀ - w'.im = (k_int : ℝ) * (2 * Real.pi) := by
        have h1 := congrArg Complex.im hk_int
        simpa using h1
      have hk_nn : 0 ≤ k_int := by
        by_contra hlt; push Not at hlt
        have hle_m1 : (k_int : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        have hw'_hi : w'.im < 0 := by linarith only [hw'_in.2.2.2]
        nlinarith only [him_eq, hle_m1, hφ₀_lo, hw'_hi, hpi]
      lift k_int to ℕ using hk_nn with k
      push_cast at him_eq
      -- By induction on `k`, `u_g ((w.re : ℂ) + (φ₀ : ℂ) * I) ≤ u_g w'`, contradicting `h_q < u_g (w.re + φ₀ I)`!
      have hmono_k : ∀ j : ℕ, j ≤ k →
          u_g ((w.re : ℂ) + (φ₀ : ℂ) * I) ≤ u_g ((w.re : ℂ) + ((φ₀ - (j : ℝ) * (2 * Real.pi)) : ℂ) * I) := by
        intro j
        induction j with
        | zero => intro _; simp
        | succ m ih =>
          intro hm
          have hm_le : m ≤ k := Nat.le_of_succ_le hm
          have hz_in : (w.re : ℂ) + ((φ₀ - ((m + 1 : ℕ) : ℝ) * (2 * Real.pi)) : ℂ) * I ∈ Ω_g := by
            refine ⟨by simp; exact hw_lo, by simp; exact hw_hi, ?_, ?_⟩
            · simp
              have hm_k : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hm
              nlinarith only [hm_k, him_eq, hw'_in.2.2.1, hpi]
            · simp
              have hm_nn : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
              nlinarith only [hm_nn, hφ₀_hi, hpi]
          have hz_step_eq : ((w.re : ℂ) + ((φ₀ - ((m + 1 : ℕ) : ℝ) * (2 * Real.pi)) : ℂ) * I) +
              logarithmicGraphStep = (w.re : ℂ) + ((φ₀ - (m : ℝ) * (2 * Real.pi)) : ℂ) * I := by
            apply Complex.ext <;> simp [logarithmicGraphStep]; ring
          have hz_step_in : ((w.re : ℂ) + ((φ₀ - ((m + 1 : ℕ) : ℝ) * (2 * Real.pi)) : ℂ) * I) +
              logarithmicGraphStep ∈ Ω_g := by
            rw [hz_step_eq]
            refine ⟨by simp; exact hw_lo, by simp; exact hw_hi, ?_, ?_⟩
            · simp
              have hm_k : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hm_le
              nlinarith only [hm_k, him_eq, hw'_in.2.2.1, hpi]
            · simp
              have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
              nlinarith only [hm_nn, hφ₀_hi, hpi]
          have hsep := hneg _ hz_in hz_step_in
          unfold sublinearSepSeparation at hsep
          rw [hz_step_eq] at hsep
          linarith only [ih hm_le, hsep]
      have hw'_eq_k : (w.re : ℂ) + ((φ₀ - (k : ℝ) * (2 * Real.pi)) : ℂ) * I = w' := by
        apply Complex.ext
        · simp [hre_w']
        · simp; linarith only [him_eq]
      have hle_ug := hmono_k k le_rfl
      rw [hw'_eq_k] at hle_ug
      have hug_w' : u_g w' = σ_z * g.u w₁ := by dsimp only [u_g]; rw [hu₁_eq, hw'_eq]
      linarith only [hle_ug, hug_w', hle_hq, hlt_φ₀]
    -- UTS separation transfer at `(x, -3π)`:
    have huts_sep : ∀ {R₀ : ℝ} {k : ℕ}, 0 < R₀ →
        Real.log R₀ + 4 ≤ Real.log (2 ^ (k + 1) * R₀) →
        s / 4 ≤ Real.exp (-(utsGrowthSheets + 1)) * R₀ →
        Real.exp (utsGrowthSheets + 1) * (2 ^ k * R₀) ≤ R_loc / (2 * C₂) →
        ∀ x : ℝ, Real.log R₀ + 2 ≤ x → x ≤ Real.log (2 ^ (k + 1) * R₀) - 2 →
          -sublinearSepSeparation u_g ((x : ℂ) + (-(3 * Real.pi) : ℂ) * I) ≤
            minimalGraphSeparationHarnackConstant ^ (64 * N + 8) *
              (pstarUTSConst * ε *
                (Real.sqrt (Real.exp x / (2 ^ (k + 1) * R₀)) + Real.sqrt (R₀ / Real.exp x)) *
                Real.exp x) := by
      intro R₀ k hR₀ hlong hlow hhigh x hx_lo hx_hi
      have huts := pstar_surface_uts_curvature_and_sep (pstarThinSlabSmoothMetric d)
        d.closedEmbedding.isEmbedding (pstar_thinSlab_smoothY d) (pstar_thinSlab_isometric d)
        d.regular d.minimal y g.mg g.injOn hN (by positivity) hR₀ hε0 (hε1000.trans (by norm_num))
        htiny hlong hlow hhigh
      -- Apply `pstar_surface_harnack_sep_transfer` on `u_g` from `a := x - π N I` to `b := x - 3π I`!
      have hx_in_lo : Real.log (s / 4) + 1 < x := by
        have h1 : Real.log (s / 4) ≤ -(utsGrowthSheets + 1) + Real.log R₀ := by
          have := Real.log_le_log (by positivity) hlow
          rwa [Real.log_mul (Real.exp_pos _).ne' hR₀.ne', Real.log_exp] at this
        linarith only [h1, hx_lo, utsGrowthSheets_gt_ten]
      have hx_in_hi : x < Real.log (R_loc / (2 * C₂)) - 1 := by
        have h1 : (utsGrowthSheets + 1) + Real.log (2 ^ k * R₀) ≤ Real.log (R_loc / (2 * C₂)) := by
          have := Real.log_le_log (by positivity) hhigh
          rwa [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp] at this
        have h2 : Real.log (2 ^ (k + 1) * R₀) = Real.log 2 + Real.log (2 ^ k * R₀) := by
          rw [show 2 ^ (k + 1) * R₀ = 2 * (2 ^ k * R₀) by ring,
            Real.log_mul two_ne_zero (by positivity)]
        have hlog2 : Real.log 2 < 1 := by
          rw [Real.log_lt_iff_lt_exp zero_lt_two]; linarith only [Real.exp_one_gt_d9]
        linarith only [h1, h2, hlog2, hx_hi, utsGrowthSheets_gt_ten]
      have hN_pos_r : (10 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge10
      set w_ref : ℂ := (x : ℂ) + (θ_ref : ℂ) * I
      set w_3pi : ℂ := (x : ℂ) + (-(3 * Real.pi) : ℂ) * I
      have hlen_ref : ‖w_3pi - w_ref‖ ≤ ((64 * N + 8 : ℕ) : ℝ) / 8 := by
        have hdiff : w_3pi - w_ref = (((-(3 * Real.pi) - θ_ref) : ℝ) : ℂ) * I := by
          apply Complex.ext <;> simp [w_3pi, w_ref]
        rw [hdiff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
        have hpi4 : Real.pi < 4 := Real.pi_lt_four
        have habs : |-(3 * Real.pi) - θ_ref| ≤ 2 * Real.pi * (N : ℝ) :=
          abs_le.mpr ⟨by nlinarith only [hθref_rng.2, hN_pos_r, hpi],
            by linarith only [hθref_rng.1, hpi]⟩
        push_cast
        nlinarith only [habs, hpi4, hN_pos_r]
      have htrans_u1 := pstar_surface_harnack_sep_transfer hmg₁ hXinj hΨ₁_inj (by omega : 2 ≤ N)
        hε0.le (hε1000.trans (by norm_num)) hlen_ref
        (by simp [w_ref]; exact hx_in_lo) (by simp [w_ref]; exact hx_in_hi)
        (by simp [w_ref]; linarith only [hθref_rng.1, Real.pi_gt_three])
        (by simp [w_ref]; linarith only [hθref_rng.2, Real.pi_gt_three])
        (by simp [w_3pi]; exact hx_in_lo) (by simp [w_3pi]; exact hx_in_hi)
        (by simp [w_3pi]; nlinarith only [hN_pos_r, Real.pi_gt_three])
        (by simp [w_3pi]; linarith only [Real.pi_gt_three])
      have hsep_mid : |sublinearSepSeparation u₁ w_ref| ≤
          pstarUTSConst * ε *
            (Real.sqrt (Real.exp x / (2 ^ (k + 1) * R₀)) + Real.sqrt (R₀ / Real.exp x)) *
            Real.exp x := by
        rw [hθref_sep x]
        have h1 := huts.2 ((x : ℂ) + ((pstarMidAngle g.α N - Real.pi) : ℂ) * I)
          (by simp; linarith only [hx_lo]) (by simp; linarith only [hx_hi]) (by simp)
        have h2pi_le : 2 * Real.pi * utsPairFactor ≤ pstarUTSConst := by
          unfold pstarUTSConst
          have := utsPairFactor_pos; have := Real.pi_lt_four; nlinarith only [this, ‹0 < utsPairFactor›]
        have hnn : 0 ≤ ε * (Real.sqrt (Real.exp x / (2 ^ (k + 1) * R₀)) + Real.sqrt (R₀ / Real.exp x)) * Real.exp x := by
          positivity
        calc |sublinearSepSeparation g.u ((x : ℂ) + ((pstarMidAngle g.α N - Real.pi) : ℂ) * I)|
            ≤ (2 * Real.pi * utsPairFactor) *
                (ε * (Real.sqrt (Real.exp x / (2 ^ (k + 1) * R₀)) + Real.sqrt (R₀ / Real.exp x)) * Real.exp x) := by
              simpa [mul_assoc] using h1
          _ ≤ pstarUTSConst *
                (ε * (Real.sqrt (Real.exp x / (2 ^ (k + 1) * R₀)) + Real.sqrt (R₀ / Real.exp x)) * Real.exp x) :=
              mul_le_mul_of_nonneg_right h2pi_le hnn
          _ = pstarUTSConst * ε *
                (Real.sqrt (Real.exp x / (2 ^ (k + 1) * R₀)) + Real.sqrt (R₀ / Real.exp x)) * Real.exp x := by ring
      have hneg_3pi : sublinearSepSeparation u_g w_3pi < 0 :=
        hneg _ ⟨by simp [w_3pi]; linarith only [hx_in_lo], by simp [w_3pi]; linarith only [hx_in_hi],
          by simp [w_3pi]; nlinarith only [hN_pos_r, hpi], by simp [w_3pi]; linarith only [hpi]⟩
          ⟨by simp [w_3pi, logarithmicGraphStep]; linarith only [hx_in_lo],
            by simp [w_3pi, logarithmicGraphStep]; linarith only [hx_in_hi],
            by simp [w_3pi, logarithmicGraphStep]; nlinarith only [hN_pos_r, hpi],
            by simp [w_3pi, logarithmicGraphStep]; linarith only [hpi]⟩
      have habs_3pi : |sublinearSepSeparation u₁ w_3pi| = -sublinearSepSeparation u_g w_3pi := by
        rw [← abs_of_neg hneg_3pi]
        unfold sublinearSepSeparation u_g
        rw [← mul_sub, abs_mul, hσz_abs, one_mul]
      rw [← habs_3pi]
      exact htrans_u1.trans (mul_le_mul_of_nonneg_left hsep_mid (pow_nonneg
        (lt_of_lt_of_le zero_lt_one sector_harnack_constant_one_le).le _))
    have hnear_g : ∃ θ₀ : ℝ, -(2 * Real.pi * (N : ℝ)) < θ₀ ∧ θ₀ < 0 ∧
        thinSlabIntrinsicEDist d y (Ψ₁ ((Real.log s : ℂ) + (θ₀ : ℂ) * I)) ≤ ENNReal.ofReal (2 * s) := by
      obtain ⟨θ₁, hθ1_lo, hθ1_hi, hθ1_mem⟩ := g.near_center
      have hw1 : (Real.log s : ℂ) + (θ₁ : ℂ) * I ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N :=
        ⟨by simp; exact Real.log_lt_log (by positivity) (by linarith only [hs]),
         by simp; exact Real.log_lt_log hs (by linarith only [h4s_lt, hs]),
         by simpa using hθ1_lo, by simpa using hθ1_hi⟩
      obtain ⟨w, hw_Ω, hw_eq⟩ := hwof_surj _ hw1
      have hw_re : w.re = Real.log s := by
        have := congrArg Complex.re hw_eq; rw [hwof_re] at this; simpa using this
      refine ⟨w.im, hw_Ω.2.2.1, by linarith only [hw_Ω.2.2.2], ?_⟩
      have hw_form : (Real.log s : ℂ) + (w.im : ℂ) * I = w := by apply Complex.ext <;> simp [hw_re]
      rw [hw_form, hΨ₁_eq, hw_eq]; exact hθ1_mem
    exact ⟨T_sc, Ψ₁, u_g, hTsc_orth, hΨ₁_inj, hΨ₁_V, hgr_g, hsm_g, hsl_g, hsub_g, hht_g, hcurv_g,
      hneg, hbuf₁, havoid, huts_sep, hnear_g⟩
  rcases hsign with hpos | hneg
  · -- Flip vertically via `pstarReflZ`:
    refine hfinish (-1) (T₁.trans pstarReflZ) (Or.inr rfl)
      (fun a b => by
        change pstarReflZ (T₁ a) ⬝ᵥ pstarReflZ (T₁ b) = a ⬝ᵥ b
        rw [pstarReflZ_orth, hT₁_orth])
      (fun v => by
        change pstarReflZ (T₁ v) = _
        ext i; fin_cases i <;> simp [pstarReflZ])
      (fun w hw hws => by
        have h := hpos w hw hws
        unfold sublinearSepSeparation at h ⊢; linarith only [h])
  · -- Already negative separation: keep `T₁`!
    refine hfinish 1 T₁ (Or.inl rfl) hT₁_orth
      (fun v => by ext i; fin_cases i <;> simp)
      (fun w hw hws => by
        have h := hneg w hw hws
        unfold sublinearSepSeparation at h ⊢; linarith only [h])

end PStarSurfaceSC
end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.pstar_surface_convex_ball_glue
#print axioms TwoAxisHelicoid.pstar_surface_pair_graph_height_le
#print axioms TwoAxisHelicoid.pstar_surface_buffer_turn_dichotomy
#print axioms TwoAxisHelicoid.pstar_surface_seam_buffer_in_SigmaMinus
#print axioms TwoAxisHelicoid.pstar_surface_sc_normalize_frame
