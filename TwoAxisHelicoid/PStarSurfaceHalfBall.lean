import TwoAxisHelicoid.PStarSurfaceSturm
import TwoAxisHelicoid.CM2Cor213LocalSheets
import TwoAxisHelicoid.UpperBallPacking
import TwoAxisHelicoid.PStarLocalizedL1

/-!
# PStar Surface Bridge, Module 2B: Surface Upper-Half-Ball, `VB^(1)` Packing & `VB^(2)` Slab Screening

Concrete surface-level realization of `$S$-only` Lemma D's bad-set geometry and dyadic packing
(`pstar-hnb-resolution.md` §3.3) on `(M, g, Y, N)`:

1. **Sheet height & upper half-ball (`pstarSheetHeight`, `pstarUpperHalfBall`)**:
   - `pstar_upperHalfBall_not_on_intrinsic_ball`: points of `pstarUpperHalfBall G ρ₁` lie outside
     `ℬ_{4 ρ₁}(p)`.
   - `pstar_upperHalfBall_min_attained`: whenever `pstarUpperHalfBall G ρ₁ ∩ (X '' S_cl)` is
     nonempty, the Euclidean distance `‖X m - X p‖` attains its minimum at an interior point
     `y_p ∈ S_cl` with `d_g(p, y_p) ≥ 4 ρ₁`.
   - `pstar_sheet_graph_unique_on_ball`: any point `G₂.parameter b` (`b ∈ ball 0 r`) over `T_{p₁}`
     has height equal to the separation graph `u₂` of `uniformTangentGraph_same_surface_sheet_separation`.
   - `pstar_upperHalfBall_normal_hit`: if the minimizer `y_p` has a curvature-scale sheet `G_y`
     inside `S_cl`, then the positive normal ray `{Y p + t • N p : t ∈ (0, 4 ρ₁)}` hits `Y '' S_cl`.
2. **Lemma 3.1 (`pstar_vb1_upper_balls_disjoint`, `pstar_vb1_shell_packing`)**:
   For `8 ρ₁`-intrinsically-separated points of `VB^(1)`, the Euclidean balls
   `ball (X p + (ρ₁ / 8) • N p) (ρ₁ / 16)` are pairwise disjoint, giving
   `(F.card : ℝ) * (ρ₁ / 16) ^ 3 ≤ (R + ρ₁) ^ 3` via `disjoint_balls_card_le`.
3. **Lemma 3.2 (`pstar_vb2_slab_screening_le_two`, `pstar_intrinsic_ball_packing_ratio`)**:
   Wires `uniformTangentGraph_same_surface_sheet_separation` + `pstar_slab_screening_at_most_two`
   to prove `|J_p| ≤ 2` for BOTH Type-2a (half-ball minimizer in `P_E`) and Type-2b (first
   normal-ray hit in `P_E`) bad points, plus the Sturm–Liouville intrinsic packing ratio
   `|I_p| ≤ C * |J_p|`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
section PStarSurfaceHalfBall

open Set Function Bundle Manifold Complex Filter Metric MeasureTheory Topology InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis
open scoped Manifold ContDiff Topology ENNReal TwoAxisHelicoid.PlateauOperators RealInnerProductSpace

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-! ## 1. Scale-invariant Lemma D sheet & half-ball constants -/

/-- Outer sheet radius `(1 / 40) / B` (matches `pstarFirstHitSheetFactor / B`). -/
def pstarPackSheetR1 (B : ℝ) : ℝ := (1 / 40) / B

/-- Inner sheet radius `(1 / 200) / B` (`200 * B * r = 1`). -/
def pstarPackSheetR (B : ℝ) : ℝ := (1 / 200) / B

/-- Tilt parameter `(1 / 200000) / B`. -/
def pstarPackTau (B : ℝ) : ℝ := (1 / 200000) / B

/-- Half-ball radius `ρ₁(B) = (5 * 10⁻¹⁰) / B` (so `4 * ρ₁(B) = (2 * 10⁻⁹) / B`). -/
def pstarPackRho (B : ℝ) : ℝ := (5 / 10000000000) / B

theorem pstarPack_toEuclidean_injective : Injective coordinateToEuclidean := fun a b h => by
  simpa [surfaceCartesian_toEuclidean] using congrArg surfaceCartesianEquiv h

theorem pstar_normal_decomp {n : SurfaceEuclideanSpace} (hn : ‖n‖ = 1)
    (v : SurfaceEuclideanSpace) :
    v = ((normalReferencePlane n).orthogonalProjectionOnto v : SurfaceEuclideanSpace) +
      ⟪v, n⟫ • n := by
  rw [upperRegion_projection_eq hn]
  abel

/-! ## 2. Sheet height, upper half-ball, minimizer attainment, and normal-ray hit -/

/-- Height of the sheet `G` above `X p` along `N p` at the orthogonal projection of `q - X p`. -/
def pstarSheetHeight {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} {N : M → SurfaceEuclideanSpace} {p : M} {B R₁ : ℝ}
    (G : UniformTangentGraph Y N p B R₁) (q : SurfaceEuclideanSpace) : ℝ :=
  ⟪coordinateToEuclidean (Y (G.parameter
    ((normalReferencePlane (N p)).orthogonalProjectionOnto (q - coordinateToEuclidean (Y p))))) -
    coordinateToEuclidean (Y p), N p⟫

/-- Strict upper half-ball `B⁺(p, ρ₁)` above the sheet `G` in the `+N p` direction. -/
def pstarUpperHalfBall {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} {N : M → SurfaceEuclideanSpace} {p : M} {B R₁ : ℝ}
    (G : UniformTangentGraph Y N p B R₁) (ρ₁ : ℝ) : Set SurfaceEuclideanSpace :=
  {q : SurfaceEuclideanSpace |
    ‖q - coordinateToEuclidean (Y p)‖ < ρ₁ ∧
    pstarSheetHeight G q < ⟪q - coordinateToEuclidean (Y p), N p⟫}

theorem pstarSheetHeight_on_sheet {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} {N : M → SurfaceEuclideanSpace} {p : M} {B R₁ : ℝ}
    (G : UniformTangentGraph Y N p B R₁) {a : normalReferencePlane (N p)} (ha : a ∈ ball 0 R₁) :
    pstarSheetHeight G (coordinateToEuclidean (Y (G.parameter a))) =
      ⟪coordinateToEuclidean (Y (G.parameter a)) - coordinateToEuclidean (Y p), N p⟫ := by
  unfold pstarSheetHeight
  rw [G.projection a ha]

theorem pstarSheetHeight_continuousOn {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} {N : M → SurfaceEuclideanSpace} {p : M} {B R₁ : ℝ}
    (G : UniformTangentGraph Y N p B R₁) (embedded : IsEmbedding Y) :
    ContinuousOn (pstarSheetHeight G) (ball (coordinateToEuclidean (Y p)) R₁) := by
  let K := normalReferencePlane (N p)
  have hproj : MapsTo (fun q : SurfaceEuclideanSpace =>
      K.orthogonalProjectionOnto (q - coordinateToEuclidean (Y p)))
      (ball (coordinateToEuclidean (Y p)) R₁) (ball (0 : K) R₁) := by
    intro q hq
    rw [mem_ball, dist_eq_norm] at hq
    rw [mem_ball_zero_iff]
    exact (K.norm_orthogonalProjectionOnto_apply_le _).trans_lt hq
  have hpar : ContinuousOn (fun q => G.parameter (K.orthogonalProjectionOnto
      (q - coordinateToEuclidean (Y p)))) (ball (coordinateToEuclidean (Y p)) R₁) :=
    G.continuous.comp
      (K.orthogonalProjectionOnto.continuous.comp (continuous_id.sub continuous_const)).continuousOn
      hproj
  have hX : ContinuousOn (fun q => coordinateToEuclidean (Y (G.parameter
      (K.orthogonalProjectionOnto (q - coordinateToEuclidean (Y p))))))
      (ball (coordinateToEuclidean (Y p)) R₁) :=
    (coordinateToEuclidean.continuous.comp embedded.continuous).comp_continuousOn hpar
  exact (hX.sub continuousOn_const).inner continuousOn_const

/-- Any point in `pstarUpperHalfBall G ρ₁` lies at intrinsic distance `≥ 4 ρ₁` from `p`. -/
theorem pstar_upperHalfBall_not_on_intrinsic_ball
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ} {N : M → SurfaceEuclideanSpace}
    (embedded : IsEmbedding Y)
    (smoothY : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (q : M) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q w⟫ =
        g.inner q v w)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    {p q : M} {B R₁ ρ₁ : ℝ} (G : UniformTangentGraph Y N p B R₁)
    (unitp : ‖N p‖ = 1) (hρ₁ : 0 < ρ₁) (h4ρ : 4 * ρ₁ ≤ R₁)
    (hq : coordinateToEuclidean (Y q) ∈ pstarUpperHalfBall G ρ₁) :
    ENNReal.ofReal (4 * ρ₁) ≤ riemannianEDistOf g p q := by
  by_contra hlt
  push Not at hlt
  obtain ⟨a, ha, rfl⟩ := cm2_intrinsic_ball_on_sheet g embedded smoothY isometric regular G unitp
    (by positivity : 0 < 4 * ρ₁) h4ρ hlt
  have hEq := pstarSheetHeight_on_sheet G (ball_subset_ball h4ρ ha)
  linarith only [hq.2, hEq]

/-- Attainment of the Euclidean distance minimizer `y_p ∈ S_cl` in `pstarUpperHalfBall G ρ₁`. -/
theorem pstar_upperHalfBall_min_attained
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ} {N : M → SurfaceEuclideanSpace}
    (embedded : IsEmbedding Y)
    (smoothY : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (q : M) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q w⟫ =
        g.inner q v w)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    {p : M} {B R₁ ρ₁ : ℝ} (G : UniformTangentGraph Y N p B R₁)
    (unitp : ‖N p‖ = 1) (hρ₁ : 0 < ρ₁) (h4ρ : 4 * ρ₁ ≤ R₁)
    {S_cl : Set M}
    (compact : IsCompact ((Y '' S_cl) ∩ closedBall (Y p) (2 * ρ₁)))
    (hne : ∃ m ∈ S_cl, coordinateToEuclidean (Y m) ∈ pstarUpperHalfBall G ρ₁) :
    ∃ y_p ∈ S_cl,
      coordinateToEuclidean (Y y_p) ∈ pstarUpperHalfBall G ρ₁ ∧
      ENNReal.ofReal (4 * ρ₁) ≤ riemannianEDistOf g p y_p ∧
      ∀ m ∈ S_cl, coordinateToEuclidean (Y m) ∈ pstarUpperHalfBall G ρ₁ →
        ‖coordinateToEuclidean (Y y_p) - coordinateToEuclidean (Y p)‖ ≤
          ‖coordinateToEuclidean (Y m) - coordinateToEuclidean (Y p)‖ := by
  obtain ⟨m₀, hm₀S, hm₀H⟩ := hne
  set r₀ : ℝ := ‖coordinateToEuclidean (Y m₀) - coordinateToEuclidean (Y p)‖ with hr₀_def
  have hr₀_lt : r₀ < ρ₁ := hm₀H.1
  have hr₀_nn : 0 ≤ r₀ := norm_nonneg _
  have h2ρR : 2 * ρ₁ ≤ R₁ := by linarith only [h4ρ, hρ₁]
  -- `OpenInner := G.parameter '' ball 0 (2 * ρ₁)` is open in `M`, so its complement is closed.
  let G2 := G.restrict h2ρR
  have hOpenInner : IsOpen (G2.parameter '' ball (0 : normalReferencePlane (N p)) (2 * ρ₁)) :=
    G2.parameter_image_isOpen embedded regular unitp
  obtain ⟨F_out, hF_closed, hF_pre⟩ :=
    embedded.isInducing.isClosed_iff.mp hOpenInner.isClosed_compl
  have hNotInner : ∀ m : M, coordinateToEuclidean (Y m) ∈ pstarUpperHalfBall G ρ₁ → Y m ∈ F_out := by
    intro m hm
    have hm_not : m ∉ G2.parameter '' ball (0 : normalReferencePlane (N p)) (2 * ρ₁) := by
      rintro ⟨a, ha, rfl⟩
      have hEq := pstarSheetHeight_on_sheet G (ball_subset_ball h2ρR ha)
      have hm2 : pstarSheetHeight G (coordinateToEuclidean (Y (G.parameter a))) <
          ⟪coordinateToEuclidean (Y (G.parameter a)) - coordinateToEuclidean (Y p), N p⟫ := hm.2
      linarith only [hm2, hEq]
    have hm_compl : m ∈ (G2.parameter '' ball (0 : normalReferencePlane (N p)) (2 * ρ₁))ᶜ := hm_not
    rw [← hF_pre] at hm_compl
    exact hm_compl
  -- Compact set of candidate points in `Fin 3 → ℝ`.
  let ClosedB : Set (Fin 3 → ℝ) :=
    {q : Fin 3 → ℝ | ‖coordinateToEuclidean q - coordinateToEuclidean (Y p)‖ ≤ r₀}
  have hClosedB : IsClosed ClosedB :=
    isClosed_le ((coordinateToEuclidean.continuous.sub continuous_const).norm) continuous_const
  let HalfClosed : Set (Fin 3 → ℝ) :=
    {q : Fin 3 → ℝ | q ∈ ClosedB ∧
      pstarSheetHeight G (coordinateToEuclidean q) ≤
        ⟪coordinateToEuclidean q - coordinateToEuclidean (Y p), N p⟫}
  have hHalfClosed : IsClosed HalfClosed := by
    have hcont_sub : ContinuousOn (fun q : Fin 3 → ℝ =>
        pstarSheetHeight G (coordinateToEuclidean q) -
          ⟪coordinateToEuclidean q - coordinateToEuclidean (Y p), N p⟫) ClosedB := by
      have hmaps : MapsTo coordinateToEuclidean ClosedB (ball (coordinateToEuclidean (Y p)) R₁) := by
        intro q hq
        rw [mem_ball, dist_eq_norm]
        have hq' : ‖coordinateToEuclidean q - coordinateToEuclidean (Y p)‖ ≤ r₀ := hq
        linarith only [hq', hr₀_lt, h4ρ, hρ₁]
      exact ((pstarSheetHeight_continuousOn G embedded).comp
        coordinateToEuclidean.continuous.continuousOn hmaps).sub
        ((coordinateToEuclidean.continuous.sub continuous_const).inner continuous_const).continuousOn
    have heq : HalfClosed = ClosedB ∩
        (fun q : Fin 3 → ℝ => pstarSheetHeight G (coordinateToEuclidean q) -
          ⟪coordinateToEuclidean q - coordinateToEuclidean (Y p), N p⟫) ⁻¹' Iic 0 := by
      ext q; simp only [HalfClosed, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Iic, sub_nonpos]
    rw [heq]
    exact hcont_sub.preimage_isClosed_of_isClosed hClosedB isClosed_Iic
  let K_E : Set (Fin 3 → ℝ) := ((Y '' S_cl) ∩ closedBall (Y p) (2 * ρ₁)) ∩ (F_out ∩ HalfClosed)
  have hK_comp : IsCompact K_E := compact.inter_right (hF_closed.inter hHalfClosed)
  have hm₀_in_K : Y m₀ ∈ K_E := by
    refine ⟨⟨⟨m₀, hm₀S, rfl⟩, ?_⟩, hNotInner m₀ hm₀H,
      show ‖coordinateToEuclidean (Y m₀) - coordinateToEuclidean (Y p)‖ ≤ r₀ from le_rfl, hm₀H.2.le⟩
    rw [mem_closedBall]
    have hd := cm2_dist_fin3_le_euclidean (Y m₀) (Y p)
    rw [dist_eq_norm (coordinateToEuclidean (Y m₀))] at hd
    linarith only [hd, hm₀H.1, hρ₁]
  obtain ⟨qStar, hqStar_K, hqStar_min⟩ := hK_comp.exists_isMinOn ⟨Y m₀, hm₀_in_K⟩
    ((coordinateToEuclidean.continuous.sub continuous_const).norm).continuousOn
  obtain ⟨⟨⟨y_p, hyS, rfl⟩, _⟩, hyF, hyB, hyHalf⟩ := hqStar_K
  have hy_lt_ρ : ‖coordinateToEuclidean (Y y_p) - coordinateToEuclidean (Y p)‖ < ρ₁ :=
    lt_of_le_of_lt hyB hr₀_lt
  have hy_strict : pstarSheetHeight G (coordinateToEuclidean (Y y_p)) <
      ⟪coordinateToEuclidean (Y y_p) - coordinateToEuclidean (Y p), N p⟫ := by
    refine lt_of_le_of_ne hyHalf fun heq => ?_
    set a := (normalReferencePlane (N p)).orthogonalProjectionOnto
      (coordinateToEuclidean (Y y_p) - coordinateToEuclidean (Y p))
    have ha_ball : a ∈ ball (0 : normalReferencePlane (N p)) (2 * ρ₁) := by
      rw [mem_ball_zero_iff]
      have hn := (normalReferencePlane (N p)).norm_orthogonalProjectionOnto_apply_le
        (coordinateToEuclidean (Y y_p) - coordinateToEuclidean (Y p))
      linarith only [hn, hy_lt_ρ, hρ₁]
    have hXg : coordinateToEuclidean (Y (G.parameter a)) = coordinateToEuclidean (Y y_p) := by
      have h1 := G.graph a (ball_subset_ball h2ρR ha_ball)
      have h2 := pstar_normal_decomp unitp
        (coordinateToEuclidean (Y y_p) - coordinateToEuclidean (Y p))
      have h3 : coordinateToEuclidean (Y y_p) = coordinateToEuclidean (Y p) +
          (a : SurfaceEuclideanSpace) +
          ⟪coordinateToEuclidean (Y y_p) - coordinateToEuclidean (Y p), N p⟫ • N p := by
        have := congrArg (coordinateToEuclidean (Y p) + ·) h2
        simpa [a, add_assoc] using this
      rw [h3, h1]
      have heq' : ⟪coordinateToEuclidean (Y (G.parameter a)) - coordinateToEuclidean (Y p), N p⟫ =
          ⟪coordinateToEuclidean (Y y_p) - coordinateToEuclidean (Y p), N p⟫ := heq
      rw [heq']
    have hy_in : y_p ∈ G2.parameter '' ball (0 : normalReferencePlane (N p)) (2 * ρ₁) :=
      ⟨a, ha_ball, embedded.injective (pstarPack_toEuclidean_injective hXg)⟩
    have hy_not : y_p ∉ G2.parameter '' ball (0 : normalReferencePlane (N p)) (2 * ρ₁) := by
      have h1 : y_p ∈ Y ⁻¹' F_out := hyF
      rwa [hF_pre] at h1
    exact hy_not hy_in
  have hy_hb : coordinateToEuclidean (Y y_p) ∈ pstarUpperHalfBall G ρ₁ := ⟨hy_lt_ρ, hy_strict⟩
  refine ⟨y_p, hyS, hy_hb,
    pstar_upperHalfBall_not_on_intrinsic_ball g embedded smoothY isometric regular G unitp
      hρ₁ h4ρ hy_hb, fun m hmS hmH => ?_⟩
  by_cases hle : ‖coordinateToEuclidean (Y m) - coordinateToEuclidean (Y p)‖ ≤ r₀
  · have hmK : Y m ∈ K_E := by
      refine ⟨⟨⟨m, hmS, rfl⟩, ?_⟩, hNotInner m hmH, hle, hmH.2.le⟩
      rw [mem_closedBall]
      have hd := cm2_dist_fin3_le_euclidean (Y m) (Y p)
      rw [dist_eq_norm (coordinateToEuclidean (Y m))] at hd
      have hm1 : ‖coordinateToEuclidean (Y m) - coordinateToEuclidean (Y p)‖ < ρ₁ := hmH.1
      linarith only [hd, hm1, hρ₁]
    exact hqStar_min hmK
  · have hge : r₀ ≤ ‖coordinateToEuclidean (Y m) - coordinateToEuclidean (Y p)‖ := le_of_not_ge hle
    exact le_trans hyB hge

/-! ## 3. Uniqueness of height over `T_{p₁}` for disjoint sheets & normal-ray hit -/

/-- **Uniqueness of sheet height over `T_{p₁}`:** for two disjoint sheets `G₁, G₂` (`200 B r ≤ 1`),
if `b₁, b₂ ∈ ball 0 r` have the same `T_{p₁}`-projection, then `G₂.parameter b₁ = G₂.parameter b₂`. -/
theorem pstar_sheet_proj_injective
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} {N : M → SurfaceEuclideanSpace} {p₁ p₂ : M} {B r : ℝ}
    (G₁ : UniformTangentGraph Y N p₁ B r) (G₂ : UniformTangentGraph Y N p₂ B r)
    (embedded : IsEmbedding Y) (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (perpendicular : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    (unit₁ : ‖N p₁‖ = 1) (unit₂ : ‖N p₂‖ = 1) (Bp : 0 ≤ B) (rp : 0 < r)
    (small : 200 * B * r ≤ 1)
    (disjointSheets : ∀ a ∈ ball (0 : normalReferencePlane (N p₁)) r,
      ∀ b ∈ ball (0 : normalReferencePlane (N p₂)) r, G₁.parameter a ≠ G₂.parameter b)
    {ρ : ℝ} (hρ : 60 * ρ ≤ r)
    (close : ‖coordinateToEuclidean (Y p₂) - coordinateToEuclidean (Y p₁)‖ ≤ ρ)
    {b₁ b₂ : normalReferencePlane (N p₂)} (hb₁ : b₁ ∈ ball 0 r) (hb₂ : b₂ ∈ ball 0 r)
    (hsame : (normalReferencePlane (N p₁)).orthogonalProjectionOnto
        (coordinateToEuclidean (Y (G₂.parameter b₁)) - coordinateToEuclidean (Y p₁)) =
      (normalReferencePlane (N p₁)).orthogonalProjectionOnto
        (coordinateToEuclidean (Y (G₂.parameter b₂)) - coordinateToEuclidean (Y p₁))) :
    G₂.parameter b₁ = G₂.parameter b₂ := by
  set X₁ := coordinateToEuclidean (Y (G₂.parameter b₁))
  set X₂ := coordinateToEuclidean (Y (G₂.parameter b₂))
  have hproj0 : (normalReferencePlane (N p₁)).orthogonalProjectionOnto (X₁ - X₂) = 0 := by
    have h1 : X₁ - X₂ = (X₁ - coordinateToEuclidean (Y p₁)) - (X₂ - coordinateToEuclidean (Y p₁)) := by abel
    rw [h1, map_sub, hsame, sub_self]
  -- Hence `X₁ - X₂ = Δ • N p₁` where `Δ = ⟪X₁ - X₂, N p₁⟫`.
  set Δ : ℝ := ⟪X₁ - X₂, N p₁⟫
  have hXdiff : X₁ - X₂ = Δ • N p₁ := by
    have hdecomp := pstar_normal_decomp unit₁ (X₁ - X₂)
    rw [hproj0] at hdecomp
    simpa [Δ] using hdecomp
  -- Tilt bound `‖N p₁ - σ • N p₂‖ ≤ 1 / 4` via `uniformTangentGraph_sheet_tilt` at `τ = r / 5`.
  have hρnn : 0 ≤ ρ := le_trans (norm_nonneg _) close
  have hτ : 0 < r / 5 := by linarith only [rp]
  have hρτ : ρ ≤ r / 5 := by linarith only [hρ, hρnn, rp]
  have hBτ : 8 * B * (r / 5) ≤ 1 := by linarith only [small]
  have hroom : 4 * (r / 5) < r := by linarith only [rp]
  have htilt := uniformTangentGraph_sheet_tilt G₁ G₂ embedded embedded regular regular
    perpendicular perpendicular unit₁ unit₂ Bp
    (fun a ha b hb h => disjointSheets a ha b hb (embedded.injective h))
    hτ hρτ hBτ hroom close
  obtain ⟨σ, hσ, hσsq⟩ := unit_normal_sign_near unit₁ unit₂
  have hσabs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have htiltnorm : ‖N p₁ - σ • N p₂‖ ≤ 1 / 4 := by
    have hdiv : ‖N p₁ - ⟪N p₁, N p₂⟫ • N p₂‖ ≤ (ρ + 10 * (8 * B) * (r / 5) ^ 2) / (r / 5) := by
      rw [le_div_iff₀ hτ, mul_comm]; exact htilt
    have hnum : (ρ + 10 * (8 * B) * (r / 5) ^ 2) / (r / 5) ≤ 1 / 6 := by
      rw [div_le_iff₀ hτ]
      have h1 : 10 * (8 * B) * (r / 5) ^ 2 = (16 / 5) * (B * r) * r := by ring
      nlinarith only [hρ, small, rp, h1]
    have hsq1 : ‖N p₁ - σ • N p₂‖ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
      have h2 := pow_le_pow_left₀ (norm_nonneg _) (hdiv.trans hnum) 2
      linarith only [hσsq, h2]
    exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq1
  -- Mean-value slope bound on `h₂(u) := ⟪X (G₂.parameter u) - X p₂, N p₂⟫`: `|h₂ b₁ - h₂ b₂| ≤ (1 / 25) ‖b₁ - b₂‖`.
  let h₂ : normalReferencePlane (N p₂) → ℝ :=
    fun u => ⟪coordinateToEuclidean (Y (G₂.parameter u)) - coordinateToEuclidean (Y p₂), N p₂⟫
  have hslope : |h₂ b₁ - h₂ b₂| ≤ (1 / 25) * ‖b₁ - b₂‖ := by
    let φ : ℝ → ℝ := fun t => h₂ (b₂ + t • (b₁ - b₂))
    have hin : ∀ t ∈ Icc (0 : ℝ) 1, b₂ + t • (b₁ - b₂) ∈ ball (0 : normalReferencePlane (N p₂)) r := by
      intro t ht
      have hconv := convex_ball (0 : normalReferencePlane (N p₂)) r hb₂ hb₁
        (sub_nonneg.mpr ht.2) ht.1 (by ring)
      have heq : (1 - t) • b₂ + t • b₁ = b₂ + t • (b₁ - b₂) := by module
      rwa [heq] at hconv
    have hderiv : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt φ ⟪fderiv ℝ ((coordinateToEuclidean ∘ Y) ∘ G₂.parameter)
          (b₂ + t • (b₁ - b₂)) (b₁ - b₂), N p₂⟫ t := by
      intro t ht
      have hX := ((G₂.smooth _ (hin t ht)).differentiableAt (by simp)).hasFDerivAt
      have hline : HasDerivAt (fun s : ℝ => b₂ + s • (b₁ - b₂)) (b₁ - b₂) t := by
        have h := (hasDerivAt_const t b₂).add ((hasDerivAt_id t).smul_const (b₁ - b₂))
        rwa [zero_add, one_smul] at h
      have hcurve := (hX.comp_hasDerivAt t hline).sub_const (coordinateToEuclidean (Y p₂))
      have h := hcurve.inner (𝕜 := ℝ) (hasDerivAt_const t (N p₂))
      rw [inner_zero_right, zero_add] at h
      exact h
    have hbd : ∀ t ∈ Ico (0 : ℝ) 1,
        ‖⟪fderiv ℝ ((coordinateToEuclidean ∘ Y) ∘ G₂.parameter)
          (b₂ + t • (b₁ - b₂)) (b₁ - b₂), N p₂⟫‖ ≤ (1 / 25) * ‖b₁ - b₂‖ := by
      intro t ht
      have htI := Ico_subset_Icc_self ht
      have htan := G₂.tangent embedded regular perpendicular (hin t htI) (b₁ - b₂)
      have hsplit : ⟪fderiv ℝ ((coordinateToEuclidean ∘ Y) ∘ G₂.parameter)
            (b₂ + t • (b₁ - b₂)) (b₁ - b₂), N p₂⟫ =
          ⟪fderiv ℝ ((coordinateToEuclidean ∘ Y) ∘ G₂.parameter)
            (b₂ + t • (b₁ - b₂)) (b₁ - b₂), N p₂ - N (G₂.parameter (b₂ + t • (b₁ - b₂)))⟫ := by
        rw [inner_sub_right, htan, sub_zero]
      rw [Real.norm_eq_abs, hsplit]
      have h1 := abs_real_inner_le_norm
        (fderiv ℝ ((coordinateToEuclidean ∘ Y) ∘ G₂.parameter) (b₂ + t • (b₁ - b₂)) (b₁ - b₂))
        (N p₂ - N (G₂.parameter (b₂ + t • (b₁ - b₂))))
      have h2 := G₂.speed _ (hin t htI) (b₁ - b₂)
      have h3 := G₂.normal_change _ (hin t htI)
      have hnorm_u : ‖b₂ + t • (b₁ - b₂)‖ < r := mem_ball_zero_iff.mp (hin t htI)
      have h4 : ‖N p₂ - N (G₂.parameter (b₂ + t • (b₁ - b₂)))‖ ≤ 4 * B * r := by
        rw [norm_sub_rev]
        exact h3.trans (mul_le_mul_of_nonneg_left hnorm_u.le (by positivity))
      have h5 : 2 * ‖b₁ - b₂‖ * (4 * B * r) ≤ (1 / 25) * ‖b₁ - b₂‖ := by
        have hbr : 8 * B * r ≤ 1 / 25 := by linarith only [small]
        have hnn := norm_nonneg (b₁ - b₂)
        nlinarith only [hbr, hnn]
      exact h1.trans ((mul_le_mul h2 h4 (norm_nonneg _) (by positivity)).trans h5)
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := φ) (C := (1 / 25) * ‖b₁ - b₂‖) (s := Icc 0 1)
      (fun t ht => (hderiv t ht).hasDerivWithinAt)
      (fun t ht => by
        by_cases h1 : t = 1
        · subst h1
          have htan := G₂.tangent embedded regular perpendicular (hin 1 ⟨zero_le_one, le_rfl⟩) (b₁ - b₂)
          have hsplit : ⟪fderiv ℝ ((coordinateToEuclidean ∘ Y) ∘ G₂.parameter)
                (b₂ + (1 : ℝ) • (b₁ - b₂)) (b₁ - b₂), N p₂⟫ =
              ⟪fderiv ℝ ((coordinateToEuclidean ∘ Y) ∘ G₂.parameter)
                (b₂ + (1 : ℝ) • (b₁ - b₂)) (b₁ - b₂),
                N p₂ - N (G₂.parameter (b₂ + (1 : ℝ) • (b₁ - b₂)))⟫ := by
            rw [inner_sub_right, htan, sub_zero]
          rw [Real.norm_eq_abs, hsplit]
          have h1' := abs_real_inner_le_norm
            (fderiv ℝ ((coordinateToEuclidean ∘ Y) ∘ G₂.parameter) (b₂ + (1 : ℝ) • (b₁ - b₂)) (b₁ - b₂))
            (N p₂ - N (G₂.parameter (b₂ + (1 : ℝ) • (b₁ - b₂))))
          have h2' := G₂.speed _ (hin 1 ⟨zero_le_one, le_rfl⟩) (b₁ - b₂)
          have h3' := G₂.normal_change _ (hin 1 ⟨zero_le_one, le_rfl⟩)
          have hnorm_u : ‖b₂ + (1 : ℝ) • (b₁ - b₂)‖ < r := mem_ball_zero_iff.mp (hin 1 ⟨zero_le_one, le_rfl⟩)
          have h4' : ‖N p₂ - N (G₂.parameter (b₂ + (1 : ℝ) • (b₁ - b₂)))‖ ≤ 4 * B * r := by
            rw [norm_sub_rev]
            exact h3'.trans (mul_le_mul_of_nonneg_left hnorm_u.le (by positivity))
          have h5' : 2 * ‖b₁ - b₂‖ * (4 * B * r) ≤ (1 / 25) * ‖b₁ - b₂‖ := by
            have hbr : 8 * B * r ≤ 1 / 25 := by linarith only [small]
            have hnn := norm_nonneg (b₁ - b₂)
            nlinarith only [hbr, hnn]
          exact h1'.trans ((mul_le_mul h2' h4' (norm_nonneg _) (by positivity)).trans h5')
        · exact hbd t ⟨ht.1, lt_of_le_of_ne ht.2 h1⟩)
      (convex_Icc 0 1) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    have hφ0 : φ 0 = h₂ b₂ := by simp [φ]
    have hφ1 : φ 1 = h₂ b₁ := by simp [φ]
    rw [hφ1, hφ0, Real.norm_eq_abs, sub_zero, Real.norm_of_nonneg zero_le_one, mul_one] at hmv
    exact hmv
  -- Compare `|h₂ b₁ - h₂ b₂| = |Δ| * |⟪N p₁, N p₂⟫| ≥ (3/4)|Δ|` vs `(1/25)‖b₁ - b₂‖ ≤ (1/100)|Δ|`.
  have hbdiff : ‖b₁ - b₂‖ ≤ (1 / 4) * |Δ| := by
    have hP : (normalReferencePlane (N p₂)).orthogonalProjectionOnto (X₁ - X₂) = b₁ - b₂ := by
      have h1 : X₁ - X₂ = (X₁ - coordinateToEuclidean (Y p₂)) - (X₂ - coordinateToEuclidean (Y p₂)) := by abel
      rw [h1, map_sub, G₂.projection b₁ hb₁, G₂.projection b₂ hb₂]
    have hPN2 : (normalReferencePlane (N p₂)).orthogonalProjectionOnto (N p₂) = 0 := by
      apply Subtype.ext
      rw [upperRegion_projection_eq unit₂, real_inner_self_eq_norm_sq, unit₂]
      simp
    have hPeq : (normalReferencePlane (N p₂)).orthogonalProjectionOnto (X₁ - X₂) =
        Δ • (normalReferencePlane (N p₂)).orthogonalProjectionOnto (N p₁ - σ • N p₂) := by
      rw [hXdiff, map_smul, map_sub, map_smul, hPN2, smul_zero, sub_zero]
    rw [← hP, hPeq, norm_smul, Real.norm_eq_abs]
    have hle := (normalReferencePlane (N p₂)).norm_orthogonalProjectionOnto_apply_le (N p₁ - σ • N p₂)
    exact (mul_le_mul_of_nonneg_left (hle.trans htiltnorm) (abs_nonneg Δ)).trans_eq (mul_comm _ _)
  have hinner_ge : 3 / 4 ≤ |⟪N p₁, N p₂⟫| := by
    have h1 : |⟪N p₁ - σ • N p₂, N p₂⟫| ≤ 1 / 4 := by
      calc |⟪N p₁ - σ • N p₂, N p₂⟫| ≤ ‖N p₁ - σ • N p₂‖ * ‖N p₂‖ := abs_real_inner_le_norm _ _
        _ = ‖N p₁ - σ • N p₂‖ := by rw [unit₂, mul_one]
        _ ≤ 1 / 4 := htiltnorm
    have h2 : ⟪N p₁ - σ • N p₂, N p₂⟫ = ⟪N p₁, N p₂⟫ - σ := by
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, unit₂, one_pow, mul_one]
    rw [h2] at h1
    have htri := abs_sub_abs_le_abs_sub σ ⟪N p₁, N p₂⟫
    rw [hσabs, abs_sub_comm] at htri
    linarith only [h1, htri]
  have hhdiff : (3 / 4) * |Δ| ≤ |h₂ b₁ - h₂ b₂| := by
    have heq : h₂ b₁ - h₂ b₂ = Δ * ⟪N p₁, N p₂⟫ := by
      dsimp only [h₂]
      rw [← inner_sub_left, show (X₁ - coordinateToEuclidean (Y p₂)) -
        (X₂ - coordinateToEuclidean (Y p₂)) = X₁ - X₂ by abel, hXdiff, real_inner_smul_left]
    rw [heq, abs_mul]
    exact (mul_le_mul_of_nonneg_right hinner_ge (abs_nonneg Δ)).trans_eq (mul_comm _ _)
  have hΔ0 : Δ = 0 := by
    have h0 : |Δ| ≤ 0 := by linarith only [hhdiff, hslope, hbdiff]
    exact abs_eq_zero.mp (le_antisymm h0 (abs_nonneg Δ))
  have hXeq : X₁ = X₂ := sub_eq_zero.mp (by rw [hXdiff, hΔ0, zero_smul])
  exact embedded.injective (pstarPack_toEuclidean_injective hXeq)

/-- **Normal-ray hit from a half-ball minimizer with a sheet:**
if `y_p` lies in `pstarUpperHalfBall G_p ρ₁` and has a sheet `G_y` whose `ball 0 (6 * ρ₁)` image
stays in `S_cl`, then the positive normal ray `{Y p + t • N p : t ∈ (0, 4 * ρ₁)}` hits `Y '' S_cl`. -/
theorem pstar_upperHalfBall_normal_hit
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ} {N : M → SurfaceEuclideanSpace}
    (embedded : IsEmbedding Y)
    (smoothY : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (q : M) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q w⟫ =
        g.inner q v w)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (unit : ∀ q, ‖N q‖ = 1)
    (perpendicular : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {p y_p : M} {B : ℝ} (hBpos : 0 < B)
    (Gp : UniformTangentGraph Y N p B (pstarPackSheetR1 B))
    (Gy : UniformTangentGraph Y N y_p B (pstarPackSheetR1 B))
    {S_cl : Set M}
    (hy_in : coordinateToEuclidean (Y y_p) ∈ pstarUpperHalfBall Gp (pstarPackRho B))
    (hGy_sub : ∀ b ∈ ball (0 : normalReferencePlane (N y_p)) (6 * pstarPackRho B),
      Gy.parameter b ∈ S_cl) :
    ∃ t ∈ Ioo 0 (4 * pstarPackRho B),
      Y p + t • surfaceCartesianEquiv (N p) ∈ Y '' S_cl := by
  let R₁ := pstarPackSheetR1 B
  let r := pstarPackSheetR B
  let ρ₁ := pstarPackRho B
  have hr_pos : 0 < r := by dsimp [r, pstarPackSheetR]; positivity
  have hρ₁_pos : 0 < ρ₁ := by dsimp [ρ₁, pstarPackRho]; positivity
  have hrR : r ≤ R₁ := by
    dsimp [r, R₁, pstarPackSheetR, pstarPackSheetR1]
    exact div_le_div_of_nonneg_right (by norm_num) hBpos.le
  have h4ρR : 4 * ρ₁ ≤ R₁ := by
    dsimp [ρ₁, R₁, pstarPackRho, pstarPackSheetR1]
    have h1 : 4 * (5 / 10000000000 : ℝ) ≤ 1 / 40 := by norm_num
    have hdiv := div_le_div_of_nonneg_right h1 hBpos.le
    linarith only [hdiv, show 4 * ((5 / 10000000000 : ℝ) / B) = (4 * (5 / 10000000000)) / B by ring]
  have hsmall : 200 * B * r ≤ 1 := by
    dsimp [r, pstarPackSheetR]
    have h1 : 200 * B * ((1 / 200) / B) = 1 := by field_simp [hBpos.ne']
    linarith only [h1]
  have h60ρ : 60 * ρ₁ ≤ r := by
    dsimp [ρ₁, r, pstarPackRho, pstarPackSheetR]
    have h1 : 60 * (5 / 10000000000 : ℝ) ≤ 1 / 200 := by norm_num
    have hdiv := div_le_div_of_nonneg_right h1 hBpos.le
    linarith only [hdiv, show 60 * ((5 / 10000000000 : ℝ) / B) = (60 * (5 / 10000000000)) / B by ring]
  have hfits : 4 * r + ρ₁ < R₁ := by
    dsimp [r, ρ₁, R₁, pstarPackSheetR, pstarPackRho, pstarPackSheetR1]
    have h1 : (4 * (1 / 200) + 5 / 10000000000 : ℝ) < 1 / 40 := by norm_num
    have hdiv := div_lt_div_of_pos_right h1 hBpos
    linarith only [hdiv, show (4 * (1 / 200) + 5 / 10000000000 : ℝ) / B =
      4 * ((1 / 200) / B) + (5 / 10000000000) / B by ring]
  have hdist_ge : ENNReal.ofReal (4 * ρ₁) ≤ riemannianEDistOf g p y_p :=
    pstar_upperHalfBall_not_on_intrinsic_ball g embedded smoothY isometric regular Gp (unit p)
      hρ₁_pos h4ρR hy_in
  have hclose : ‖coordinateToEuclidean (Y y_p) - coordinateToEuclidean (Y p)‖ ≤ ρ₁ := hy_in.1.le
  -- Disjointness of `Gp.restrict r` and `Gy.restrict r`.
  have hdisj : ∀ a ∈ ball (0 : normalReferencePlane (N p)) r,
      ∀ b ∈ ball (0 : normalReferencePlane (N y_p)) r,
        (Gp.restrict hrR).parameter a ≠ (Gy.restrict hrR).parameter b := by
    rcases uniformTangentGraph_same_sheet_or_disjoint Gp (Gy.restrict hrR) embedded regular
      (unit p) hr_pos hclose hfits with hdisjFull | ⟨a, ha, hap⟩
    · exact fun a ha b hb => hdisjFull a (ball_subset_ball hrR ha) b hb
    · exfalso
      have ha_norm : ‖a‖ < ρ₁ := by
        have hproj := Gp.projection a ha
        rw [hap] at hproj
        rw [← hproj]
        exact ((normalReferencePlane (N p)).norm_orthogonalProjectionOnto_apply_le _).trans_lt hy_in.1
      have hdg := cm2_uniformTangentGraph_riemannianEDist_le g embedded smoothY isometric regular Gp ha
      rw [hap] at hdg
      have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 2 * ‖a‖)).mp (hdist_ge.trans hdg)
      linarith only [ha_norm, hreal, hρ₁_pos]
  -- Apply `uniformTangentGraph_same_surface_sheet_separation` to `Gp.restrict r` and `Gy.restrict r`.
  obtain ⟨u₁, u₂, hsheets, hu₁0, hu₂0, horder, _⟩ :=
    uniformTangentGraph_same_surface_sheet_separation (Gp.restrict hrR) (Gy.restrict hrR)
      embedded regular minimal perpendicular (unit p) (unit y_p) hBpos.le hr_pos hsmall
      hdisj h60ρ hclose
  -- Evaluate at `z_y := coords⁻¹ (P_p (X y_p - X p))` to prove `u₁ < u₂` everywhere on `ball 0 (r / 6)`.
  set z_y : ℂ := (normalReferencePlaneCoordinates (unit p)).symm
    ((normalReferencePlane (N p)).orthogonalProjectionOnto
      (coordinateToEuclidean (Y y_p) - coordinateToEuclidean (Y p)))
  have hz_y_ball : z_y ∈ ball (0 : ℂ) (r / 6) := by
    rw [mem_ball_zero_iff]
    have hn : ‖z_y‖ ≤ ‖coordinateToEuclidean (Y y_p) - coordinateToEuclidean (Y p)‖ := by
      dsimp [z_y]; simp only [LinearIsometryEquiv.norm_map]
      exact (normalReferencePlane (N p)).norm_orthogonalProjectionOnto_apply_le _
    have hy1 : ‖coordinateToEuclidean (Y y_p) - coordinateToEuclidean (Y p)‖ < ρ₁ := hy_in.1
    linarith only [hn, hy1, h60ρ, hρ₁_pos]
  obtain ⟨hsh1_y, ⟨b_y, hb_y, hsh2_y⟩, _⟩ := hsheets z_y hz_y_ball
  have hproj_eq : (normalReferencePlane (N p)).orthogonalProjectionOnto
      (coordinateToEuclidean (Y ((Gy.restrict hrR).parameter b_y)) - coordinateToEuclidean (Y p)) =
      (normalReferencePlane (N p)).orthogonalProjectionOnto
        (coordinateToEuclidean (Y ((Gy.restrict hrR).parameter 0)) - coordinateToEuclidean (Y p)) := by
    rw [hsh2_y, show (Gy.restrict hrR).parameter 0 = y_p from Gy.center]
    have hPN : (normalReferencePlane (N p)).orthogonalProjectionOnto (N p) = 0 := by
      apply Subtype.ext
      rw [upperRegion_projection_eq (unit p), real_inner_self_eq_norm_sq, unit p]; simp
    have hsub : (coordinateToEuclidean (Y p) +
        (normalReferencePlaneCoordinates (unit p) z_y : SurfaceEuclideanSpace) + u₂ z_y • N p) -
        coordinateToEuclidean (Y p) =
        (normalReferencePlaneCoordinates (unit p) z_y : SurfaceEuclideanSpace) + u₂ z_y • N p := by abel
    rw [hsub, map_add, map_smul, hPN, smul_zero, add_zero]
    have hmem : (normalReferencePlaneCoordinates (unit p) z_y : SurfaceEuclideanSpace) ∈
        normalReferencePlane (N p) := (normalReferencePlaneCoordinates (unit p) z_y).property
    rw [(normalReferencePlane (N p)).orthogonalProjectionOnto_mem_subspace_eq_self ⟨_, hmem⟩]
    dsimp [z_y]
    exact (normalReferencePlaneCoordinates (unit p)).apply_symm_apply _
  have hby_eq : (Gy.restrict hrR).parameter b_y = (Gy.restrict hrR).parameter 0 :=
    pstar_sheet_proj_injective (Gp.restrict hrR) (Gy.restrict hrR) embedded regular perpendicular
      (unit p) (unit y_p) hBpos.le hr_pos hsmall hdisj h60ρ hclose hb_y (mem_ball_self hr_pos) hproj_eq
  have hu₂_zy : u₂ z_y = ⟪coordinateToEuclidean (Y y_p) - coordinateToEuclidean (Y p), N p⟫ := by
    have h1 := congrArg (fun v => ⟪v - coordinateToEuclidean (Y p), N p⟫) hsh2_y
    rw [hby_eq, show (Gy.restrict hrR).parameter 0 = y_p from Gy.center] at h1
    have horth : ⟪(normalReferencePlaneCoordinates (unit p) z_y : SurfaceEuclideanSpace), N p⟫ = 0 :=
      (normalReferencePlane_mem (N p) _).mp (normalReferencePlaneCoordinates (unit p) z_y).property
    have hsub : (coordinateToEuclidean (Y p) +
        (normalReferencePlaneCoordinates (unit p) z_y : SurfaceEuclideanSpace) + u₂ z_y • N p) -
        coordinateToEuclidean (Y p) =
        (normalReferencePlaneCoordinates (unit p) z_y : SurfaceEuclideanSpace) + u₂ z_y • N p := by abel
    rw [hsub, inner_add_left, horth, zero_add, real_inner_smul_left,
      real_inner_self_eq_norm_sq, unit p, one_pow, mul_one] at h1
    exact h1.symm
  have hu₁_zy : u₁ z_y = pstarSheetHeight Gp (coordinateToEuclidean (Y y_p)) := by
    have h1 := congrArg (fun v => ⟪v - coordinateToEuclidean (Y p), N p⟫) hsh1_y
    have horth : ⟪(normalReferencePlaneCoordinates (unit p) z_y : SurfaceEuclideanSpace), N p⟫ = 0 :=
      (normalReferencePlane_mem (N p) _).mp (normalReferencePlaneCoordinates (unit p) z_y).property
    have hsub : (coordinateToEuclidean (Y p) +
        (normalReferencePlaneCoordinates (unit p) z_y : SurfaceEuclideanSpace) + u₁ z_y • N p) -
        coordinateToEuclidean (Y p) =
        (normalReferencePlaneCoordinates (unit p) z_y : SurfaceEuclideanSpace) + u₁ z_y • N p := by abel
    rw [hsub, inner_add_left, horth, zero_add, real_inner_smul_left,
      real_inner_self_eq_norm_sq, unit p, one_pow, mul_one] at h1
    have hparam : (Gp.restrict hrR).complexParameter (unit p) z_y =
        Gp.parameter ((normalReferencePlane (N p)).orthogonalProjectionOnto
          (coordinateToEuclidean (Y y_p) - coordinateToEuclidean (Y p))) := by
      unfold UniformTangentGraph.complexParameter UniformTangentGraph.restrict
      dsimp [z_y]
      rw [(normalReferencePlaneCoordinates (unit p)).apply_symm_apply]
    rw [hparam] at h1
    exact h1.symm
  have hlt_all : ∀ z ∈ ball (0 : ℂ) (r / 6), u₁ z < u₂ z := by
    rcases horder with hlt | hgt
    · exact hlt
    · exfalso
      have hbad := hgt z_y hz_y_ball
      rw [hu₁_zy, hu₂_zy] at hbad
      linarith only [hy_in.2, hbad]
  -- Evaluate at `z = 0`: `0 = u₁ 0 < u₂ 0 ≤ 3 ρ₁ < 4 ρ₁`!
  have h0_ball : (0 : ℂ) ∈ ball (0 : ℂ) (r / 6) := mem_ball_self (by positivity)
  obtain ⟨_, ⟨b₀, hb₀, hsh2_0⟩, _⟩ := hsheets 0 h0_ball
  have hu₂0_pos : 0 < u₂ 0 := by
    have h := hlt_all 0 h0_ball
    rwa [hu₁0] at h
  have hu₂0_lt : u₂ 0 < 4 * ρ₁ := by
    have hle := (abs_le.mp hu₂0).2
    linarith only [hle, hρ₁_pos]
  have hb₀_small : b₀ ∈ ball (0 : normalReferencePlane (N y_p)) (6 * ρ₁) := by
    rw [mem_ball_zero_iff]
    have hproj0 := (Gy.restrict hrR).projection b₀ hb₀
    rw [← hproj0]
    have h1 := (normalReferencePlane (N y_p)).norm_orthogonalProjectionOnto_apply_le
      (coordinateToEuclidean (Y ((Gy.restrict hrR).parameter b₀)) - coordinateToEuclidean (Y y_p))
    have h2 : coordinateToEuclidean (Y ((Gy.restrict hrR).parameter b₀)) - coordinateToEuclidean (Y p) =
        u₂ 0 • N p := by
      rw [hsh2_0, map_zero, Submodule.coe_zero, add_zero, add_sub_cancel_left]
    have h3 : ‖coordinateToEuclidean (Y ((Gy.restrict hrR).parameter b₀)) - coordinateToEuclidean (Y y_p)‖ ≤
        ‖u₂ 0 • N p‖ + ‖coordinateToEuclidean (Y p) - coordinateToEuclidean (Y y_p)‖ := by
      have heq : coordinateToEuclidean (Y ((Gy.restrict hrR).parameter b₀)) - coordinateToEuclidean (Y y_p) =
          (coordinateToEuclidean (Y ((Gy.restrict hrR).parameter b₀)) - coordinateToEuclidean (Y p)) +
            (coordinateToEuclidean (Y p) - coordinateToEuclidean (Y y_p)) := by abel
      rw [heq, h2]
      exact norm_add_le _ _
    rw [norm_smul, Real.norm_eq_abs, unit p, mul_one,
      norm_sub_rev (coordinateToEuclidean (Y p))] at h3
    have hy1 : ‖coordinateToEuclidean (Y y_p) - coordinateToEuclidean (Y p)‖ < ρ₁ := hy_in.1
    linarith only [h1, h3, hu₂0, hy1, hρ₁_pos]
  refine ⟨u₂ 0, ⟨hu₂0_pos, hu₂0_lt⟩, Gy.parameter b₀, hGy_sub b₀ hb₀_small, ?_⟩
  apply pstarPack_toEuclidean_injective
  rw [map_add, map_smul, surfaceEuclidean_toCartesian]
  have h0eq : coordinateToEuclidean (Y ((Gy.restrict hrR).parameter b₀)) =
      coordinateToEuclidean (Y p) + u₂ 0 • N p := by
    rw [hsh2_0, map_zero, Submodule.coe_zero, add_zero]
  exact h0eq

/-- **Sturm–Liouville intrinsic ball packing ratio (`|I_p| ≤ C * |J_p|`):**
if `I_p` is `ρ₁`-intrinsically-separated, every `x ∈ I_p` lies in `ℬ_{16 ρ₁}(z)` for some `z ∈ J_p`,
and every ball `ℬ_{17 ρ₁}(z)` (`z ∈ J_p`) is normal and has curvature `κ ≤ B` (`17 * B * ρ₁ ≤ M_cap`),
then `(I_p.card : ℝ) ≤ (4 * ((2 / M_cap ^ 2) * (Real.cosh M_cap - 1)) * 17 ^ 2) * (J_p.card : ℝ)`. -/
theorem pstar_intrinsic_ball_packing_ratio
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)] [PreconnectedSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smoothY : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (q : M) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q w⟫ =
        g.inner q v w)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (hM : M ≃ₜ ℂ)
    {ρ₁ B M_cap : ℝ} (hρ₁ : 0 < ρ₁) (hMcap : 0 < M_cap) (hBr : B * (17 * ρ₁) ≤ M_cap)
    (I_p J_p : Finset M)
    (hI_sep : ∀ x₁ ∈ I_p, ∀ x₂ ∈ I_p, x₁ ≠ x₂ →
      ENNReal.ofReal ρ₁ ≤ riemannianEDistOf g x₁ x₂)
    (hI_cov : ∀ x ∈ I_p, ∃ z ∈ J_p, riemannianEDistOf g x z < ENNReal.ofReal (16 * ρ₁))
    (hcompI : ∀ x ∈ I_p, IsCompact {q : M | riemannianEDistOf g x q ≤ ENNReal.ofReal (3 * ρ₁)})
    (hcompJ : ∀ z ∈ J_p, IsCompact {q : M | riemannianEDistOf g z q ≤ ENNReal.ofReal (3 * (18 * ρ₁))})
    (hcurvJ : ∀ z ∈ J_p, ∀ q : M, riemannianEDistOf g z q ≤ ENNReal.ofReal (17 * ρ₁) →
      surfaceCurvatureScale Y q ≤ B) :
    (I_p.card : ℝ) ≤
      (4 * ((2 / M_cap ^ 2) * (Real.cosh M_cap - 1)) * 17 ^ 2) * (J_p.card : ℝ) := by
  let _ : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  let μ := riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g
  let B_half : M → Set M := fun x => {q : M | riemannianEDistOf g x q < ENNReal.ofReal (ρ₁ / 2)}
  let B_big : M → Set M := fun z => {q : M | riemannianEDistOf g z q < ENNReal.ofReal (17 * ρ₁)}
  have hdisj : (I_p : Set M).PairwiseDisjoint B_half := by
    intro x₁ hx₁ x₂ hx₂ hne
    change Disjoint (B_half x₁) (B_half x₂)
    rw [Set.disjoint_left]
    intro q hq₁ hq₂
    have htri := riemannianEDistOf_triangle g x₁ q x₂
    rw [riemannianEDistOf_comm g q x₂] at htri
    have hsum : riemannianEDistOf g x₁ q + riemannianEDistOf g x₂ q < ENNReal.ofReal ρ₁ := by
      have h1 := ENNReal.add_lt_add hq₁ hq₂
      rwa [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves] at h1
    exact not_lt_of_ge (hI_sep x₁ hx₁ x₂ hx₂ hne) (htri.trans_lt hsum)
  have hsub : (⋃ x ∈ I_p, B_half x) ⊆ ⋃ z ∈ J_p, B_big z := by
    rintro q hq
    obtain ⟨x, hxI, hqx⟩ := mem_iUnion₂.mp hq
    obtain ⟨z, hzJ, hxz⟩ := hI_cov x hxI
    refine mem_iUnion₂.mpr ⟨z, hzJ, ?_⟩
    have htri := riemannianEDistOf_triangle g z x q
    rw [riemannianEDistOf_comm g z x] at htri
    have hsum : riemannianEDistOf g x z + riemannianEDistOf g x q < ENNReal.ofReal (17 * ρ₁) := by
      have h1 := ENNReal.add_lt_add hxz hqx
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at h1
      exact h1.trans_le (ENNReal.ofReal_le_ofReal (by linarith only [hρ₁]))
    exact htri.trans_lt hsum
  have hmeas_half : ∀ x ∈ I_p, MeasurableSet (B_half x) := fun x hx => by
    have hopen : IsOpen (B_half x) := by
      -- Open via normal ball `framedExpMap g x '' ball 0 (ρ₁ / 2)`.
      have hnorm : IsNormalIntrinsicBall g x (3 * ρ₁) :=
        minimal_nonpos_curv_disk_normal_ball_of_plane g smoothY isometric regular minimal x le_rfl
          (hcompI x hx) isOpen_univ ((Homeomorph.Set.univ M).trans hM) (subset_univ _)
      have hdom : ∀ w ∈ ball (0 : ℂ) (3 * ρ₁), normalFrame g x w ∈ expDomain g x :=
        fun w hw => framed_exp_domain_of_compact_distance_ball g x (hcompI x hx) hw
      have nonpos := minimal_nonpos_curv_sectional g smoothY isometric regular minimal
      let Uexp : TopologicalSpace.Opens ℂ := ⟨ball (0 : ℂ) (3 * ρ₁), isOpen_ball⟩
      have localF : IsLocalDiffeomorphOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (framedExpMap g x) Uexp :=
        (finite_exponential_metric_data g x isOpen_ball hdom nonpos).2.2.2.2
      let Φ := injectiveLocalPartialChart Uexp localF hnorm.injective
      have himg : Φ '' ball (0 : ℂ) (ρ₁ / 2) = B_half x := by
        rw [injectiveLocalPartialChart_coe]
        ext q; constructor
        · rintro ⟨w, hw, rfl⟩
          have hw3 : w ∈ ball (0 : ℂ) (3 * ρ₁) := ball_subset_ball (by linarith only [hρ₁]) hw
          show riemannianEDistOf g x (framedExpMap g x w) < ENNReal.ofReal (ρ₁ / 2)
          rw [hnorm.distance w hw3]
          exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (mem_ball_zero_iff.mp hw)
        · intro hq
          have hq3 : riemannianEDistOf g x q < ENNReal.ofReal (3 * ρ₁) :=
            hq.trans_le (ENNReal.ofReal_le_ofReal (by linarith only [hρ₁]))
          obtain ⟨w, hw3, rfl⟩ := hnorm.surjective q hq3
          refine ⟨w, mem_ball_zero_iff.mpr ?_, rfl⟩
          have hd : riemannianEDistOf g x (framedExpMap g x w) < ENNReal.ofReal (ρ₁ / 2) := hq
          rw [hnorm.distance w hw3] at hd
          exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hd
      rw [← himg]
      have hsub_src : (⟨ball (0 : ℂ) (ρ₁ / 2), isOpen_ball⟩ : TopologicalSpace.Opens ℂ).1 ⊆ Φ.source := by
        rw [injectiveLocalPartialChart_source]; exact ball_subset_ball (by linarith only [hρ₁])
      exact image_opens_isOpen Φ hsub_src
    exact hopen.measurableSet
  have hlo : ENNReal.ofReal ((I_p.card : ℝ) * (Real.pi * (ρ₁ / 2) ^ 2)) ≤ μ (⋃ x ∈ I_p, B_half x) := by
    rw [measure_biUnion_finset hdisj hmeas_half]
    calc ENNReal.ofReal ((I_p.card : ℝ) * (Real.pi * (ρ₁ / 2) ^ 2))
        = ∑ _x ∈ I_p, ENNReal.ofReal (Real.pi * (ρ₁ / 2) ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ∑ x ∈ I_p, μ (B_half x) := Finset.sum_le_sum fun x hx =>
            pstar_surface_ball_area_lower g smoothY isometric regular minimal hM x
              (by positivity) (by linarith only [hρ₁]) (hcompI x hx)
  set C_sturm : ℝ := (2 * Real.pi / M_cap ^ 2) * (Real.cosh M_cap - 1)
  have hC_nn : 0 ≤ C_sturm := by
    have hcosh : 1 ≤ Real.cosh M_cap := Real.one_le_cosh M_cap
    dsimp [C_sturm]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hcosh)
  have hhi : μ (⋃ z ∈ J_p, B_big z) ≤ ENNReal.ofReal ((J_p.card : ℝ) * (C_sturm * (17 * ρ₁) ^ 2)) := by
    calc μ (⋃ z ∈ J_p, B_big z)
        ≤ ∑ z ∈ J_p, μ (B_big z) := measure_biUnion_finset_le J_p B_big
      _ ≤ ∑ _z ∈ J_p, ENNReal.ofReal (C_sturm * (17 * ρ₁) ^ 2) := Finset.sum_le_sum fun z hz =>
            pstar_surface_ball_area_upper_scaled g smoothY isometric regular minimal hM z
              (by positivity) (by linarith only [hρ₁]) hMcap hBr (hcompJ z hz) (hcurvJ z hz)
      _ = ENNReal.ofReal ((J_p.card : ℝ) * (C_sturm * (17 * ρ₁) ^ 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hcomb := (hlo.trans (measure_mono hsub)).trans hhi
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcomb
  have hpi_pos : 0 < Real.pi * (ρ₁ / 2) ^ 2 := by positivity
  have hdiv := (le_div_iff₀ hpi_pos).mpr hreal
  refine hdiv.trans_eq ?_
  dsimp [C_sturm]
  field_simp [Real.pi_pos.ne', hρ₁.ne', hMcap.ne']
  ring

end PStarSurfaceHalfBall
end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.pstar_upperHalfBall_not_on_intrinsic_ball
#print axioms TwoAxisHelicoid.pstar_upperHalfBall_min_attained
#print axioms TwoAxisHelicoid.pstar_sheet_proj_injective
#print axioms TwoAxisHelicoid.pstar_upperHalfBall_normal_hit
#print axioms TwoAxisHelicoid.pstar_intrinsic_ball_packing_ratio
