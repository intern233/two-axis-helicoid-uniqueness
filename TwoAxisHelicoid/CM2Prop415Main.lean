import TwoAxisHelicoid.CM2Prop415Helpers
import TwoAxisHelicoid.CM2Thm04Scaling
import TwoAxisHelicoid.CM2Thm04Assembly
import TwoAxisHelicoid.AlmostFlatSubsectorScaleHalfStable

/-!
# CM II Proposition 4.15: linear sheet separation for the multivalued graph of Theorem 0.4

Proves Colding–Minicozzi II, Proposition 4.15 (Annals 2004, p. 12):

* `cm2_proposition_4_15_normalized`: in the normalized scale `|A|²(p) = 1`, `|A|² ≤ 4` on
  `B̄_{C_sep}(Y p)`, any injective `N`-valued `AlmostFlatMultigraph` (`ε = 1/10`, `Rbar ≤ R_hi`,
  `∃ w₀, dist_Σ(p, Ψ w₀) ≤ 4 Rbar`) has consecutive-sheet separation
  `β * Rbar ≤ |u (w + 2πi) - u w|`.
* `cm2_theorem_0_4_with_proposition_4_15`: full scale-invariant CM II Theorem 0.4 together with
  Proposition 4.15 for arbitrary `ω₁ > 1`, `ε > 0`, `N ≥ 1`, and `r₀ > 0`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
section CM2Prop415Main

open Set Function Bundle Manifold Complex Filter Metric MeasureTheory Topology InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Analysis
open scoped Manifold ContDiff Topology ENNReal NNReal TwoAxisHelicoid.PlateauOperators RealInnerProductSpace

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- **CM II Proposition 4.15 (normalized scale `|A|²(p) = 1`)**: for every `ω₁ > 1`, `R_hi > 0`,
`N : ℕ`, there exist `C_sep ≥ 1` and `β > 0` such that on every embedded minimal topological plane
with `|A|²(p) = 1`, `|A|² ≤ 4` on `B̄_{C_sep}(Y p)`, properness on `B̄_{C_sep}(Y p)`, and compact
`B̄_{3 C_sep}(p)`, every injective `AlmostFlatMultigraph` (`ε = 1/10`, `0 < Rbar ≤ R_hi`,
`∃ w₀, dist_Σ(p, Ψ w₀) ≤ 4 Rbar`) satisfies `β * Rbar ≤ |u (w + 2πi) - u w|` for every
`w, w + 2πi ∈ almostFlatLogRegion Rbar (ω₁ * Rbar) α N`. -/
theorem cm2_proposition_4_15_normalized.{v} {ω₁ R_hi : ℝ} {N : ℕ}
    (hω₁ : 1 < ω₁) (hRhi : 0 < R_hi) :
    ∃ (C_sep β : ℝ), 1 ≤ C_sep ∧ 0 < β ∧
      ∀ (M : Type v) [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
        [IsManifold 𝓘(ℂ,ℂ) ω M] [T2Space M] [SigmaCompactSpace M]
        [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)] [PreconnectedSpace M]
        (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (Y : M → Fin 3 → ℝ)
        (N_vec : M → SurfaceEuclideanSpace) (p : M),
        IsEmbedding Y →
        ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y →
        (∀ (x : M) (v w : TangentSpace 𝓘(ℝ,ℂ) x),
          ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) x v,
            mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) x w⟫ =
            g.inner x v w) →
        (∀ x, RegularImmersionChart Y (chartAt ℂ x)) →
        (∀ x, coordinateMeanCurvature (Y ∘ (chartAt ℂ x).symm) ((chartAt ℂ x) x) = 0) →
        (∀ x : M, ∀ y ∈ (chartAt ℂ x).target,
          ConformalCoordinateDerivatives (Y ∘ (chartAt ℂ x).symm) y) →
        (M ≃ₜ ℂ) →
        Continuous N_vec → (∀ x, ‖N_vec x‖ = 1) →
        (∀ x v, ⟪coordinateToEuclidean
          (fderiv ℝ (Y ∘ (chartAt ℂ x).symm) ((chartAt ℂ x) x) v), N_vec x⟫ = 0) →
        -2 * surfaceGaussianCurvature g p = 1 →
        IsClosed (range Y ∩ closedBall (Y p) C_sep) →
        (∀ x, dist (coordinateToEuclidean (Y x)) (coordinateToEuclidean (Y p)) ≤ C_sep →
          -2 * surfaceGaussianCurvature g x ≤ 4) →
        IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal (3 * C_sep)} →
        ∀ {Rbar : ℝ} {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} {Ψ : ℂ → M} {u : ℂ → ℝ} {α : ℝ},
        0 < Rbar → Rbar ≤ R_hi →
        AlmostFlatMultigraph Y (surfaceCurvatureScale Y) T Ψ u Rbar (ω₁ * Rbar) α N (1 / 10) →
        InjOn Ψ (almostFlatLogRegion Rbar (ω₁ * Rbar) α N) →
        (∃ w₀ ∈ almostFlatLogRegion Rbar (ω₁ * Rbar) α N,
          riemannianEDistOf g p (Ψ w₀) ≤ ENNReal.ofReal (4 * Rbar)) →
        ∀ w, w ∈ almostFlatLogRegion Rbar (ω₁ * Rbar) α N →
          w + 2 * Real.pi * I ∈ almostFlatLogRegion Rbar (ω₁ * Rbar) α N →
          β * Rbar ≤ |u (w + 2 * Real.pi * I) - u w| := by
  set B : ℝ := 2 with hBdef
  set r : ℝ := 1 / 2500 with hrdef
  set C_u : ℝ := max universalWeightedStableCurvatureConstant 1 with hCudef
  set R_stab : ℝ := 24 * C_u with hRstabdef
  set D_max : ℝ := (4 + 2 * (ω₁ + 2 * Real.pi * (N : ℝ)) * ω₁) * R_hi + 1 with hDmaxdef
  set K₁ : ℕ := Nat.ceil (80 * D_max / r) + 1 with hK₁def
  set K₂ : ℕ := Nat.ceil (80 * R_stab / r) + 1 with hK₂def
  set C_s : ℝ := cm2HarnackStepFactor with hCsdef
  have hCs_ge1 : 1 ≤ C_s := cm2HarnackStepFactor_ge_one
  have hCs_pos : 0 < C_s := by linarith only [hCs_ge1]
  have hCupos : 0 < C_u := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hRstab_pos : 0 < R_stab := by linarith only [hRstabdef, hCupos]
  have hDmax_pos : 0 < D_max := by rw [hDmaxdef]; positivity
  have hr_pos : 0 < r := by rw [hrdef]; norm_num
  have hK₁pos : 0 < K₁ := by rw [hK₁def]; omega
  have hK₂pos : 0 < K₂ := by rw [hK₂def]; omega
  have hK₁real : (0 : ℝ) < (K₁ : ℝ) := by exact_mod_cast hK₁pos
  have hK₂real : (0 : ℝ) < (K₂ : ℝ) := by exact_mod_cast hK₂pos
  have hstepK₁ : D_max / (K₁ : ℝ) < r / 80 := by
    rw [div_lt_div_iff₀ hK₁real (by norm_num), mul_comm D_max 80]
    have hceil : 80 * D_max / r ≤ (Nat.ceil (80 * D_max / r) : ℝ) := Nat.le_ceil _
    have h1 := (div_le_iff₀ hr_pos).mp hceil
    have hK : (Nat.ceil (80 * D_max / r) : ℝ) + 1 = (K₁ : ℝ) := by rw [hK₁def]; push_cast; rfl
    have hKr : (Nat.ceil (80 * D_max / r) : ℝ) * r + r = r * (K₁ : ℝ) := by rw [← hK]; ring
    calc 80 * D_max ≤ (Nat.ceil (80 * D_max / r) : ℝ) * r := h1
      _ < (Nat.ceil (80 * D_max / r) : ℝ) * r + r := lt_add_of_pos_right _ hr_pos
      _ = r * (K₁ : ℝ) := hKr
  have hstepK₂ : R_stab / (K₂ : ℝ) < r / 80 := by
    rw [div_lt_div_iff₀ hK₂real (by norm_num), mul_comm R_stab 80]
    have hceil : 80 * R_stab / r ≤ (Nat.ceil (80 * R_stab / r) : ℝ) := Nat.le_ceil _
    have h1 := (div_le_iff₀ hr_pos).mp hceil
    have hK : (Nat.ceil (80 * R_stab / r) : ℝ) + 1 = (K₂ : ℝ) := by rw [hK₂def]; push_cast; rfl
    have hKr : (Nat.ceil (80 * R_stab / r) : ℝ) * r + r = r * (K₂ : ℝ) := by rw [← hK]; ring
    calc 80 * R_stab ≤ (Nat.ceil (80 * R_stab / r) : ℝ) * r := h1
      _ < (Nat.ceil (80 * R_stab / r) : ℝ) * r + r := lt_add_of_pos_right _ hr_pos
      _ = r * (K₂ : ℝ) := hKr
  have hρMatch_pos : 0 < cm2MatchedSheetRho r (1 / 2) := cm2MatchedSheetRho_pos hr_pos (by norm_num)
  set ρ₂ : ℝ := min (r / (120 * C_s ^ K₂))
    (min (r / (5 * (K₂ : ℝ) * C_s ^ K₂)) (cm2MatchedSheetRho r (1 / 2) / C_s ^ K₂)) with hρ₂def
  have hρ₂_pos : 0 < ρ₂ := by rw [hρ₂def]; exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  set ρ₁ : ℝ := min (r / 2) (min (r / (120 * C_s ^ K₁))
    (min (r / (5 * (K₁ : ℝ) * C_s ^ K₁)) (ρ₂ / C_s ^ K₁))) with hρ₁def
  have hρ₁_pos : 0 < ρ₁ := by
    rw [hρ₁def]
    exact lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  set β : ℝ := ρ₁ / (2 * R_hi) with hβdef
  have hβ_pos : 0 < β := by rw [hβdef]; positivity
  set C_sep : ℝ := 3 * D_max + 2 * R_stab + 10 with hCsepdef
  have hCsep_ge1 : 1 ≤ C_sep := by linarith only [hCsepdef, hDmax_pos, hRstab_pos]
  refine ⟨C_sep, β, hCsep_ge1, hβ_pos, ?_⟩
  intro M _ _ _ _ _ _ _ _ g Y N_vec p embedded smoothY isometric regular minimal conformalAtlas
    hM continuousN unit perpendicular hK0 properC curvC compactC
    Rbar T Ψ u α hRbar hRbarLe hGraph hinj ⟨w₀, hw₀, hdist0⟩ w hw hw'
  by_contra hlt
  push Not at hlt
  have hsmall5 : 200 * B * (5 * r) ≤ 1 := by rw [hBdef, hrdef]; norm_num
  have nonpos := minimal_nonpos_curv_sectional g smoothY isometric regular minimal
  have domain3 : ∀ z ∈ ball (0 : ℂ) (3 * C_sep), normalFrame g p z ∈ expDomain g p :=
    fun z hz => framed_exp_domain_of_compact_distance_ball g p compactC hz
  have normal3 : IsNormalIntrinsicBall g p (3 * C_sep) :=
    minimal_nonpos_curv_disk_normal_ball_of_plane g smoothY isometric regular minimal p le_rfl
      compactC isOpen_univ ((Homeomorph.Set.univ M).trans hM) (subset_univ _)
  let S : Set M := {q | riemannianEDistOf g p q < ENNReal.ofReal (3 * D_max + 2 * R_stab + 4)}
  have hκBall : ∀ q, riemannianEDistOf g p q ≤ ENNReal.ofReal (3 * D_max + 2 * R_stab + 5) →
      surfaceCurvatureScale Y q ≤ B := by
    intro q hq
    have hlt3 : riemannianEDistOf g p q < ENNReal.ofReal (3 * C_sep) :=
      lt_of_le_of_lt hq ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
        (by linarith only [hCsepdef, hDmax_pos, hRstab_pos]))
    obtain ⟨z, hz3, rfl⟩ := normal3.surjective q hlt3
    have hznorm : ‖z‖ ≤ 3 * D_max + 2 * R_stab + 5 := by
      have hd := hq
      rw [normal3.distance z hz3] at hd
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hd
    have hextr := cm2_exponential_extrinsic_dist_le g smoothY isometric p domain3 hz3
    have hK := curvC _ (hextr.trans (by linarith only [hznorm, hCsepdef]))
    have hsq := minimal_nonpos_curv_scale_sq g smoothY isometric regular minimal (framedExpMap g p z)
    have hBsq : surfaceCurvatureScale Y (framedExpMap g p z) ^ 2 ≤ B ^ 2 := by
      rw [hBdef]; linarith only [hK, hsq]
    exact (sq_le_sq₀ (surfaceCurvatureScale_nonnegative Y _) (by positivity)).mp hBsq
  have hGex : ∀ q ∈ S, Nonempty (UniformTangentGraph Y N_vec q B (5 * r)) := fun q hq => by
    have hlt3 : riemannianEDistOf g p q < ENNReal.ofReal (3 * C_sep) :=
      lt_of_lt_of_le hq (ENNReal.ofReal_le_ofReal (by linarith only [hCsepdef, hDmax_pos, hRstab_pos]))
    obtain ⟨z, hz3, rfl⟩ := normal3.surjective q hlt3
    have hznorm : ‖z‖ < 3 * D_max + 2 * R_stab + 4 := by
      have hd : riemannianEDistOf g p (framedExpMap g p z) < ENNReal.ofReal (3 * D_max + 2 * R_stab + 4) := hq
      rw [normal3.distance z hz3] at hd
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hd
    have hextr := cm2_exponential_extrinsic_dist_le g smoothY isometric p domain3 hz3
    have hproperQ : IsClosed (range Y ∩ closedBall (Y (framedExpMap g p z)) (1 / 4)) := by
      have hsub : closedBall (Y (framedExpMap g p z)) (1 / 4) ⊆ closedBall (Y p) C_sep := by
        intro y hy
        rw [mem_closedBall] at hy ⊢
        have hd := cm2_dist_fin3_le_euclidean (Y (framedExpMap g p z)) (Y p)
        linarith only [dist_triangle y (Y (framedExpMap g p z)) (Y p), hy, hd, hextr, hznorm, hCsepdef]
      have heq : range Y ∩ closedBall (Y (framedExpMap g p z)) (1 / 4) =
          (range Y ∩ closedBall (Y p) C_sep) ∩ closedBall (Y (framedExpMap g p z)) (1 / 4) := by
        ext y; constructor
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, hsub h2⟩, h2⟩
        · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
      rw [heq]; exact properC.inter isClosed_closedBall
    refine cm2_intrinsic_ball_uniform_tangent_graph g embedded smoothY isometric regular minimal
      continuousN unit perpendicular (framedExpMap g p z) (R := 1 / 4) (B := B) (r := 5 * r)
      (ρ₀ := 1 / 4) (by positivity) (by positivity) (by rw [hrdef]; norm_num) (by rw [hBdef, hrdef]; norm_num)
      ?_ hproperQ (by rw [hrdef]; norm_num)
    intro q' hq'
    apply hκBall
    have htri := riemannianEDistOf_triangle g p (framedExpMap g p z) q'
    refine (htri.trans (add_le_add (le_of_lt hq) hq')).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith only [])
  let G : ∀ q ∈ S, UniformTangentGraph Y N_vec q B (5 * r) := fun q hq => Classical.choice (hGex q hq)
  have hdistPw : riemannianEDistOf g p (Ψ w) < ENNReal.ofReal D_max := by
    have hseg := cm2_multigraph_intrinsic_dist_le g embedded smoothY isometric regular hRbar hω₁
      hGraph hw₀ hw
    have htri := riemannianEDistOf_triangle g p (Ψ w₀) (Ψ w)
    refine lt_of_le_of_lt (htri.trans (add_le_add hdist0 hseg)) ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine (ENNReal.ofReal_lt_ofReal_iff hDmax_pos).mpr ?_
    have hmul := mul_le_mul_of_nonneg_left hRbarLe
      (by positivity : 0 ≤ 4 + 2 * (ω₁ + 2 * Real.pi * (N : ℝ)) * ω₁)
    linarith only [hmul, hDmaxdef]
  have hdistPw' : riemannianEDistOf g p (Ψ (w + 2 * Real.pi * I)) < ENNReal.ofReal D_max := by
    have hseg := cm2_multigraph_intrinsic_dist_le g embedded smoothY isometric regular hRbar hω₁
      hGraph hw₀ hw'
    have htri := riemannianEDistOf_triangle g p (Ψ w₀) (Ψ (w + 2 * Real.pi * I))
    refine lt_of_le_of_lt (htri.trans (add_le_add hdist0 hseg)) ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine (ENNReal.ofReal_lt_ofReal_iff hDmax_pos).mpr ?_
    have hmul := mul_le_mul_of_nonneg_left hRbarLe
      (by positivity : 0 ≤ 4 + 2 * (ω₁ + 2 * Real.pi * (N : ℝ)) * ω₁)
    linarith only [hmul, hDmaxdef]
  have hclose0 : ‖coordinateToEuclidean (Y (Ψ (w + 2 * Real.pi * I))) -
      coordinateToEuclidean (Y (Ψ w))‖ ≤ ρ₁ := by
    have hnormEq : ‖coordinateToEuclidean (Y (Ψ (w + 2 * Real.pi * I))) -
        coordinateToEuclidean (Y (Ψ w))‖ = |u (w + 2 * Real.pi * I) - u w| := by
      have hsq : ‖coordinateToEuclidean (Y (Ψ (w + 2 * Real.pi * I)) - Y (Ψ w))‖ ^ 2 =
          |u (w + 2 * Real.pi * I) - u w| ^ 2 := by
        have h1 : ⟪coordinateToEuclidean (Y (Ψ (w + 2 * Real.pi * I)) - Y (Ψ w)),
            coordinateToEuclidean (Y (Ψ (w + 2 * Real.pi * I)) - Y (Ψ w))⟫ =
            ‖coordinateToEuclidean (Y (Ψ (w + 2 * Real.pi * I)) - Y (Ψ w))‖ ^ 2 :=
          real_inner_self_eq_norm_sq _
        rw [← h1, coordinateToEuclidean_apply, EuclideanSpace.inner_toLp_toLp, star_trivial,
          ← hGraph.orthogonal, map_sub, hGraph.graph _ hw', hGraph.graph _ hw, sq_abs]
        have hexpPer : Complex.exp (w + 2 * Real.pi * I) = Complex.exp w :=
          logarithmicGraph_horizontal_period w
        simp only [dotProduct, Fin.sum_univ_three, logarithmicGraph, Pi.sub_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hexpPer, sub_self,
          zero_mul, zero_add]
        ring
      rw [← map_sub]
      exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq
    rw [hnormEq]
    have h1 : β * Rbar ≤ β * R_hi := mul_le_mul_of_nonneg_left hRbarLe hβ_pos.le
    have h2 : β * R_hi = ρ₁ / 2 := by rw [hβdef]; field_simp [hRhi.ne']
    linarith only [hlt, h1, h2, hρ₁_pos]
  have hwInS : Ψ w ∈ S := lt_of_lt_of_le hdistPw (ENNReal.ofReal_le_ofReal (by linarith only [hDmax_pos, hRstab_pos]))
  have hw'InS : Ψ (w + 2 * Real.pi * I) ∈ S :=
    lt_of_lt_of_le hdistPw' (ENNReal.ofReal_le_ofReal (by linarith only [hDmax_pos, hRstab_pos]))
  have hnotOn0 := cm2_multigraph_consecutive_sheets_not_on embedded regular unit perpendicular
    hGraph hinj hw hw' (by positivity) (by positivity) hsmall5 (G (Ψ w) hwInS)
  have hdisj0 := cm2_same_surface_disj_of_not_on embedded regular unit hr_pos
    (G (Ψ w) hwInS) (G (Ψ (w + 2 * Real.pi * I)) hw'InS) (hclose0.trans (min_le_left _ _)) hnotOn0
  -- Curve Harnack lift from `Ψ w` to `p`
  have hρ₁Max : 120 * (C_s ^ K₁ * ρ₁) ≤ r := by
    have h1 : ρ₁ ≤ r / (120 * C_s ^ K₁) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 := (le_div_iff₀ (by positivity : 0 < 120 * C_s ^ K₁)).mp h1
    linarith only [h2]
  have hρ₁Travel : (11 / 10) * (2 * (K₁ : ℝ) * (C_s ^ K₁ * ρ₁)) ≤ r / 2 := by
    have h1 : ρ₁ ≤ r / (5 * (K₁ : ℝ) * C_s ^ K₁) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 := (le_div_iff₀ (by positivity : 0 < 5 * (K₁ : ℝ) * C_s ^ K₁)).mp h1
    have heq : ρ₁ * (5 * (K₁ : ℝ) * C_s ^ K₁) = ((K₁ : ℝ) * (C_s ^ K₁ * ρ₁)) * 5 := by ring
    rw [heq] at h2
    have h3 : (K₁ : ℝ) * (C_s ^ K₁ * ρ₁) ≤ r / 5 :=
      (le_div_iff₀ (by norm_num : (0 : ℝ) < 5)).mpr h2
    calc (11 / 10 : ℝ) * (2 * (K₁ : ℝ) * (C_s ^ K₁ * ρ₁))
        = (11 / 5 : ℝ) * ((K₁ : ℝ) * (C_s ^ K₁ * ρ₁)) := by ring
      _ ≤ (11 / 5 : ℝ) * (r / 5) := mul_le_mul_of_nonneg_left h3 (by norm_num)
      _ ≤ r / 2 := by rw [hrdef]; norm_num
  have hρ₁Toρ₂ : C_s ^ K₁ * ρ₁ ≤ ρ₂ := by
    have h1 : ρ₁ ≤ ρ₂ / C_s ^ K₁ :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have h2 := (le_div_iff₀ (by positivity : 0 < C_s ^ K₁)).mp h1
    linarith only [h2]
  have hpInS : p ∈ S := by
    show riemannianEDistOf g p p < _
    rw [riemannianEDistOf_self]; exact ENNReal.ofReal_pos.mpr (by positivity)
  obtain ⟨q₂, hq₂In, hq₂Dist, hq₂Close, hq₂Disj⟩ :=
    cm2_curve_sheet_lift g g embedded embedded smoothY smoothY isometric isometric
      regular regular minimal minimal continuousN unit unit perpendicular perpendicular
      (Ψ w) p (Ψ (w + 2 * Real.pi * I)) hDmax_pos (by positivity) hr_pos hsmall5 hρ₁_pos.le
      (by rwa [riemannianEDistOf_comm]) K₁ hK₁pos hstepK₁ hρ₁Max hρ₁Travel S S
      (fun q hq => by
        have htri := riemannianEDistOf_triangle g p (Ψ w) q
        refine lt_of_le_of_lt (htri.trans (add_le_add hdistPw.le hq.le)) ?_
        rw [← ENNReal.ofReal_add hDmax_pos.le hDmax_pos.le]
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith only [hDmax_pos, hRstab_pos]))
      (fun q hq => by
        have htri := riemannianEDistOf_triangle g p (Ψ (w + 2 * Real.pi * I)) q
        refine lt_of_le_of_lt (htri.trans (add_le_add hdistPw'.le hq.le)) ?_
        rw [← ENNReal.ofReal_add hDmax_pos.le (by positivity)]
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith only [hrdef, hDmax_pos, hRstab_pos]))
      G G (fun q₁' hq₁' q₂' hq₂' hcl hnot =>
        cm2_same_surface_disj_of_not_on embedded regular unit hr_pos (G q₁' hq₁') (G q₂' hq₂') hcl hnot)
      hwInS hw'InS hclose0 hdisj0
  -- `½`-stability on `B_{R_stab}(p)`
  have hρ₂Max : 120 * (C_s ^ K₂ * ρ₂) ≤ r := by
    have h1 : ρ₂ ≤ r / (120 * C_s ^ K₂) := min_le_left _ _
    have h2 := (le_div_iff₀ (by positivity : 0 < 120 * C_s ^ K₂)).mp h1
    linarith only [h2]
  have hρ₂Travel : (11 / 10) * (2 * (K₂ : ℝ) * (C_s ^ K₂ * ρ₂)) ≤ r / 2 := by
    have h1 : ρ₂ ≤ r / (5 * (K₂ : ℝ) * C_s ^ K₂) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 := (le_div_iff₀ (by positivity : 0 < 5 * (K₂ : ℝ) * C_s ^ K₂)).mp h1
    have heq : ρ₂ * (5 * (K₂ : ℝ) * C_s ^ K₂) = ((K₂ : ℝ) * (C_s ^ K₂ * ρ₂)) * 5 := by ring
    rw [heq] at h2
    have h3 : (K₂ : ℝ) * (C_s ^ K₂ * ρ₂) ≤ r / 5 :=
      (le_div_iff₀ (by norm_num : (0 : ℝ) < 5)).mpr h2
    calc (11 / 10 : ℝ) * (2 * (K₂ : ℝ) * (C_s ^ K₂ * ρ₂))
        = (11 / 5 : ℝ) * ((K₂ : ℝ) * (C_s ^ K₂ * ρ₂)) := by ring
      _ ≤ (11 / 5 : ℝ) * (r / 5) := mul_le_mul_of_nonneg_left h3 (by norm_num)
      _ ≤ r / 2 := by rw [hrdef]; norm_num
  have hρ₂Match : C_s ^ K₂ * ρ₂ ≤ cm2MatchedSheetRho r (1 / 2) := by
    have h1 : ρ₂ ≤ cm2MatchedSheetRho r (1 / 2) / C_s ^ K₂ :=
      (min_le_right _ _).trans (min_le_right _ _)
    have h2 := (le_div_iff₀ (by positivity : 0 < C_s ^ K₂)).mp h1
    linarith only [h2]
  have hcomp2R : IsCompact {q | riemannianEDistOf g p q ≤ ENNReal.ofReal (2 * R_stab)} :=
    compactC.of_isClosed_subset (intrinsic_surface_closed_ball_isClosed g p (by positivity))
      fun q hq => hq.trans (ENNReal.ofReal_le_ofReal (by linarith only [hCsepdef, hDmax_pos, hRstab_pos]))
  have hnormal2R : IsNormalIntrinsicBall g p (2 * R_stab) :=
    normal3.mono (by linarith only [hCsepdef, hDmax_pos, hRstab_pos])
  have hdistPq₂ : riemannianEDistOf g p q₂ ≤ ENNReal.ofReal ((21 / 10) * D_max + r / 2) := by
    have htri := riemannianEDistOf_triangle g p (Ψ (w + 2 * Real.pi * I)) q₂
    refine (htri.trans (add_le_add hdistPw'.le hq₂Dist)).trans ?_
    rw [← ENNReal.ofReal_add hDmax_pos.le (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith only [])
  have hHalfStab : ∀ f : M → ℝ, ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f →
      tsupport f ⊆ {q | riemannianEDistOf g p q < ENNReal.ofReal R_stab} →
      0 ≤ intrinsicJacobiEnergy g (fun x => -2 * (1 / 2) * surfaceGaussianCurvature g x) f :=
    fun _ smoothf compactf supportf =>
      cm2_prop415_half_stable_ball g embedded smoothY isometric regular minimal conformalAtlas hM
        continuousN unit perpendicular p q₂ hRstab_pos (by positivity) hr_pos hsmall5 hρ₂_pos.le
        hcomp2R hnormal2R K₂ hK₂pos hstepK₂ hρ₂Max hρ₂Travel hρ₂Match S
        (fun q hq => lt_of_lt_of_le hq (ENNReal.ofReal_le_ofReal (by linarith only [hDmax_pos, hRstab_pos])))
        (fun q hq => by
          have htri := riemannianEDistOf_triangle g p q₂ q
          refine lt_of_le_of_lt (htri.trans (add_le_add hdistPq₂ hq.le)) ?_
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith only [hrdef, hDmax_pos, hRstab_pos]))
        (fun q hq => hκBall q (le_of_lt (lt_of_lt_of_le hq (ENNReal.ofReal_le_ofReal (by linarith only [])))))
        G hpInS hq₂In (hq₂Close.trans hρ₁Toρ₂) (hq₂Disj hpInS) smoothf compactf supportf
  -- `almost_flat_scale_local_weighted_curvature` (`F7`) contradicts `|A|²(p) = 1`
  have hcompRho : IsCompact {q | riemannianEDistOf g p q ≤ ENNReal.ofReal (20 * C_u)} :=
    hcomp2R.of_isClosed_subset (intrinsic_surface_closed_ball_isClosed g p (by positivity))
      fun q hq => hq.trans (ENNReal.ofReal_le_ofReal (by linarith only [hRstabdef, hCupos]))
  have hsubRho : {q | riemannianEDistOf g p q ≤ ENNReal.ofReal (20 * C_u)} ⊆
      {q | riemannianEDistOf g p q < ENNReal.ofReal R_stab} := fun q hq =>
    lt_of_le_of_lt hq ((ENNReal.ofReal_lt_ofReal_iff hRstab_pos).mpr (by linarith only [hRstabdef, hCupos]))
  have hF7 := almost_flat_scale_local_weighted_curvature g smoothY isometric regular minimal nonpos
    (c := 1 / 2) le_rfl hHalfStab p (ρ := 20 * C_u) (by positivity) hcompRho hsubRho
  have hCuGe : universalWeightedStableCurvatureConstant ≤ C_u := le_max_left _ _
  have hF7' : 20 * C_u * surfaceCurvatureScale Y p ≤ 12 * C_u := by linarith only [hF7, hCuGe]
  have hκ0sq : surfaceCurvatureScale Y p ^ 2 = 1 / 2 := by
    have := minimal_nonpos_curv_scale_sq g smoothY isometric regular minimal p
    linarith only [this, hK0]
  have hsqLe : (20 * C_u * surfaceCurvatureScale Y p) ^ 2 ≤ (12 * C_u) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (by positivity) (surfaceCurvatureScale_nonnegative Y p)) hF7' 2
  have hLHS : (20 * C_u * surfaceCurvatureScale Y p) ^ 2 = 200 * C_u ^ 2 := by
    rw [mul_pow, hκ0sq]; ring
  have hRHS : (12 * C_u) ^ 2 = 144 * C_u ^ 2 := by ring
  nlinarith only [hsqLe, hLHS, hRHS, sq_pos_of_pos hCupos]

/-- **CM II Theorem 0.4 + Proposition 4.15 (full scale-invariant statement)**: for every `ω₁ > 1`,
`ε > 0`, `N ≥ 1`, there exist `C ≥ 1` and `β > 0` such that for every `r₀ > 0` and every embedded
minimal topological plane `M ≃ₜ ℂ` with `Y p = 0`, `|A|²(p) = C² r₀⁻²`, `|A|² ≤ 4 C² r₀⁻²` on
`B̄_{r₀}(0)`, properness on `B̄_{r₀}(0)`, and compact `B̄_{3 r₀}(p)`:
there exist `Rbar ∈ (0, r₀ / ω₁)` and an injective `N`-valued `AlmostFlatMultigraph` over
`D_{ω₁ Rbar} \ D_{Rbar}` with gradient `≤ ε`, `|A| ≤ ε / r`, `∃ w₀, dist_Σ(p, Ψ w₀) ≤ 4 Rbar`,
and consecutive-sheet separation `β * Rbar ≤ |u (w + 2πi) - u w|` for every
`w, w + 2πi ∈ almostFlatLogRegion Rbar (ω₁ * Rbar) α N`. -/
theorem cm2_theorem_0_4_with_proposition_4_15.{v} {ω₁ ε : ℝ} {N : ℕ}
    (hω₁ : 1 < ω₁) (hε : 0 < ε) (hN : 0 < N) :
    ∃ (C β : ℝ), 1 ≤ C ∧ 0 < β ∧
      ∀ (M : Type v) [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
        [IsManifold 𝓘(ℂ,ℂ) ω M] [T2Space M] [SigmaCompactSpace M]
        [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)] [PreconnectedSpace M]
        (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (Y : M → Fin 3 → ℝ)
        (N_vec : M → SurfaceEuclideanSpace) (p : M) {r₀ : ℝ}, 0 < r₀ →
        IsEmbedding Y →
        ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y →
        (∀ (x : M) (v w : TangentSpace 𝓘(ℝ,ℂ) x),
          ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) x v,
            mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) x w⟫ =
            g.inner x v w) →
        (∀ x, RegularImmersionChart Y (chartAt ℂ x)) →
        (∀ x, coordinateMeanCurvature (Y ∘ (chartAt ℂ x).symm) ((chartAt ℂ x) x) = 0) →
        (∀ x : M, ∀ y ∈ (chartAt ℂ x).target,
          ConformalCoordinateDerivatives (Y ∘ (chartAt ℂ x).symm) y) →
        (M ≃ₜ ℂ) →
        Continuous N_vec → (∀ x, ‖N_vec x‖ = 1) →
        (∀ x v, ⟪coordinateToEuclidean
          (fderiv ℝ (Y ∘ (chartAt ℂ x).symm) ((chartAt ℂ x) x) v), N_vec x⟫ = 0) →
        Y p = 0 →
        -2 * surfaceGaussianCurvature g p = C ^ 2 / r₀ ^ 2 →
        IsClosed (range Y ∩ closedBall (Y p) r₀) →
        (∀ x, dist (coordinateToEuclidean (Y x)) (coordinateToEuclidean (Y p)) ≤ r₀ →
          -2 * surfaceGaussianCurvature g x ≤ 4 * C ^ 2 / r₀ ^ 2) →
        IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal (3 * r₀)} →
        ∃ (Rbar : ℝ) (T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (Ψ : ℂ → M) (u : ℂ → ℝ) (α : ℝ),
          0 < Rbar ∧ Rbar < r₀ / ω₁ ∧
          AlmostFlatMultigraph Y (surfaceCurvatureScale Y) T Ψ u Rbar (ω₁ * Rbar) α N ε ∧
          InjOn Ψ (almostFlatLogRegion Rbar (ω₁ * Rbar) α N) ∧
          (∃ w₀ ∈ almostFlatLogRegion Rbar (ω₁ * Rbar) α N,
            riemannianEDistOf g p (Ψ w₀) ≤ ENNReal.ofReal (4 * Rbar)) ∧
          (∀ w, w ∈ almostFlatLogRegion Rbar (ω₁ * Rbar) α N →
            w + 2 * Real.pi * I ∈ almostFlatLogRegion Rbar (ω₁ * Rbar) α N →
            β * Rbar ≤ |u (w + 2 * Real.pi * I) - u w|) := by
  set ε₀ : ℝ := min ε (1 / 10) with hε₀def
  have hε₀pos : 0 < ε₀ := lt_min hε (by norm_num)
  have hε₀le : ε₀ ≤ ε := min_le_left _ _
  have hε₀10 : ε₀ ≤ 1 / 10 := min_le_right _ _
  obtain ⟨C₀, R_lo, R_hi, hC₀ge1, hRlo_pos, hRlo_le, hωRhi_lt, hThm04⟩ :=
    cm2_theorem_0_4_normalized.{v} hω₁ hε₀pos hN
  have hRhi_pos : 0 < R_hi := lt_of_lt_of_le hRlo_pos hRlo_le
  obtain ⟨C_sep, β, hCsep_ge1, hβ_pos, hProp415⟩ :=
    cm2_proposition_4_15_normalized.{v} (N := N) hω₁ hRhi_pos
  set C : ℝ := max C₀ C_sep with hCdef
  have hCge1 : 1 ≤ C := hC₀ge1.trans (le_max_left _ _)
  have hCpos : 0 < C := by linarith only [hCge1]
  have hC₀le : C₀ ≤ C := le_max_left _ _
  have hCseple : C_sep ≤ C := le_max_right _ _
  refine ⟨C, β, hCge1, hβ_pos, ?_⟩
  intro M _ _ _ _ _ _ _ _ g Y N_vec p r₀ hr₀ embedded smoothY isometric regular minimal
    conformalAtlas hM continuousN unit perpendicular hYp hK0 properR₀ curvR₀ compactR₀
  set a : ℝ := C / r₀ with hadef
  have ha : 0 < a := div_pos hCpos hr₀
  let Y' : M → Fin 3 → ℝ := fun q => a • Y q
  let g' : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M := scaleMetric (a ^ 2) (sq_pos_of_pos ha) g
  have hY'eq : Y' = fun q => a • (Y q - 0) := by funext q; simp [Y']
  have hembedded' : IsEmbedding Y' := (Homeomorph.smulOfNeZero a ha.ne').isEmbedding.comp embedded
  have hsmoothY' : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y' :=
    (a • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).contDiff.contMDiff.comp smoothY
  have hisometric' : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ,ℂ) x),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y') x v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y') x w⟫ =
        g'.inner x v w := fun x v w => by
    rw [hY'eq]; exact positive_surface_dilation_metric g smoothY isometric ha 0 x v w
  have hregular' : ∀ x, RegularImmersionChart Y' (chartAt ℂ x) := fun x => by
    rw [hY'eq]; exact regular_chart_positive_dilation (regular x) ha 0
  have hminimal' : ∀ x, coordinateMeanCurvature (Y' ∘ (chartAt ℂ x).symm) ((chartAt ℂ x) x) = 0 :=
    fun x => by
      have hfun : Y' ∘ (chartAt ℂ x).symm = fun w => a • ((Y ∘ (chartAt ℂ x).symm) w - 0) := by
        funext w; simp [Y']
      rw [hfun]; exact coordinate_minimal_dilation_translation ha.ne' 0 (minimal x)
  have hconf' : ∀ x : M, ∀ y ∈ (chartAt ℂ x).target,
      ConformalCoordinateDerivatives (Y' ∘ (chartAt ℂ x).symm) y := fun x y hy => by
    rw [hY'eq]; exact cm2_conformalAtlas_positive_dilation regular conformalAtlas 0 x y hy
  have hperp' : ∀ x v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y' ∘ (chartAt ℂ x).symm) ((chartAt ℂ x) x) v), N_vec x⟫ = 0 := fun x v => by
    rw [hY'eq]; exact positive_surface_dilation_normal regular perpendicular a 0 x v
  have hY'p : Y' p = 0 := by simp [Y', hYp]
  have hK0' : -2 * surfaceGaussianCurvature g' p = 1 := by
    dsimp only [g']
    rw [surface_gaussian_curvature_scale g (sq_pos_of_pos ha) p]
    have hmul : -2 * ((a ^ 2)⁻¹ * surfaceGaussianCurvature g p) =
        (a ^ 2)⁻¹ * (-2 * surfaceGaussianCurvature g p) := by ring
    rw [hmul, hK0, hadef]
    field_simp [hCpos.ne', hr₀.ne']
  have hproperC' : IsClosed (range Y' ∩ closedBall (Y' p) C) := by
    rw [hY'p]
    have har₀ : a * r₀ = C := div_mul_cancel₀ C hr₀.ne'
    rw [← har₀]
    have hpr0 : IsClosed (range Y ∩ closedBall (0 : Fin 3 → ℝ) r₀) := by rwa [hYp] at properR₀
    exact cm2_proper_ball_scale ha hpr0
  have hproperSub : ∀ R ≤ C, IsClosed (range Y' ∩ closedBall (Y' p) R) := fun R hR => by
    have heq : range Y' ∩ closedBall (Y' p) R =
        (range Y' ∩ closedBall (Y' p) C) ∩ closedBall (Y' p) R := by
      ext y; constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, closedBall_subset_closedBall hR h2⟩, h2⟩
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    rw [heq]; exact hproperC'.inter isClosed_closedBall
  have hcurvC' : ∀ x, dist (coordinateToEuclidean (Y' x)) (coordinateToEuclidean (Y' p)) ≤ C →
      -2 * surfaceGaussianCurvature g' x ≤ 4 := by
    intro x hx
    have hx0 : dist (coordinateToEuclidean (Y x)) (coordinateToEuclidean (Y p)) ≤ r₀ := by
      rw [hY'p, map_zero, dist_zero_right] at hx
      rw [hYp, map_zero, dist_zero_right]
      have h1 : ‖coordinateToEuclidean (Y' x)‖ = a * ‖coordinateToEuclidean (Y x)‖ := by
        dsimp only [Y']; rw [map_smul, norm_smul, Real.norm_of_nonneg ha.le]
      rw [h1, hadef, div_mul_eq_mul_div, div_le_iff₀ hr₀] at hx
      nlinarith only [hx, hCpos]
    have hKx := curvR₀ x hx0
    dsimp only [g']
    rw [surface_gaussian_curvature_scale g (sq_pos_of_pos ha) x]
    have hmul : -2 * ((a ^ 2)⁻¹ * surfaceGaussianCurvature g x) =
        (a ^ 2)⁻¹ * (-2 * surfaceGaussianCurvature g x) := by ring
    rw [hmul]
    calc (a ^ 2)⁻¹ * (-2 * surfaceGaussianCurvature g x)
        ≤ (a ^ 2)⁻¹ * (4 * C ^ 2 / r₀ ^ 2) := mul_le_mul_of_nonneg_left hKx (by positivity)
      _ = 4 := by rw [hadef]; field_simp [hCpos.ne', hr₀.ne']
  have hcompactC' : IsCompact {x | riemannianEDistOf g' p x ≤ ENNReal.ofReal (3 * C)} := by
    have heq : a * (3 * r₀) = 3 * C := by rw [hadef]; field_simp [hr₀.ne']
    rw [← heq]
    exact cm2_compact_ball_scale g p ha compactR₀
  have hcompactSub : ∀ R, 0 ≤ R → R ≤ C → IsCompact {x | riemannianEDistOf g' p x ≤ ENNReal.ofReal (3 * R)} :=
    fun R hR0 hRC => hcompactC'.of_isClosed_subset
      (intrinsic_surface_closed_ball_isClosed g' p (by positivity))
      fun x hx => hx.trans (ENNReal.ofReal_le_ofReal (by linarith only [hRC]))
  obtain ⟨Rbar_norm, T, Ψ, u, α, hRbarmem, hGraphε₀, hinj, w₀, hw₀, hdist⟩ :=
    hThm04 M g' Y' N_vec p hembedded' hsmoothY' hisometric' hregular' hminimal' hconf' hM
      continuousN unit hperp' hY'p hK0' (hproperSub C₀ hC₀le)
      (fun x hx => hcurvC' x (hx.trans hC₀le)) (hcompactSub C₀ (by linarith only [hC₀ge1]) hC₀le)
  have hRbar_norm_pos : 0 < Rbar_norm := lt_of_lt_of_le hRlo_pos hRbarmem.1
  have hGraph10 : AlmostFlatMultigraph Y' (surfaceCurvatureScale Y') T Ψ u Rbar_norm
      (ω₁ * Rbar_norm) α N (1 / 10) :=
    ⟨hGraphε₀.orthogonal, hGraphε₀.continuous, hGraphε₀.graph, hGraphε₀.smooth, hGraphε₀.minimal,
      fun w hw => (hGraphε₀.gradient w hw).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hε₀pos.le hε₀10 2) (Real.exp_pos _).le),
      fun w hw => (hGraphε₀.curvature w hw).trans hε₀10⟩
  have hGraphε : AlmostFlatMultigraph Y' (surfaceCurvatureScale Y') T Ψ u Rbar_norm
      (ω₁ * Rbar_norm) α N ε :=
    ⟨hGraphε₀.orthogonal, hGraphε₀.continuous, hGraphε₀.graph, hGraphε₀.smooth, hGraphε₀.minimal,
      fun w hw => (hGraphε₀.gradient w hw).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hε₀pos.le hε₀le 2) (Real.exp_pos _).le),
      fun w hw => (hGraphε₀.curvature w hw).trans hε₀le⟩
  have hSepNorm := hProp415 M g' Y' N_vec p hembedded' hsmoothY' hisometric' hregular' hminimal'
    hconf' hM continuousN unit hperp' hK0' (hproperSub C_sep hCseple)
    (fun x hx => hcurvC' x (hx.trans hCseple)) (hcompactSub C_sep (by linarith only [hCsep_ge1]) hCseple)
    hRbar_norm_pos hRbarmem.2 hGraph10 hinj ⟨w₀, hw₀, hdist⟩
  obtain ⟨hGraphBack, hinjBack, hdistBack⟩ :=
    cm2_almostFlatMultigraph_rescale g regular minimal ha hRbar_norm_pos (by positivity) hGraphε
  set Rbar : ℝ := Rbar_norm / a with hRbardef
  have hRbarpos : 0 < Rbar := div_pos hRbar_norm_pos ha
  have hωRbar : ω₁ * Rbar_norm / a = ω₁ * Rbar := by rw [hRbardef]; ring
  rw [hωRbar] at hGraphBack hinjBack hdistBack
  obtain ⟨hw₀', hdist'⟩ := hdistBack p (4 * Rbar_norm) w₀ hw₀ hdist
  have h4Rbar : 4 * Rbar_norm / a = 4 * Rbar := by rw [hRbardef]; ring
  rw [h4Rbar] at hdist'
  refine ⟨Rbar, T, fun w => Ψ (w + (Real.log a : ℂ)), fun w => a⁻¹ * u (w + (Real.log a : ℂ)), α,
    hRbarpos, ?_, hGraphBack, hinjBack hinj, ⟨w₀ - (Real.log a : ℂ), hw₀', hdist'⟩, ?_⟩
  · rw [hRbardef, hadef, div_div_eq_mul_div, div_lt_div_iff₀ hCpos (by linarith only [hω₁] : 0 < ω₁)]
    have hm := mul_le_mul_of_nonneg_left hRbarmem.2 (by linarith only [hω₁] : 0 ≤ ω₁)
    have h1 : Rbar_norm * ω₁ < C := by linarith only [hm, hωRhi_lt, hC₀le]
    nlinarith only [h1, hr₀]
  · intro w hw hw'
    let shift : ℂ := (Real.log a : ℂ)
    have hshiftMap : ∀ z ∈ almostFlatLogRegion Rbar (ω₁ * Rbar) α N,
        z + shift ∈ almostFlatLogRegion Rbar_norm (ω₁ * Rbar_norm) α N := by
      intro z hz
      have hre : shift.re = Real.log a := Complex.ofReal_re _
      have him : shift.im = 0 := Complex.ofReal_im _
      have h1 := hz.1; have h2 := hz.2.1
      rw [hRbardef, Real.log_div hRbar_norm_pos.ne' ha.ne'] at h1
      rw [← hωRbar, Real.log_div (by positivity) ha.ne'] at h2
      exact ⟨by simp only [Complex.add_re, hre]; linarith only [h1],
        by simp only [Complex.add_re, hre]; linarith only [h2],
        by simp only [Complex.add_im, him, add_zero]; exact hz.2.2.1,
        by simp only [Complex.add_im, him, add_zero]; exact hz.2.2.2⟩
    have hwS := hshiftMap w hw
    have hw'S : w + shift + 2 * Real.pi * I ∈ almostFlatLogRegion Rbar_norm (ω₁ * Rbar_norm) α N := by
      have heq : w + shift + 2 * Real.pi * I = w + 2 * Real.pi * I + shift := by ring
      rw [heq]; exact hshiftMap _ hw'
    have hsep := hSepNorm (w + shift) hwS hw'S
    have heq1 : w + 2 * Real.pi * I + shift = w + shift + 2 * Real.pi * I := by ring
    change β * Rbar ≤ |a⁻¹ * u (w + 2 * Real.pi * I + shift) - a⁻¹ * u (w + shift)|
    rw [heq1, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr ha)]
    have hmul := mul_le_mul_of_nonneg_left hsep (inv_nonneg.mpr ha.le)
    have hLHS : a⁻¹ * (β * Rbar_norm) = β * Rbar := by rw [hRbardef]; ring
    linarith only [hmul, hLHS]

end CM2Prop415Main
end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm2_proposition_4_15_normalized
#print axioms TwoAxisHelicoid.cm2_theorem_0_4_with_proposition_4_15
