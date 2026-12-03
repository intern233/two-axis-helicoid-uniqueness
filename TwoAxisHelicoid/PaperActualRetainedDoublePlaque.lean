import TwoAxisHelicoid.TwoAxisLeafDoubleSheet
import TwoAxisHelicoid.PaperCompactPhysicalHits

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

private lemma plaque_tangent_graph_distance_le {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ} {N : M → E3} {p : M} {B r : ℝ}
    (G : UniformTangentGraph Y N p B r) (hunit_p : ‖N p‖ = 1)
    (hemb : IsEmbedding Y) (hreg : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (hperp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    (hB : 0 ≤ B) {V : E3} (hV : ‖V‖ = 1) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (htilt : ‖V - σ • N p‖ + 4 * B * r ≤ 1 / 4)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ ball (0 : ℂ) r) (hz₂ : z₂ ∈ ball (0 : ℂ) r) :
    let X₁ := G.complexPosition hunit_p z₁
    let X₂ := G.complexPosition hunit_p z₂
    ‖X₁ - X₂‖ ≤ 2 * ‖((normalReferencePlane V).orthogonalProjectionOnto (X₁ - X₂) : E3)‖ := by
  intro X₁ X₂
  -- Bound `|⟪X₁ - X₂, V⟫| ≤ (1/2) * ‖z₁ - z₂‖` via MVT along the segment `[z₂, z₁]`!
  let φ : ℝ → ℝ := fun τ => ⟪G.complexPosition hunit_p (z₂ + τ • (z₁ - z₂)), V⟫
  have hseg : ∀ τ ∈ Icc (0 : ℝ) 1, z₂ + τ • (z₁ - z₂) ∈ ball (0 : ℂ) r := by
    intro τ hτ
    have hconv : z₂ + τ • (z₁ - z₂) = (1 - τ) • z₂ + τ • z₁ := by
      simp only [Complex.real_smul]; push_cast; ring
    rw [hconv]
    exact (convex_ball (0 : ℂ) r) hz₂ hz₁ (sub_nonneg.mpr hτ.2) hτ.1 (by ring)
  have hφ_deriv : ∀ τ ∈ Icc (0 : ℝ) 1,
      HasDerivAt φ ⟪fderiv ℝ (G.complexPosition hunit_p) (z₂ + τ • (z₁ - z₂)) (z₁ - z₂), V⟫ τ := by
    intro τ hτ
    have hline : HasDerivAt (fun t : ℝ => z₂ + t • (z₁ - z₂)) (z₁ - z₂) τ := by
      simpa only [one_smul] using ((hasDerivAt_id' τ).smul_const (z₁ - z₂)).const_add z₂
    have hX_d := ((G.complexPosition_smooth hunit_p (hseg τ hτ)).differentiableAt (by simp)).hasFDerivAt
    have hcomp := (innerSL ℝ V).hasFDerivAt.comp (z₂ + τ • (z₁ - z₂)) hX_d
    have hd := hcomp.comp_hasDerivAt τ hline
    simpa only [φ, Function.comp_def, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      real_inner_comm] using hd
  have hφ_bd : ∀ τ ∈ Icc (0 : ℝ) 1, ‖deriv φ τ‖ ≤ (1 / 2 : ℝ) * ‖z₁ - z₂‖ := by
    intro τ hτ
    rw [(hφ_deriv τ hτ).deriv, Real.norm_eq_abs]
    have hmem := hseg τ hτ
    have hsb := G.slope_bound hunit_p hemb hreg hperp (h := id) differentiableAt_id hmem (z₁ - z₂) V σ
    have hspd := G.complexPosition_speed hunit_p hmem (z₁ - z₂)
    have hnnear := G.normal_near hunit_p hB (V := V) hσ hmem
    have hsp_eq : fderiv ℝ (G.complexPosition hunit_p ∘ id) (z₂ + τ • (z₁ - z₂)) (z₁ - z₂) =
        fderiv ℝ (G.complexPosition hunit_p) (z₂ + τ • (z₁ - z₂)) (z₁ - z₂) := rfl
    rw [hsp_eq] at hsb
    have h1 : ‖V - σ • N (G.complexParameter hunit_p (z₂ + τ • (z₁ - z₂)))‖ ≤ 1 / 4 :=
      hnnear.trans htilt
    calc |⟪fderiv ℝ (G.complexPosition hunit_p) (z₂ + τ • (z₁ - z₂)) (z₁ - z₂), V⟫|
        ≤ ‖fderiv ℝ (G.complexPosition hunit_p) (z₂ + τ • (z₁ - z₂)) (z₁ - z₂)‖ *
            ‖V - σ • N (G.complexParameter hunit_p (z₂ + τ • (z₁ - z₂)))‖ := hsb
      _ ≤ (2 * ‖z₁ - z₂‖) * (1 / 4) := mul_le_mul hspd h1 (norm_nonneg _) (by positivity)
      _ = (1 / 2 : ℝ) * ‖z₁ - z₂‖ := by ring
  have hmv := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun τ hτ => (hφ_deriv τ hτ).differentiableAt) hφ_bd
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hφ1 : φ 1 = ⟪X₁, V⟫ := by dsimp [φ, X₁]; simp
  have hφ0 : φ 0 = ⟪X₂, V⟫ := by dsimp [φ, X₂]; simp
  rw [hφ1, hφ0, ← inner_sub_left, Real.norm_eq_abs, sub_zero, Real.norm_eq_abs, abs_one, mul_one] at hmv
  -- Next bound `‖z₁ - z₂‖ ≤ ‖X₁ - X₂‖` via `G.projection`!
  have hz_le : ‖z₁ - z₂‖ ≤ ‖X₁ - X₂‖ := by
    let e := normalReferencePlaneCoordinates hunit_p
    have h1 : (normalReferencePlane (N p)).orthogonalProjectionOnto (X₁ - coordinateToEuclidean (Y p)) = e z₁ :=
      G.projection (e z₁) ((normalReferencePlaneCoordinates_ball hunit_p).mpr hz₁)
    have h2 : (normalReferencePlane (N p)).orthogonalProjectionOnto (X₂ - coordinateToEuclidean (Y p)) = e z₂ :=
      G.projection (e z₂) ((normalReferencePlaneCoordinates_ball hunit_p).mpr hz₂)
    have hsub : (normalReferencePlane (N p)).orthogonalProjectionOnto (X₁ - X₂) = e z₁ - e z₂ := by
      have heq : X₁ - X₂ = (X₁ - coordinateToEuclidean (Y p)) - (X₂ - coordinateToEuclidean (Y p)) := by abel
      rw [heq, map_sub, h1, h2]
    calc ‖z₁ - z₂‖ = ‖e (z₁ - z₂)‖ := (e.norm_map _).symm
      _ = ‖e z₁ - e z₂‖ := by rw [map_sub]
      _ = ‖(normalReferencePlane (N p)).orthogonalProjectionOnto (X₁ - X₂)‖ := by rw [hsub]
      _ ≤ ‖X₁ - X₂‖ := (normalReferencePlane (N p)).norm_orthogonalProjectionOnto_apply_le (X₁ - X₂)
  -- Orthogonal decomposition `X₁ - X₂ = P_V(X₁ - X₂) + ⟪X₁ - X₂, V⟫ • V`!
  have hdecomp : X₁ - X₂ = ((normalReferencePlane V).orthogonalProjectionOnto (X₁ - X₂) : E3) +
      ⟪X₁ - X₂, V⟫ • V := by
    rw [normalReferencePlane_projection hV]
    simp only [fixedNormalProjection, _root_.sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply, ContinuousLinearMap.toSpanSingleton_apply]
    rw [real_inner_comm]
    abel
  have hnorm_le : ‖X₁ - X₂‖ ≤ ‖((normalReferencePlane V).orthogonalProjectionOnto (X₁ - X₂) : E3)‖ +
      |⟪X₁ - X₂, V⟫| := by
    calc ‖X₁ - X₂‖
        = ‖((normalReferencePlane V).orthogonalProjectionOnto (X₁ - X₂) : E3) + ⟪X₁ - X₂, V⟫ • V‖ := by
            conv_lhs => rw [hdecomp]
      _ ≤ ‖((normalReferencePlane V).orthogonalProjectionOnto (X₁ - X₂) : E3)‖ + ‖⟪X₁ - X₂, V⟫ • V‖ :=
            norm_add_le _ _
      _ = ‖((normalReferencePlane V).orthogonalProjectionOnto (X₁ - X₂) : E3)‖ + |⟪X₁ - X₂, V⟫| := by
            rw [norm_smul, Real.norm_eq_abs, hV, mul_one]
  linarith

/-- Fixed disjoint approximating plaques from one pair of normal seeds cover all test points in every compact inner parameter set to arbitrarily small spatial error. -/
theorem prescribed_normal_seeds_retained_over_compact_plaque
    {s : PaperSurface} {N : s.carrier → E3}
    (hN_cont : Continuous N) (hN_unit : ∀ q, ‖N q‖ = 1)
    (hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) (hfiner : (l : Filter ℕ) ≤ atTop)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {y : E3} (hy : y ∈ L \ S) (P : ActualRegularLimitPatch s a l L y) :
    ∃ r_s B r_u:ℝ,0<r_s ∧ r_s≤1/4096 ∧ 0<B ∧ 0<r_u ∧
      ∀ z₁∈ball (0:ℂ) r_s,∀ (p₁ p₂:ℕ→s.carrier) (t:ℕ→ℝ),
      Tendsto (fun n=>a n • coordinateToEuclidean (s.position (p₁ n))) (l:Filter ℕ) (𝓝 (coordinateToEuclidean (P.position z₁))) →
      Tendsto t (l:Filter ℕ) (𝓝 0) → (∀ᶠ n in (l:Filter ℕ),
        a n • coordinateToEuclidean (s.position (p₂ n))=a n • coordinateToEuclidean (s.position (p₁ n))+t n • N (p₁ n)) →
      ∃ (S₁ S₂:ℕ→Set s.carrier),
        (∀ᶠ n in (l:Filter ℕ),
          ∃ (G₁:UniformTangentGraph (fun q=>a n • s.position q) N (p₁ n) B r_u)
            (G₂:UniformTangentGraph (fun q=>a n • s.position q) N (p₂ n) B r_u),
            S₁ n=G₁.parameter '' ball (0:normalReferencePlane (N (p₁ n))) (r_u/16) ∧
            S₂ n=G₂.parameter '' ball (0:normalReferencePlane (N (p₂ n))) (r_u/16) ∧
            (t n≠0 → Disjoint (G₁.parameter '' ball (0:normalReferencePlane (N (p₁ n))) r_u)
              (G₂.parameter '' ball (0:normalReferencePlane (N (p₂ n))) (r_u/8)))) ∧
        ∀ K:Set ℂ,IsCompact K → K⊆ball 0 r_s → ∀ ε>0,∀ᶠ n in (l:Filter ℕ),∀ z∈K,
          ∃ q₁∈S₁ n,∃ q₂∈S₂ n,dist (a n • coordinateToEuclidean (s.position q₁)) (coordinateToEuclidean (P.position z))<ε ∧
            dist (a n • coordinateToEuclidean (s.position q₂)) (coordinateToEuclidean (P.position z))<ε := by
  classical
  obtain ⟨V, hV_nhds, B₀, hB₀⟩ := regular y hy.2
  obtain ⟨R, hR_pos, hR_sub⟩ := Metric.mem_nhds_iff.mp hV_nhds
  let B : ℝ := max B₀ 1
  have hB_pos : 0 < B := by dsimp [B]; positivity
  let r_u : ℝ := min (R / 16) (1 / (64 * B))
  have hr_u_pos : 0 < r_u := by dsimp [r_u]; positivity
  have hr_u_R : 4 * r_u ≤ R / 4 := by
    have : r_u ≤ R / 16 := min_le_left _ _; linarith
  have hr_u_B : 4 * B * r_u ≤ 1 / 16 := by
    have h1 : r_u ≤ 1 / (64 * B) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 * B)
    have h3 : 4 * B * (1 / (64 * B)) = 1 / 16 := by field_simp; ring
    linarith
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (1 / 4096) := mem_ball_self (by norm_num)
  have hP_cont0 : ContinuousAt (fun z => coordinateToEuclidean (P.position z)) 0 :=
    coordinateToEuclidean.continuous.continuousAt.comp (P.analytic 0 h0).continuousAt
  have hN_P_cont0 : ContinuousAt (euclideanUnitChartNormal P.position) 0 :=
    (euclideanUnitChartNormal_contDiffAt (P.analytic 0 h0).contDiffAt (P.regular 0 h0)).continuousAt
  have hnotS : ∀ᶠ z in 𝓝 (0 : ℂ), coordinateToEuclidean (P.position z) ∉ S :=
    hP_cont0.preimage_mem_nhds (A.closedS.isOpen_compl.mem_nhds (by rw [P.center]; exact hy.2))
  have hnear_y : ∀ᶠ z in 𝓝 (0 : ℂ), dist (coordinateToEuclidean (P.position z)) y < r_u / 64 :=
    hP_cont0.eventually (show ∀ᶠ w in 𝓝 (coordinateToEuclidean (P.position 0)), dist w y < r_u / 64 by
      rw [P.center]; exact Metric.ball_mem_nhds y (by positivity))
  have hnear_N : ∀ᶠ z in 𝓝 (0 : ℂ),
      dist (euclideanUnitChartNormal P.position z) (euclideanUnitChartNormal P.position 0) < 1 / 32 :=
    hN_P_cont0.preimage_mem_nhds (ball_mem_nhds _ (by norm_num))
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (inter_mem (isOpen_ball.mem_nhds h0) hnotS) (inter_mem hnear_y hnear_N))
  let r_s : ℝ := min r₁ (1 / 4096)
  have hr_s_pos : 0 < r_s := lt_min hr₁_pos (by norm_num)
  have hr_s_le : r_s ≤ 1 / 4096 := min_le_right _ _
  have hr_s_sub : ball (0 : ℂ) r_s ⊆ ball (0 : ℂ) r₁ := ball_subset_ball (min_le_left _ _)
  have hreg_rs : ∀ z ∈ ball (0 : ℂ) r_s, coordinateToEuclidean (P.position z) ∈ L \ S := fun z hz =>
    ⟨P.in_limit z (hr₁_sub (hr_s_sub hz)).1.1, (hr₁_sub (hr_s_sub hz)).1.2⟩
  refine ⟨r_s,B,r_u,hr_s_pos,hr_s_le,hB_pos,hr_u_pos,?_⟩
  intro z₁ hz₁ p₁ p₂ t hp₁_lim ht_zero ht_ev
  let x₁ : E3 := coordinateToEuclidean (P.position z₁)
  have hp₂_lim : Tendsto (fun n => a n • coordinateToEuclidean (s.position (p₂ n))) (l : Filter ℕ) (𝓝 x₁) := by
    have h1 : Tendsto (fun n => a n • coordinateToEuclidean (s.position (p₁ n)) + t n • N (p₁ n))
        (l : Filter ℕ) (𝓝 (x₁ + 0)) := by
      refine hp₁_lim.add ?_
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
        (fun n => by rw [norm_smul, Real.norm_eq_abs, hN_unit (p₁ n), mul_one]) ?_)
      simpa using ht_zero.abs
    rw [add_zero] at h1
    exact h1.congr' (ht_ev.mono fun n hn => hn.symm)
  have hG_ev : ∀ᶠ n in (l : Filter ℕ),
      ∃ (G₁ : UniformTangentGraph (fun q => a n • s.position q) N (p₁ n) B r_u)
        (G₂ : UniformTangentGraph (fun q => a n • s.position q) N (p₂ n) B r_u),
        t n ≠ 0 → ∀ a₁ ∈ ball (0 : normalReferencePlane (N (p₁ n))) r_u,
          ∀ a₂ ∈ ball (0 : normalReferencePlane (N (p₂ n))) (r_u / 8),
            G₁.parameter a₁ ≠ G₂.parameter a₂ := by
    filter_upwards [hfiner hB₀, ht_ev,
      Metric.tendsto_nhds.mp hp₁_lim (r_u / 64) (by positivity),
      Metric.tendsto_nhds.mp hp₂_lim (r_u / 64) (by positivity),
      Metric.tendsto_nhds.mp ht_zero (r_u / 8) (by positivity)] with n hBn htn hp₁n hp₂n ht_sm
    let Y_n : s.carrier → Fin 3 → ℝ := fun q => a n • s.position q
    have hemb_n : IsClosedEmbedding Y_n :=
      (Homeomorph.smulOfNeZero (a n) (A.positive n).ne').isClosedEmbedding.comp s.closedEmbedding
    have hreg_n : ∀ q, RegularImmersionChart Y_n (chartAt ℂ q) := fun q => by
      simpa only [sub_zero] using regular_chart_positive_dilation (s.regular_charts q) (A.positive n) 0
    have hmin_n : ∀ q, coordinateMeanCurvature (Y_n ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0 := fun q => by
      simpa only [Y_n, Function.comp_def, sub_zero] using
        coordinate_minimal_dilation_translation (A.positive n).ne' 0 (s.minimal q)
    have hperp_n : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (Y_n ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0 := by
      intro q v
      have hfd : fderiv ℝ (Y_n ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) =
          a n • fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) :=
        (((s.regular_charts q ((chartAt ℂ q) q) ((chartAt ℂ q).map_source (mem_chart_source ℂ q))).1.differentiableAt
          (by simp)).hasFDerivAt.const_smul (a n)).fderiv
      rw [hfd, smul_apply, map_smul, real_inner_smul_left, hN_perp q v, mul_zero]
    have hx₁_y : dist x₁ y < r_u / 64 := (hr₁_sub (hr_s_sub hz₁)).2.1
    have hcurv_ball (p₀ : s.carrier) (hp₀ : dist (a n • coordinateToEuclidean (s.position p₀)) x₁ < r_u / 64) :
        ∀ q, dist (coordinateToEuclidean (Y_n q)) (coordinateToEuclidean (Y_n p₀)) ≤ R / 4 →
          surfaceCurvatureScale Y_n q ≤ B := by
      intro q hq
      have hqV : a n • coordinateToEuclidean (s.position q) ∈ V := by
        apply hR_sub
        have ht1 := dist_triangle (a n • coordinateToEuclidean (s.position q))
          (a n • coordinateToEuclidean (s.position p₀)) y
        have ht2 := dist_triangle (a n • coordinateToEuclidean (s.position p₀)) x₁ y
        have hq' : dist (a n • coordinateToEuclidean (s.position q))
            (a n • coordinateToEuclidean (s.position p₀)) ≤ R / 4 := by simpa only [Y_n, map_smul] using hq
        exact mem_ball.mpr (by linarith [hr_u_R])
      exact (hBn q hqV).trans (le_max_left B₀ 1)
    obtain ⟨G₁⟩ := minimal_curvature_ball_uniform_tangent_graph hemb_n hreg_n hmin_n
      hN_cont hN_unit hperp_n (p₁ n) hB_pos.le hr_u_pos hr_u_R (by linarith [hr_u_B]) (hcurv_ball (p₁ n) hp₁n)
    obtain ⟨G₂⟩ := minimal_curvature_ball_uniform_tangent_graph hemb_n hreg_n hmin_n
      hN_cont hN_unit hperp_n (p₂ n) hB_pos.le hr_u_pos hr_u_R (by linarith [hr_u_B]) (hcurv_ball (p₂ n) hp₂n)
    refine ⟨G₁,G₂,?_⟩
    intro nonzero
    have hnot_on : p₂ n ∉ G₁.parameter '' ball (0 : normalReferencePlane (N (p₁ n))) r_u :=
      normal_hit_not_on_sheet G₁ (hN_unit (p₁ n)) nonzero (by simpa only [Y_n, map_smul] using htn)
    have hclose : ‖coordinateToEuclidean (Y_n (p₂ n)) - coordinateToEuclidean (Y_n (p₁ n))‖ ≤ r_u / 8 := by
      have h1 : coordinateToEuclidean (Y_n (p₂ n)) - coordinateToEuclidean (Y_n (p₁ n)) = t n • N (p₁ n) := by
        simpa only [Y_n, map_smul, add_sub_cancel_left] using congrArg (fun v => v - a n • coordinateToEuclidean (s.position (p₁ n))) htn
      rw [h1, norm_smul, Real.norm_eq_abs, hN_unit (p₁ n), mul_one]
      rw [Real.dist_eq, sub_zero] at ht_sm; linarith
    have hdisj := (uniformTangentGraph_same_sheet_or_disjoint G₁ (G₂.restrict (r' := r_u / 8) (by linarith))
      hemb_n.isEmbedding hreg_n (hN_unit (p₁ n)) (by positivity : 0 < r_u / 8) hclose (by linarith)).resolve_right hnot_on
    exact hdisj
  have hG_ex : ∃ (S₁ S₂ : ℕ → Set s.carrier),
      ∀ᶠ n in (l : Filter ℕ),
        ∃ (G₁ : UniformTangentGraph (fun q => a n • s.position q) N (p₁ n) B r_u)
          (G₂ : UniformTangentGraph (fun q => a n • s.position q) N (p₂ n) B r_u),
          S₁ n = G₁.parameter '' ball (0 : normalReferencePlane (N (p₁ n))) (r_u / 16) ∧
          S₂ n = G₂.parameter '' ball (0 : normalReferencePlane (N (p₂ n))) (r_u / 16) ∧
          (t n ≠ 0 → Disjoint (G₁.parameter '' ball (0 : normalReferencePlane (N (p₁ n))) r_u)
            (G₂.parameter '' ball (0 : normalReferencePlane (N (p₂ n))) (r_u / 8))) := by
    let S₁ : ℕ → Set s.carrier := fun n =>
      if h : ∃ (G₁ : UniformTangentGraph (fun q => a n • s.position q) N (p₁ n) B r_u)
        (G₂ : UniformTangentGraph (fun q => a n • s.position q) N (p₂ n) B r_u),
        t n ≠ 0 → ∀ a₁ ∈ ball (0 : normalReferencePlane (N (p₁ n))) r_u,
          ∀ a₂ ∈ ball (0 : normalReferencePlane (N (p₂ n))) (r_u / 8),
            G₁.parameter a₁ ≠ G₂.parameter a₂
      then h.choose.parameter '' ball (0 : normalReferencePlane (N (p₁ n))) (r_u / 16) else ∅
    let S₂ : ℕ → Set s.carrier := fun n =>
      if h : ∃ (G₁ : UniformTangentGraph (fun q => a n • s.position q) N (p₁ n) B r_u)
        (G₂ : UniformTangentGraph (fun q => a n • s.position q) N (p₂ n) B r_u),
        t n ≠ 0 → ∀ a₁ ∈ ball (0 : normalReferencePlane (N (p₁ n))) r_u,
          ∀ a₂ ∈ ball (0 : normalReferencePlane (N (p₂ n))) (r_u / 8),
            G₁.parameter a₁ ≠ G₂.parameter a₂
      then h.choose_spec.choose.parameter '' ball (0 : normalReferencePlane (N (p₂ n))) (r_u / 16) else ∅
    refine ⟨S₁, S₂, ?_⟩
    filter_upwards [hG_ev] with n hn
    refine ⟨hn.choose, hn.choose_spec.choose, by simp only [S₁, hn, ↓reduceDIte], by simp only [S₂, hn, ↓reduceDIte], ?_⟩
    intro nonzero
    rw [Set.disjoint_left]
    rintro _ ⟨a₁, ha₁, rfl⟩ ⟨a₂, ha₂, hEq⟩
    exact hn.choose_spec.choose_spec nonzero a₁ ha₁ a₂ ha₂ hEq.symm
  obtain ⟨S₁, S₂, hS_ev⟩ := hG_ex
  let W : Set ℂ := {z ∈ ball (0 : ℂ) r_s |
    ∃ q₁ q₂ : ℕ → s.carrier,
      (∀ᶠ n in (l : Filter ℕ), q₁ n ∈ S₁ n ∧ q₂ n ∈ S₂ n) ∧
      Tendsto (fun n => a n • coordinateToEuclidean (s.position (q₁ n))) (l : Filter ℕ)
        (𝓝 (coordinateToEuclidean (P.position z))) ∧
      Tendsto (fun n => a n • coordinateToEuclidean (s.position (q₂ n))) (l : Filter ℕ)
        (𝓝 (coordinateToEuclidean (P.position z)))}
  have hz₁_W : z₁ ∈ W := by
    refine ⟨hz₁, p₁, p₂, ?_, hp₁_lim, hp₂_lim⟩
    filter_upwards [hS_ev] with n ⟨G₁, G₂, hS₁, hS₂, _⟩
    exact ⟨by rw [hS₁]; exact ⟨0, mem_ball_self (by positivity), G₁.center⟩,
           by rw [hS₂]; exact ⟨0, mem_ball_self (by positivity), G₂.center⟩⟩
  have hsheet_open (S_k : ℕ → Set s.carrier) (p_k : ℕ → s.carrier)
      (hp_k_lim : Tendsto (fun n => a n • coordinateToEuclidean (s.position (p_k n))) (l : Filter ℕ) (𝓝 x₁))
      (hSk_ev : ∀ᶠ n in (l : Filter ℕ),
        ∃ G : UniformTangentGraph (fun q => a n • s.position q) N (p_k n) B r_u,
          S_k n = G.parameter '' ball (0 : normalReferencePlane (N (p_k n))) (r_u / 16))
      {z : ℂ} (hz : z ∈ ball (0 : ℂ) r_s) (q : ℕ → s.carrier)
      (hq_in : ∀ᶠ n in (l : Filter ℕ), q n ∈ S_k n)
      (hq_lim : Tendsto (fun n => a n • coordinateToEuclidean (s.position (q n))) (l : Filter ℕ)
        (𝓝 (coordinateToEuclidean (P.position z)))) :
      ∃ δ > 0, ∀ w ∈ ball z δ ∩ ball (0 : ℂ) r_s,
        ∃ q' : ℕ → s.carrier, (∀ᶠ n in (l : Filter ℕ), q' n ∈ S_k n) ∧
          Tendsto (fun n => a n • coordinateToEuclidean (s.position (q' n))) (l : Filter ℕ)
            (𝓝 (coordinateToEuclidean (P.position w))) := by
    let x_z : E3 := coordinateToEuclidean (P.position z)
    have hxz_reg : x_z ∈ L \ S := hreg_rs z hz
    obtain ⟨Vz, hVz, Bz, hBz⟩ := regular x_z hxz_reg.2
    obtain ⟨Q, hQ0, hQcont⟩ := paper_regular_limit_patch_along_ultrafilter s l hfiner a A.positive q
      hq_lim hVz Bz hBz (hits x_z hxz_reg.1) outside
    have hsame : Q.position 0 = P.position z := surfaceCartesianEquiv.symm.injective Q.center
    obtain ⟨U_Q, U_P, hUQ_open, hUP_open, h0UQ, hzUP, hUQ_sub, hUP_sub, _, _, hEqImg⟩ :=
      Q.compatible A.positive P h0 (ball_subset_ball hr_s_le hz) hsame
        (isOpen_ball.mem_nhds h0) (isOpen_ball.mem_nhds hz)
    have hxz_x₁ : dist x_z x₁ < r_u / 32 := by
      have h1 : dist x_z y < r_u / 64 := (hr₁_sub (hr_s_sub hz)).2.1
      have h2 : dist x₁ y < r_u / 64 := (hr₁_sub (hr_s_sub hz₁)).2.1
      have htri := dist_triangle x_z y x₁; rw [dist_comm y x₁] at htri; linarith
    have hQ_near : ∀ᶠ ζ in 𝓝 (0 : ℂ), dist (coordinateToEuclidean (Q.position ζ)) x₁ < r_u / 24 :=
      (coordinateToEuclidean.continuous.continuousAt.comp (Q.analytic 0 h0).continuousAt).eventually
        (isOpen_ball.mem_nhds (by change dist (coordinateToEuclidean (Q.position 0)) x₁ < r_u / 24; rw [Q.center]; linarith))
    obtain ⟨ρ₁, hρ₁_pos, hρ₁_sub⟩ := Metric.mem_nhds_iff.mp
      (inter_mem (inter_mem (isOpen_ball.mem_nhds h0) (hUQ_open.mem_nhds h0UQ)) hQ_near)
    let ρ_Q : ℝ := ρ₁ / 2
    have hρQ_pos : 0 < ρ_Q := half_pos hρ₁_pos
    have hρQ_ball : closedBall (0 : ℂ) ρ_Q ⊆ ball (0 : ℂ) (1 / 4096) :=
      fun ζ hζ => (hρ₁_sub (closedBall_subset_ball (by dsimp [ρ_Q]; linarith) hζ)).1.1
    have hQ_in_Sk : ∀ᶠ n in (l : Filter ℕ), ∀ ζ ∈ ball (0 : ℂ) ρ_Q, Q.parameter n ζ ∈ S_k n := by
      have hQ_unif := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp Q.values
        (closedBall (0 : ℂ) ρ_Q) hρQ_ball (isCompact_closedBall (0 : ℂ) ρ_Q)
      rw [Metric.tendstoUniformlyOn_iff] at hQ_unif
      filter_upwards [hSk_ev, hq_in, hQ0, hQ_unif (r_u / 256) (by positivity),
        Metric.tendsto_nhds.mp hp_k_lim (r_u / 128) (by positivity)] with n ⟨G, hSG⟩ hqn hQ0n hQn hpk
      let K_n := normalReferencePlane (N (p_k n))
      let O_sheet : Set s.carrier := G.parameter '' ball (0 : K_n) (r_u / 16)
      let C_sheet : Set s.carrier := G.parameter '' closedBall (0 : K_n) (r_u / 16)
      have hemb_n : IsEmbedding (fun w => a n • s.position w) :=
        (Homeomorph.smulOfNeZero (a n) (A.positive n).ne').isEmbedding.comp s.closedEmbedding.isEmbedding
      have hreg_n : ∀ w, RegularImmersionChart (fun v => a n • s.position v) (chartAt ℂ w) := fun w => by
        simpa only [sub_zero] using regular_chart_positive_dilation (s.regular_charts w) (A.positive n) 0
      have hO_open : IsOpen O_sheet :=
        (G.restrict (r' := r_u / 16) (by linarith)).parameter_image_isOpen hemb_n hreg_n (hN_unit (p_k n))
      have hC_closed : IsClosed C_sheet := by
        let _ : T2Space s.carrier := s.closedEmbedding.isEmbedding.t2Space
        exact ((isCompact_closedBall (0 : K_n) (r_u / 16)).image_of_continuousOn
          (G.continuous.mono (closedBall_subset_ball (by linarith)))).isClosed
      have hQ_c : ContinuousOn (Q.parameter n) (ball (0 : ℂ) ρ_Q) :=
        (hQcont n).mono (ball_subset_closedBall.trans hρQ_ball)
      let A₁ : Set ℂ := ball (0 : ℂ) ρ_Q ∩ Q.parameter n ⁻¹' O_sheet
      let A₂ : Set ℂ := ball (0 : ℂ) ρ_Q ∩ Q.parameter n ⁻¹' C_sheetᶜ
      have hA₁_open : IsOpen A₁ := hQ_c.isOpen_inter_preimage isOpen_ball hO_open
      have hA₂_open : IsOpen A₂ := hQ_c.isOpen_inter_preimage isOpen_ball hC_closed.isOpen_compl
      have hcov : ball (0 : ℂ) ρ_Q ⊆ A₁ ∪ A₂ := by
        intro ζ hζ
        by_cases hC : Q.parameter n ζ ∈ C_sheet
        · left
          obtain ⟨u, huC, hu_eq⟩ := hC
          have hproj_u := G.projection u (closedBall_subset_ball (by linarith) huC)
          rw [hu_eq] at hproj_u
          have hu_norm : ‖u‖ < r_u / 16 := by
            rw [← hproj_u]
            have h1 := K_n.norm_orthogonalProjectionOnto_apply_le
              (coordinateToEuclidean (a n • s.position (Q.parameter n ζ)) -
                coordinateToEuclidean (a n • s.position (p_k n)))
            have h2 : dist (a n • coordinateToEuclidean (s.position (Q.parameter n ζ)))
                (coordinateToEuclidean (Q.position ζ)) < r_u / 128 := by
              have hd := hQn ζ (ball_subset_closedBall hζ)
              rw [dist_eq_norm] at hd ⊢
              have hsq : ‖coordinateToEuclidean (Q.position ζ - a n • s.position (Q.parameter n ζ))‖ ≤
                  2 * ‖Q.position ζ - a n • s.position (Q.parameter n ζ)‖ := by
                have h3 : ‖coordinateToEuclidean (Q.position ζ - a n • s.position (Q.parameter n ζ))‖ ^ 2 ≤
                    3 * ‖Q.position ζ - a n • s.position (Q.parameter n ζ)‖ ^ 2 := by
                  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
                  simp only [coordinateToEuclidean, star_trivial, dotProduct, Fin.sum_univ_three]
                  set v := Q.position ζ - a n • s.position (Q.parameter n ζ)
                  have c0 : |v 0| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v 0
                  have c1 : |v 1| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v 1
                  have c2 : |v 2| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v 2
                  have hsq0 : v 0 * v 0 ≤ ‖v‖ ^ 2 := by
                    rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) c0 2
                  have hsq1 : v 1 * v 1 ≤ ‖v‖ ^ 2 := by
                    rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) c1 2
                  have hsq2 : v 2 * v 2 ≤ ‖v‖ ^ 2 := by
                    rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) c2 2
                  change v 0 * v 0 + v 1 * v 1 + v 2 * v 2 ≤ 3 * ‖v‖ ^ 2
                  linarith
                apply le_of_sq_le_sq _ (by positivity)
                nlinarith [sq_nonneg ‖Q.position ζ - a n • s.position (Q.parameter n ζ)‖]
              rw [map_sub, map_smul, norm_sub_rev] at hsq
              linarith
            have h3 : dist (coordinateToEuclidean (Q.position ζ)) x₁ < r_u / 24 :=
              (hρ₁_sub (ball_subset_ball (by dsimp [ρ_Q]; linarith) hζ)).2
            have ht1 := dist_triangle (a n • coordinateToEuclidean (s.position (Q.parameter n ζ)))
              (coordinateToEuclidean (Q.position ζ)) (a n • coordinateToEuclidean (s.position (p_k n)))
            have ht2 := dist_triangle (coordinateToEuclidean (Q.position ζ)) x₁
              (a n • coordinateToEuclidean (s.position (p_k n)))
            rw [dist_comm x₁] at ht2
            have hd_eq : ‖coordinateToEuclidean (a n • s.position (Q.parameter n ζ)) -
                coordinateToEuclidean (a n • s.position (p_k n))‖ =
                dist (a n • coordinateToEuclidean (s.position (Q.parameter n ζ)))
                  (a n • coordinateToEuclidean (s.position (p_k n))) := by
              rw [map_smul, map_smul, dist_eq_norm]
            rw [hd_eq] at h1
            linarith
          exact ⟨hζ, u, mem_ball_zero_iff.mpr hu_norm, hu_eq⟩
        · exact Or.inr ⟨hζ, hC⟩
      have h0_in : (0 : ℂ) ∈ ball (0 : ℂ) ρ_Q ∩ A₁ := by
        refine ⟨mem_ball_self hρQ_pos, mem_ball_self hρQ_pos, ?_⟩
        change Q.parameter n 0 ∈ O_sheet
        rw [hQ0n]
        dsimp only [O_sheet]
        rw [← hSG]; exact hqn
      intro ζ hζ
      rw [hSG]
      by_contra hnot
      have hζA₂ : ζ ∈ ball (0 : ℂ) ρ_Q ∩ A₂ := by
        rcases hcov hζ with h1 | h2
        · exact absurd h1.2 hnot
        · exact ⟨hζ, h2⟩
      obtain ⟨ζ', _, h1, h2⟩ := (convex_ball (0 : ℂ) ρ_Q).isPreconnected A₁ A₂ hA₁_open hA₂_open
        hcov ⟨0, h0_in⟩ ⟨ζ, hζA₂⟩
      exact h2.2 (Set.image_mono ball_subset_closedBall h1.2)
    have hP_pre : ∀ᶠ w in 𝓝 z, w ∈ U_P ∧
        ∃ ζ ∈ ball (0 : ℂ) ρ_Q, Q.position ζ = P.position w := by
      obtain ⟨U_Q', U_P', hUQ'_o, hUP'_o, h0UQ', hzUP', hUQ'_sub, hUP'_sub, _, _, hEqImg'⟩ :=
        Q.compatible A.positive P h0 (ball_subset_ball hr_s_le hz) hsame
          (Metric.ball_mem_nhds (0 : ℂ) hρQ_pos) (hUP_open.mem_nhds hzUP)
      filter_upwards [hUP'_o.mem_nhds hzUP'] with w hw
      have hw_mem : P.position w ∈ Q.position '' U_Q' := hEqImg'.symm ▸ ⟨w, hw, rfl⟩
      obtain ⟨ζ, hζ, hζeq⟩ := hw_mem
      exact ⟨hUP'_sub hw, ζ, hUQ'_sub hζ, hζeq⟩
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hP_pre
    refine ⟨δ, hδ_pos, fun w hw => ?_⟩
    obtain ⟨_, ζ, hζ_ball, hζ_eq⟩ := hδ_sub hw.1
    refine ⟨fun n => Q.parameter n ζ, hQ_in_Sk.mono fun n hn => hn ζ hζ_ball, ?_⟩
    have hcv := (coordinateToEuclidean.continuous.continuousAt.tendsto).comp
      (Q.values.tendsto_at (hρQ_ball (ball_subset_closedBall hζ_ball)))
    rw [hζ_eq] at hcv
    exact hcv.congr (fun n => (map_smul coordinateToEuclidean (a n) (s.position (Q.parameter n ζ))).symm)
  have hW_open : IsOpen W := by
    rw [isOpen_iff_mem_nhds]
    intro z ⟨hz_rs, q₁, q₂, hq_in, hq₁_lim, hq₂_lim⟩
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hsheet_open S₁ p₁ hp₁_lim
      (hS_ev.mono fun n ⟨G₁, _, hS₁, _, _⟩ => ⟨G₁, hS₁⟩) hz_rs q₁ (hq_in.mono fun n hn => hn.1) hq₁_lim
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hsheet_open S₂ p₂ hp₂_lim
      (hS_ev.mono fun n ⟨_, G₂, _, hS₂, _⟩ => ⟨G₂, hS₂⟩) hz_rs q₂ (hq_in.mono fun n hn => hn.2) hq₂_lim
    refine Filter.mem_of_superset (inter_mem (ball_mem_nhds z (lt_min hδ₁_pos hδ₂_pos))
      (isOpen_ball.mem_nhds hz_rs)) (fun w ⟨hw_d, hw_rs⟩ => ?_)
    obtain ⟨q₁', hq₁'_in, hq₁'_lim⟩ := hδ₁ w ⟨ball_subset_ball (min_le_left _ _) hw_d, hw_rs⟩
    obtain ⟨q₂', hq₂'_in, hq₂'_lim⟩ := hδ₂ w ⟨ball_subset_ball (min_le_right _ _) hw_d, hw_rs⟩
    exact ⟨hw_rs, q₁', q₂', hq₁'_in.and hq₂'_in, hq₁'_lim, hq₂'_lim⟩
  have hW_closed : closure W ∩ ball (0 : ℂ) r_s ⊆ W := by
    intro z₀ ⟨hz₀_cl, hz₀_rs⟩
    let x₀ : E3 := coordinateToEuclidean (P.position z₀)
    have hx₀_x₁ : dist x₀ x₁ < r_u / 32 := by
      have h1 : dist x₀ y < r_u / 64 := (hr₁_sub (hr_s_sub hz₀_rs)).2.1
      have h2 : dist x₁ y < r_u / 64 := (hr₁_sub (hr_s_sub hz₁)).2.1
      have htri := dist_triangle x₀ y x₁; rw [dist_comm y x₁] at htri; linarith
    have hpick_sheet (S_k : ℕ → Set s.carrier) (p_k : ℕ → s.carrier)
        (hp_k_lim : Tendsto (fun n => a n • coordinateToEuclidean (s.position (p_k n))) (l : Filter ℕ) (𝓝 x₁))
        (hSk_ev : ∀ᶠ n in (l : Filter ℕ),
          ∃ G : UniformTangentGraph (fun q => a n • s.position q) N (p_k n) B r_u,
            S_k n = G.parameter '' ball (0 : normalReferencePlane (N (p_k n))) (r_u / 16))
        (hW_side : ∀ w ∈ W, ∃ r : ℕ → s.carrier, (∀ᶠ n in (l : Filter ℕ), r n ∈ S_k n) ∧
          Tendsto (fun n => a n • coordinateToEuclidean (s.position (r n))) (l : Filter ℕ)
            (𝓝 (coordinateToEuclidean (P.position w)))) :
        ∃ q : ℕ → s.carrier, (∀ᶠ n in (l : Filter ℕ), q n ∈ S_k n) ∧
          Tendsto (fun n => a n • coordinateToEuclidean (s.position (q n))) (l : Filter ℕ) (𝓝 x₀) := by
      have hproj_ex : ∀ᶠ n in (l : Filter ℕ),
          ∃ q ∈ S_k n, ∀ r ∈ S_k n,
            ‖a n • coordinateToEuclidean (s.position q) - a n • coordinateToEuclidean (s.position r)‖ ≤
              2 * ‖x₀ - a n • coordinateToEuclidean (s.position r)‖ := by
        filter_upwards [hSk_ev, Metric.tendsto_nhds.mp hp_k_lim (r_u / 64) (by positivity)] with n ⟨G, hSG⟩ hpk
        let K_n := normalReferencePlane (N (p_k n))
        let u₀ : K_n := K_n.orthogonalProjectionOnto
          (x₀ - a n • coordinateToEuclidean (s.position (p_k n)))
        have hu₀_in : u₀ ∈ ball (0 : K_n) (r_u / 16) := by
          rw [mem_ball_zero_iff]
          have h1 := K_n.norm_orthogonalProjectionOnto_apply_le (x₀ - a n • coordinateToEuclidean (s.position (p_k n)))
          have htri := dist_triangle x₀ x₁ (a n • coordinateToEuclidean (s.position (p_k n)))
          rw [dist_comm x₁] at htri
          rw [← dist_eq_norm] at h1
          linarith
        refine ⟨G.parameter u₀, by rw [hSG]; exact ⟨u₀, hu₀_in, rfl⟩, fun r hr => ?_⟩
        rw [hSG] at hr
        obtain ⟨u_r, hu_r, rfl⟩ := hr
        let Y_n : s.carrier → Fin 3 → ℝ := fun w => a n • s.position w
        have hemb_n : IsEmbedding Y_n :=
          (Homeomorph.smulOfNeZero (a n) (A.positive n).ne').isEmbedding.comp s.closedEmbedding.isEmbedding
        have hreg_n : ∀ w, RegularImmersionChart Y_n (chartAt ℂ w) := fun w => by
          simpa only [sub_zero] using regular_chart_positive_dilation (s.regular_charts w) (A.positive n) 0
        have hperp_n : ∀ w v, ⟪coordinateToEuclidean (fderiv ℝ (Y_n ∘ (chartAt ℂ w).symm) ((chartAt ℂ w) w) v), N w⟫ = 0 := by
          intro w v
          have hfd : fderiv ℝ (Y_n ∘ (chartAt ℂ w).symm) ((chartAt ℂ w) w) =
              a n • fderiv ℝ (s.position ∘ (chartAt ℂ w).symm) ((chartAt ℂ w) w) :=
            (((s.regular_charts w ((chartAt ℂ w) w) ((chartAt ℂ w).map_source (mem_chart_source ℂ w))).1.differentiableAt
              (by simp)).hasFDerivAt.const_smul (a n)).fderiv
          rw [hfd, smul_apply, map_smul, real_inner_smul_left, hN_perp w v, mul_zero]
        let e_n := normalReferencePlaneCoordinates (hN_unit (p_k n))
        have htilt : ‖N (p_k n) - (1 : ℝ) • N (p_k n)‖ + 4 * B * r_u ≤ 1 / 4 := by
          rw [one_smul, sub_self, norm_zero, zero_add]; linarith [hr_u_B]
        have hz₀_in : e_n.symm u₀ ∈ ball (0 : ℂ) r_u := by
          rw [mem_ball_zero_iff, e_n.symm.norm_map]; exact (mem_ball_zero_iff.mp hu₀_in).trans (by linarith)
        have hzr_in : e_n.symm u_r ∈ ball (0 : ℂ) r_u := by
          rw [mem_ball_zero_iff, e_n.symm.norm_map]; exact (mem_ball_zero_iff.mp hu_r).trans (by linarith)
        have hdist := plaque_tangent_graph_distance_le G (hN_unit (p_k n))
          hemb_n hreg_n hperp_n hB_pos.le (hN_unit (p_k n)) (Or.inl rfl) htilt hz₀_in hzr_in
        have hc1 : G.complexPosition (hN_unit (p_k n)) (e_n.symm u₀) =
            a n • coordinateToEuclidean (s.position (G.parameter u₀)) := by
          change coordinateToEuclidean (a n • s.position (G.parameter (e_n (e_n.symm u₀)))) = _
          rw [e_n.apply_symm_apply, map_smul]
        have hc2 : G.complexPosition (hN_unit (p_k n)) (e_n.symm u_r) =
            a n • coordinateToEuclidean (s.position (G.parameter u_r)) := by
          change coordinateToEuclidean (a n • s.position (G.parameter (e_n (e_n.symm u_r)))) = _
          rw [e_n.apply_symm_apply, map_smul]
        dsimp only at hdist
        rw [hc1, hc2] at hdist
        have hpr_eq : K_n.orthogonalProjectionOnto
            (a n • coordinateToEuclidean (s.position (G.parameter u₀)) -
              a n • coordinateToEuclidean (s.position (G.parameter u_r))) =
            K_n.orthogonalProjectionOnto (x₀ - a n • coordinateToEuclidean (s.position (G.parameter u_r))) := by
          have hp0 := G.projection u₀ (ball_subset_ball (by linarith) hu₀_in)
          have hsplit1 : a n • coordinateToEuclidean (s.position (G.parameter u₀)) -
              a n • coordinateToEuclidean (s.position (G.parameter u_r)) =
              (coordinateToEuclidean (Y_n (G.parameter u₀)) - coordinateToEuclidean (Y_n (p_k n))) -
              (a n • coordinateToEuclidean (s.position (G.parameter u_r)) - a n • coordinateToEuclidean (s.position (p_k n))) := by
            simp only [Y_n, map_smul]; abel
          have hsplit2 : x₀ - a n • coordinateToEuclidean (s.position (G.parameter u_r)) =
              (x₀ - a n • coordinateToEuclidean (s.position (p_k n))) -
              (a n • coordinateToEuclidean (s.position (G.parameter u_r)) - a n • coordinateToEuclidean (s.position (p_k n))) := by
            abel
          conv_lhs => rw [hsplit1, map_sub, hp0]
          conv_rhs => rw [hsplit2, map_sub]
        have hproj_le : ‖(K_n.orthogonalProjectionOnto
            (a n • coordinateToEuclidean (s.position (G.parameter u₀)) -
              a n • coordinateToEuclidean (s.position (G.parameter u_r))) : E3)‖ ≤
            ‖x₀ - a n • coordinateToEuclidean (s.position (G.parameter u_r))‖ := by
          rw [hpr_eq]
          exact K_n.norm_orthogonalProjectionOnto_apply_le _
        exact hdist.trans (mul_le_mul_of_nonneg_left hproj_le (by norm_num))
      have hq_ex : ∃ q : ℕ → s.carrier, ∀ᶠ n in (l : Filter ℕ),
          q n ∈ S_k n ∧ ∀ r ∈ S_k n,
            ‖a n • coordinateToEuclidean (s.position (q n)) - a n • coordinateToEuclidean (s.position r)‖ ≤
              2 * ‖x₀ - a n • coordinateToEuclidean (s.position r)‖ := by
        let pick (n : ℕ) : s.carrier :=
          if h : ∃ q ∈ S_k n, ∀ r ∈ S_k n,
            ‖a n • coordinateToEuclidean (s.position q) - a n • coordinateToEuclidean (s.position r)‖ ≤
              2 * ‖x₀ - a n • coordinateToEuclidean (s.position r)‖
          then h.choose else p_k n
        refine ⟨pick, ?_⟩
        filter_upwards [hproj_ex] with n hn
        simpa only [pick, hn, ↓reduceDIte] using hn.choose_spec
      obtain ⟨q, hq_ev⟩ := hq_ex
      refine ⟨q, hq_ev.mono fun n hn => hn.1, ?_⟩
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hP_cont := coordinateToEuclidean.continuous.continuousAt.comp
        (P.analytic z₀ (ball_subset_ball hr_s_le hz₀_rs)).continuousAt
      have hnear_W := (Metric.mem_closure_iff.mp hz₀_cl)
      obtain ⟨δ, hδ_pos, hδ_P⟩ := Metric.mem_nhds_iff.mp
        (hP_cont.preimage_mem_nhds (ball_mem_nhds x₀ (by positivity : 0 < ε / 6)))
      obtain ⟨w, hw_W, hw_d⟩ := hnear_W δ hδ_pos
      have hPw_d : dist (coordinateToEuclidean (P.position w)) x₀ < ε / 6 :=
        mem_ball.mp (hδ_P (mem_ball.mpr (by rwa [dist_comm])))
      obtain ⟨r, hr_in, hr_lim⟩ := hW_side w hw_W
      filter_upwards [hq_ev, hr_in, Metric.tendsto_nhds.mp hr_lim (ε / 6) (by positivity)] with n hqn hrn hr_d
      have hrx₀ : ‖x₀ - a n • coordinateToEuclidean (s.position (r n))‖ < ε / 3 := by
        rw [← dist_eq_norm, dist_comm]
        have htri := dist_triangle (a n • coordinateToEuclidean (s.position (r n)))
          (coordinateToEuclidean (P.position w)) x₀
        linarith
      have hqr := hqn.2 (r n) hrn
      rw [dist_eq_norm]
      have htri := norm_sub_le_norm_sub_add_norm_sub (a n • coordinateToEuclidean (s.position (q n)))
        (a n • coordinateToEuclidean (s.position (r n))) x₀
      rw [norm_sub_rev (a n • coordinateToEuclidean (s.position (r n))) x₀] at htri
      linarith
    obtain ⟨q₁, hq₁_in, hq₁_lim⟩ := hpick_sheet S₁ p₁ hp₁_lim
      (hS_ev.mono fun n ⟨G₁, _, hS₁, _, _⟩ => ⟨G₁, hS₁⟩)
      (fun w ⟨_, r₁, _, hr, hr₁, _⟩ => ⟨r₁, hr.mono fun n hn => hn.1, hr₁⟩)
    obtain ⟨q₂, hq₂_in, hq₂_lim⟩ := hpick_sheet S₂ p₂ hp₂_lim
      (hS_ev.mono fun n ⟨_, G₂, _, hS₂, _⟩ => ⟨G₂, hS₂⟩)
      (fun w ⟨_, _, r₂, hr, _, hr₂⟩ => ⟨r₂, hr.mono fun n hn => hn.2, hr₂⟩)
    exact ⟨hz₀_rs, q₁, q₂, hq₁_in.and hq₂_in, hq₁_lim, hq₂_lim⟩
  have all : ball (0:ℂ) r_s⊆W:=(convex_ball (0 : ℂ) r_s).isPreconnected.subset_of_closure_inter_subset
    hW_open ⟨z₁,hz₁,hz₁_W⟩ hW_closed
  refine ⟨S₁,S₂,hS_ev,?_⟩
  intro K compact sub ε ep
  let F:=coordinateToEuclidean ∘ P.position
  let X:=fun (n:ℕ) (q:s.carrier)=>a n • coordinateToEuclidean (s.position q)
  have ck:IsCompact (F '' K):=compact.image_of_continuousOn
    (fun z hz=>(coordinateToEuclidean.continuous.continuousAt.comp (P.analytic z (ball_subset_ball hr_s_le (sub hz))).continuousAt).continuousWithinAt)
  have h1 (y:E3) (hy:y∈F '' K):∃ q:ℕ→s.carrier,(∀ᶠ i in (l:Filter ℕ),q i∈S₁ i) ∧ Tendsto (fun i=>X i (q i)) (l:Filter ℕ) (𝓝 y):=by
    obtain ⟨z,hz,rfl⟩:=hy
    obtain ⟨_,q,_,mem,cc,_⟩:=all (sub hz)
    exact ⟨q,mem.mono (fun _ v=>v.1),cc⟩
  have h2 (y:E3) (hy:y∈F '' K):∃ q:ℕ→s.carrier,(∀ᶠ i in (l:Filter ℕ),q i∈S₂ i) ∧ Tendsto (fun i=>X i (q i)) (l:Filter ℕ) (𝓝 y):=by
    obtain ⟨z,hz,rfl⟩:=hy
    obtain ⟨_,_,q,mem,_,cc⟩:=all (sub hz)
    exact ⟨q,mem.mono (fun _ v=>v.2),cc⟩
  filter_upwards [compact_uniform_physical_hits X S₁ ck h1 ε ep,compact_uniform_physical_hits X S₂ ck h2 ε ep] with n g h z hz
  obtain ⟨q₁,sq₁,cq₁⟩:=g (F z) (mem_image_of_mem _ hz)
  obtain ⟨q₂,sq₂,cq₂⟩:=h (F z) (mem_image_of_mem _ hz)
  exact ⟨q₁,sq₁,q₂,sq₂,cq₁,cq₂⟩

/-- Prescribed distinct normal seeds produce disjoint uniform physical graphs. -/
theorem prescribed_double_sheets_retained_over_compact_plaque
    {s : PaperSurface} {N : s.carrier → E3}
    (hN_cont : Continuous N) (hN_unit : ∀ q, ‖N q‖ = 1)
    (hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) (hfiner : (l : Filter ℕ) ≤ atTop)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {y : E3} (hy : y ∈ L \ S) (P : ActualRegularLimitPatch s a l L y) :
    ∃ r_s B r_u:ℝ,0<r_s ∧ r_s≤1/4096 ∧ 0<B ∧ 0<r_u ∧
      ∀ z₁∈ball (0:ℂ) r_s,∀ (p₁ p₂:ℕ→s.carrier) (t:ℕ→ℝ),
      Tendsto (fun n=>a n • coordinateToEuclidean (s.position (p₁ n))) (l:Filter ℕ) (𝓝 (coordinateToEuclidean (P.position z₁))) →
      Tendsto t (l:Filter ℕ) (𝓝 0) → (∀ᶠ n in (l:Filter ℕ),t n≠0 ∧
        a n • coordinateToEuclidean (s.position (p₂ n))=a n • coordinateToEuclidean (s.position (p₁ n))+t n • N (p₁ n)) →
      ∃ (S₁ S₂:ℕ→Set s.carrier),
        (∀ᶠ n in (l:Filter ℕ),
          ∃ (G₁:UniformTangentGraph (fun q=>a n • s.position q) N (p₁ n) B r_u)
            (G₂:UniformTangentGraph (fun q=>a n • s.position q) N (p₂ n) B r_u),
            S₁ n=G₁.parameter '' ball (0:normalReferencePlane (N (p₁ n))) (r_u/16) ∧
            S₂ n=G₂.parameter '' ball (0:normalReferencePlane (N (p₂ n))) (r_u/16) ∧
            Disjoint (G₁.parameter '' ball (0:normalReferencePlane (N (p₁ n))) r_u)
              (G₂.parameter '' ball (0:normalReferencePlane (N (p₂ n))) (r_u/8))) ∧
        ∀ K:Set ℂ,IsCompact K → K⊆ball 0 r_s → ∀ ε>0,∀ᶠ n in (l:Filter ℕ),∀ z∈K,
          ∃ q₁∈S₁ n,∃ q₂∈S₂ n,dist (a n • coordinateToEuclidean (s.position q₁)) (coordinateToEuclidean (P.position z))<ε ∧
            dist (a n • coordinateToEuclidean (s.position q₂)) (coordinateToEuclidean (P.position z))<ε := by
  obtain ⟨r,B,t,rp,rs,bp,tp,window⟩:=prescribed_normal_seeds_retained_over_compact_plaque hN_cont hN_unit hN_perp A hfiner regular hits outside hy P
  refine ⟨r,B,t,rp,rs,bp,tp,?_⟩
  intro z hz p₁ p₂ gap approaches small normal
  obtain ⟨S₁,S₂,graphs,close⟩:=window z hz p₁ p₂ gap approaches small (normal.mono (fun _ h=>h.2))
  refine ⟨S₁,S₂,?_,close⟩
  filter_upwards [graphs,normal] with n data atSeed
  obtain ⟨G₁,G₂,one,two,sep⟩:=data
  exact ⟨G₁,G₂,one,two,sep atSeed.1⟩

/-- A single arbitrarily prescribed seed sequence approaching the regular plaque also extends over its fixed inner disk. -/
theorem prescribed_single_sheet_retained_over_compact_plaque
    {s : PaperSurface} {N : s.carrier → E3}
    (hN_cont : Continuous N) (hN_unit : ∀ q, ‖N q‖ = 1)
    (hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) (hfiner : (l : Filter ℕ) ≤ atTop)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {y : E3} (hy : y ∈ L \ S) (P : ActualRegularLimitPatch s a l L y) :
    ∃ r B t:ℝ,0<r ∧ r≤1/4096 ∧ 0<B ∧ 0<t ∧
      ∀ z∈ball (0:ℂ) r,∀ p:ℕ→s.carrier,
        Tendsto (fun n=>a n • coordinateToEuclidean (s.position (p n))) (l:Filter ℕ) (𝓝 (coordinateToEuclidean (P.position z))) →
        ∃ C:ℕ→Set s.carrier,
          (∀ᶠ n in (l:Filter ℕ),∃ G:UniformTangentGraph (fun q=>a n • s.position q) N (p n) B t,
            C n=G.parameter '' ball (0:normalReferencePlane (N (p n))) (t/16)) ∧
          ∀ K:Set ℂ,IsCompact K → K⊆ball 0 r → ∀ ε>0,∀ᶠ n in (l:Filter ℕ),∀ w∈K,
            ∃ q∈C n,dist (a n • coordinateToEuclidean (s.position q)) (coordinateToEuclidean (P.position w))<ε := by
  obtain ⟨r,B,t,rp,rs,bp,tp,window⟩:=prescribed_normal_seeds_retained_over_compact_plaque hN_cont hN_unit hN_perp A hfiner regular hits outside hy P
  refine ⟨r,B,t,rp,rs,bp,tp,?_⟩
  intro z hz p approaches
  obtain ⟨C,_,graphs,near⟩:=window z hz p p (fun _=>0) approaches tendsto_const_nhds (by simp)
  refine ⟨C,graphs.mono (fun _ h=>⟨h.choose,h.choose_spec.choose_spec.1⟩),?_⟩
  intro K ck sub ε ep
  filter_upwards [near K ck sub ε ep] with n hits₀ w hw
  obtain ⟨q,q1,_,_,dq,_⟩:=hits₀ w hw
  exact ⟨q,q1,dq⟩

/-- Existence form when the two initial seeds have not yet been named. -/
theorem actual_double_sheet_retained_over_compact_plaque
    {s : PaperSurface} {N : s.carrier → E3}
    (hN_cont : Continuous N) (hN_unit : ∀ q, ‖N q‖ = 1)
    (hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) (hfiner : (l : Filter ℕ) ≤ atTop)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {y : E3} (hy : y ∈ L \ S) (P : ActualRegularLimitPatch s a l L y) :
    ∃ r_s:ℝ,0<r_s ∧ r_s≤1/4096 ∧
      ∀ z₁∈ball (0:ℂ) r_s, HasDoubleNormalSheets s N a l S L (coordinateToEuclidean (P.position z₁)) →
      ∃ (B r_u:ℝ) (p₁ p₂:ℕ→s.carrier) (S₁ S₂:ℕ→Set s.carrier),0<B ∧ 0<r_u ∧
        (∀ᶠ n in (l:Filter ℕ),
          ∃ (G₁:UniformTangentGraph (fun q=>a n • s.position q) N (p₁ n) B r_u)
            (G₂:UniformTangentGraph (fun q=>a n • s.position q) N (p₂ n) B r_u),
            S₁ n=G₁.parameter '' ball (0:normalReferencePlane (N (p₁ n))) (r_u/16) ∧
            S₂ n=G₂.parameter '' ball (0:normalReferencePlane (N (p₂ n))) (r_u/16) ∧
            Disjoint (G₁.parameter '' ball (0:normalReferencePlane (N (p₁ n))) r_u)
              (G₂.parameter '' ball (0:normalReferencePlane (N (p₂ n))) (r_u/8))) ∧
        ∀ K:Set ℂ,IsCompact K → K⊆ball 0 r_s → ∀ ε>0,∀ᶠ n in (l:Filter ℕ),∀ z∈K,
          ∃ q₁∈S₁ n,∃ q₂∈S₂ n,dist (a n • coordinateToEuclidean (s.position q₁)) (coordinateToEuclidean (P.position z))<ε ∧
            dist (a n • coordinateToEuclidean (s.position q₂)) (coordinateToEuclidean (P.position z))<ε := by
  obtain ⟨r,B,t,rp,rs,bp,tp,window⟩:=prescribed_double_sheets_retained_over_compact_plaque hN_cont hN_unit hN_perp A hfiner regular hits outside hy P
  refine ⟨r,rp,rs,?_⟩
  intro z hz hd
  obtain ⟨_,p₁,p₂,gap,approaches,small,normal⟩:=hd
  obtain ⟨S₁,S₂,graphs,close⟩:=window z hz p₁ p₂ gap approaches small normal
  exact ⟨B,t,p₁,p₂,S₁,S₂,bp,tp,graphs,close⟩

end TwoAxisHelicoid.Paper
