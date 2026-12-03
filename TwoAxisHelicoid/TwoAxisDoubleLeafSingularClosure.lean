import TwoAxisHelicoid.TwoAxisPlanarLeafDiscreteSlice
import TwoAxisHelicoid.PaperGeometricDoubleLeafCurvatureConsequences
import TwoAxisHelicoid.PaperAffineFlatLeafDoubleBarrier

/-!
# Track A2-9i-2: Double-Leaf Singular Closure & Planar Barrier Glue

Lean glue module combining:
- `TwoAxisPlanarLeafDiscreteSlice` (`flat_leaf_fills_plane_and_discrete_singularity`,
  `flat_leaf_isFlatBlowdownPlane_of_subset_plane`, `flat_blowdown_plane_meets_S`),
- `PaperGeometricDoubleLeafCurvatureConsequences` (`physical_double_has_finite_intrinsic_singular_end`),
- `PaperLeafPlanarCurvatureGerm` (`flat_curvature_germ_yields_global_affine_plane`),
- `PaperAffineHalfspaceDoubleLeafPlane` (`double_leaf_single_accumulation_affine_halfspace_planar`),
- `PaperAffineFlatLeafDoubleBarrier` (`physical_double_leaf_planar_if_flat_leaf_through_singular_center`)

to prove unconditionally (pure `[propext, Classical.choice, Quot.sound]`):
1. **`double_leaf_closure_meets_S`**:
   NO physically double-sheeted regular blowdown leaf `A.leaf x` can have `closure (A.leaf x) ∩ S = ∅`!
2. **`double_leaf_single_accumulation_halfspace_isFlatBlowdownPlane`**:
   ANY physically double-sheeted leaf `A.leaf x` with `closure (A.leaf x) ∩ S ⊆ {o}` lying in a closed
   halfspace `{y | ⟪y - o, n⟫ ≥ 0}` fills an entire punctured plane and satisfies `IsFlatBlowdownPlane`.
3. **`double_leaf_single_accumulation_flat_barrier_isFlatBlowdownPlane`**:
   ANY physically double-sheeted leaf `A.leaf x` with `closure (A.leaf x) ∩ S ⊆ {o}` where a flat
   blowdown plane passes through `o` fills an entire punctured plane and satisfies `IsFlatBlowdownPlane`.
4. **`double_leaf_single_accumulation_flat_barrier_parallel`**:
   Under the same hypotheses, `A.leaf x` is PARALLEL to the barrier plane (`IsFlatBlowdownPlane A n ⟪x, n⟫`)!
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

namespace TwoAxisHelicoid.Paper
open TwoAxisHelicoid
open Complex Set Function Metric Filter Topology InnerProductSpace Matrix Manifold
open scoped Topology ContDiff Manifold RealInnerProductSpace

private lemma plane_dense_of_isolated_nz_9i2 {n₀ : E3} (hn₀ : ‖n₀‖ = 1) {c₀ : ℝ}
    {U : Set E3}
    (hiso : ∀ z ∈ ({y : E3 | ⟪y, n₀⟫ = c₀} \ U) \ {(0 : E3)},
      ∃ ρ > 0, ({y : E3 | ⟪y, n₀⟫ = c₀} ∩ ball z ρ) \ {z} ⊆ U)
    {z : E3} (hzP : ⟪z, n₀⟫ = c₀) :
    z ∈ closure U := by
  let P : Set E3 := {y : E3 | ⟪y, n₀⟫ = c₀}
  obtain ⟨T, hT_orth, _, hT2⟩ := exists_orthogonal_frame_sending_normal_to_e3 hn₀
  let e_a : E3 := coordinateToEuclidean (T.symm ![1, 0, 0])
  have hea_norm : ‖e_a‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← real_inner_self_eq_norm_sq, inner_eq_dot]
    have h1 := hT_orth (T.symm ![1, 0, 0]) (T.symm ![1, 0, 0])
    rw [T.apply_symm_apply] at h1
    rw [one_pow]
    change (T.symm ![1, 0, 0]) ⬝ᵥ (T.symm ![1, 0, 0]) = 1
    rw [← h1]; simp [dotProduct, Fin.sum_univ_three]
  have hea_orth : ⟪e_a, n₀⟫ = 0 := by
    rw [← hT2 e_a]; change T (T.symm ![1, 0, 0]) 2 = 0; rw [T.apply_symm_apply]; rfl
  rw [Metric.mem_closure_iff]
  intro ε hε
  by_cases hzU : z ∈ U
  · exact ⟨z, hzU, by simp [hε]⟩
  · let t₁ : ℝ := ε / 2
    have ht₁_pos : 0 < t₁ := half_pos hε
    let y₁ : E3 := if z + t₁ • e_a ≠ 0 then z + t₁ • e_a else z - t₁ • e_a
    have hy₁_ne0 : y₁ ≠ 0 := by
      dsimp only [y₁]
      split_ifs with h1
      · exact h1
      · push Not at h1
        intro h2
        have hdiff : (2 * t₁) • e_a = 0 := by
          have : (z + t₁ • e_a) - (z - t₁ • e_a) = 0 := by rw [h1, h2, sub_self]
          have h3 : (z + t₁ • e_a) - (z - t₁ • e_a) = (2 * t₁) • e_a := by module
          rw [← h3]; exact this
        have he_ne : e_a ≠ 0 := by intro h0; rw [h0, norm_zero] at hea_norm; norm_num at hea_norm
        have h2t : 2 * t₁ = 0 := (smul_eq_zero.mp hdiff).resolve_right he_ne
        linarith
    have hy₁_P : y₁ ∈ P := by
      dsimp only [y₁]
      split_ifs
      · change ⟪z + t₁ • e_a, n₀⟫ = c₀
        rw [inner_add_left, real_inner_smul_left, hea_orth, mul_zero, add_zero]; exact hzP
      · change ⟪z - t₁ • e_a, n₀⟫ = c₀
        rw [inner_sub_left, real_inner_smul_left, hea_orth, mul_zero, sub_zero]; exact hzP
    have hy₁_dist : dist z y₁ = t₁ := by
      dsimp only [y₁]
      split_ifs
      · rw [dist_eq_norm, show z - (z + t₁ • e_a) = -(t₁ • e_a) by abel,
          norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos ht₁_pos, hea_norm, mul_one]
      · rw [dist_eq_norm, show z - (z - t₁ • e_a) = t₁ • e_a by abel,
          norm_smul, Real.norm_eq_abs, abs_of_pos ht₁_pos, hea_norm, mul_one]
    by_cases hy₁U : y₁ ∈ U
    · exact ⟨y₁, hy₁U, by rw [hy₁_dist]; dsimp [t₁]; linarith⟩
    · obtain ⟨ρ, hρ_pos, hρ_sub⟩ := hiso y₁ ⟨⟨hy₁_P, hy₁U⟩, hy₁_ne0⟩
      let t₂ : ℝ := min (ρ / 2) (ε / 4)
      have ht₂_pos : 0 < t₂ := lt_min (half_pos hρ_pos) (by positivity)
      let y₂ : E3 := y₁ + t₂ • e_a
      have hy₂_P : y₂ ∈ P := by
        change ⟪y₁ + t₂ • e_a, n₀⟫ = c₀
        rw [inner_add_left, real_inner_smul_left, hea_orth, mul_zero, add_zero]; exact hy₁_P
      have hy₂_dist1 : dist y₂ y₁ = t₂ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos ht₂_pos, hea_norm, mul_one]
      have hy₂_U : y₂ ∈ U := hρ_sub ⟨⟨hy₂_P, mem_ball.mpr (by
        rw [hy₂_dist1]; exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hρ_pos))⟩, fun heq => by
        rw [heq, dist_self] at hy₂_dist1; linarith⟩
      refine ⟨y₂, hy₂_U, ?_⟩
      have htri := dist_triangle z y₁ y₂
      rw [dist_comm y₁ y₂, hy₂_dist1, hy₁_dist] at htri
      have ht₂_le : t₂ ≤ ε / 4 := min_le_right _ _
      dsimp only [t₁] at htri
      linarith

/-- Every physically double-sheeted regular blowdown leaf `A.leaf x` of a two-axis `PaperSurface`
must accumulate on the singular set `S` (i.e. `(closure (A.leaf x) ∩ S).Nonempty`). -/
theorem double_leaf_closure_meets_S
    (cm : OneSidedEmbeddedMinimalDiskEstimate) (cm2 : TwoNearSheetsCurvatureEstimate)
    (s : PaperSurface)
    (horizontal : ∀ t : ℝ, (![t, 0, 0] : Fin 3 → ℝ) ∈ range s.position)
    (vertical : ∀ t : ℝ, (![0, 0, t] : Fin 3 → ℝ) ∈ range s.position)
    {N : s.carrier → E3} (hN_cont : Continuous N) (hN_unit : ∀ q, ‖N q‖ = 1)
    (hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    (a : ℕ → ℝ) (shrinks : Tendsto a atTop (𝓝 0))
    {l : Ultrafilter ℕ} (hfiner : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    (hno_x2 : ∀ t : ℝ, t ≠ 0 → coordinateToEuclidean ![0, t, 0] ∉ S)
    {x : E3} (hx : x ∈ L \ S) (hdouble : HasDoubleNormalSheets s N a l S L x) :
    (closure (A.leaf x) ∩ S).Nonempty := by
  let _ := A.intrinsicLeafTopology hx
  let _ := A.intrinsicLeafChartedSpace hx
  let _ := A.intrinsicLeaf_isManifold hx
  let _ := A.intrinsicLeaf_hausdorff hx
  let _ := A.intrinsicLeaf_pathConnected hx
  let p₀ : IntrinsicBlowdownLeaf A x := ⟨x, A.mem_leaf_self x⟩
  let Y := IntrinsicBlowdownLeaf.cartesian A (x := x)
  by_cases hflat_all : ∀ q : IntrinsicBlowdownLeaf A x, surfaceCurvatureScale Y q = 0
  · obtain ⟨n_vec, d, hn_dot, hplane⟩ :=
      A.flat_curvature_germ_yields_global_affine_plane hx p₀ (Filter.Eventually.of_forall hflat_all)
    let n₀ : E3 := coordinateToEuclidean n_vec
    have hn₀_norm : ‖n₀‖ = 1 := by
      apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      rw [← real_inner_self_eq_norm_sq, inner_eq_dot, one_pow]
      exact hn_dot
    have hsub : A.leaf x ⊆ {y : E3 | ⟪y, n₀⟫ = d} := by
      intro y hy
      change ⟪y, n₀⟫ = d
      rw [real_inner_comm, inner_eq_dot]
      exact hplane y hy
    have hxd : ⟪x, n₀⟫ = d := hsub (A.mem_leaf_self x)
    obtain ⟨hleaf_eq, _, hflat⟩ :=
      flat_leaf_isFlatBlowdownPlane_of_subset_plane cm s hN_cont hN_unit hN_perp
        a shrinks hfiner A blowup regular hits outside hx hn₀_norm hsub
    have horth : ∀ y ∈ A.leaf x, ∀ v ∈ A.tangentPlane y, ⟪coordinateToEuclidean v, n₀⟫ = 0 :=
      hflat.2.2.2 x hx hxd
    obtain ⟨hiso, _, _, _⟩ :=
      flat_leaf_fills_plane_and_discrete_singularity cm s hN_cont hN_unit hN_perp
        a shrinks hfiner A blowup regular hits outside hx hn₀_norm horth
    obtain ⟨z, hzS, hzP⟩ :=
      flat_blowdown_plane_meets_S cm cm2 s horizontal vertical a shrinks hfiner A
        blowup regular hits outside hno_x2 hflat
    refine ⟨z, ?_, hzS⟩
    rw [hxd] at hiso
    exact plane_dense_of_isolated_nz_9i2 hn₀_norm hiso hzP
  · push Not at hflat_all
    obtain ⟨q, hq_ne⟩ := hflat_all
    have hq_nn : 0 ≤ surfaceCurvatureScale Y q := by
      dsimp only [surfaceCurvatureScale]
      exact Real.sqrt_nonneg _
    have hq_pos : 0 < surfaceCurvatureScale Y q := lt_of_le_of_ne hq_nn (Ne.symm hq_ne)
    let C_st : ℝ := max (12 * universalStableCurvatureConstant) 0 + 1
    have hC_pos : 0 < C_st := by dsimp [C_st]; linarith [le_max_right (12 * universalStableCurvatureConstant) 0]
    let R : ℝ := C_st / surfaceCurvatureScale Y q
    have hR_pos : 0 < R := div_pos hC_pos hq_pos
    have hR_gt : 12 * universalStableCurvatureConstant < R * surfaceCurvatureScale Y q := by
      have hmul : R * surfaceCurvatureScale Y q = C_st := div_mul_cancel₀ C_st hq_pos.ne'
      rw [hmul]
      dsimp [C_st]
      linarith [le_max_left (12 * universalStableCurvatureConstant) 0]
    obtain ⟨z, hzS, u, _, _, hu_lim, _⟩ :=
      A.physical_double_has_finite_intrinsic_singular_end hN_cont hN_unit hN_perp hfiner
        regular hits outside hx p₀ hdouble q R hR_pos hR_gt
    exact ⟨z, mem_closure_of_tendsto hu_lim (Eventually.of_forall fun n => (u n).mem_leaf), hzS⟩

/-- Any physically double leaf with single singular accumulation `closure (A.leaf x) ∩ S ⊆ {o}`
lying in a closed halfspace `{y | ⟪y - o, n⟫ ≥ 0}` fills a complete punctured plane
and yields `IsFlatBlowdownPlane A n ⟪x, n⟫`. -/
theorem double_leaf_single_accumulation_halfspace_isFlatBlowdownPlane
    (cm : OneSidedEmbeddedMinimalDiskEstimate) (s : PaperSurface)
    {N : s.carrier → E3} (hN_cont : Continuous N) (hN_unit : ∀ q, ‖N q‖ = 1)
    (hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    (a : ℕ → ℝ) (shrinks : Tendsto a atTop (𝓝 0))
    {l : Ultrafilter ℕ} (hfiner : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {x o n : E3} (hx : x ∈ L \ S) (hdouble : HasDoubleNormalSheets s N a l S L x)
    (habsent : o ∉ A.leaf x) (honly : closure (A.leaf x) ∩ S ⊆ {o})
    (hn : ‖n‖ = 1) (hside : ∀ y ∈ A.leaf x, 0 ≤ ⟪y - o, n⟫) :
    A.leaf x = {y : E3 | ⟪y, n⟫ = ⟪x, n⟫} \ S ∧
    (S ∩ {y : E3 | ⟪y, n⟫ = ⟪x, n⟫}).Countable ∧
    IsFlatBlowdownPlane A n ⟪x, n⟫ := by
  let p₀ : IntrinsicBlowdownLeaf A x := ⟨x, A.mem_leaf_self x⟩
  let T : E3 →L[ℝ] ℝ := innerSL ℝ n
  have hT_norm : ‖T‖ ≤ 1 := by simp [T, innerSL_apply_norm, hn]
  have hT_nn : ∀ q : IntrinsicBlowdownLeaf A x, 0 ≤ T (q.position - o) := by
    intro q
    change 0 ≤ ⟪n, q.position - o⟫
    rw [real_inner_comm]
    exact hside q.position q.mem_leaf
  obtain ⟨d, _, hsub_d⟩ :=
    A.double_leaf_single_accumulation_affine_halfspace_planar hN_cont hN_unit hN_perp hfiner
      regular hits outside hx p₀ hdouble o habsent honly T hT_norm hT_nn
  have hsub : A.leaf x ⊆ {y : E3 | ⟪y, n⟫ = d + ⟪o, n⟫} := by
    intro y hy
    have h1 : ⟪n, y - o⟫ = d := hsub_d hy
    rw [real_inner_comm, inner_sub_left] at h1
    change ⟪y, n⟫ = d + ⟪o, n⟫
    linarith
  have hcx : ⟪x, n⟫ = d + ⟪o, n⟫ := hsub (A.mem_leaf_self x)
  rw [hcx]
  exact flat_leaf_isFlatBlowdownPlane_of_subset_plane cm s hN_cont hN_unit hN_perp
    a shrinks hfiner A blowup regular hits outside hx hn hsub

/-- Any physically double leaf with single singular accumulation `closure (A.leaf x) ∩ S ⊆ {o}`
for which some flat blowdown plane `IsFlatBlowdownPlane A n c` passes through `o`
is itself a flat blowdown plane! -/
theorem double_leaf_single_accumulation_flat_barrier_isFlatBlowdownPlane
    (cm : OneSidedEmbeddedMinimalDiskEstimate) (s : PaperSurface)
    {N : s.carrier → E3} (hN_cont : Continuous N) (hN_unit : ∀ q, ‖N q‖ = 1)
    (hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    (a : ℕ → ℝ) (shrinks : Tendsto a atTop (𝓝 0))
    {l : Ultrafilter ℕ} (hfiner : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {x o n : E3} {c : ℝ} (hx : x ∈ L \ S) (hdouble : HasDoubleNormalSheets s N a l S L x)
    (habsent : o ∉ A.leaf x) (honly : closure (A.leaf x) ∩ S ⊆ {o})
    (hflat_o : IsFlatBlowdownPlane A n c) (ho_on : ⟪o, n⟫ = c) :
    ∃ m : E3, ‖m‖ = 1 ∧
      A.leaf x = {y : E3 | ⟪y, m⟫ = ⟪x, m⟫} \ S ∧
      (S ∩ {y : E3 | ⟪y, m⟫ = ⟪x, m⟫}).Countable ∧
      IsFlatBlowdownPlane A m ⟪x, m⟫ := by
  let p₀ : IntrinsicBlowdownLeaf A x := ⟨x, A.mem_leaf_self x⟩
  obtain ⟨q, hq_reg, hq_plane⟩ := hflat_o.2.2.1
  have hq_orth : ∀ y ∈ A.leaf q, ∀ v ∈ A.tangentPlane y, ⟪coordinateToEuclidean v, n⟫ = 0 :=
    hflat_o.2.2.2 q hq_reg hq_plane
  obtain ⟨_, _, hSP_count, _⟩ :=
    flat_leaf_fills_plane_and_discrete_singularity cm s hN_cont hN_unit hN_perp
      a shrinks hfiner A blowup regular hits outside hq_reg hflat_o.1 hq_orth
  obtain ⟨m, hm_norm, hm_orth⟩ :=
    A.physical_double_leaf_planar_if_flat_leaf_through_singular_center hN_cont hN_unit hN_perp
      hfiner regular hits outside hx p₀ hdouble o habsent honly hq_reg hflat_o.1
      (hq_plane.trans ho_on.symm) hSP_count hq_orth
  obtain ⟨_, hleaf_eq, hSm_count, hflat_m⟩ :=
    flat_leaf_fills_plane_and_discrete_singularity cm s hN_cont hN_unit hN_perp
      a shrinks hfiner A blowup regular hits outside hx hm_norm hm_orth
  exact ⟨m, hm_norm, hleaf_eq, hSm_count, hflat_m⟩

/-- Moreover, any physically double leaf `A.leaf x` with `closure (A.leaf x) ∩ S ⊆ {o}` where a
flat blowdown plane `IsFlatBlowdownPlane A n c` passes through `o` MUST be **parallel** to that plane! -/
theorem double_leaf_single_accumulation_flat_barrier_parallel
    (cm : OneSidedEmbeddedMinimalDiskEstimate) (s : PaperSurface)
    {N : s.carrier → E3} (hN_cont : Continuous N) (hN_unit : ∀ q, ‖N q‖ = 1)
    (hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    (a : ℕ → ℝ) (shrinks : Tendsto a atTop (𝓝 0))
    {l : Ultrafilter ℕ} (hfiner : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {x o n : E3} {c : ℝ} (hx : x ∈ L \ S) (hdouble : HasDoubleNormalSheets s N a l S L x)
    (habsent : o ∉ A.leaf x) (honly : closure (A.leaf x) ∩ S ⊆ {o})
    (hflat_o : IsFlatBlowdownPlane A n c) (ho_on : ⟪o, n⟫ = c) :
    A.leaf x = {y : E3 | ⟪y, n⟫ = ⟪x, n⟫} \ S ∧
    IsFlatBlowdownPlane A n ⟪x, n⟫ := by
  obtain ⟨m, hm_norm, hleaf_m, _, hflat_m⟩ :=
    double_leaf_single_accumulation_flat_barrier_isFlatBlowdownPlane cm s hN_cont hN_unit hN_perp
      a shrinks hfiner A blowup regular hits outside hx hdouble habsent honly hflat_o ho_on
  -- If `m` is not parallel to `n`, then `{⟪y, m⟫ = ⟪x, m⟫}` meets `{⟪y, n⟫ = c}` in an entire line!
  -- Every point of that line except possibly countably many points of `S` belongs to BOTH leaves!
  have hcol : m = n ∨ m = -n := by
    by_contra hnot
    push Not at hnot
    obtain ⟨q, hq_reg, hq_plane⟩ := hflat_o.2.2.1
    have hq_orth : ∀ y ∈ A.leaf q, ∀ v ∈ A.tangentPlane y, ⟪coordinateToEuclidean v, n⟫ = 0 :=
      hflat_o.2.2.2 q hq_reg hq_plane
    obtain ⟨hiso_q, hleaf_q, _, _⟩ :=
      flat_leaf_fills_plane_and_discrete_singularity cm s hN_cont hN_unit hN_perp
        a shrinks hfiner A blowup regular hits outside hq_reg hflat_o.1 hq_orth
    -- Build a direction `d` orthogonal to BOTH `n` and `m`, and a basepoint `p_line` on both planes
    let α : ℝ := ⟪m, n⟫
    have hα_sq_lt : α ^ 2 < 1 := by
      have hcs := abs_real_inner_le_norm m n
      rw [hm_norm, hflat_o.1, mul_one] at hcs
      have hle : α ^ 2 ≤ 1 := by nlinarith [abs_le.mp hcs]
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact hlt
      · exfalso
        have hcases : α = 1 ∨ α = -1 := sq_eq_one_iff.mp heq
        have hα' : ⟪n, m⟫ = α := real_inner_comm m n
        rcases hcases with h1 | hneg1
        · have hsub : ‖m - n‖ ^ 2 = 0 := by
            rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
              real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hm_norm, hflat_o.1, hα']
            change 1 ^ 2 - α - (α - 1 ^ 2) = 0
            linarith
          exact hnot.1 (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsub)))
        · have hadd : ‖m + n‖ ^ 2 = 0 := by
            rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
              real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hm_norm, hflat_o.1, hα']
            change 1 ^ 2 + α + (α + 1 ^ 2) = 0
            linarith
          exact hnot.2 (eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp hadd)))
    have hden_pos : 0 < 1 - α ^ 2 := by linarith
    let p_line : E3 := ((⟪x, m⟫ - α * c) / (1 - α ^ 2)) • m + ((c - α * ⟪x, m⟫) / (1 - α ^ 2)) • n
    have hp_m : ⟪p_line, m⟫ = ⟪x, m⟫ := by
      dsimp only [p_line]
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hm_norm, real_inner_comm m n]
      change (⟪x, m⟫ - α * c) / (1 - α ^ 2) * 1 ^ 2 + (c - α * ⟪x, m⟫) / (1 - α ^ 2) * α = ⟪x, m⟫
      field_simp [hden_pos.ne']; ring
    have hp_n : ⟪p_line, n⟫ = c := by
      dsimp only [p_line]
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hflat_o.1]
      change (⟪x, m⟫ - α * c) / (1 - α ^ 2) * α + (c - α * ⟪x, m⟫) / (1 - α ^ 2) * 1 ^ 2 = c
      field_simp [hden_pos.ne']; ring
    -- Build a nonzero vector `d_dir` orthogonal to BOTH `n` and `m`
    obtain ⟨T, hT_orth, _, hT2⟩ := exists_orthogonal_frame_sending_normal_to_e3 hflat_o.1
    let e_a : E3 := coordinateToEuclidean (T.symm ![1, 0, 0])
    let e_b : E3 := coordinateToEuclidean (T.symm ![0, 1, 0])
    have hea_n : ⟪e_a, n⟫ = 0 := by
      rw [← hT2 e_a]; change T (T.symm ![1, 0, 0]) 2 = 0; rw [T.apply_symm_apply]; rfl
    have heb_n : ⟪e_b, n⟫ = 0 := by
      rw [← hT2 e_b]; change T (T.symm ![0, 1, 0]) 2 = 0; rw [T.apply_symm_apply]; rfl
    let d_dir : E3 := ⟪e_b, m⟫ • e_a - ⟪e_a, m⟫ • e_b
    have hd_n : ⟪d_dir, n⟫ = 0 := by
      dsimp only [d_dir]; rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, hea_n, heb_n]; ring
    have hd_m : ⟪d_dir, m⟫ = 0 := by
      dsimp only [d_dir]; rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left]; ring
    have hd_ne0 : d_dir ≠ 0 := by
      intro hd0
      have hdot_a : T d_dir.ofLp 0 = 0 := by rw [hd0]; simp
      have hdot_b : T d_dir.ofLp 1 = 0 := by rw [hd0]; simp
      have hma : ⟪e_b, m⟫ = 0 := by
        dsimp only [d_dir, e_a, e_b] at hdot_a
        rw [WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.ofLp_smul, map_sub, map_smul, map_smul] at hdot_a
        change (⟪coordinateToEuclidean (T.symm ![0, 1, 0]), m⟫ • T (T.symm ![1, 0, 0]) -
          ⟪coordinateToEuclidean (T.symm ![1, 0, 0]), m⟫ • T (T.symm ![0, 1, 0])) 0 = 0 at hdot_a
        rw [T.apply_symm_apply, T.apply_symm_apply] at hdot_a
        have hdot_a' : ⟪coordinateToEuclidean (T.symm ![0, 1, 0]), m⟫ = 0 := by
          simpa [coordinateToEuclidean] using hdot_a
        exact hdot_a'
      have hmb : ⟪e_a, m⟫ = 0 := by
        dsimp only [d_dir, e_a, e_b] at hdot_b
        rw [WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.ofLp_smul, map_sub, map_smul, map_smul] at hdot_b
        change (⟪coordinateToEuclidean (T.symm ![0, 1, 0]), m⟫ • T (T.symm ![1, 0, 0]) -
          ⟪coordinateToEuclidean (T.symm ![1, 0, 0]), m⟫ • T (T.symm ![0, 1, 0])) 1 = 0 at hdot_b
        rw [T.apply_symm_apply, T.apply_symm_apply] at hdot_b
        have hdot_b' : ⟪coordinateToEuclidean (T.symm ![1, 0, 0]), m⟫ = 0 := by
          simpa [coordinateToEuclidean] using hdot_b
        exact hdot_b'
      have hTm0 : T m.ofLp 0 = 0 := by
        have h1 := hT_orth (T.symm ![1, 0, 0]) m.ofLp
        rw [T.apply_symm_apply] at h1
        have h2 : ⟪e_a, m⟫ = (T.symm ![1, 0, 0]) ⬝ᵥ m.ofLp := inner_eq_dot _ _
        rw [hmb, ← h1] at h2
        simpa [dotProduct, Fin.sum_univ_three] using h2.symm
      have hTm1 : T m.ofLp 1 = 0 := by
        have h1 := hT_orth (T.symm ![0, 1, 0]) m.ofLp
        rw [T.apply_symm_apply] at h1
        have h2 : ⟪e_b, m⟫ = (T.symm ![0, 1, 0]) ⬝ᵥ m.ofLp := inner_eq_dot _ _
        rw [hma, ← h1] at h2
        simpa [dotProduct, Fin.sum_univ_three] using h2.symm
      have hTm2 : T m.ofLp 2 = α := hT2 m
      have hmnorm : 1 = α ^ 2 := by
        have h1 : ‖m‖ ^ 2 = T m.ofLp ⬝ᵥ T m.ofLp := by
          rw [← real_inner_self_eq_norm_sq, inner_eq_dot, hT_orth]
        rw [hm_norm, one_pow] at h1
        rw [h1]
        simp [dotProduct, Fin.sum_univ_three, hTm0, hTm1, hTm2, sq]
      linarith
    -- Pick a point on the intersection line avoiding `0` and `o`: then either it's not in `S` or isolated!
    have hex_pt : ∃ z : E3, ⟪z, m⟫ = ⟪x, m⟫ ∧ ⟪z, n⟫ = c ∧ z ∉ S := by
      -- Since `A.leaf x` has `closure (A.leaf x) ∩ S ⊆ {o}`, ANY point `z ∈ P_m \ {o}` cannot be in `S`!
      -- Wait: `hleaf_m : A.leaf x = P_m \ S`, and `P_m ⊆ closure (A.leaf x)` by `plane_dense_of_isolated_nz_9i2`!
      -- So EVERY `z ∈ P_m ∩ S` lies in `closure (A.leaf x) ∩ S ⊆ {o}`, i.e. `P_m ∩ S ⊆ {o}`!
      have horth_x : ∀ y ∈ A.leaf x, ∀ v ∈ A.tangentPlane y, ⟪coordinateToEuclidean v, m⟫ = 0 :=
        hflat_m.2.2.2 x hx rfl
      obtain ⟨hiso_x, _, _, _⟩ :=
        flat_leaf_fills_plane_and_discrete_singularity cm s hN_cont hN_unit hN_perp
          a shrinks hfiner A blowup regular hits outside hx hm_norm horth_x
      let t_pick : ℝ := if p_line = o then 1 else 0
      let z : E3 := p_line + t_pick • d_dir
      have hz_m : ⟪z, m⟫ = ⟪x, m⟫ := by
        dsimp only [z]; rw [inner_add_left, real_inner_smul_left, hd_m, mul_zero, add_zero]; exact hp_m
      have hz_n : ⟪z, n⟫ = c := by
        dsimp only [z]; rw [inner_add_left, real_inner_smul_left, hd_n, mul_zero, add_zero]; exact hp_n
      have hz_ne_o : z ≠ o := by
        dsimp only [z, t_pick]
        split_ifs with hpo
        · rw [hpo, one_smul]; intro heq; exact hd_ne0 (add_left_cancel (heq.trans (add_zero o).symm))
        · simpa using hpo
      have hz_cl : z ∈ closure (A.leaf x) := plane_dense_of_isolated_nz_9i2 hm_norm hiso_x hz_m
      have hz_notS : z ∉ S := fun hzS => hz_ne_o (mem_singleton_iff.mp (honly ⟨hz_cl, hzS⟩))
      exact ⟨z, hz_m, hz_n, hz_notS⟩
    obtain ⟨z, hz_m, hz_n, hz_notS⟩ := hex_pt
    have hz_lx : z ∈ A.leaf x := by rw [hleaf_m]; exact ⟨hz_m, hz_notS⟩
    have hz_lq : z ∈ A.leaf q := by rw [hleaf_q, hq_plane]; exact ⟨hz_n, hz_notS⟩
    have hleaf_eq : A.leaf x = A.leaf q := by
      rcases A.leaf_eq_or_disjoint x q with heq | hdisj
      · exact heq
      · exact (Set.disjoint_left.mp hdisj hz_lx hz_lq).elim
    -- Now `A.leaf x = A.leaf q`! Take `w_dir = m - α • n ∈ n⊥` with `⟪w_dir, m⟫ = 1 - α² > 0`!
    let w_dir : E3 := m - α • n
    have hw_n : ⟪w_dir, n⟫ = 0 := by
      dsimp only [w_dir]; rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hflat_o.1]
      change α - α * 1 ^ 2 = 0; ring
    have hw_m : ⟪w_dir, m⟫ = 1 - α ^ 2 := by
      have hα' : ⟪n, m⟫ = α := real_inner_comm m n
      dsimp only [w_dir]; rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hm_norm, hα']
      ring
    obtain ⟨W_q, hWq_open, hWq_eq⟩ := A.leaf_open_in_plane_of_constant_normal hq_reg hflat_o.1 hq_orth
    have hz_Wq : z ∈ W_q := by
      have hz' := hz_lq; rw [hWq_eq] at hz'; exact hz'.1
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp hWq_open z hz_Wq
    have hw_ne : w_dir ≠ 0 := by
      intro h0; rw [h0, inner_zero_left] at hw_m; linarith
    have hw_norm_pos : 0 < ‖w_dir‖ := norm_pos_iff.mpr hw_ne
    let t_w : ℝ := ρ / (2 * ‖w_dir‖)
    have htw_pos : 0 < t_w := by positivity
    let z' : E3 := z + t_w • w_dir
    have hz'_n : ⟪z', n⟫ = ⟪q, n⟫ := by
      dsimp only [z']; rw [inner_add_left, real_inner_smul_left, hw_n, mul_zero, add_zero, hz_n, hq_plane]
    have hz'_Wq : z' ∈ W_q := hρ_sub (mem_ball.mpr (by
      rw [dist_eq_norm, show z' - z = t_w • w_dir by dsimp [z']; abel, norm_smul, Real.norm_eq_abs,
        abs_of_pos htw_pos]
      have hsimp : ρ / (2 * ‖w_dir‖) * ‖w_dir‖ = ρ / 2 := by field_simp [hw_norm_pos.ne']
      dsimp only [t_w]; linarith))
    have hz'_lq : z' ∈ A.leaf q := by rw [hWq_eq]; exact ⟨hz'_Wq, hz'_n⟩
    have hz'_lx : z' ∈ A.leaf x := hleaf_eq ▸ hz'_lq
    have hz'_m : ⟪z', m⟫ = ⟪x, m⟫ := (hleaf_m ▸ hz'_lx).1
    dsimp only [z'] at hz'_m
    rw [inner_add_left, real_inner_smul_left, hz_m, hw_m] at hz'_m
    have hprod : t_w * (1 - α ^ 2) = 0 := by linarith
    exact (mul_pos htw_pos hden_pos).ne' hprod
  rcases hcol with rfl | rfl
  · exact ⟨hleaf_m, hflat_m⟩
  · have hflat_neg := flat_plane_neg_normal A hflat_m
    rw [neg_neg, inner_neg_right, neg_neg] at hflat_neg
    refine ⟨?_, hflat_neg⟩
    rw [hleaf_m]
    ext y; simp [inner_neg_right]

end TwoAxisHelicoid.Paper
