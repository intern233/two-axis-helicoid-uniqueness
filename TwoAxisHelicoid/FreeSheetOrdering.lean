import TwoAxisHelicoid.UpperBallEmpty

/-!
# CM II Lemma 2.15: nearby points of `V_B` with the same orientation lie on one sheet

`V_B` is the set of points `p` whose normal segment `(Y p, Y p + ρ ν(p))` misses the surface,
where `ν(p) = ε N p` (`ε = ±1`) is the normal of the chosen orientation.

`free_points_same_orientation_same_sheet`: if `p, p' ∈ V_B` are close (`|Y p' - Y p| ≤ d₀`) and
have nearly the same orientation (`|ν(p') - ν(p)| ≤ δ ≤ 1/2`), then `p'` lies on the
curvature-scale sheet of `p`.

Otherwise the sheets are disjoint (the "same sheet or disjoint sheets" dichotomy). Write both
sheets as graphs over the tangent plane of `p` and of `p'`
(`uniformTangentGraph_same_surface_sheet_separation`).
* Over `T_p`, the sheet of `p'` meets the normal line of `p` at a point `A` of height
  `|u₂(0)| ≤ 3 d₀ < ρ`. As `p ∈ V_B`, `A` lies below `p`: `ε u₂(0) < 0`.
* Over `T_{p'}`, the sheet of `p` meets the normal line of `p'` at a point `B` with
  `Y p' = B + L ν(p')`, `L > 0`, as `p' ∈ V_B`.
Let `h(x) = ⟪x - Y p, N p⟫ - u₁(x̄)` be the height above the sheet of `p` (`x̄` the horizontal
coordinate, `u₁` the graph function of the sheet of `p`). Then `ε h(A) = ε u₂(0) < 0`, while
`h(B) = 0` and, as `ν(p') ≈ ν(p)` and `|∇u₁| ≤ 1/2`, `ε h(Y p') ≥ L (7/8 - δ/2) > 0`. Along the
segment from `p'` to the parameter of `A` in the sheet of `p'`, `h` vanishes somewhere
(intermediate value theorem). That point is on both sheets, a contradiction.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Metric Filter Topology Complex Function
open scoped Topology ContDiff RealInnerProductSpace

/-- A plane functional with `L 1² + L I² ≤ 1/4` has norm at most `1/2`. -/
theorem plane_functional_norm_le_half (L : ℂ →L[ℝ] ℝ) (h : L 1 ^ 2 + L I ^ 2 ≤ 1 / 4) :
    ‖L‖ ≤ 1 / 2 := by
  refine ContinuousLinearMap.opNorm_le_bound L (by norm_num) fun d => ?_
  have hd : L d = d.re * L 1 + d.im * L I := by
    have e : d = d.re • (1 : ℂ) + d.im • I := by
      rw [Complex.real_smul, Complex.real_smul, mul_one]
      exact (Complex.re_add_im d).symm
    conv_lhs => rw [e]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hnorm : ‖d‖ ^ 2 = d.re ^ 2 + d.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hsq : (L d) ^ 2 ≤ (1 / 2 * ‖d‖) ^ 2 := by
    rw [hd, mul_pow, hnorm]
    nlinarith [sq_nonneg (d.re * L I - d.im * L 1),
      mul_le_mul_of_nonneg_left h (add_nonneg (sq_nonneg d.re) (sq_nonneg d.im))]
  have habs := sq_le_sq.mp hsq
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2 * ‖d‖)] at habs
  rw [Real.norm_eq_abs]
  exact habs

private theorem freeSheet_toEuclidean_injective : Injective coordinateToEuclidean := by
  intro a b h
  have := congrArg surfaceCartesianEquiv h
  rwa [surfaceCartesian_toEuclidean, surfaceCartesian_toEuclidean] at this

/-- The height of `x` above the graph `u` over the plane normal to `n` through `x₀`. -/
def sheetHeight (x₀ n : SurfaceEuclideanSpace) (unit : ‖n‖ = 1) (u : ℂ → ℝ)
    (x : SurfaceEuclideanSpace) : ℝ :=
  ⟪x - x₀, n⟫ - u ((normalReferencePlaneCoordinates unit).symm
    ((normalReferencePlane n).orthogonalProjectionOnto (x - x₀)))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ}
  {N : M → SurfaceEuclideanSpace}

omit [TopologicalSpace M] [ChartedSpace ℂ M] in
/-- A point of the surface on the normal line of a free point lies below it. -/
theorem free_point_normal_line_below {p m : M} {ρ ε u : ℝ} (hε : ε = 1 ∨ ε = -1)
    (free : ∀ s ∈ Ioo 0 ρ, ∀ m : M,
      coordinateToEuclidean (Y m) ≠ coordinateToEuclidean (Y p) + s • (ε • N p))
    (hm : coordinateToEuclidean (Y m) = coordinateToEuclidean (Y p) + u • N p)
    (hu : u ≠ 0) (hρ : |u| < ρ) : ε * u < 0 := by
  have hε2 : ε * ε = 1 := by rcases hε with h | h <;> rw [h] <;> norm_num
  have hεne : ε ≠ 0 := by rcases hε with h | h <;> rw [h] <;> norm_num
  by_contra hge
  have pos : 0 < ε * u := lt_of_le_of_ne (not_lt.mp hge) (mul_ne_zero hεne hu).symm
  have le : ε * u ≤ |u| := by
    rcases hε with he | he <;> rw [he] <;> linarith [le_abs_self u, neg_abs_le u]
  refine free (ε * u) ⟨pos, by linarith⟩ m ?_
  rw [hm, smul_smul, show ε * u * ε = u by linear_combination u * hε2]

/-- **The segment from `p'` to `A` in the sheet of `p'` crosses the sheet of `p`.** -/
theorem sheet_height_crossing {p p' : M} {B r d₀ ε : ℝ}
    (g₁ : UniformTangentGraph Y N p B r) (G' : UniformTangentGraph Y N p' B r)
    (embedded : IsEmbedding Y) (unitp : ‖N p‖ = 1) {u₁ : ℂ → ℝ}
    (graph : ∀ z ∈ ball (0 : ℂ) (r / 6),
      coordinateToEuclidean (Y (g₁.complexParameter unitp z)) = coordinateToEuclidean (Y p) +
        (normalReferencePlaneCoordinates unitp z : SurfaceEuclideanSpace) + u₁ z • N p)
    (cont : ∀ z ∈ ball (0 : ℂ) (r / 6), ContinuousAt u₁ z)
    (close : ‖coordinateToEuclidean (Y p') - coordinateToEuclidean (Y p)‖ ≤ d₀)
    (hd₀r : 102 * d₀ < r) {bA : normalReferencePlane (N p')} (hbA : ‖bA‖ ≤ 4 * d₀)
    (start : 0 < ε * sheetHeight (coordinateToEuclidean (Y p)) (N p) unitp u₁
      (coordinateToEuclidean (Y p')))
    (finish : ε * sheetHeight (coordinateToEuclidean (Y p)) (N p) unitp u₁
      (coordinateToEuclidean (Y (G'.parameter bA))) < 0) :
    ∃ a ∈ ball (0 : normalReferencePlane (N p')) r,
      ∃ b ∈ ball (0 : normalReferencePlane (N p)) r, G'.parameter a = g₁.parameter b := by
  have d₀nn : 0 ≤ d₀ := le_trans (norm_nonneg _) close
  obtain ⟨K, hK⟩ : ∃ K : SurfaceEuclideanSpace → ℂ, K = fun x =>
      (normalReferencePlaneCoordinates unitp).symm
        ((normalReferencePlane (N p)).orthogonalProjectionOnto
          (x - coordinateToEuclidean (Y p))) := ⟨_, rfl⟩
  have Kcont : Continuous K := by
    rw [hK]
    exact (normalReferencePlaneCoordinates unitp).symm.continuous.comp
      ((normalReferencePlane (N p)).orthogonalProjectionOnto.continuous.comp
        (continuous_id.sub continuous_const))
  have Knorm : ∀ x, ‖K x‖ ≤ ‖x - coordinateToEuclidean (Y p)‖ := by
    intro x
    rw [hK]
    simp only [LinearIsometryEquiv.norm_map]
    exact (normalReferencePlane (N p)).norm_orthogonalProjectionOnto_apply_le _
  have heightEq : ∀ x, sheetHeight (coordinateToEuclidean (Y p)) (N p) unitp u₁ x =
      ⟪x - coordinateToEuclidean (Y p), N p⟫ - u₁ (K x) := by
    intro x
    rw [hK]
    rfl
  obtain ⟨path, hpath⟩ : ∃ f : ℝ → SurfaceEuclideanSpace,
      f = fun t => coordinateToEuclidean (Y (G'.parameter (t • bA))) := ⟨_, rfl⟩
  have tball : ∀ t ∈ Icc (0 : ℝ) 1, t • bA ∈ ball (0 : normalReferencePlane (N p')) r := by
    intro t ht
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht.1]
    calc t * ‖bA‖ ≤ 1 * ‖bA‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
      _ < r := by linarith
  have zball : ∀ t ∈ Icc (0 : ℝ) 1, K (path t) ∈ ball (0 : ℂ) (r / 6) := by
    intro t ht
    rw [mem_ball_zero_iff]
    have travel := G'.travel (t • bA) (tball t ht)
    rw [dist_eq_norm] at travel
    have tb : ‖t • bA‖ ≤ ‖bA‖ := by
      rw [norm_smul, Real.norm_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    have pt : path t = coordinateToEuclidean (Y (G'.parameter (t • bA))) := by rw [hpath]
    calc ‖K (path t)‖ ≤ ‖path t - coordinateToEuclidean (Y p)‖ := Knorm _
      _ = ‖(path t - coordinateToEuclidean (Y p')) +
          (coordinateToEuclidean (Y p') - coordinateToEuclidean (Y p))‖ := by
          congr 1; abel
      _ ≤ ‖path t - coordinateToEuclidean (Y p')‖ +
          ‖coordinateToEuclidean (Y p') - coordinateToEuclidean (Y p)‖ := norm_add_le _ _
      _ ≤ 4 * ‖bA‖ + d₀ := by
          rw [pt]
          exact add_le_add (travel.trans (by linarith)) close
      _ < r / 6 := by linarith
  obtain ⟨φ, hφ⟩ : ∃ f : ℝ → ℝ,
      f = fun t => ε * (⟪path t - coordinateToEuclidean (Y p), N p⟫ - u₁ (K (path t))) :=
    ⟨_, rfl⟩
  have φcont : ContinuousOn φ (Icc 0 1) := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    have hpar : ContinuousAt G'.parameter (t • bA) :=
      G'.continuous.continuousAt (isOpen_ball.mem_nhds (tball t ht))
    have hsm : Continuous (fun s : ℝ => s • bA) := continuous_id.smul continuous_const
    have c0 : ContinuousAt (fun s : ℝ => G'.parameter (s • bA)) t :=
      ContinuousAt.comp (g := G'.parameter) hpar hsm.continuousAt
    have c1 : ContinuousAt path t := by
      rw [hpath]
      exact (coordinateToEuclidean.continuous.comp embedded.continuous).continuousAt.comp c0
    have c3 : ContinuousAt (fun s => u₁ (K (path s))) t :=
      ContinuousAt.comp (g := u₁) (cont _ (zball t ht)) (Kcont.continuousAt.comp c1)
    have c4 : ContinuousAt (fun s => ⟪path s - coordinateToEuclidean (Y p), N p⟫) t :=
      (c1.sub continuousAt_const).inner continuousAt_const
    rw [hφ]
    exact continuousAt_const.mul (c4.sub c3)
  have path0 : path 0 = coordinateToEuclidean (Y p') := by
    rw [hpath]
    simp only [zero_smul, G'.center]
  have path1 : path 1 = coordinateToEuclidean (Y (G'.parameter bA)) := by
    rw [hpath]
    simp only [one_smul]
  have φ0 : 0 < φ 0 := by
    rw [hφ]
    show 0 < ε * (⟪path 0 - coordinateToEuclidean (Y p), N p⟫ - u₁ (K (path 0)))
    rw [path0, ← heightEq]
    exact start
  have φ1 : φ 1 < 0 := by
    rw [hφ]
    show ε * (⟪path 1 - coordinateToEuclidean (Y p), N p⟫ - u₁ (K (path 1))) < 0
    rw [path1, ← heightEq]
    exact finish
  obtain ⟨t, ht, hφt⟩ := intermediate_value_Icc' zero_le_one φcont ⟨φ1.le, φ0.le⟩
  have hεne : ε ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at start
    exact lt_irrefl 0 start
  have hzero : ⟪path t - coordinateToEuclidean (Y p), N p⟫ - u₁ (K (path t)) = 0 := by
    have h' : ε * (⟪path t - coordinateToEuclidean (Y p), N p⟫ - u₁ (K (path t))) = 0 := by
      rw [hφ] at hφt; exact hφt
    rcases mul_eq_zero.mp h' with h | h
    · exact absurd h hεne
    · exact h
  have zsball := zball t ht
  have coordsS : normalReferencePlaneCoordinates unitp (K (path t)) =
      (normalReferencePlane (N p)).orthogonalProjectionOnto
        (path t - coordinateToEuclidean (Y p)) := by
    rw [hK]; exact LinearIsometryEquiv.apply_symm_apply _ _
  have heightS : ⟪path t - coordinateToEuclidean (Y p), N p⟫ = u₁ (K (path t)) := by
    linarith
  have onBoth : coordinateToEuclidean (Y (g₁.parameter
      (normalReferencePlaneCoordinates unitp (K (path t))))) = path t := by
    have e : g₁.complexParameter unitp (K (path t)) =
        g₁.parameter (normalReferencePlaneCoordinates unitp (K (path t))) := rfl
    rw [← e, graph _ zsball, coordsS, upperRegion_projection_eq unitp, heightS]
    abel
  have pt : path t = coordinateToEuclidean (Y (G'.parameter (t • bA))) := by rw [hpath]
  have same := embedded.injective (freeSheet_toEuclidean_injective (onBoth.trans pt))
  have zsr : normalReferencePlaneCoordinates unitp (K (path t)) ∈
      ball (0 : normalReferencePlane (N p)) r := by
    rw [mem_ball_zero_iff, LinearIsometryEquiv.norm_map]
    have := mem_ball_zero_iff.mp zsball
    linarith
  exact ⟨t • bA, tball t ht, _, zsr, same.symm⟩

/-- **A free point with nearly the orientation of `p` lies above the sheet of `p`.** -/
theorem free_point_height_positive {p p' : M} {B r d₀ δ ε ε' L : ℝ}
    (g₁ : UniformTangentGraph Y N p B r) (unitp : ‖N p‖ = 1) (unitp' : ‖N p'‖ = 1)
    {u₁ : ℂ → ℝ}
    (graph : ∀ z ∈ ball (0 : ℂ) (r / 6),
      coordinateToEuclidean (Y (g₁.complexParameter unitp z)) = coordinateToEuclidean (Y p) +
        (normalReferencePlaneCoordinates unitp z : SurfaceEuclideanSpace) + u₁ z • N p)
    (smooth : ∀ z ∈ ball (0 : ℂ) (r / 6), ContDiffAt ℝ ∞ u₁ z)
    (gradient : ∀ z ∈ ball (0 : ℂ) (r / 6), fderiv ℝ u₁ z 1 ^ 2 + fderiv ℝ u₁ z I ^ 2 ≤ 1 / 4)
    (hd₀r : 102 * d₀ < r) (hε : ε = 1 ∨ ε = -1) (hε' : ε' = 1 ∨ ε' = -1)
    (hδ : δ ≤ 1 / 2) (orient : ‖ε' • N p' - ε • N p‖ ≤ δ)
    {bB : normalReferencePlane (N p)} (hbB : bB ∈ ball 0 r) (bBnorm : ‖bB‖ ≤ 4 * d₀)
    (Lpos : 0 < L) (Lle : L ≤ 3 * d₀)
    (p'eq : coordinateToEuclidean (Y p') =
      coordinateToEuclidean (Y (g₁.parameter bB)) + L • (ε' • N p')) :
    0 < ε * sheetHeight (coordinateToEuclidean (Y p)) (N p) unitp u₁
      (coordinateToEuclidean (Y p')) := by
  have hε2 : ε * ε = 1 := by rcases hε with h | h <;> rw [h] <;> norm_num
  have hεabs : |ε| = 1 := by rcases hε with h | h <;> rw [h] <;> norm_num
  have hε'abs : |ε'| = 1 := by rcases hε' with h | h <;> rw [h] <;> norm_num
  have d₀nn : 0 ≤ d₀ := by linarith
  let P := (normalReferencePlane (N p)).orthogonalProjectionOnto
  let cs := (normalReferencePlaneCoordinates unitp).symm
  let x₀ := coordinateToEuclidean (Y p)
  have PN : P (N p) = 0 := by
    apply Subtype.ext
    rw [upperRegion_projection_eq unitp, real_inner_self_eq_norm_sq, unitp]
    simp
  have unitν : ‖ε • N p‖ = 1 := by rw [norm_smul, Real.norm_eq_abs, hεabs, unitp, one_mul]
  have unitν' : ‖ε' • N p'‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, hε'abs, unitp', one_mul]
  have plane (b : normalReferencePlane (N p)) : ⟪(b : SurfaceEuclideanSpace), N p⟫ = 0 :=
    (normalReferencePlane_mem _ _).mp b.2
  have hprojB := g₁.projection bB hbB
  obtain ⟨zB, hzB⟩ : ∃ z : ℂ, z = cs bB := ⟨_, rfl⟩
  have zBnorm : ‖zB‖ ≤ 4 * d₀ := by rw [hzB, LinearIsometryEquiv.norm_map]; exact bBnorm
  have zBball : zB ∈ ball (0 : ℂ) (r / 6) := by rw [mem_ball_zero_iff]; linarith
  have coordsB : normalReferencePlaneCoordinates unitp zB = bB := by
    rw [hzB]; exact LinearIsometryEquiv.apply_symm_apply _ _
  have graphB' : coordinateToEuclidean (Y (g₁.parameter bB)) =
      x₀ + (bB : SurfaceEuclideanSpace) + u₁ zB • N p := by
    have e : g₁.complexParameter unitp zB = g₁.parameter bB := by
      show g₁.parameter (normalReferencePlaneCoordinates unitp zB) = g₁.parameter bB
      rw [coordsB]
    rw [← e, graph zB zBball, coordsB]
  have heightB : ⟪coordinateToEuclidean (Y (g₁.parameter bB)) - x₀, N p⟫ = u₁ zB := by
    rw [graphB', add_assoc, add_sub_cancel_left, inner_add_left, plane, zero_add,
      real_inner_smul_left, real_inner_self_eq_norm_sq, unitp, one_pow, mul_one]
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w = cs (P (ε' • N p')) := ⟨_, rfl⟩
  have wnorm : ‖w‖ ≤ δ := by
    rw [hw, LinearIsometryEquiv.norm_map]
    have e : P (ε' • N p') = P (ε' • N p' - ε • N p) := by
      rw [map_sub, map_smul P ε (N p), PN, smul_zero, sub_zero]
    rw [e]
    exact ((normalReferencePlane (N p)).norm_orthogonalProjectionOnto_apply_le _).trans orient
  have Lw : L * ‖w‖ ≤ 3 * d₀ * (1 / 2) :=
    mul_le_mul Lle (wnorm.trans hδ) (norm_nonneg w) (by linarith)
  have zBwball : zB + L • w ∈ ball (0 : ℂ) (r / 6) := by
    rw [mem_ball_zero_iff]
    calc ‖zB + L • w‖ ≤ ‖zB‖ + ‖L • w‖ := norm_add_le _ _
      _ = ‖zB‖ + L * ‖w‖ := by rw [norm_smul, Real.norm_of_nonneg Lpos.le]
      _ ≤ 4 * d₀ + 3 * d₀ * (1 / 2) := add_le_add zBnorm Lw
      _ < r / 6 := by linarith
  have mvt : |u₁ (zB + L • w) - u₁ zB| ≤ 1 / 2 * (L * δ) := by
    have diff : ∀ z ∈ ball (0 : ℂ) (r / 6), DifferentiableAt ℝ u₁ z :=
      fun z hz => (smooth z hz).differentiableAt (by simp)
    have bound : ∀ z ∈ ball (0 : ℂ) (r / 6), ‖fderiv ℝ u₁ z‖ ≤ 1 / 2 :=
      fun z hz => plane_functional_norm_le_half _ (gradient z hz)
    have h := (convex_ball (0 : ℂ) (r / 6)).norm_image_sub_le_of_norm_fderiv_le diff bound
      zBball zBwball
    rw [Real.norm_eq_abs, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg Lpos.le] at h
    have h' : L * ‖w‖ ≤ L * δ := mul_le_mul_of_nonneg_left wnorm Lpos.le
    linarith
  have innerν : 7 / 8 ≤ ⟪ε' • N p', ε • N p⟫ := by
    have hsq := norm_sub_sq_real (ε' • N p') (ε • N p)
    rw [unitν, unitν'] at hsq
    have h1 : ‖ε' • N p' - ε • N p‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) orient 2
    have hδ0 : 0 ≤ δ := le_trans (norm_nonneg _) orient
    have h2 : δ ^ 2 ≤ 1 / 4 := by nlinarith
    linarith
  have shift : coordinateToEuclidean (Y p') - x₀ =
      (coordinateToEuclidean (Y (g₁.parameter bB)) - x₀) + L • (ε' • N p') := by
    rw [p'eq]; abel
  have e2 : cs (P (coordinateToEuclidean (Y p') - x₀)) = zB + L • w := by
    rw [shift, map_add, map_smul, hprojB, map_add, map_smul, hzB, hw]
  have e3 : ⟪coordinateToEuclidean (Y p') - x₀, N p⟫ =
      u₁ zB + L * (ε * ⟪ε' • N p', ε • N p⟫) := by
    rw [shift, inner_add_left, heightB, real_inner_smul_left,
      real_inner_smul_right (ε' • N p') (N p) ε, ← mul_assoc ε ε, hε2, one_mul]
  have e4 : ε * sheetHeight x₀ (N p) unitp u₁ (coordinateToEuclidean (Y p')) =
      L * ⟪ε' • N p', ε • N p⟫ - ε * (u₁ (zB + L • w) - u₁ zB) := by
    have e5 : sheetHeight x₀ (N p) unitp u₁ (coordinateToEuclidean (Y p')) =
        ⟪coordinateToEuclidean (Y p') - x₀, N p⟫ - u₁ (cs (P (coordinateToEuclidean (Y p') - x₀))) :=
      rfl
    rw [e5, e2, e3]
    linear_combination (L * ⟪ε' • N p', ε • N p⟫) * hε2
  rw [e4]
  have habs : |ε * (u₁ (zB + L • w) - u₁ zB)| ≤ 1 / 2 * (L * δ) := by
    rw [abs_mul, hεabs, one_mul]; exact mvt
  have hle := (abs_le.mp habs).2
  have hLδ : L * δ ≤ L * (1 / 2) := mul_le_mul_of_nonneg_left hδ Lpos.le
  have hLν : L * (7 / 8) ≤ L * ⟪ε' • N p', ε • N p⟫ := mul_le_mul_of_nonneg_left innerν Lpos.le
  linarith

/-- **Nearby free points with the same orientation lie on one sheet.** -/
theorem free_points_same_orientation_same_sheet {p p' : M} {B R₁ r ρ d₀ δ ε ε' : ℝ}
    (G : UniformTangentGraph Y N p B R₁) (G' : UniformTangentGraph Y N p' B r)
    (embedded : IsEmbedding Y) (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (perpendicular : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    (unit : ∀ q, ‖N q‖ = 1) (Bp : 0 ≤ B) (rpos : 0 < r) (hrR : r ≤ R₁)
    (small : 200 * B * r ≤ 1)
    (close : ‖coordinateToEuclidean (Y p') - coordinateToEuclidean (Y p)‖ ≤ d₀)
    (fits : 4 * r + d₀ < R₁) (hd₀r : 102 * d₀ < r) (hd₀ρ : 3 * d₀ < ρ)
    (hε : ε = 1 ∨ ε = -1) (hε' : ε' = 1 ∨ ε' = -1)
    (free : ∀ s ∈ Ioo 0 ρ, ∀ m : M,
      coordinateToEuclidean (Y m) ≠ coordinateToEuclidean (Y p) + s • (ε • N p))
    (free' : ∀ s ∈ Ioo 0 ρ, ∀ m : M,
      coordinateToEuclidean (Y m) ≠ coordinateToEuclidean (Y p') + s • (ε' • N p'))
    (hδ : δ ≤ 1 / 2) (orient : ‖ε' • N p' - ε • N p‖ ≤ δ) :
    p' ∈ G.parameter '' ball 0 R₁ := by
  have unitp := unit p
  have unitp' := unit p'
  have d₀nn : 0 ≤ d₀ := le_trans (norm_nonneg _) close
  have hε'2 : ε' * ε' = 1 := by rcases hε' with h | h <;> rw [h] <;> norm_num
  rcases uniformTangentGraph_same_sheet_or_disjoint G G' embedded regular unitp rpos close fits
    with disj | same
  swap
  · exact same
  exfalso
  let g₁ := G.restrict hrR
  have disj₁ : ∀ a ∈ ball (0 : normalReferencePlane (N p)) r,
      ∀ b ∈ ball (0 : normalReferencePlane (N p')) r, g₁.parameter a ≠ G'.parameter b :=
    fun a ha b hb => disj a (ball_subset_ball hrR ha) b hb
  have disj₂ : ∀ a ∈ ball (0 : normalReferencePlane (N p')) r,
      ∀ b ∈ ball (0 : normalReferencePlane (N p)) r, G'.parameter a ≠ g₁.parameter b :=
    fun a ha b hb h => disj₁ b hb a ha h.symm
  have hρc : 60 * d₀ ≤ r := by linarith
  have close' : ‖coordinateToEuclidean (Y p) - coordinateToEuclidean (Y p')‖ ≤ d₀ := by
    rw [norm_sub_rev]; exact close
  obtain ⟨u₁, u₂, hgraph, hu₁0, hu₂0, -, -⟩ := uniformTangentGraph_same_surface_sheet_separation
    g₁ G' embedded regular minimal perpendicular unitp unitp' Bp rpos small disj₁ hρc close
  obtain ⟨v₁, v₂, hgraph', -, hv₂0, -, -⟩ := uniformTangentGraph_same_surface_sheet_separation
    G' g₁ embedded regular minimal perpendicular unitp' unitp Bp rpos small disj₂ hρc close'
  have r6 : (0 : ℂ) ∈ ball (0 : ℂ) (r / 6) := mem_ball_self (by linarith)
  -- the point `A` of the sheet of `p'` on the normal line of `p`
  obtain ⟨-, ⟨bA, hbA, hA⟩, -⟩ := hgraph 0 r6
  rw [map_zero, Submodule.coe_zero, add_zero] at hA
  have u₂ne : u₂ 0 ≠ 0 := by
    intro h0
    rw [h0, zero_smul, add_zero] at hA
    have e := embedded.injective (freeSheet_toEuclidean_injective hA)
    exact disj₂ bA hbA 0 (mem_ball_self rpos) (e.trans g₁.center.symm)
  have hεu := free_point_normal_line_below hε free hA u₂ne (by linarith)
  -- the point `B` of the sheet of `p` on the normal line of `p'`
  obtain ⟨-, ⟨bB, hbB, hBpt⟩, -⟩ := hgraph' 0 r6
  rw [map_zero, Submodule.coe_zero, add_zero] at hBpt
  have v₂ne : v₂ 0 ≠ 0 := by
    intro h0
    rw [h0, zero_smul, add_zero] at hBpt
    have e := embedded.injective (freeSheet_toEuclidean_injective hBpt)
    exact disj₁ bB hbB 0 (mem_ball_self rpos) (e.trans G'.center.symm)
  have hε'v := free_point_normal_line_below hε' free' hBpt v₂ne (by linarith)
  -- bounds on the parameters of `A` and `B`
  have bBnorm : ‖bB‖ ≤ 4 * d₀ := by
    have hprojB := g₁.projection bB hbB
    calc ‖bB‖ = ‖(normalReferencePlane (N p)).orthogonalProjectionOnto
          (coordinateToEuclidean (Y (g₁.parameter bB)) - coordinateToEuclidean (Y p))‖ := by
          rw [hprojB]
      _ ≤ ‖coordinateToEuclidean (Y (g₁.parameter bB)) - coordinateToEuclidean (Y p)‖ :=
          (normalReferencePlane (N p)).norm_orthogonalProjectionOnto_apply_le _
      _ = ‖(coordinateToEuclidean (Y p') - coordinateToEuclidean (Y p)) + v₂ 0 • N p'‖ := by
          rw [hBpt]; congr 1; abel
      _ ≤ ‖coordinateToEuclidean (Y p') - coordinateToEuclidean (Y p)‖ + ‖v₂ 0 • N p'‖ :=
          norm_add_le _ _
      _ ≤ d₀ + 3 * d₀ := by
          rw [norm_smul, unitp', mul_one, Real.norm_eq_abs]
          exact add_le_add close hv₂0
      _ = 4 * d₀ := by ring
  have bAnorm : ‖bA‖ ≤ 4 * d₀ := by
    have hprojA := G'.projection bA hbA
    calc ‖bA‖ = ‖(normalReferencePlane (N p')).orthogonalProjectionOnto
          (coordinateToEuclidean (Y (G'.parameter bA)) - coordinateToEuclidean (Y p'))‖ := by
          rw [hprojA]
      _ ≤ ‖coordinateToEuclidean (Y (G'.parameter bA)) - coordinateToEuclidean (Y p')‖ :=
          (normalReferencePlane (N p')).norm_orthogonalProjectionOnto_apply_le _
      _ = ‖u₂ 0 • N p - (coordinateToEuclidean (Y p') - coordinateToEuclidean (Y p))‖ := by
          rw [hA]; congr 1; abel
      _ ≤ ‖u₂ 0 • N p‖ + ‖coordinateToEuclidean (Y p') - coordinateToEuclidean (Y p)‖ :=
          norm_sub_le _ _
      _ ≤ 3 * d₀ + d₀ := by
          rw [norm_smul, unitp, mul_one, Real.norm_eq_abs]
          exact add_le_add hu₂0 close
      _ = 4 * d₀ := by ring
  -- the height of `A` above the sheet of `p` has the sign of `u₂ 0`
  have PN : (normalReferencePlane (N p)).orthogonalProjectionOnto (N p) = 0 := by
    apply Subtype.ext
    rw [upperRegion_projection_eq unitp, real_inner_self_eq_norm_sq, unitp]
    simp
  have hA' : ε * sheetHeight (coordinateToEuclidean (Y p)) (N p) unitp u₁
      (coordinateToEuclidean (Y (G'.parameter bA))) < 0 := by
    have e : sheetHeight (coordinateToEuclidean (Y p)) (N p) unitp u₁
        (coordinateToEuclidean (Y (G'.parameter bA))) = u₂ 0 := by
      unfold sheetHeight
      rw [hA, add_sub_cancel_left, map_smul, PN, smul_zero, map_zero, hu₁0, sub_zero,
        real_inner_smul_left, real_inner_self_eq_norm_sq, unitp]
      ring
    rw [e]; exact hεu
  -- the height of `p'` above the sheet of `p` has the sign of `ε`
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = -(ε' * v₂ 0) := ⟨_, rfl⟩
  have Lpos : 0 < L := by rw [hL]; linarith
  have Lle : L ≤ 3 * d₀ := by
    have : -(ε' * v₂ 0) ≤ |v₂ 0| := by
      rcases hε' with he | he <;> rw [he] <;> linarith [le_abs_self (v₂ 0), neg_abs_le (v₂ 0)]
    linarith
  have p'eq : coordinateToEuclidean (Y p') =
      coordinateToEuclidean (Y (g₁.parameter bB)) + L • (ε' • N p') := by
    rw [hBpt, smul_smul, hL,
      show -(ε' * v₂ 0) * ε' = -v₂ 0 by linear_combination -(v₂ 0) * hε'2,
      neg_smul, add_neg_cancel_right]
  have hp' := free_point_height_positive g₁ unitp unitp' (fun z hz => (hgraph z hz).1)
    (fun z hz => (hgraph z hz).2.2.1) (fun z hz => (hgraph z hz).2.2.2.2.2.2.1) hd₀r hε hε'
    hδ orient hbB bBnorm Lpos Lle p'eq
  obtain ⟨a, ha, b, hb, hab⟩ := sheet_height_crossing g₁ G' embedded unitp
    (fun z hz => (hgraph z hz).1) (fun z hz => ((hgraph z hz).2.2.1).continuousAt) close hd₀r
    bAnorm hp' hA'
  exact disj₂ a ha b hb hab

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.free_points_same_orientation_same_sheet
