import TwoAxisHelicoid.SheetGraphOverPlane
import TwoAxisHelicoid.UniformTangentGraphMinimal
import TwoAxisHelicoid.MinimalGraphHessianCurvature

/-!
# CM II Lemma 2.11 at surface level

Two disjoint curvature-scale sheets `g₁`, `g₂` (`UniformTangentGraph`s of embedded
minimal surfaces with the same curvature bound `B` and radius `r`, `200 B r ≤ 1`)
whose centers are `ρ`-close (`60 ρ ≤ r`) are both minimal graphs over the
tangent plane of the first sheet, and their separation is controlled
(`uniformTangentGraph_sheet_separation`):

* (2.12) the sheets are nearly parallel (`uniformTangentGraph_sheet_tilt`), so
  for a sign `σ = ±1`, `‖N₁ - σ N₂‖ ≤ 1/4` (`unit_normal_sign_near`);
* hence the second sheet is a graph over the first tangent plane
  (`uniformTangentGraph_graph_over_plane`, via
  `quantitative_projected_immersion_section`); both heights `u₁`, `u₂` solve
  the minimal graph equation (`referencePlane_minimal_graph`) and have
  `|∇uᵢ|² ≤ 1/4` (`referencePlane_graph_gradient`);
* disjointness and connectedness order the graphs (`ball_constant_sign`), and the
  planar Lemma 2.11 (`planar_minimal_graph_separation_lemma`) gives
  `|u₂ - u₁| ≤ C · 3ρ` and the interpolated gradient bound on `B_{r/72}`
  (`disjoint_minimal_graphs_separation`).

`uniformTangentGraph_same_surface_sheet_separation` is the version for two disjoint
sheets of one embedded surface. The normal-graph gauge `{z + u n}` of the paper is
not used: both sheets are written as graphs over the same plane.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Metric Filter Topology Complex
open scoped Topology ContDiff RealInnerProductSpace

/-- Sheet-level form of `uniformTangentGraph_tilt` (2.12): only the two curvature-scale sheets
need to be disjoint, so both may lie on one surface. (Same proof as
`uniformTangentGraph_tilt`, with the disjointness used only on the sheets.) -/
theorem uniformTangentGraph_sheet_tilt {M₁ M₂ : Type*} [TopologicalSpace M₁]
    [ChartedSpace ℂ M₁] [TopologicalSpace M₂] [ChartedSpace ℂ M₂]
    {Y₁ : M₁ → Fin 3 → ℝ} {Y₂ : M₂ → Fin 3 → ℝ}
    {N₁ : M₁ → SurfaceEuclideanSpace} {N₂ : M₂ → SurfaceEuclideanSpace} {p₁ : M₁} {p₂ : M₂}
    {B r : ℝ} (g₁ : UniformTangentGraph Y₁ N₁ p₁ B r) (g₂ : UniformTangentGraph Y₂ N₂ p₂ B r)
    (embedded₁ : IsEmbedding Y₁) (embedded₂ : IsEmbedding Y₂)
    (regular₁ : ∀ q, RegularImmersionChart Y₁ (chartAt ℂ q))
    (regular₂ : ∀ q, RegularImmersionChart Y₂ (chartAt ℂ q))
    (perpendicular₁ : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y₁ ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N₁ q⟫ = 0)
    (perpendicular₂ : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y₂ ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N₂ q⟫ = 0)
    (unit₁ : ‖N₁ p₁‖ = 1) (unit₂ : ‖N₂ p₂‖ = 1) (Bp : 0 ≤ B)
    (disjointSheets : ∀ a ∈ ball (0 : normalReferencePlane (N₁ p₁)) r,
      ∀ b ∈ ball (0 : normalReferencePlane (N₂ p₂)) r, Y₁ (g₁.parameter a) ≠ Y₂ (g₂.parameter b))
    {ρ τ : ℝ} (hτ : 0 < τ) (hρτ : ρ ≤ τ)
    (hBτ : 8 * B * τ ≤ 1) (room : 4 * τ < r)
    (close : ‖coordinateToEuclidean (Y₂ p₂) - coordinateToEuclidean (Y₁ p₁)‖ ≤ ρ) :
    τ * ‖N₁ p₁ - ⟪N₁ p₁, N₂ p₂⟫ • N₂ p₂‖ ≤ ρ + 10 * (8 * B) * τ ^ 2 := by
  let K₁ := normalReferencePlane (N₁ p₁)
  let K₂ := normalReferencePlane (N₂ p₂)
  let h₁ : SurfaceEuclideanSpace → ℝ := fun v =>
    ⟪coordinateToEuclidean (Y₁ (g₁.parameter (K₁.orthogonalProjectionOnto v))) -
      coordinateToEuclidean (Y₁ p₁), N₁ p₁⟫
  let h₂ : SurfaceEuclideanSpace → ℝ := fun w =>
    ⟪coordinateToEuclidean (Y₂ (g₂.parameter (K₂.orthogonalProjectionOnto w))) -
      coordinateToEuclidean (Y₂ p₂), N₂ p₂⟫
  have projBall₁ (v : SurfaceEuclideanSpace) (hv : v ∈ ball (0 : SurfaceEuclideanSpace) r) :
      K₁.orthogonalProjectionOnto v ∈ ball (0 : K₁) r := by
    rw [mem_ball_zero_iff] at hv ⊢
    exact (K₁.norm_orthogonalProjectionOnto_apply_le v).trans_lt hv
  have projBall₂ (w : SurfaceEuclideanSpace) (hw : w ∈ ball (0 : SurfaceEuclideanSpace) r) :
      K₂.orthogonalProjectionOnto w ∈ ball (0 : K₂) r := by
    rw [mem_ball_zero_iff] at hw ⊢
    exact (K₂.norm_orthogonalProjectionOnto_apply_le w).trans_lt hw
  have cont₁ : ContinuousOn h₁ (ball 0 r) := by
    have hpar : ContinuousOn (fun v => g₁.parameter (K₁.orthogonalProjectionOnto v)) (ball 0 r) :=
      g₁.continuous.comp K₁.orthogonalProjectionOnto.continuous.continuousOn projBall₁
    have hX : ContinuousOn (fun v => coordinateToEuclidean (Y₁ (g₁.parameter
        (K₁.orthogonalProjectionOnto v)))) (ball 0 r) :=
      (coordinateToEuclidean.continuous.comp embedded₁.continuous).comp_continuousOn hpar
    exact (hX.sub continuousOn_const).inner continuousOn_const
  have cont₂ : ContinuousOn h₂ (ball 0 r) := by
    have hpar : ContinuousOn (fun w => g₂.parameter (K₂.orthogonalProjectionOnto w)) (ball 0 r) :=
      g₂.continuous.comp K₂.orthogonalProjectionOnto.continuous.continuousOn projBall₂
    have hX : ContinuousOn (fun w => coordinateToEuclidean (Y₂ (g₂.parameter
        (K₂.orthogonalProjectionOnto w)))) (ball 0 r) :=
      (coordinateToEuclidean.continuous.comp embedded₂.continuous).comp_continuousOn hpar
    exact (hX.sub continuousOn_const).inner continuousOn_const
  have height₁ (v : SurfaceEuclideanSpace) (hv : ‖v‖ < r) : |h₁ v| ≤ 8 * B * ‖v‖ ^ 2 := by
    have hb := g₁.height_bound embedded₁ regular₁ perpendicular₁ Bp
      (projBall₁ v (mem_ball_zero_iff.mpr hv))
    have hn : ‖(K₁.orthogonalProjectionOnto v : K₁)‖ ≤ ‖v‖ :=
      K₁.norm_orthogonalProjectionOnto_apply_le v
    have hn2 : ‖(K₁.orthogonalProjectionOnto v : K₁)‖ ^ 2 ≤ ‖v‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hn 2
    exact hb.trans (mul_le_mul_of_nonneg_left hn2 (by positivity))
  have height₂ (w : SurfaceEuclideanSpace) (hw : ‖w‖ < r) : |h₂ w| ≤ 8 * B * ‖w‖ ^ 2 := by
    have hb := g₂.height_bound embedded₂ regular₂ perpendicular₂ Bp
      (projBall₂ w (mem_ball_zero_iff.mpr hw))
    have hn : ‖(K₂.orthogonalProjectionOnto w : K₂)‖ ≤ ‖w‖ :=
      K₂.norm_orthogonalProjectionOnto_apply_le w
    have hn2 : ‖(K₂.orthogonalProjectionOnto w : K₂)‖ ^ 2 ≤ ‖w‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hn 2
    exact hb.trans (mul_le_mul_of_nonneg_left hn2 (by positivity))
  refine disjoint_sheets_tilt unit₁ unit₂ (c := 8 * B) (r := r) (by positivity) hτ hρτ
    (by nlinarith) room cont₁ cont₂ height₁ height₂ close ?_
  intro v w hv hvr hw hwr equal
  have memv : v ∈ K₁ := (normalReferencePlane_mem (N₁ p₁) v).mpr hv
  have memw : w ∈ K₂ := (normalReferencePlane_mem (N₂ p₂) w).mpr hw
  have pv : K₁.orthogonalProjectionOnto v = ⟨v, memv⟩ :=
    K₁.orthogonalProjectionOnto_mem_subspace_eq_self ⟨v, memv⟩
  have pw : K₂.orthogonalProjectionOnto w = ⟨w, memw⟩ :=
    K₂.orthogonalProjectionOnto_mem_subspace_eq_self ⟨w, memw⟩
  have ballv : (⟨v, memv⟩ : K₁) ∈ ball (0 : K₁) r := mem_ball_zero_iff.mpr (by simpa using hvr)
  have ballw : (⟨w, memw⟩ : K₂) ∈ ball (0 : K₂) r := mem_ball_zero_iff.mpr (by simpa using hwr)
  have graph₁ := g₁.graph ⟨v, memv⟩ ballv
  have graph₂ := g₂.graph ⟨w, memw⟩ ballw
  apply disjointSheets ⟨v, memv⟩ ballv ⟨w, memw⟩ ballw
  have inj : Function.Injective coordinateToEuclidean := fun a b hab => by
    simpa [surfaceCartesian_toEuclidean] using congrArg surfaceCartesianEquiv hab
  apply inj
  rw [graph₁, graph₂]
  simpa [h₁, h₂, pv, pw] using equal

/-- The sign `σ = ±1` of `⟪N₁, N₂⟫`: `‖N₁ - σ N₂‖² ≤ 2 ‖N₁ - ⟪N₁, N₂⟫ N₂‖²`. -/
theorem unit_normal_sign_near {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N₁ N₂ : E} (unit₁ : ‖N₁‖ = 1) (unit₂ : ‖N₂‖ = 1) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ‖N₁ - σ • N₂‖ ^ 2 ≤ 2 * ‖N₁ - ⟪N₁, N₂⟫ • N₂‖ ^ 2 := by
  have hcs : |⟪N₁, N₂⟫| ≤ 1 := by
    have h := abs_real_inner_le_norm N₁ N₂
    rwa [unit₁, unit₂, one_mul] at h
  have tilt : ‖N₁ - ⟪N₁, N₂⟫ • N₂‖ ^ 2 = 1 - ⟪N₁, N₂⟫ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, unit₁, unit₂, Real.norm_eq_abs, mul_one,
      sq_abs]
    ring
  have sign (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
      ‖N₁ - σ • N₂‖ ^ 2 = 2 - 2 * (σ * ⟪N₁, N₂⟫) := by
    have hσ2 : |σ| = 1 := by rcases hσ with h | h <;> simp [h]
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, unit₁, unit₂, Real.norm_eq_abs, hσ2]
    ring
  rcases le_or_gt 0 ⟪N₁, N₂⟫ with h0 | h0
  · refine ⟨1, Or.inl rfl, ?_⟩
    rw [sign 1 (Or.inl rfl), tilt]
    have h1 : ⟪N₁, N₂⟫ ≤ 1 := (abs_le.mp hcs).2
    nlinarith
  · refine ⟨-1, Or.inr rfl, ?_⟩
    rw [sign (-1) (Or.inr rfl), tilt]
    have h1 : -1 ≤ ⟪N₁, N₂⟫ := (abs_le.mp hcs).1
    nlinarith

/-- A point projecting to `coords z` on the reference plane is `x + coords z + height • V`. -/
theorem referencePlane_decomposition {V : SurfaceEuclideanSpace} (unit : ‖V‖ = 1)
    {w x : SurfaceEuclideanSpace} {z : ℂ}
    (projection : (normalReferencePlane V).orthogonalProjectionOnto (w - x) =
      normalReferencePlaneCoordinates unit z) :
    w = x + (normalReferencePlaneCoordinates unit z : SurfaceEuclideanSpace) + ⟪w - x, V⟫ • V := by
  have hq := congrArg (fun a : normalReferencePlane V => (a : SurfaceEuclideanSpace)) projection
  simp only [normalReferencePlane_projection unit] at hq
  have decomp : w - x =
      (normalReferencePlaneCoordinates unit z : SurfaceEuclideanSpace) + ⟪w - x, V⟫ • V := by
    rw [← hq]
    simp [fixedNormalProjection, real_inner_comm V]
  rw [add_assoc, ← decomp]
  abel

/-- Differential of a graph over a reference plane: `dX d = coords d + du(d) V`. -/
theorem referencePlane_graph_fderiv {V : SurfaceEuclideanSpace} (unit : ‖V‖ = 1)
    {X : ℂ → SurfaceEuclideanSpace} {x : SurfaceEuclideanSpace} {U : Set ℂ} (openU : IsOpen U)
    {z : ℂ} (hz : z ∈ U) (hX : DifferentiableAt ℝ X z)
    (projection : ∀ w ∈ U, (normalReferencePlane V).orthogonalProjectionOnto (X w - x) =
      normalReferencePlaneCoordinates unit w) (d : ℂ) :
    fderiv ℝ (fun w => ⟪X w - x, V⟫) z d = ⟪fderiv ℝ X z d, V⟫ ∧
      fderiv ℝ X z d = (normalReferencePlaneCoordinates unit d : SurfaceEuclideanSpace) +
        ⟪fderiv ℝ X z d, V⟫ • V := by
  have e : (fun w => ⟪X w - x, V⟫) = (innerSL ℝ V) ∘ (fun w => X w - x) := by
    funext w
    simp [real_inner_comm V]
  have hu : HasFDerivAt (fun w => ⟪X w - x, V⟫) ((innerSL ℝ V).comp (fderiv ℝ X z)) z := by
    rw [e]
    exact (innerSL ℝ V).hasFDerivAt.comp z (hX.hasFDerivAt.sub_const x)
  have first : fderiv ℝ (fun w => ⟪X w - x, V⟫) z d = ⟪fderiv ℝ X z d, V⟫ := by
    rw [hu.fderiv]
    simp [real_inner_comm V]
  refine ⟨first, ?_⟩
  let coordsL : ℂ →L[ℝ] SurfaceEuclideanSpace := (normalReferencePlane V).subtypeL.comp
    ((normalReferencePlaneCoordinates unit).toContinuousLinearEquiv :
      ℂ →L[ℝ] normalReferencePlane V)
  have hcoords (w : ℂ) :
      coordsL w = (normalReferencePlaneCoordinates unit w : SurfaceEuclideanSpace) := rfl
  have germ : (fun w => fixedNormalProjection V (X w - x)) =ᶠ[𝓝 z] coordsL := by
    filter_upwards [openU.mem_nhds hz] with w hw
    have hq := congrArg (fun a : normalReferencePlane V => (a : SurfaceEuclideanSpace))
      (projection w hw)
    simp only [normalReferencePlane_projection unit] at hq
    show fixedNormalProjection V (X w - x) = coordsL w
    rw [hq, hcoords]
  have hP : HasFDerivAt (fun w => fixedNormalProjection V (X w - x))
      ((fixedNormalProjection V).comp (fderiv ℝ X z)) z :=
    (fixedNormalProjection V).hasFDerivAt.comp z (hX.hasFDerivAt.sub_const x)
  have hP' : HasFDerivAt (fun w => fixedNormalProjection V (X w - x)) coordsL z :=
    coordsL.hasFDerivAt.congr_of_eventuallyEq germ
  have plane : fixedNormalProjection V (fderiv ℝ X z d) = coordsL d :=
    congrArg (fun L : ℂ →L[ℝ] SurfaceEuclideanSpace => L d) (hP.unique hP')
  rw [hcoords] at plane
  rw [← plane]
  simp [fixedNormalProjection, real_inner_comm V]

/-- A real functional on `ℂ` with `|L d| ≤ ‖d‖ / 2` has `L 1² + L i² ≤ 1/4`. -/
theorem complex_functional_gradient_le (L : ℂ →L[ℝ] ℝ) (half : ∀ d, |L d| ≤ ‖d‖ / 2) :
    L 1 ^ 2 + L I ^ 2 ≤ 1 / 4 := by
  have hval : L (((L 1 : ℝ) : ℂ) + ((L I : ℝ) : ℂ) * I) = L 1 ^ 2 + L I ^ 2 := by
    have e : ((L 1 : ℝ) : ℂ) + ((L I : ℝ) : ℂ) * I = (L 1) • (1 : ℂ) + (L I) • I := by
      rw [Complex.real_smul, Complex.real_smul, mul_one]
    rw [e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  have h := half (((L 1 : ℝ) : ℂ) + ((L I : ℝ) : ℂ) * I)
  rw [hval, Complex.norm_add_mul_I,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ L 1 ^ 2 + L I ^ 2)] at h
  have hs := Real.sq_sqrt (show 0 ≤ L 1 ^ 2 + L I ^ 2 by positivity)
  have hs0 := Real.sqrt_nonneg (L 1 ^ 2 + L I ^ 2)
  have hle : √(L 1 ^ 2 + L I ^ 2) ≤ 1 / 2 := by
    by_contra hcon
    have hgt : 1 / 2 < √(L 1 ^ 2 + L I ^ 2) := lt_of_not_ge hcon
    have hmul := mul_lt_mul_of_pos_left hgt (by linarith : (0 : ℝ) < √(L 1 ^ 2 + L I ^ 2))
    nlinarith
  linarith

/-- **Gradient of a graph over a reference plane.** If the slope of the parametrization over
`V⊥` is at most `κ ≤ 1/3`, its height has `|∇u|² ≤ 1/4`. -/
theorem referencePlane_graph_gradient {V : SurfaceEuclideanSpace} (unit : ‖V‖ = 1)
    {X : ℂ → SurfaceEuclideanSpace} {x : SurfaceEuclideanSpace} {U : Set ℂ} (openU : IsOpen U)
    {z : ℂ} (hz : z ∈ U) (hX : DifferentiableAt ℝ X z)
    (projection : ∀ w ∈ U, (normalReferencePlane V).orthogonalProjectionOnto (X w - x) =
      normalReferencePlaneCoordinates unit w)
    {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / 3)
    (slope : ∀ d, |⟪fderiv ℝ X z d, V⟫| ≤ ‖fderiv ℝ X z d‖ * κ) :
    fderiv ℝ (fun w => ⟪X w - x, V⟫) z 1 ^ 2 + fderiv ℝ (fun w => ⟪X w - x, V⟫) z I ^ 2 ≤
      1 / 4 := by
  refine complex_functional_gradient_le _ (fun d => ?_)
  obtain ⟨first, second⟩ := referencePlane_graph_fderiv unit openU hz hX projection d
  rw [first]
  have hn : ‖fderiv ℝ X z d‖ ≤ ‖d‖ + |⟪fderiv ℝ X z d, V⟫| := by
    have h := norm_add_le (normalReferencePlaneCoordinates unit d : SurfaceEuclideanSpace)
      (⟪fderiv ℝ X z d, V⟫ • V)
    rw [← second, norm_smul, unit, mul_one, Real.norm_eq_abs] at h
    have hc : ‖(normalReferencePlaneCoordinates unit d : SurfaceEuclideanSpace)‖ = ‖d‖ :=
      (normalReferencePlaneCoordinates unit).norm_map d
    rw [hc] at h
    exact h
  have hs := slope d
  have h1 := mul_le_mul_of_nonneg_right hn hκ0
  have h2 := mul_le_mul_of_nonneg_left hκ
    (by positivity : (0 : ℝ) ≤ ‖d‖ + |⟪fderiv ℝ X z d, V⟫|)
  nlinarith [abs_nonneg ⟪fderiv ℝ X z d, V⟫, norm_nonneg d]

/-- **The second sheet as a graph over a nearby reference plane**, recentred at a point `x`
with `‖y - x‖ ≤ ρ`: on `B_{r' - ρ}` it projects onto `coords z`, is smooth, has slope over `V⊥`
at most `‖V - σ N p‖ + 4 B r`, and stays `2 (‖z‖ + ρ)`-close to its center. -/
theorem uniformTangentGraph_graph_over_plane {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ} {N : M → SurfaceEuclideanSpace} {p : M} {B r : ℝ}
    (g : UniformTangentGraph Y N p B r) (unit : ‖N p‖ = 1) (embedded : IsEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (perpendicular : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    (Bp : 0 ≤ B) {V : SurfaceEuclideanSpace} (unitV : ‖V‖ = 1) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (near : ‖V - σ • N p‖ ≤ 1 / 4) (small : 4 * B * r ≤ 1 / 4) {r' : ℝ} (hr' : 0 < r')
    (room : 2 * r' < r / 2) {x : SurfaceEuclideanSpace} {ρ : ℝ}
    (close : ‖coordinateToEuclidean (Y p) - x‖ ≤ ρ) :
    ∃ f : ℂ → M, ∀ z ∈ ball (0 : ℂ) (r' - ρ),
      (∃ b ∈ ball (0 : normalReferencePlane (N p)) (r / 2), f z = g.parameter b) ∧
      ContDiffAt ℝ ∞ (Y ∘ f) z ∧
      (normalReferencePlane V).orthogonalProjectionOnto (coordinateToEuclidean (Y (f z)) - x) =
        normalReferencePlaneCoordinates unitV z ∧
      (∀ d, |⟪fderiv ℝ (fun w => coordinateToEuclidean (Y (f w))) z d, V⟫| ≤
        ‖fderiv ℝ (fun w => coordinateToEuclidean (Y (f w))) z d‖ *
          (‖V - σ • N p‖ + 4 * B * r)) ∧
      ‖coordinateToEuclidean (Y (f z)) - coordinateToEuclidean (Y p)‖ ≤ 2 * (‖z‖ + ρ) := by
  obtain ⟨s, s0, hs⟩ := uniformTangentGraph_section_over_plane g unit embedded regular
    perpendicular Bp unitV hσ near small hr' room
  obtain ⟨shift, hshift⟩ : ∃ sh : normalReferencePlane V,
      sh = (normalReferencePlane V).orthogonalProjectionOnto (coordinateToEuclidean (Y p) - x) :=
    ⟨_, rfl⟩
  have shiftNorm : ‖shift‖ ≤ ρ := by
    rw [hshift]
    exact ((normalReferencePlane V).norm_orthogonalProjectionOnto_apply_le _).trans close
  obtain ⟨q, hq⟩ : ∃ q : ℂ → normalReferencePlane V,
      q = fun z => normalReferencePlaneCoordinates unitV z - shift := ⟨_, rfl⟩
  have qSmooth : ContDiff ℝ ∞ q := by
    rw [hq]
    exact (normalReferencePlaneCoordinates unitV).toContinuousLinearEquiv.contDiff.sub
      contDiff_const
  have qNorm (z : ℂ) : ‖q z‖ ≤ ‖z‖ + ρ := by
    rw [hq]
    calc ‖normalReferencePlaneCoordinates unitV z - shift‖
        ≤ ‖normalReferencePlaneCoordinates unitV z‖ + ‖shift‖ := norm_sub_le _ _
      _ ≤ ‖z‖ + ρ := by rw [LinearIsometryEquiv.norm_map]; linarith
  have lip : ∀ u ∈ ball (0 : normalReferencePlane V) r',
      ‖g.complexPosition unit (s u) - coordinateToEuclidean (Y p)‖ ≤ 2 * ‖u‖ := by
    intro u hu
    have hdiff : ∀ w ∈ ball (0 : normalReferencePlane V) r',
        DifferentiableAt ℝ (g.complexPosition unit ∘ s) w :=
      fun w hw => ((hs w hw).2.2.2.1).differentiableAt (by simp)
    have hbound : ∀ w ∈ ball (0 : normalReferencePlane V) r',
        ‖fderiv ℝ (g.complexPosition unit ∘ s) w‖ ≤ 2 :=
      fun w hw => ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (hs w hw).2.2.2.2
    have h := (convex_ball (0 : normalReferencePlane V) r').norm_image_sub_le_of_norm_fderiv_le
      hdiff hbound (mem_ball_self hr') hu
    simpa [s0, g.complexPosition_zero unit] using h
  refine ⟨fun z => g.complexParameter unit (s (q z)), fun z hz => ?_⟩
  have hqz : q z ∈ ball (0 : normalReferencePlane V) r' := by
    rw [mem_ball_zero_iff]
    rw [mem_ball_zero_iff] at hz
    linarith [qNorm z]
  obtain ⟨sball, sproj, ssmooth, -, -⟩ := hs (q z) hqz
  have sballr : s (q z) ∈ ball (0 : ℂ) r := ball_subset_ball (by linarith) sball
  have hdiffh : DifferentiableAt ℝ (fun w => s (q w)) z :=
    (ssmooth.differentiableAt (by simp)).comp z (qSmooth.differentiable (by simp) z)
  refine ⟨⟨normalReferencePlaneCoordinates unit (s (q z)), ?_, rfl⟩, ?_, ?_, ?_, ?_⟩
  · rw [mem_ball_zero_iff, LinearIsometryEquiv.norm_map]
    exact mem_ball_zero_iff.mp sball
  · have h : ContDiffAt ℝ ∞ ((Y ∘ g.complexParameter unit) ∘ (s ∘ q)) z :=
      (g.complexCartesian_smooth unit sballr).comp z (ssmooth.comp z qSmooth.contDiffAt)
    exact h
  · have e : coordinateToEuclidean (Y (g.complexParameter unit (s (q z)))) - x =
        (g.complexPosition unit (s (q z)) - g.complexPosition unit 0) +
          (coordinateToEuclidean (Y p) - x) := by
      rw [g.complexPosition_zero unit]
      simp only [UniformTangentGraph.complexPosition, Function.comp_apply]
      abel
    show (normalReferencePlane V).orthogonalProjectionOnto
        (coordinateToEuclidean (Y (g.complexParameter unit (s (q z)))) - x) =
      normalReferencePlaneCoordinates unitV z
    rw [e, map_add, sproj, ← hshift, hq]
    exact sub_add_cancel _ _
  · intro d
    have hslope := g.slope_bound unit embedded regular perpendicular hdiffh sballr d V σ
    have hnear := g.normal_near unit Bp hσ (V := V) sballr
    exact hslope.trans (mul_le_mul_of_nonneg_left hnear (norm_nonneg _))
  · have h := lip (q z) hqz
    calc ‖coordinateToEuclidean (Y (g.complexParameter unit (s (q z)))) -
          coordinateToEuclidean (Y p)‖
        = ‖g.complexPosition unit (s (q z)) - coordinateToEuclidean (Y p)‖ := rfl
      _ ≤ 2 * ‖q z‖ := h
      _ ≤ 2 * (‖z‖ + ρ) := by linarith [qNorm z]

/-- Two continuous functions that never agree on a ball are strictly ordered on it. -/
theorem ball_constant_sign {f g : ℂ → ℝ} {c : ℂ} {R : ℝ} (hf : ContinuousOn f (ball c R))
    (hg : ContinuousOn g (ball c R)) (ne : ∀ z ∈ ball c R, f z ≠ g z) (hc : c ∈ ball c R) :
    (∀ z ∈ ball c R, f z < g z) ∨ (∀ z ∈ ball c R, g z < f z) := by
  have hw : ContinuousOn (fun z => g z - f z) (ball c R) := hg.sub hf
  have conn : IsPreconnected (ball c R) := (convex_ball c R).isPreconnected
  rcases lt_or_gt_of_ne (ne c hc) with h0 | h0
  · left
    intro z hz
    by_contra hcon
    have hle : g z - f z ≤ 0 := by linarith [not_lt.mp hcon]
    have hmem : (0 : ℝ) ∈ Icc (g z - f z) (g c - f c) := ⟨hle, by linarith⟩
    obtain ⟨w, hw', hw0⟩ := conn.intermediate_value hz hc hw hmem
    have hw0' : g w - f w = 0 := hw0
    exact ne w hw' (by linarith)
  · right
    intro z hz
    by_contra hcon
    have hle : 0 ≤ g z - f z := by linarith [not_lt.mp hcon]
    have hmem : (0 : ℝ) ∈ Icc (g c - f c) (g z - f z) := ⟨by linarith, hle⟩
    obtain ⟨w, hw', hw0⟩ := conn.intermediate_value hc hz hw hmem
    have hw0' : g w - f w = 0 := hw0
    exact ne w hw' (by linarith)

/-- **Planar Lemma 2.11 for disjoint graphs.** Two minimal graphs with `|∇uᵢ|² ≤ 1/4` on
`B_{3R}` that never meet are ordered, and their separation and its gradient are controlled
on `B_{R/4}` by the separation `ρ` at the center. -/
theorem disjoint_minimal_graphs_separation {u₁ u₂ : ℂ → ℝ} {R ρ : ℝ} (radius : 0 < R)
    (smooth₁ : ∀ z ∈ ball (0 : ℂ) (3 * R), ContDiffAt ℝ ∞ u₁ z)
    (smooth₂ : ∀ z ∈ ball (0 : ℂ) (3 * R), ContDiffAt ℝ ∞ u₂ z)
    (minimal₁ : ∀ z ∈ ball (0 : ℂ) (3 * R), MinimalGraphEquation u₁ z)
    (minimal₂ : ∀ z ∈ ball (0 : ℂ) (3 * R), MinimalGraphEquation u₂ z)
    (gradient₁ : ∀ z ∈ ball (0 : ℂ) (3 * R), fderiv ℝ u₁ z 1 ^ 2 + fderiv ℝ u₁ z I ^ 2 ≤ 1 / 4)
    (gradient₂ : ∀ z ∈ ball (0 : ℂ) (3 * R), fderiv ℝ u₂ z 1 ^ 2 + fderiv ℝ u₂ z I ^ 2 ≤ 1 / 4)
    (apart : ∀ z ∈ ball (0 : ℂ) (3 * R), u₁ z ≠ u₂ z) (close : |u₂ 0 - u₁ 0| ≤ ρ) :
    ((∀ z ∈ ball (0 : ℂ) (3 * R), u₁ z < u₂ z) ∨ (∀ z ∈ ball (0 : ℂ) (3 * R), u₂ z < u₁ z)) ∧
      ∀ z ∈ ball (0 : ℂ) (R / 4),
        |u₂ z - u₁ z| ≤ minimalGraphSeparationHarnackConstant * ρ ∧
        ∀ d : ℂ, ‖d‖ ≤ 1 → ∀ t : ℝ, 0 < t → t ≤ R / 4 →
          |fderiv ℝ (fun w => u₂ w - u₁ w) z d| ≤
            2 * (minimalGraphSeparationHarnackConstant * ρ) / t + 2 * (7 * (3072 / R)) * t := by
  have openU : IsOpen (ball (0 : ℂ) (3 * R)) := isOpen_ball
  have inside : closedBall (0 : ℂ) (2 * R) ⊆ ball 0 (3 * R) := closedBall_subset_ball (by linarith)
  have hc : (0 : ℂ) ∈ ball (0 : ℂ) (3 * R) := mem_ball_self (by linarith)
  have cont₁ : ContinuousOn u₁ (ball 0 (3 * R)) :=
    fun z hz => (smooth₁ z hz).continuousAt.continuousWithinAt
  have cont₂ : ContinuousOn u₂ (ball 0 (3 * R)) :=
    fun z hz => (smooth₂ z hz).continuousAt.continuousWithinAt
  have sign := ball_constant_sign cont₁ cont₂ apart hc
  refine ⟨sign, ?_⟩
  intro z hz
  have hz3 : z ∈ ball (0 : ℂ) (3 * R) := ball_subset_ball (by linarith) hz
  rcases sign with order | order
  · have ordered : ∀ w ∈ ball (0 : ℂ) R, u₁ w < u₂ w :=
      fun w hw => order w (ball_subset_ball (by linarith) hw)
    have cl : u₂ 0 - u₁ 0 ≤ ρ := (le_abs_self _).trans close
    obtain ⟨sep, -⟩ := planar_minimal_graph_separation_lemma openU radius inside smooth₁ smooth₂
      minimal₁ minimal₂ gradient₁ gradient₂ ordered cl (d := 0) (by simp) hz
      (t := R / 4) (by positivity) le_rfl
    refine ⟨?_, fun d hd t ht htR => (planar_minimal_graph_separation_lemma openU radius inside
      smooth₁ smooth₂ minimal₁ minimal₂ gradient₁ gradient₂ ordered cl hd hz ht htR).2⟩
    rw [abs_of_pos (sub_pos.mpr (order z hz3))]
    exact sep
  · have ordered : ∀ w ∈ ball (0 : ℂ) R, u₂ w < u₁ w :=
      fun w hw => order w (ball_subset_ball (by linarith) hw)
    have cl : u₁ 0 - u₂ 0 ≤ ρ := by
      rw [abs_sub_comm] at close
      exact (le_abs_self _).trans close
    obtain ⟨sep, -⟩ := planar_minimal_graph_separation_lemma openU radius inside smooth₂ smooth₁
      minimal₂ minimal₁ gradient₂ gradient₁ ordered cl (d := 0) (by simp) hz
      (t := R / 4) (by positivity) le_rfl
    refine ⟨?_, fun d hd t ht htR => ?_⟩
    · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (order z hz3))]
      exact sep
    · have h := (planar_minimal_graph_separation_lemma openU radius inside smooth₂ smooth₁
        minimal₂ minimal₁ gradient₂ gradient₁ ordered cl hd hz ht htR).2
      have e : (fun w => u₂ w - u₁ w) = fun w => -(u₁ w - u₂ w) := by
        funext w
        ring
      rw [e, fderiv_fun_neg]
      simpa using h

/-- **CM II Lemma 2.11 (surface level).** Two disjoint `ρ`-close curvature-scale sheets of
embedded minimal surfaces are minimal graphs `u₁`, `u₂` over the first tangent plane on
`B_{r/6}`, with `|∇uᵢ|² ≤ 1/4`, strictly ordered, and on `B_{r/72}`
`|u₂ - u₁| ≤ C · 3ρ` together with the interpolated gradient bound. -/
theorem uniformTangentGraph_sheet_separation {M₁ M₂ : Type*} [TopologicalSpace M₁]
    [ChartedSpace ℂ M₁] [TopologicalSpace M₂] [ChartedSpace ℂ M₂]
    {Y₁ : M₁ → Fin 3 → ℝ} {Y₂ : M₂ → Fin 3 → ℝ}
    {N₁ : M₁ → SurfaceEuclideanSpace} {N₂ : M₂ → SurfaceEuclideanSpace} {p₁ : M₁} {p₂ : M₂}
    {B r : ℝ} (g₁ : UniformTangentGraph Y₁ N₁ p₁ B r) (g₂ : UniformTangentGraph Y₂ N₂ p₂ B r)
    (embedded₁ : IsEmbedding Y₁) (embedded₂ : IsEmbedding Y₂)
    (regular₁ : ∀ q, RegularImmersionChart Y₁ (chartAt ℂ q))
    (regular₂ : ∀ q, RegularImmersionChart Y₂ (chartAt ℂ q))
    (minimal₁ : ∀ q, coordinateMeanCurvature (Y₁ ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (minimal₂ : ∀ q, coordinateMeanCurvature (Y₂ ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (perpendicular₁ : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y₁ ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N₁ q⟫ = 0)
    (perpendicular₂ : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y₂ ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N₂ q⟫ = 0)
    (unit₁ : ‖N₁ p₁‖ = 1) (unit₂ : ‖N₂ p₂‖ = 1) (Bp : 0 ≤ B) (rp : 0 < r)
    (small : 200 * B * r ≤ 1)
    (disjointSheets : ∀ a ∈ ball (0 : normalReferencePlane (N₁ p₁)) r,
      ∀ b ∈ ball (0 : normalReferencePlane (N₂ p₂)) r, Y₁ (g₁.parameter a) ≠ Y₂ (g₂.parameter b))
    {ρ : ℝ} (hρ : 60 * ρ ≤ r)
    (close : ‖coordinateToEuclidean (Y₂ p₂) - coordinateToEuclidean (Y₁ p₁)‖ ≤ ρ) :
    ∃ u₁ u₂ : ℂ → ℝ,
      (∀ z ∈ ball (0 : ℂ) (r / 6),
        coordinateToEuclidean (Y₁ (g₁.complexParameter unit₁ z)) =
          coordinateToEuclidean (Y₁ p₁) +
            (normalReferencePlaneCoordinates unit₁ z : SurfaceEuclideanSpace) + u₁ z • N₁ p₁ ∧
        (∃ b ∈ ball (0 : normalReferencePlane (N₂ p₂)) r,
          coordinateToEuclidean (Y₂ (g₂.parameter b)) =
            coordinateToEuclidean (Y₁ p₁) +
              (normalReferencePlaneCoordinates unit₁ z : SurfaceEuclideanSpace) + u₂ z • N₁ p₁) ∧
        ContDiffAt ℝ ∞ u₁ z ∧ ContDiffAt ℝ ∞ u₂ z ∧
        MinimalGraphEquation u₁ z ∧ MinimalGraphEquation u₂ z ∧
        fderiv ℝ u₁ z 1 ^ 2 + fderiv ℝ u₁ z I ^ 2 ≤ 1 / 4 ∧
        fderiv ℝ u₂ z 1 ^ 2 + fderiv ℝ u₂ z I ^ 2 ≤ 1 / 4) ∧
      u₁ 0 = 0 ∧ |u₂ 0| ≤ 3 * ρ ∧
      ((∀ z ∈ ball (0 : ℂ) (r / 6), u₁ z < u₂ z) ∨ (∀ z ∈ ball (0 : ℂ) (r / 6), u₂ z < u₁ z)) ∧
      ∀ z ∈ ball (0 : ℂ) (r / 72),
        |u₂ z - u₁ z| ≤ minimalGraphSeparationHarnackConstant * (3 * ρ) ∧
        ∀ d : ℂ, ‖d‖ ≤ 1 → ∀ t : ℝ, 0 < t → t ≤ r / 72 →
          |fderiv ℝ (fun w => u₂ w - u₁ w) z d| ≤
            2 * (minimalGraphSeparationHarnackConstant * (3 * ρ)) / t +
              2 * (7 * (3072 / (r / 18))) * t := by
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans close
  have hBr : 4 * B * r ≤ 1 / 50 := by nlinarith
  -- (2.12): the two sheets are nearly parallel
  have tilt := uniformTangentGraph_sheet_tilt g₁ g₂ embedded₁ embedded₂ regular₁ regular₂
    perpendicular₁ perpendicular₂ unit₁ unit₂ Bp disjointSheets (τ := r / 5) (by positivity)
    (by linarith) (by nlinarith) (by linarith) close
  have hT : ‖N₁ p₁ - ⟪N₁ p₁, N₂ p₂⟫ • N₂ p₂‖ ≤ 1 / 6 := by
    by_contra hcon
    have hgt : 1 / 6 < ‖N₁ p₁ - ⟪N₁ p₁, N₂ p₂⟫ • N₂ p₂‖ := lt_of_not_ge hcon
    have h1 := mul_lt_mul_of_pos_left hgt (by positivity : (0 : ℝ) < r / 5)
    have h2 : 200 * B * r * r ≤ 1 * r := mul_le_mul_of_nonneg_right small rp.le
    nlinarith
  obtain ⟨σ, hσ, hσnear⟩ := unit_normal_sign_near unit₁ unit₂
  have near : ‖N₁ p₁ - σ • N₂ p₂‖ ≤ 1 / 4 := by
    have hT2 := pow_le_pow_left₀ (norm_nonneg _) hT 2
    nlinarith [norm_nonneg (N₁ p₁ - σ • N₂ p₂)]
  -- the second sheet over the first tangent plane
  obtain ⟨f₂, hf₂⟩ := uniformTangentGraph_graph_over_plane g₂ unit₂ embedded₂ regular₂
    perpendicular₂ Bp unit₁ hσ near (by linarith) (r' := r / 5) (by positivity) (by linarith)
    close
  have coordsBall (z : ℂ) (hz : z ∈ ball (0 : ℂ) r) :
      normalReferencePlaneCoordinates unit₁ z ∈ ball (0 : normalReferencePlane (N₁ p₁)) r :=
    (normalReferencePlaneCoordinates_ball unit₁).mpr hz
  have sub₁ : ball (0 : ℂ) (r / 6) ⊆ ball 0 r := ball_subset_ball (by linarith)
  have sub₂ : ball (0 : ℂ) (r / 6) ⊆ ball 0 (r / 5 - ρ) := ball_subset_ball (by linarith)
  have graph₁ := referencePlane_minimal_graph embedded₁ regular₁ minimal₁ unit₁
    (x := coordinateToEuclidean (Y₁ p₁)) (f := g₁.complexParameter unit₁) (U := ball 0 r)
    isOpen_ball (fun w hw => g₁.complexCartesian_smooth unit₁ hw)
    (fun w hw => g₁.projection _ (coordsBall w hw))
  have graph₂ := referencePlane_minimal_graph embedded₂ regular₂ minimal₂ unit₁
    (x := coordinateToEuclidean (Y₁ p₁)) (f := f₂) (U := ball 0 (r / 5 - ρ))
    isOpen_ball (fun w hw => (hf₂ w hw).2.1) (fun w hw => (hf₂ w hw).2.2.1)
  obtain ⟨u₁, hu₁⟩ : ∃ u : ℂ → ℝ, u = fun z =>
      ⟪coordinateToEuclidean (Y₁ (g₁.complexParameter unit₁ z)) -
        coordinateToEuclidean (Y₁ p₁), N₁ p₁⟫ := ⟨_, rfl⟩
  obtain ⟨u₂, hu₂⟩ : ∃ u : ℂ → ℝ, u = fun z =>
      ⟪coordinateToEuclidean (Y₂ (f₂ z)) - coordinateToEuclidean (Y₁ p₁), N₁ p₁⟫ := ⟨_, rfl⟩
  have smooth₁ : ∀ z ∈ ball (0 : ℂ) (r / 6), ContDiffAt ℝ ∞ u₁ z := fun z hz => by
    rw [hu₁]; exact (graph₁ z (sub₁ hz)).1
  have smooth₂ : ∀ z ∈ ball (0 : ℂ) (r / 6), ContDiffAt ℝ ∞ u₂ z := fun z hz => by
    rw [hu₂]; exact (graph₂ z (sub₂ hz)).1
  have minimalGraph₁ : ∀ z ∈ ball (0 : ℂ) (r / 6), MinimalGraphEquation u₁ z := fun z hz => by
    rw [hu₁]; exact (graph₁ z (sub₁ hz)).2
  have minimalGraph₂ : ∀ z ∈ ball (0 : ℂ) (r / 6), MinimalGraphEquation u₂ z := fun z hz => by
    rw [hu₂]; exact (graph₂ z (sub₂ hz)).2
  have gradient₁ : ∀ z ∈ ball (0 : ℂ) (r / 6),
      fderiv ℝ u₁ z 1 ^ 2 + fderiv ℝ u₁ z I ^ 2 ≤ 1 / 4 := by
    intro z hz
    have hzr := sub₁ hz
    have slope : ∀ d, |⟪fderiv ℝ (g₁.complexPosition unit₁) z d, N₁ p₁⟫| ≤
        ‖fderiv ℝ (g₁.complexPosition unit₁) z d‖ * (4 * B * r) := by
      intro d
      have hslope := g₁.slope_bound unit₁ embedded₁ regular₁ perpendicular₁ (h := id)
        differentiableAt_id (by simpa using hzr) d (N₁ p₁) 1
      simp only [Function.comp_id, id, one_smul] at hslope
      have hnear := g₁.normal_near unit₁ Bp (σ := 1) (Or.inl rfl) (V := N₁ p₁) hzr
      simp only [one_smul, sub_self, norm_zero, zero_add] at hnear
      exact hslope.trans (mul_le_mul_of_nonneg_left hnear (norm_nonneg _))
    rw [hu₁]
    exact referencePlane_graph_gradient unit₁ (X := g₁.complexPosition unit₁)
      (x := coordinateToEuclidean (Y₁ p₁)) isOpen_ball hzr
      ((g₁.complexPosition_smooth unit₁ hzr).differentiableAt (by simp))
      (fun w hw => g₁.projection _ (coordsBall w hw)) (by positivity) (by linarith) slope
  have gradient₂ : ∀ z ∈ ball (0 : ℂ) (r / 6),
      fderiv ℝ u₂ z 1 ^ 2 + fderiv ℝ u₂ z I ^ 2 ≤ 1 / 4 := by
    intro z hz
    have hz₂ := sub₂ hz
    obtain ⟨-, hsmooth, -, hslope, -⟩ := hf₂ z hz₂
    rw [hu₂]
    exact referencePlane_graph_gradient unit₁ (X := fun w => coordinateToEuclidean (Y₂ (f₂ w)))
      (x := coordinateToEuclidean (Y₁ p₁)) isOpen_ball hz₂
      ((coordinateToEuclidean.contDiff.contDiffAt.comp z hsmooth).differentiableAt (by simp))
      (fun w hw => (hf₂ w hw).2.2.1) (κ := ‖N₁ p₁ - σ • N₂ p₂‖ + 4 * B * r)
      (by positivity) (by linarith) hslope
  have inj : Function.Injective coordinateToEuclidean := fun a b hab => by
    simpa [surfaceCartesian_toEuclidean] using congrArg surfaceCartesianEquiv hab
  have sheet₁ : ∀ z ∈ ball (0 : ℂ) r, coordinateToEuclidean (Y₁ (g₁.complexParameter unit₁ z)) =
      coordinateToEuclidean (Y₁ p₁) +
        (normalReferencePlaneCoordinates unit₁ z : SurfaceEuclideanSpace) + u₁ z • N₁ p₁ := by
    intro z hz
    rw [hu₁]
    exact g₁.graph _ (coordsBall z hz)
  have sheet₂ : ∀ z ∈ ball (0 : ℂ) (r / 5 - ρ), coordinateToEuclidean (Y₂ (f₂ z)) =
      coordinateToEuclidean (Y₁ p₁) +
        (normalReferencePlaneCoordinates unit₁ z : SurfaceEuclideanSpace) + u₂ z • N₁ p₁ := by
    intro z hz
    rw [hu₂]
    exact referencePlane_decomposition unit₁ (hf₂ z hz).2.2.1
  have apart : ∀ z ∈ ball (0 : ℂ) (r / 6), u₁ z ≠ u₂ z := by
    intro z hz heq
    obtain ⟨⟨b, hb, hfb⟩, -⟩ := hf₂ z (sub₂ hz)
    apply disjointSheets (normalReferencePlaneCoordinates unit₁ z) (coordsBall z (sub₁ hz)) b
      (ball_subset_ball (by linarith) hb)
    apply inj
    have e₁ := sheet₁ z (sub₁ hz)
    have e₂ := sheet₂ z (sub₂ hz)
    rw [hfb] at e₂
    rw [heq] at e₁
    exact e₁.trans e₂.symm
  have zero₁ : u₁ 0 = 0 := by
    rw [hu₁]
    simp only [g₁.complexParameter_zero unit₁, sub_self, inner_zero_left]
  have zero₂ : |u₂ 0| ≤ 3 * ρ := by
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (r / 5 - ρ) := mem_ball_self (by linarith)
    obtain ⟨-, -, -, -, hdist⟩ := hf₂ 0 h0
    rw [norm_zero, zero_add] at hdist
    rw [hu₂]
    show |⟪coordinateToEuclidean (Y₂ (f₂ 0)) - coordinateToEuclidean (Y₁ p₁), N₁ p₁⟫| ≤ 3 * ρ
    have hcs := abs_real_inner_le_norm
      (coordinateToEuclidean (Y₂ (f₂ 0)) - coordinateToEuclidean (Y₁ p₁)) (N₁ p₁)
    rw [unit₁, mul_one] at hcs
    have htri := norm_sub_le_norm_sub_add_norm_sub (coordinateToEuclidean (Y₂ (f₂ 0)))
      (coordinateToEuclidean (Y₂ p₂)) (coordinateToEuclidean (Y₁ p₁))
    linarith
  have e3 : 3 * (r / 18) = r / 6 := by ring
  have planar := disjoint_minimal_graphs_separation (u₁ := u₁) (u₂ := u₂) (R := r / 18)
    (ρ := 3 * ρ) (by positivity) (by rw [e3]; exact smooth₁) (by rw [e3]; exact smooth₂)
    (by rw [e3]; exact minimalGraph₁) (by rw [e3]; exact minimalGraph₂)
    (by rw [e3]; exact gradient₁) (by rw [e3]; exact gradient₂) (by rw [e3]; exact apart)
    (by rw [zero₁, sub_zero]; exact zero₂)
  rw [e3] at planar
  refine ⟨u₁, u₂, ?_, zero₁, zero₂, planar.1, ?_⟩
  · intro z hz
    obtain ⟨⟨b, hb, hfb⟩, -⟩ := hf₂ z (sub₂ hz)
    refine ⟨sheet₁ z (sub₁ hz), ⟨b, ball_subset_ball (by linarith) hb, ?_⟩, smooth₁ z hz,
      smooth₂ z hz, minimalGraph₁ z hz, minimalGraph₂ z hz, gradient₁ z hz, gradient₂ z hz⟩
    rw [← hfb]
    exact sheet₂ z (sub₂ hz)
  · intro z hz
    have hz' : z ∈ ball (0 : ℂ) (r / 18 / 4) := by
      rw [show r / 18 / 4 = r / 72 by ring]
      exact hz
    obtain ⟨sep, grad⟩ := planar.2 z hz'
    exact ⟨sep, fun d hd t ht htR => grad d hd t ht (by linarith)⟩

/-- **CM II Lemma 2.11 for one surface.** Two disjoint `ρ`-close curvature-scale sheets of a
single embedded minimal surface. -/
theorem uniformTangentGraph_same_surface_sheet_separation {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ} {N : M → SurfaceEuclideanSpace} {p₁ p₂ : M}
    {B r : ℝ} (g₁ : UniformTangentGraph Y N p₁ B r) (g₂ : UniformTangentGraph Y N p₂ B r)
    (embedded : IsEmbedding Y) (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (perpendicular : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    (unit₁ : ‖N p₁‖ = 1) (unit₂ : ‖N p₂‖ = 1) (Bp : 0 ≤ B) (rp : 0 < r)
    (small : 200 * B * r ≤ 1)
    (disjointSheets : ∀ a ∈ ball (0 : normalReferencePlane (N p₁)) r,
      ∀ b ∈ ball (0 : normalReferencePlane (N p₂)) r, g₁.parameter a ≠ g₂.parameter b)
    {ρ : ℝ} (hρ : 60 * ρ ≤ r)
    (close : ‖coordinateToEuclidean (Y p₂) - coordinateToEuclidean (Y p₁)‖ ≤ ρ) :
    ∃ u₁ u₂ : ℂ → ℝ,
      (∀ z ∈ ball (0 : ℂ) (r / 6),
        coordinateToEuclidean (Y (g₁.complexParameter unit₁ z)) =
          coordinateToEuclidean (Y p₁) +
            (normalReferencePlaneCoordinates unit₁ z : SurfaceEuclideanSpace) + u₁ z • N p₁ ∧
        (∃ b ∈ ball (0 : normalReferencePlane (N p₂)) r,
          coordinateToEuclidean (Y (g₂.parameter b)) =
            coordinateToEuclidean (Y p₁) +
              (normalReferencePlaneCoordinates unit₁ z : SurfaceEuclideanSpace) + u₂ z • N p₁) ∧
        ContDiffAt ℝ ∞ u₁ z ∧ ContDiffAt ℝ ∞ u₂ z ∧
        MinimalGraphEquation u₁ z ∧ MinimalGraphEquation u₂ z ∧
        fderiv ℝ u₁ z 1 ^ 2 + fderiv ℝ u₁ z I ^ 2 ≤ 1 / 4 ∧
        fderiv ℝ u₂ z 1 ^ 2 + fderiv ℝ u₂ z I ^ 2 ≤ 1 / 4) ∧
      u₁ 0 = 0 ∧ |u₂ 0| ≤ 3 * ρ ∧
      ((∀ z ∈ ball (0 : ℂ) (r / 6), u₁ z < u₂ z) ∨ (∀ z ∈ ball (0 : ℂ) (r / 6), u₂ z < u₁ z)) ∧
      ∀ z ∈ ball (0 : ℂ) (r / 72),
        |u₂ z - u₁ z| ≤ minimalGraphSeparationHarnackConstant * (3 * ρ) ∧
        ∀ d : ℂ, ‖d‖ ≤ 1 → ∀ t : ℝ, 0 < t → t ≤ r / 72 →
          |fderiv ℝ (fun w => u₂ w - u₁ w) z d| ≤
            2 * (minimalGraphSeparationHarnackConstant * (3 * ρ)) / t +
              2 * (7 * (3072 / (r / 18))) * t :=
  uniformTangentGraph_sheet_separation g₁ g₂ embedded embedded regular regular minimal minimal
    perpendicular perpendicular unit₁ unit₂ Bp rp small
    (fun a ha b hb h => disjointSheets a ha b hb (embedded.injective h)) hρ close

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.uniformTangentGraph_sheet_tilt
#print axioms TwoAxisHelicoid.uniformTangentGraph_sheet_separation
#print axioms TwoAxisHelicoid.uniformTangentGraph_same_surface_sheet_separation
