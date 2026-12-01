import TwoAxisHelicoid.TubeSheetBetweenWalls
import TwoAxisHelicoid.MinimalGraphHessianCurvature
import TwoAxisHelicoid.ImmersedMinimalParametrization
import TwoAxisHelicoid.MinimalSurfaceGraphChart

/-!
# R1′: upgrading an extended sheet (steps S2 and S3 on the extension)

In the exhaustion of `convex_exhaustion_lift`, the sheet over `Aₙ` is good: strictly between
the walls, with small tilt. Step S1 extends it to a graph over the `r`-neighbourhood
`W = N_r(Aₙ)`, with height `v` of slope `≤ s₁` but no betweenness. This file upgrades it.

* `section_height_minimal_graph`: a horizontal section of a regular minimal immersion is a
  smooth graph solving the minimal graph equation (no embedding is used).
* `lipschitz_of_slope_on_convex`: the mean value inequality for the height.
* `sheet_between_walls_on_extension` (S2): R1 applied to `(u₁, v)` and `(v, u₃)` on `W`, with
  constant scale `r₁`, gives `u₁ < v < u₃` on `N_{r-8r₁}(Aₙ)`. Thinness on that set follows
  from betweenness on `Aₙ` and the Lipschitz bounds. Presence comes from points of `Σ` on the
  vertical segments over `k₀`, as in hypothesis (P) of study §4.12(A).
* `sheet_slope_from_walls` (S3): between δ-Lipschitz walls of gap `≤ w₀`, a minimal graph
  with slope `≤ 1/4` has `|∇v(u)| ≤ w₀/t + 2δ + 7·3072 t/ρ_H`. This combines
  `sheet_slope_of_between` with the Heinz bound `minimal_graph_second_derivative_heinz`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Function Topology Metric
open scoped Topology ContDiff

/-- A horizontal section of a regular minimal immersion is a smooth minimal graph. -/
theorem section_height_minimal_graph {N : Type*} [TopologicalSpace N] [ChartedSpace ℂ N]
    {X : N → Fin 3 → ℝ}
    (regular : ∀ q, RegularImmersionChart X (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (X ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {ψ : ℂ → N} {W : Set ℂ} (openW : IsOpen W)
    (continuous : ∀ w ∈ W, ContinuousAt ψ w)
    (smooth : ∀ w ∈ W, ContDiffAt ℝ ∞ (fun z => X (ψ z)) w)
    (projection : ∀ w ∈ W, spatialGraphProjection 0 1 (X (ψ w)) = w) :
    ∀ w ∈ W, X (ψ w) = euclideanGraph (fun z => X (ψ z) 2) w ∧
      ContDiffAt ℝ ∞ (fun z => X (ψ z) 2) w ∧ MinimalGraphEquation (fun z => X (ψ z) 2) w := by
  have graph : ∀ w ∈ W, X (ψ w) = euclideanGraph (fun z => X (ψ z) 2) w := by
    intro w hw
    have coordinates := projection w hw
    ext i
    fin_cases i
    · exact congrArg Complex.re coordinates
    · exact congrArg Complex.im coordinates
    · rfl
  intro w hw
  have smoothH : ContDiffAt ℝ ∞ (fun z => X (ψ z) 2) w :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).contDiff.contDiffAt.comp w
      (smooth w hw)
  have zero := continuous_minimal_surface_parameter regular minimal (continuous w hw) (smooth w hw)
  have equal : X ∘ ψ =ᶠ[𝓝 w] euclideanGraph (fun z => X (ψ z) 2) := by
    filter_upwards [openW.mem_nhds hw] with z hz
    exact graph z hz
  rw [coordinateMeanCurvature_congr equal] at zero
  exact ⟨graph w hw, smoothH,
    (euclideanGraph_zero_mean_curvature_iff (smoothH.of_le (by norm_num))).mp zero⟩

/-- The mean value inequality for a function of bounded slope on a convex set. -/
theorem lipschitz_of_slope_on_convex {v : ℂ → ℝ} {B : Set ℂ} (convex : Convex ℝ B)
    (differentiable : ∀ x ∈ B, DifferentiableAt ℝ v x) {s : ℝ} (nonnegative : 0 ≤ s)
    (slope : ∀ x ∈ B, ∀ d, |fderiv ℝ v x d| ≤ s * ‖d‖) :
    ∀ x ∈ B, ∀ z ∈ B, |v z - v x| ≤ s * ‖z - x‖ := by
  intro x hx z hz
  have bound : ∀ y ∈ B, ‖fderiv ℝ v y‖ ≤ s := fun y hy =>
    ContinuousLinearMap.opNorm_le_bound _ nonnegative (fun d => by
      rw [Real.norm_eq_abs]
      exact slope y hy d)
  have estimate := convex.norm_image_sub_le_of_norm_fderiv_le differentiable bound hx hz
  rwa [Real.norm_eq_abs] at estimate

/-- The vertical offset between two wall midpoints over the same point. -/
theorem wallMidpoint_sub_norm (u₁ v u₃ : ℂ → ℝ) (x : ℂ) :
    ‖coordinateToEuclidean (wallMidpoint u₁ v x - wallMidpoint u₁ u₃ x)‖ ≤ |v x - u₃ x| / 2 := by
  have bound := physical_norm_le_radius_add_height (wallMidpoint u₁ v x - wallMidpoint u₁ u₃ x)
  have radius : catenoidSpatialRadius (wallMidpoint u₁ v x - wallMidpoint u₁ u₃ x) = 0 := by
    change ‖spatialGraphProjection 0 1 (wallMidpoint u₁ v x - wallMidpoint u₁ u₃ x)‖ = 0
    rw [spatialGraphProjection_sub_wallMidpoint, spatialGraphProjection_wallMidpoint, sub_self,
      norm_zero]
  have height : (wallMidpoint u₁ v x - wallMidpoint u₁ u₃ x) 2 = (v x - u₃ x) / 2 := by
    rw [Pi.sub_apply, wallMidpoint_height, wallMidpoint_height]
    ring
  rw [radius, height, abs_div, abs_two] at bound
  linarith

/-- The same, with the moving wall in the first slot. -/
theorem wallMidpoint_sub_norm' (u₁ v u₃ : ℂ → ℝ) (x : ℂ) :
    ‖coordinateToEuclidean (wallMidpoint v u₃ x - wallMidpoint u₁ u₃ x)‖ ≤ |v x - u₁ x| / 2 := by
  have bound := physical_norm_le_radius_add_height (wallMidpoint v u₃ x - wallMidpoint u₁ u₃ x)
  have radius : catenoidSpatialRadius (wallMidpoint v u₃ x - wallMidpoint u₁ u₃ x) = 0 := by
    change ‖spatialGraphProjection 0 1 (wallMidpoint v u₃ x - wallMidpoint u₁ u₃ x)‖ = 0
    rw [spatialGraphProjection_sub_wallMidpoint, spatialGraphProjection_wallMidpoint, sub_self,
      norm_zero]
  have height : (wallMidpoint v u₃ x - wallMidpoint u₁ u₃ x) 2 = (v x - u₁ x) / 2 := by
    rw [Pi.sub_apply, wallMidpoint_height, wallMidpoint_height]
    ring
  rw [radius, height, abs_div, abs_two] at bound
  linarith

/-- A point of `Σ` on the vertical segment over `x` strictly between two heights is present. -/
theorem trapped_presence_of_vertical {M : Type*} {Y : M → Fin 3 → ℝ} {U : Set ℂ}
    {u₁ u₃ : ℂ → ℝ} {x : ℂ} (hx : x ∈ U) {q : M}
    (vertical : spatialGraphProjection 0 1 (Y q) = x) (low : u₁ x < Y q 2) (high : Y q 2 < u₃ x)
    {r : ℝ} (wide : u₃ x - u₁ x < 2 * r) : TrappedPresence Y U u₁ u₃ x r := by
  refine ⟨q, ⟨by rw [vertical]; exact hx, by rw [vertical]; exact low, by rw [vertical]; exact high⟩, ?_⟩
  have bound := physical_norm_le_radius_add_height (Y q - wallMidpoint u₁ u₃ x)
  have radius : catenoidSpatialRadius (Y q - wallMidpoint u₁ u₃ x) = 0 := by
    change ‖spatialGraphProjection 0 1 (Y q - wallMidpoint u₁ u₃ x)‖ = 0
    rw [spatialGraphProjection_sub_wallMidpoint, vertical, sub_self, norm_zero]
  have height : (Y q - wallMidpoint u₁ u₃ x) 2 = Y q 2 - (u₁ x + u₃ x) / 2 := by
    rw [Pi.sub_apply, wallMidpoint_height]
  rw [radius, height, zero_add] at bound
  have offset : |Y q 2 - (u₁ x + u₃ x) / 2| < r := by
    rw [abs_lt]
    constructor <;> linarith
  linarith

/-- **R1′, S2 on the extension.** -/
theorem sheet_between_walls_on_extension {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ} (continuousY : Continuous Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {O : Set (Fin 3 → ℝ)} (proper : ∀ K, IsCompact K → K ⊆ O → IsCompact (Y ⁻¹' K))
    {F : ℂ → Fin 3 → ℝ} (avoid : ∀ q, ∀ a ∈ ball (0 : ℂ) 1, F a ≠ Y q)
    {Ω : Set ℂ} {u₁ u₃ : ℂ → ℝ} (continuous₁ : ContinuousOn u₁ Ω)
    (continuous₃ : ContinuousOn u₃ Ω) {δ : ℝ} (nonnegativeδ : 0 ≤ δ)
    (lipschitz : ∀ x ρ, closedBall x ρ ⊆ Ω → ∀ z ∈ closedBall x ρ,
      |u₁ z - u₁ x| ≤ δ * ‖z - x‖ ∧ |u₃ z - u₃ x| ≤ δ * ‖z - x‖)
    (lower : ∀ z ∈ Ω, ∃ a ∈ ball (0 : ℂ) 1, F a = wallGraphPoint u₁ z)
    (upper : ∀ z ∈ Ω, ∃ a ∈ ball (0 : ℂ) 1, F a = wallGraphPoint u₃ z)
    {w₀ : ℝ} (gap : ∀ z ∈ Ω, u₃ z - u₁ z ≤ w₀) {r₁ : ℝ}
    (room : ∀ z ∈ Ω, ∀ P, ‖coordinateToEuclidean (P - wallMidpoint u₁ u₃ z)‖ ≤ 9 * r₁ → P ∈ O)
    {A : Set ℂ} (convexA : Convex ℝ A) {r : ℝ} (inside : thickening r A ⊆ Ω)
    {v : ℂ → ℝ} {s₁ : ℝ} (nonnegativeS : 0 ≤ s₁) (continuousV : ContinuousOn v (thickening r A))
    (lipschitzV : ∀ x ∈ thickening r A, ∀ z ∈ thickening r A, |v z - v x| ≤ s₁ * ‖z - x‖)
    (sheet : ∀ z ∈ thickening r A, ∃ a ∈ ball (0 : ℂ) 1, F a = wallGraphPoint v z)
    (betweenA : ∀ u ∈ A, u₁ u < v u ∧ v u < u₃ u) {k₀ : ℂ} (hk₀ : k₀ ∈ A)
    (presentBelow : ∃ q, spatialGraphProjection 0 1 (Y q) = k₀ ∧ u₁ k₀ < Y q 2 ∧ Y q 2 < v k₀)
    (presentAbove : ∃ q, spatialGraphProjection 0 1 (Y q) = k₀ ∧ v k₀ < Y q 2 ∧ Y q 2 < u₃ k₀)
    (positive₁ : 0 < r₁) (margin : 8 * r₁ < r) (small : δ ≤ 1 / 1600)
    (smallV : s₁ ≤ 1 / 1600) (thin : w₀ + (s₁ + δ) * r ≤ r₁ / 100) :
    ∀ x ∈ thickening (r - 8 * r₁) A, u₁ x < v x ∧ v x < u₃ x := by
  set W := thickening r A with hW
  set V := thickening (r - 8 * r₁) A with hV
  have openW : IsOpen W := isOpen_thickening
  have positiveR : 0 < r := by linarith
  have positiveV : 0 < r - 8 * r₁ := by linarith
  have hk₀V : k₀ ∈ V := self_subset_thickening positiveV A hk₀
  have hk₀W : k₀ ∈ W := self_subset_thickening positiveR A hk₀
  have connected : IsPreconnected V := (convexA.thickening _).isPreconnected
  set δ' := max δ s₁ with hδ'
  have small' : δ' ≤ 1 / 1600 := max_le small smallV
  have δle : δ ≤ δ' := le_max_left _ _
  have sle : s₁ ≤ δ' := le_max_right _ _
  have lipPair : ∀ x ρ, closedBall x ρ ⊆ W → ∀ z ∈ closedBall x ρ,
      (|u₁ z - u₁ x| ≤ δ' * ‖z - x‖ ∧ |v z - v x| ≤ δ' * ‖z - x‖) ∧
      (|v z - v x| ≤ δ' * ‖z - x‖ ∧ |u₃ z - u₃ x| ≤ δ' * ‖z - x‖) := by
    intro x ρ hball z hz
    have hxρ : x ∈ closedBall x ρ := mem_closedBall_self (le_trans dist_nonneg hz)
    have walls := lipschitz x ρ (hball.trans inside) z hz
    have sheetBound := lipschitzV x (hball hxρ) z (hball hz)
    have norm := norm_nonneg (z - x)
    have w₁ : δ * ‖z - x‖ ≤ δ' * ‖z - x‖ := mul_le_mul_of_nonneg_right δle norm
    have w₂ : s₁ * ‖z - x‖ ≤ δ' * ‖z - x‖ := mul_le_mul_of_nonneg_right sle norm
    exact ⟨⟨walls.1.trans w₁, sheetBound.trans w₂⟩, ⟨sheetBound.trans w₂, walls.2.trans w₁⟩⟩
  have lowerWalls : TrappedWalls Y W u₁ v δ' :=
    TrappedWalls.of_disk_walls continuousY regular minimal openW (continuous₁.mono inside)
      continuousV small' (fun x ρ hb z hz => (lipPair x ρ hb z hz).1)
      (fun z hz => lower z (inside hz)) sheet avoid
  have upperWalls : TrappedWalls Y W v u₃ δ' :=
    TrappedWalls.of_disk_walls continuousY regular minimal openW continuousV
      (continuous₃.mono inside) small' (fun x ρ hb z hz => (lipPair x ρ hb z hz).2)
      sheet (fun z hz => upper z (inside hz)) avoid
  have growth₀ : 0 ≤ (s₁ + δ) * r := mul_nonneg (by linarith) positiveR.le
  have thinV : ∀ x ∈ V, |v x - u₁ x| ≤ r₁ / 100 ∧ |u₃ x - v x| ≤ r₁ / 100 := by
    intro x hx
    obtain ⟨u, hu, hd⟩ := mem_thickening_iff.mp hx
    have near : ‖x - u‖ < r := by
      rw [← dist_eq_norm]
      linarith
    have uW : u ∈ W := self_subset_thickening positiveR A hu
    have xW : x ∈ W := mem_thickening_iff.mpr ⟨u, hu, by linarith⟩
    have ballΩ : closedBall u ‖x - u‖ ⊆ Ω := by
      intro y hy
      apply inside
      apply mem_thickening_iff.mpr
      refine ⟨u, hu, ?_⟩
      have close : dist y u ≤ ‖x - u‖ := hy
      linarith
    have xmem : x ∈ closedBall u ‖x - u‖ := by
      rw [mem_closedBall, dist_eq_norm]
    obtain ⟨l₁, l₃⟩ := lipschitz u ‖x - u‖ ballΩ x xmem
    have sheetBound := lipschitzV u uW x xW
    have betweenU := betweenA u hu
    have gapU := gap u (inside uW)
    have growth : (s₁ + δ) * ‖x - u‖ ≤ (s₁ + δ) * r :=
      mul_le_mul_of_nonneg_left near.le (by linarith)
    rw [abs_le] at l₁ l₃ sheetBound
    obtain ⟨b₁, b₂⟩ := betweenU
    constructor
    · rw [abs_le]
      constructor <;> nlinarith
    · rw [abs_le]
      constructor <;> nlinarith
  have marginV : ∀ x ∈ V, closedBall x (8 * r₁) ⊆ W := by
    intro x hx y hy
    obtain ⟨u, hu, hd⟩ := mem_thickening_iff.mp hx
    apply mem_thickening_iff.mpr
    refine ⟨u, hu, ?_⟩
    have triangle := dist_triangle y x u
    have hy' : dist y x ≤ 8 * r₁ := hy
    linarith
  have xΩ : ∀ x ∈ V, x ∈ Ω := fun x hx =>
    inside (marginV x hx (mem_closedBall_self (by linarith)))
  have lowerBalls : ∀ x ∈ V,
      {P | ‖coordinateToEuclidean (P - wallMidpoint u₁ v x)‖ ≤ 8 * r₁} ⊆ O := by
    intro x hx P hP
    have hP' : ‖coordinateToEuclidean (P - wallMidpoint u₁ v x)‖ ≤ 8 * r₁ := hP
    apply room x (xΩ x hx)
    have split : P - wallMidpoint u₁ u₃ x =
        (P - wallMidpoint u₁ v x) + (wallMidpoint u₁ v x - wallMidpoint u₁ u₃ x) := by abel
    rw [split, map_add]
    have offset := wallMidpoint_sub_norm u₁ v u₃ x
    have thin' := (thinV x hx).2
    rw [abs_sub_comm] at thin'
    calc ‖coordinateToEuclidean (P - wallMidpoint u₁ v x) +
          coordinateToEuclidean (wallMidpoint u₁ v x - wallMidpoint u₁ u₃ x)‖
        ≤ ‖coordinateToEuclidean (P - wallMidpoint u₁ v x)‖ +
          ‖coordinateToEuclidean (wallMidpoint u₁ v x - wallMidpoint u₁ u₃ x)‖ := norm_add_le _ _
      _ ≤ 8 * r₁ + |v x - u₃ x| / 2 := add_le_add hP' offset
      _ ≤ 9 * r₁ := by linarith
  have upperBalls : ∀ x ∈ V,
      {P | ‖coordinateToEuclidean (P - wallMidpoint v u₃ x)‖ ≤ 8 * r₁} ⊆ O := by
    intro x hx P hP
    have hP' : ‖coordinateToEuclidean (P - wallMidpoint v u₃ x)‖ ≤ 8 * r₁ := hP
    apply room x (xΩ x hx)
    have split : P - wallMidpoint u₁ u₃ x =
        (P - wallMidpoint v u₃ x) + (wallMidpoint v u₃ x - wallMidpoint u₁ u₃ x) := by abel
    rw [split, map_add]
    have offset := wallMidpoint_sub_norm' u₁ v u₃ x
    have thin' := (thinV x hx).1
    calc ‖coordinateToEuclidean (P - wallMidpoint v u₃ x) +
          coordinateToEuclidean (wallMidpoint v u₃ x - wallMidpoint u₁ u₃ x)‖
        ≤ ‖coordinateToEuclidean (P - wallMidpoint v u₃ x)‖ +
          ‖coordinateToEuclidean (wallMidpoint v u₃ x - wallMidpoint u₁ u₃ x)‖ := norm_add_le _ _
      _ ≤ 8 * r₁ + |v x - u₁ x| / 2 := add_le_add hP' offset
      _ ≤ 9 * r₁ := by linarith
  have lowerScale : TrappedScale Y W u₁ v V (fun _ => r₁) :=
    ⟨continuousOn_const, fun _ _ => positive₁, marginV, fun x hx => (thinV x hx).1,
      trappedScale_proper_of_proper proper lowerBalls⟩
  have upperScale : TrappedScale Y W v u₃ V (fun _ => r₁) :=
    ⟨continuousOn_const, fun _ _ => positive₁, marginV, fun x hx => (thinV x hx).2,
      trappedScale_proper_of_proper proper upperBalls⟩
  obtain ⟨q₁, vert₁, low₁, high₁⟩ := presentBelow
  obtain ⟨q₃, vert₃, low₃, high₃⟩ := presentAbove
  have between₀ := betweenA k₀ hk₀
  have gap₀ := gap k₀ (inside hk₀W)
  have presence₁ : TrappedPresence Y W u₁ v k₀ r₁ :=
    trapped_presence_of_vertical hk₀W vert₁ low₁ high₁ (by linarith)
  have presence₃ : TrappedPresence Y W v u₃ k₀ r₁ :=
    trapped_presence_of_vertical hk₀W vert₃ low₃ high₃ (by linarith)
  exact f6_sheet_between_walls lowerWalls upperWalls lowerScale upperScale connected hk₀V
    between₀.1 between₀.2 presence₁ presence₃

/-- **R1′, S3 on the extension.** -/
theorem sheet_slope_from_walls {v u₁ u₃ : ℂ → ℝ} {Ω W : Set ℂ} {u : ℂ} {t ρH δ w₀ κ s₁ : ℝ}
    (positiveT : 0 < t) (positiveρ : 0 < ρH)
    (smooth : ∀ y ∈ W, ContDiffAt ℝ ∞ v y) (minimalV : ∀ y ∈ W, MinimalGraphEquation v y)
    (slopeV : ∀ y ∈ W, ∀ d, |fderiv ℝ v y d| ≤ s₁ * ‖d‖) (smallV : s₁ ≤ 1 / 4)
    (balls : ∀ y ∈ closedBall u t, ball y ρH ⊆ W)
    (between : ∀ y ∈ closedBall u t, u₁ y ≤ v y ∧ v y ≤ u₃ y)
    (lipschitz : ∀ x ρ, closedBall x ρ ⊆ Ω → ∀ z ∈ closedBall x ρ,
      |u₁ z - u₁ x| ≤ δ * ‖z - x‖ ∧ |u₃ z - u₃ x| ≤ δ * ‖z - x‖)
    (wallsBall : closedBall u t ⊆ Ω) (gap : u₃ u - u₁ u ≤ w₀)
    (bound : w₀ / t + 2 * δ + 7 * (3072 / ρH) * t ≤ κ) :
    ∀ d, |fderiv ℝ v u d| ≤ κ * ‖d‖ := by
  have unitBound : ∀ d : ℂ, ‖d‖ = 1 → |fderiv ℝ v u d| ≤ κ := by
    intro d hd
    have length : ∀ s ∈ Icc (0 : ℝ) t, ‖u + s • d - u‖ = s := by
      intro s hs
      rw [add_sub_cancel_left, norm_smul, hd, mul_one, Real.norm_eq_abs, abs_of_nonneg hs.1]
    have onSegment : ∀ s ∈ Icc (0 : ℝ) t, u + s • d ∈ closedBall u t := by
      intro s hs
      rw [mem_closedBall, dist_eq_norm, length s hs]
      exact hs.2
    have inW : ∀ s ∈ Icc (0 : ℝ) t, u + s • d ∈ W := fun s hs =>
      balls _ (onSegment s hs) (mem_ball_self positiveρ)
    have second : ∀ s ∈ Icc (0 : ℝ) t,
        |fderiv ℝ (fun y => fderiv ℝ v y d) (u + s • d) d| ≤ 7 * (3072 / ρH) := by
      intro s hs
      have yW := inW s hs
      have e₁ : |fderiv ℝ v (u + s • d) 1| ≤ s₁ := by
        simpa using slopeV _ yW 1
      have e₂ : |fderiv ℝ v (u + s • d) I| ≤ s₁ := by
        simpa using slopeV _ yW I
      have nonneg : 0 ≤ s₁ := (abs_nonneg _).trans e₁
      have q₁ : fderiv ℝ v (u + s • d) 1 ^ 2 ≤ s₁ ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) e₁ 2
      have q₂ : fderiv ℝ v (u + s • d) I ^ 2 ≤ s₁ ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) e₂ 2
      have q₀ : s₁ ^ 2 ≤ 1 / 16 := by nlinarith
      have gradient : fderiv ℝ v (u + s • d) 1 ^ 2 + fderiv ℝ v (u + s • d) I ^ 2 ≤ 1 / 4 := by
        linarith
      exact minimal_graph_second_derivative_heinz positiveρ
        (fun x hx => smooth x (balls _ (onSegment s hs) hx))
        (fun x hx => minimalV x (balls _ (onSegment s hs) hx)) gradient hd.le
    have main := sheet_slope_of_between (S := W) (fun y hy => (smooth y hy).of_le (by norm_num))
      positiveT inW (fun s hs => between _ (onSegment s hs))
      (fun s hs => by
        have walls := lipschitz u t wallsBall _ (onSegment s hs)
        rw [length s hs] at walls
        exact walls)
      second
    have shrink : (u₃ u - u₁ u) / t ≤ w₀ / t := div_le_div_of_nonneg_right gap positiveT.le
    linarith
  intro d
  by_cases zero : d = 0
  · rw [zero, map_zero, abs_zero, norm_zero, mul_zero]
  · have positiveD : 0 < ‖d‖ := norm_pos_iff.mpr zero
    set e : ℂ := (‖d‖⁻¹ : ℝ) • d with he
    have unitE : ‖e‖ = 1 := by
      rw [he, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ positiveD.ne']
    have scale : d = ‖d‖ • e := by
      rw [he, smul_smul, mul_inv_cancel₀ positiveD.ne', one_smul]
    have value : fderiv ℝ v u d = ‖d‖ * fderiv ℝ v u e := by
      conv_lhs => rw [scale]
      rw [map_smul, smul_eq_mul]
    rw [value, abs_mul, abs_norm]
    calc ‖d‖ * |fderiv ℝ v u e| ≤ ‖d‖ * κ :=
          mul_le_mul_of_nonneg_left (unitBound e unitE) positiveD.le
      _ = κ * ‖d‖ := mul_comm _ _

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.section_height_minimal_graph
#print axioms TwoAxisHelicoid.lipschitz_of_slope_on_convex
#print axioms TwoAxisHelicoid.wallMidpoint_sub_norm
#print axioms TwoAxisHelicoid.trapped_presence_of_vertical
#print axioms TwoAxisHelicoid.sheet_between_walls_on_extension
#print axioms TwoAxisHelicoid.sheet_slope_from_walls
