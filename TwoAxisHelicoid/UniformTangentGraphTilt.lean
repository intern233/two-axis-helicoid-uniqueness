import TwoAxisHelicoid.DisjointSheetTilt
import TwoAxisHelicoid.UniformMinimalTangentGraph
import TwoAxisHelicoid.SurfaceParameterChartLift
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Curvature-scale graphs: tangency, quadratic height, and the tilt of disjoint sheets

For a `UniformTangentGraph` of an embedded surface with a normal field `N`
orthogonal to the chart tangent planes:

* the differential of the graph parametrization is orthogonal to `N` along the
  graph (`UniformTangentGraph.tangent`), by the chart factorization
  `embedded_surface_parameter_chart_derivative`;
* the height over the tangent plane is quadratic,
  `|⟨X(s u) - X p, N p⟩| ≤ 8 B ‖u‖²` (`UniformTangentGraph.height_bound`);
* two such graphs of surfaces with disjoint images and `ρ`-close centers are
  nearly parallel: `τ sin θ ≤ ρ + 80 B τ²` (`uniformTangentGraph_tilt`,
  CM II (2.12) at the curvature scale).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Metric Filter Topology
open scoped Topology ContDiff RealInnerProductSpace

namespace UniformTangentGraph
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  {Y : M → Fin 3 → ℝ} {N : M → SurfaceEuclideanSpace} {p : M} {B r : ℝ}

/-- The graph parametrization is tangent to the surface. -/
theorem tangent (g : UniformTangentGraph Y N p B r) (embedded : IsEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (perpendicular : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {u : normalReferencePlane (N p)} (hu : u ∈ ball 0 r) (v : normalReferencePlane (N p)) :
    ⟪fderiv ℝ ((coordinateToEuclidean ∘ Y) ∘ g.parameter) u v, N (g.parameter u)⟫ = 0 := by
  have hX := (g.smooth u hu).differentiableAt (by simp)
  have hY : HasFDerivAt (Y ∘ g.parameter)
      ((surfaceCartesianEquiv : SurfaceEuclideanSpace →L[ℝ] (Fin 3 → ℝ)).comp
        (fderiv ℝ ((coordinateToEuclidean ∘ Y) ∘ g.parameter) u)) u := by
    have h := surfaceCartesianEquiv.hasFDerivAt.comp u hX.hasFDerivAt
    have hfun : (surfaceCartesianEquiv ∘ ((coordinateToEuclidean ∘ Y) ∘ g.parameter)) =
        Y ∘ g.parameter := by
      funext w
      simp only [Function.comp_apply, surfaceCartesian_toEuclidean]
    rw [hfun] at h
    exact h
  obtain ⟨D, -, factor⟩ := embedded_surface_parameter_chart_derivative embedded
    (regular (g.parameter u)) (mem_chart_source ℂ _) hY
  have key := congrArg (fun L => L v) factor
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at key
  have hp := perpendicular (g.parameter u) (D v)
  rw [key, surfaceEuclidean_toCartesian] at hp
  exact hp

/-- The height of the graph over its tangent plane is quadratic. -/
theorem height_bound (g : UniformTangentGraph Y N p B r) (embedded : IsEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (perpendicular : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    (Bp : 0 ≤ B) {u : normalReferencePlane (N p)} (hu : u ∈ ball 0 r) :
    |⟪coordinateToEuclidean (Y (g.parameter u)) - coordinateToEuclidean (Y p), N p⟫| ≤
      8 * B * ‖u‖ ^ 2 := by
  let X := (coordinateToEuclidean ∘ Y) ∘ g.parameter
  let f : ℝ → ℝ := fun t => ⟪X (t • u) - coordinateToEuclidean (Y p), N p⟫
  have inside (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : t • u ∈ ball (0 : normalReferencePlane (N p)) r := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht.1]
    have := mem_ball_zero_iff.mp hu
    nlinarith [norm_nonneg u, ht.2]
  have derivative (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt f ⟪fderiv ℝ X (t • u) u, N p⟫ t := by
    have hX := ((g.smooth _ (inside t ht)).differentiableAt (by simp)).hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ => t • u) u t := by
      simpa using (hasDerivAt_id t).smul_const u
    have hcurve := (hX.comp_hasDerivAt t hline).sub_const (coordinateToEuclidean (Y p))
    have h := hcurve.inner (𝕜 := ℝ) (hasDerivAt_const t (N p))
    rw [inner_zero_right, zero_add] at h
    exact h
  have bound (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) : ‖⟪fderiv ℝ X (t • u) u, N p⟫‖ ≤ 8 * B * ‖u‖ ^ 2 := by
    have htI : t ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self ht
    have tan := g.tangent embedded regular perpendicular (inside t htI) u
    have split : ⟪fderiv ℝ X (t • u) u, N p⟫ =
        ⟪fderiv ℝ X (t • u) u, N p - N (g.parameter (t • u))⟫ := by
      rw [inner_sub_right, tan, sub_zero]
    rw [Real.norm_eq_abs, split]
    have h1 := abs_real_inner_le_norm (fderiv ℝ X (t • u) u) (N p - N (g.parameter (t • u)))
    have h2 := g.speed _ (inside t htI) u
    have h3 := g.normal_change _ (inside t htI)
    rw [norm_sub_rev] at h3
    have h4 : ‖t • u‖ ≤ ‖u‖ := by
      rw [norm_smul, Real.norm_of_nonneg ht.1]
      nlinarith [norm_nonneg u, ht.2.le]
    have h5 : ‖N p - N (g.parameter (t • u))‖ ≤ 4 * B * ‖u‖ :=
      h3.trans (mul_le_mul_of_nonneg_left h4 (by positivity))
    calc |⟪fderiv ℝ X (t • u) u, N p - N (g.parameter (t • u))⟫|
        ≤ ‖fderiv ℝ X (t • u) u‖ * ‖N p - N (g.parameter (t • u))‖ := h1
      _ ≤ (2 * ‖u‖) * (4 * B * ‖u‖) :=
          mul_le_mul h2 h5 (norm_nonneg _) (by positivity)
      _ = 8 * B * ‖u‖ ^ 2 := by ring
  have mvt := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := f) (fun t ht => (derivative t ht).hasDerivWithinAt) bound 1 (right_mem_Icc.mpr zero_le_one)
  have f0 : f 0 = 0 := by simp [f, X, g.center]
  have f1 : f 1 = ⟪coordinateToEuclidean (Y (g.parameter u)) - coordinateToEuclidean (Y p), N p⟫ := by
    simp [f, X]
  rw [f0, f1, sub_zero, sub_zero, mul_one, Real.norm_eq_abs] at mvt
  exact mvt

end UniformTangentGraph

/-- **Tilt of disjoint nearby curvature-scale graphs** (CM II (2.12)). -/
theorem uniformTangentGraph_tilt {M₁ M₂ : Type*} [TopologicalSpace M₁] [ChartedSpace ℂ M₁]
    [TopologicalSpace M₂] [ChartedSpace ℂ M₂]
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
    (disjointImages : ∀ a b, Y₁ a ≠ Y₂ b) {ρ τ : ℝ} (hτ : 0 < τ) (hρτ : ρ ≤ τ)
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
    have hn : ‖(K₁.orthogonalProjectionOnto v : K₁)‖ ≤ ‖v‖ := K₁.norm_orthogonalProjectionOnto_apply_le v
    have hn2 : ‖(K₁.orthogonalProjectionOnto v : K₁)‖ ^ 2 ≤ ‖v‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hn 2
    exact hb.trans (mul_le_mul_of_nonneg_left hn2 (by positivity))
  have height₂ (w : SurfaceEuclideanSpace) (hw : ‖w‖ < r) : |h₂ w| ≤ 8 * B * ‖w‖ ^ 2 := by
    have hb := g₂.height_bound embedded₂ regular₂ perpendicular₂ Bp
      (projBall₂ w (mem_ball_zero_iff.mpr hw))
    have hn : ‖(K₂.orthogonalProjectionOnto w : K₂)‖ ≤ ‖w‖ := K₂.norm_orthogonalProjectionOnto_apply_le w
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
  have graph₁ := g₁.graph ⟨v, memv⟩ (mem_ball_zero_iff.mpr (by simpa using hvr))
  have graph₂ := g₂.graph ⟨w, memw⟩ (mem_ball_zero_iff.mpr (by simpa using hwr))
  apply disjointImages (g₁.parameter ⟨v, memv⟩) (g₂.parameter ⟨w, memw⟩)
  have inj : Function.Injective coordinateToEuclidean := fun a b hab => by
    simpa [surfaceCartesian_toEuclidean] using congrArg surfaceCartesianEquiv hab
  apply inj
  rw [graph₁, graph₂]
  simpa [h₁, h₂, pv, pw] using equal

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.UniformTangentGraph.height_bound
#print axioms TwoAxisHelicoid.uniformTangentGraph_tilt
