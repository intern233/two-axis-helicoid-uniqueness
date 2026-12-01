import TwoAxisHelicoid.NormalPlaneProjectionIsomorphism
import Mathlib.Analysis.InnerProductSpace.Calculus

namespace TwoAxisHelicoid
open Complex Set Filter Topology
open scoped Topology ContDiff RealInnerProductSpace

theorem normal_projection_kernel_length {n₀ n w : SurfaceEuclideanSpace}
    (unit : ‖n₀‖ = 1) (near : ‖n - n₀‖ ≤ 1/4)
    (kernel : fixedNormalProjection n₀ w = 0) : ‖w‖ ≤ 2*|⟪w,n⟫| := by
  rw [fixedNormalProjection_apply, projectedTangentVelocity, sub_eq_zero] at kernel
  have length : ‖w‖ = |⟪w,n₀⟫| := by
    have h := congrArg norm kernel
    simpa only [norm_smul, Real.norm_eq_abs, unit, mul_one] using h
  have changeInner := abs_real_inner_le_norm w (n₀-n)
  rw [inner_sub_right, norm_sub_rev] at changeInner
  have bound : |⟪w,n₀⟫-⟪w,n⟫| ≤ ‖w‖/4 := changeInner.trans (by
    simpa only [div_eq_mul_inv, one_mul] using mul_le_mul_of_nonneg_left near (norm_nonneg w))
  have triangle := abs_sub (⟪w,n₀⟫-⟪w,n⟫) (-⟪w,n⟫)
  simp only [sub_neg_eq_add, sub_add_cancel, abs_neg] at triangle
  rw [← length] at triangle
  linarith [abs_nonneg ⟪w,n⟫]

/-- The second derivative of a graph over a fixed plane is controlled
by the actual derivative of its unit normal. This is a quantitative
geometric identity; no elliptic regularity estimate is an input. -/
theorem projected_surface_second_derivative_bound
    {n₀ c : SurfaceEuclideanSpace} (unit : ‖n₀‖ = 1)
    {F N : normalReferencePlane n₀ → SurfaceEuclideanSpace}
    {u : normalReferencePlane n₀} {A : normalReferencePlane n₀ →L[ℝ] SurfaceEuclideanSpace}
    (smooth : ContDiffAt ℝ 2 F u) (normal : HasFDerivAt N A u)
    (near : ‖N u - n₀‖ ≤ 1/4)
    (projection : ∀ᶠ y in 𝓝 u, fixedNormalProjection n₀ (F y-c) = (y : SurfaceEuclideanSpace))
    (tangent : ∀ᶠ y in 𝓝 u, ∀ v, ⟪fderiv ℝ F y v,N y⟫ = 0)
    {B C : ℝ} (_Bp : 0 ≤ B) (Cp : 0 ≤ C)
    (normalBound : ∀ v, ‖A v‖ ≤ B*‖v‖)
    (speedBound : ∀ v, ‖fderiv ℝ F u v‖ ≤ C*‖v‖) :
    ∀ v w, ‖fderiv ℝ (fderiv ℝ F) u v w‖ ≤ 2*B*C*‖v‖*‖w‖ := by
  let K := normalReferencePlane n₀
  let P := fixedNormalProjection n₀
  have first (v : K) : ∀ᶠ y in 𝓝 u, P (fderiv ℝ F y v) = (v : SurfaceEuclideanSpace) := by
    filter_upwards [eventually_eventually_nhds.mpr projection, smooth.eventually (by norm_num)] with y hy sy
    have germ : (fun x => P (F x-c)) =ᶠ[𝓝 y] (fun x : K => (x : SurfaceEuclideanSpace)) := hy
    have h := (P.hasFDerivAt.comp y ((sy.differentiableAt (by norm_num)).hasFDerivAt.sub_const c)).congr_of_eventuallyEq germ.symm
    have equality := h.unique K.subtypeL.hasFDerivAt
    exact DFunLike.congr_fun equality v
  have derivative : DifferentiableAt ℝ (fderiv ℝ F) u :=
    (smooth.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  intro v w
  let H := fun y : K => fderiv ℝ F y w
  let D := (fderiv ℝ (fderiv ℝ F) u).flip w
  have dH : HasFDerivAt H D u := by
    simpa only [ContinuousLinearMap.comp_zero, zero_add] using
      derivative.hasFDerivAt.clm_apply (hasFDerivAt_const w u)
  have kernel : P (D v) = 0 := by
    have firstw : P ∘ H =ᶠ[𝓝 u] (fun _ => (w : SurfaceEuclideanSpace)) := first w
    have zero := (P.hasFDerivAt.comp u dH).congr_of_eventuallyEq firstw.symm
    have equality := zero.unique (hasFDerivAt_const (w : SurfaceEuclideanSpace) u)
    exact DFunLike.congr_fun equality v
  have orthogonal : (fun y => ⟪H y,N y⟫) =ᶠ[𝓝 u] (fun _ => (0 : ℝ)) :=
    tangent.mono fun y hy => hy w
  have zero := (dH.inner ℝ normal).congr_of_eventuallyEq orthogonal.symm
  have equality := DFunLike.congr_fun (zero.unique (hasFDerivAt_const (0 : ℝ) u)) v
  have relation : ⟪H u,A v⟫ + ⟪D v,N u⟫ = 0 := equality
  have length := normal_projection_kernel_length unit near kernel
  have innerBound : |⟪D v,N u⟫| ≤ (B*‖v‖)*(C*‖w‖) := by
    have opposite : ⟪D v,N u⟫ = -⟪H u,A v⟫ := by linarith
    rw [opposite, abs_neg]
    have h := (abs_real_inner_le_norm (H u) (A v)).trans
      (mul_le_mul (speedBound w) (normalBound v) (norm_nonneg _) (by positivity))
    simpa only [mul_comm] using h
  exact length.trans (by nlinarith [innerBound])

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.normal_projection_kernel_length
#print axioms TwoAxisHelicoid.projected_surface_second_derivative_bound
