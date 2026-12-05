import TwoAxisHelicoid.PaperIntrinsicLipschitzOnConvexDisk
import TwoAxisHelicoid.PaperTrueHarmonicParametersForArea
import TwoAxisHelicoid.PaperCompactParameterTestExtension
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Operator.Gradient.NormSquared
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Manifold Bundle
open scoped Manifold ContDiff RealInnerProductSpace NNReal
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- A true conformal parameter is locally Lipschitz in intrinsic distance with
constant arbitrarily close to its differential's actual scale. -/
theorem conformal_parameter_has_local_intrinsic_lipschitz_constant_arbitrarily_close_to_its_metric_factor
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] [PreconnectedSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (Φ : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ M ∞)
    {scale : ℂ → ℝ} (cl : ContinuousOn scale Φ.source) (pos : ∀ z ∈ Φ.source, 0 < scale z)
    (metric : ∀ z ∈ Φ.source, ∀ v : ℂ, let w := mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ z v
      g.inner (Φ z) w w = (scale z)^2 * ‖v‖^2)
    {z : ℂ} (hz : z ∈ Φ.source) {ε : ℝ} (ep : 0 < ε) :
    letI := intrinsicSurfaceMetric g
    ∃ r > 0, ball z r ⊆ Φ.source ∧ LipschitzOnWith (Real.toNNReal (scale z+ε)) Φ (ball z r) := by
  let _ := intrinsicSurfaceMetric g
  have lt : scale z < scale z + ε := lt_add_of_pos_right _ ep
  have near := (cl.continuousAt (Φ.open_source.mem_nhds hz)).tendsto.eventually_lt_const lt
  obtain ⟨r,rp,good⟩ := Metric.mem_nhds_iff.mp (near.and (Φ.open_source.mem_nhds hz))
  have inside (x:ℂ) (hx:x∈ball z r) : x∈Φ.source := (good hx).2
  refine ⟨r,rp,fun _ hx=>inside _ hx,?_⟩
  apply intrinsic_lipschitz_on_convex_of_speed g Φ (convex_ball z r) _
  · intro x hx
    exact (Φ.contMDiffOn_toFun.contMDiffAt (Φ.open_source.mem_nhds (inside x hx))).of_le (by simp)
  · intro x hx v
    dsimp only
    rw [metric _ (inside _ hx) v,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (pos _ (inside _ hx)).le,
      Real.sqrt_sq (norm_nonneg _),Real.coe_toNNReal _ (add_nonneg (pos _ hz).le ep.le)]
    exact mul_le_mul_of_nonneg_right (good hx).1.le (norm_nonneg _)

/-- The physical norm of the gradient of a smooth scalar field is controlled
by its coordinate differential divided by the conformal scale, with no loss. -/
theorem physical_gradient_square_is_bounded_by_the_square_of_the_coordinate_differential_bound_divided_by_the_true_conformal_factor
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (Φ : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ M ∞)
    {z : ℂ} (hz : z ∈ Φ.source) {scale B : ℝ} (pos : 0 < scale)
    (metric : ∀ v : ℂ, let w := mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ z v
      g.inner (Φ z) w w = scale^2 * ‖v‖^2)
    {f : M → ℝ} (sm : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f)
    (bd : ‖fderiv ℝ (f ∘ Φ) z‖ ≤ scale*B) :
    normGradSqFun (I:=𝓘(ℝ,ℂ)) g f (Φ z) ≤ B^2 := by
  let grad := gradFun (I:=𝓘(ℝ,ℂ)) g f (Φ z)
  let loc := PartialDiffeomorph.isLocalDiffeomorphAt (I:=𝓘(ℝ,ℂ)) (J:=𝓘(ℝ,ℂ)) (n:=∞) Φ hz
  obtain ⟨v₀,hv₀⟩ := (loc.mfderivToContinuousLinearEquiv (by simp)).surjective grad
  let v : ℂ := v₀
  have hv : mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ z v = grad := hv₀
  have measure := metric v
  change g.inner (Φ z) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ z v) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ z v) = _ at measure
  rw [hv] at measure
  have chain := mfderiv_comp z (sm.mdifferentiable (by simp) (Φ z)) (loc.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at chain
  change fderiv ℝ (f ∘ Φ) z = (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) f (Φ z) : ℂ →L[ℝ] ℝ).comp
    (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ z : ℂ →L[ℝ] ℂ) at chain
  have atv : fderiv ℝ (f ∘ Φ) z v = mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) f (Φ z) grad := by
    rw [chain]
    exact congrArg _ hv
  have eq : fderiv ℝ (f ∘ Φ) z v = scale^2 * ‖v‖^2 :=
    atv.trans ((inner_gradFun (I:=𝓘(ℝ,ℂ)) g f (Φ z) grad).symm.trans measure)
  have est := ((fderiv ℝ (f ∘ Φ) z).le_opNorm v).trans (mul_le_mul_of_nonneg_right bd (norm_nonneg _))
  rw [eq,Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))] at est
  change g.inner (Φ z) grad grad ≤ _
  rw [measure,←mul_pow]
  by_cases zero : ‖v‖=0
  · rw [zero,mul_zero]
    norm_num
    exact sq_nonneg B
  · have p : 0 < scale*‖v‖ := mul_pos pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm zero))
    have le : scale*‖v‖ ≤ B := by
      apply (mul_le_mul_iff_left₀ p).mp
      nlinarith only [est]
    exact pow_le_pow_left₀ p.le le 2
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.conformal_parameter_has_local_intrinsic_lipschitz_constant_arbitrarily_close_to_its_metric_factor
#print axioms TwoAxisHelicoid.Paper.physical_gradient_square_is_bounded_by_the_square_of_the_coordinate_differential_bound_divided_by_the_true_conformal_factor
