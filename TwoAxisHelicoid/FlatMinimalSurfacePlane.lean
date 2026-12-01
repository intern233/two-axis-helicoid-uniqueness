import TwoAxisHelicoid.MinimalNormalParameterDerivative
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.LocallyConstant.Basic

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Topology Function
open scoped Topology ContDiff RealInnerProductSpace

/-- Zero derivatives in the actual smooth charts imply local constancy
on the original surface. -/
theorem chartwise_zero_derivative_locally_constant {M F : Type*}
    [TopologicalSpace M] [ChartedSpace ℂ M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : M → F}
    (zero : ∀ q : M, ∀ z∈(chartAt ℂ q).target,
      DifferentiableAt ℝ (f ∘ (chartAt ℂ q).symm) z ∧
      fderiv ℝ (f ∘ (chartAt ℂ q).symm) z=0) : IsLocallyConstant f := by
  apply (IsLocallyConstant.iff_eventually_eq f).mpr
  intro p
  let e := chartAt ℂ p
  have source : p∈e.source := mem_chart_source ℂ p
  obtain ⟨r,rp,sub⟩ := Metric.isOpen_iff.mp e.open_target (e p) (e.map_source source)
  have near : ∀ᶠ q in 𝓝 p, e q∈Metric.ball (e p) r :=
    (e.continuousAt source).eventually (Metric.ball_mem_nhds (e p) rp)
  filter_upwards [e.open_source.mem_nhds source,near] with q hq inside
  have equal := Metric.isOpen_ball.is_const_of_fderiv_eq_zero
    (convex_ball (e p) r).isPreconnected
    (fun z hz => (zero p z (sub hz)).1.differentiableWithinAt)
    (fun z hz => (zero p z (sub hz)).2) inside (Metric.mem_ball_self rp)
  change f (e.symm (e q))=f (e.symm (e p)) at equal
  simpa only [e.left_inv hq,e.left_inv source] using equal

/-- A connected embedded minimal surface whose actual principal
curvature vanishes everywhere lies in one affine plane. The continuous
unit normal and all derivative identifications are explicit geometric
data; no completeness or end description enters this implication. -/
theorem minimal_zero_curvature_affine_plane {M : Type*}
    [TopologicalSpace M] [PreconnectedSpace M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (embedded : IsEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    {N : M → SurfaceEuclideanSpace} (continuous : Continuous N) (unit : ∀ q, ‖N q‖=1)
    (perpendicular : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫=0)
    (zero : ∀ q, surfaceCurvatureScale Y q=0) (o : M) :
    (∀ q, N q=N o) ∧ ∀ q, ⟪N o,coordinateToEuclidean (Y q)⟫=
      ⟪N o,coordinateToEuclidean (Y o)⟫ := by
  have coordinate (q : M) (z : ℂ) (hz : z∈(chartAt ℂ q).target) :=
    coordinateToEuclidean.hasFDerivAt.comp z
      (((regular q z hz).1.differentiableAt (by simp)).hasFDerivAt)
  have normalConstant : IsLocallyConstant N := by
    apply chartwise_zero_derivative_locally_constant
    intro q z hz
    obtain ⟨A,derivative,length⟩ := minimal_normal_parameter_derivative embedded regular minimal
      continuous unit perpendicular (coordinate q z hz)
    refine ⟨derivative.differentiableAt,?_⟩
    rw [derivative.fderiv]
    apply ContinuousLinearMap.ext
    intro v
    change A v=0
    exact norm_eq_zero.mp (by simpa only [zero,zero_mul] using (length v).1)
  have constant (q : M) : N q=N o := normalConstant.apply_eq_of_preconnectedSpace q o
  refine ⟨constant,?_⟩
  let h := fun q : M => ⟪N o,coordinateToEuclidean (Y q)⟫
  have heightConstant : IsLocallyConstant h := by
    apply chartwise_zero_derivative_locally_constant
    intro q z hz
    have d := (innerSL ℝ (N o)).hasFDerivAt.comp z (coordinate q z hz)
    refine ⟨d.differentiableAt,?_⟩
    change fderiv ℝ ((innerSL ℝ (N o)) ∘ coordinateToEuclidean ∘ Y ∘ (chartAt ℂ q).symm) z=0
    rw [d.fderiv]
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨_,_,length⟩ := minimal_normal_parameter_derivative embedded regular minimal
      continuous unit perpendicular (coordinate q z hz)
    change ⟪N o,coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) z v)⟫=0
    simpa only [constant,real_inner_comm,ContinuousLinearMap.comp_apply] using (length v).2
  exact fun q => heightConstant.apply_eq_of_preconnectedSpace q o

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.chartwise_zero_derivative_locally_constant
#print axioms TwoAxisHelicoid.minimal_zero_curvature_affine_plane
