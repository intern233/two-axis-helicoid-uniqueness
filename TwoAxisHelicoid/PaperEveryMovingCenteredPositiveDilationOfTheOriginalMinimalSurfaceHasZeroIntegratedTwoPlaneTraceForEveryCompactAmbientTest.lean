import TwoAxisHelicoid.PaperEveryCompactAmbientTestOnEveryRescaledWholeSurfaceHasZeroTotalTangentialHessianTrace
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter MeasureTheory Manifold Topology InnerProductSpace
open scoped Manifold Topology ContDiff RealInnerProductSpace
/-- Translating a test in the Euclidean ambient space moves its full
Hessian without changing the two tangent vectors or the area measure. -/
theorem the_full_second_derivative_of_a_translated_smooth_spatial_test_is_its_actual_hessian_at_the_translated_point
    (ψ:E3→ℝ)(sm:ContDiff ℝ ∞ ψ)(v:E3):
    let F:=fun y:E3=>ψ (y-v)
    (∀y,fderiv ℝ F y=fderiv ℝ ψ (y-v)) ∧ ∀y,fderiv ℝ (fderiv ℝ F) y=fderiv ℝ (fderiv ℝ ψ) (y-v):=by
  intro F
  have shift(y:E3):HasFDerivAt (fun x:E3=>x-v) (ContinuousLinearMap.id ℝ E3) y:=(hasFDerivAt_id y).sub_const v
  have first(y:E3):fderiv ℝ F y=fderiv ℝ ψ (y-v):=by
    simpa only [F,Function.comp_def,ContinuousLinearMap.comp_id] using (((sm.differentiable (by simp) _).hasFDerivAt.comp y (shift y)).fderiv)
  refine ⟨first,?_⟩
  have eq:fderiv ℝ F=fun y=>fderiv ℝ ψ (y-v):=funext first
  intro y
  rw [eq]
  simpa only [F,Function.comp_def,ContinuousLinearMap.comp_id] using ((((sm.fderiv_right (m:=∞) (by simp)).differentiable (by simp) _).hasFDerivAt.comp y (shift y)).fderiv)
theorem PaperSurface.integral_tangential_hessian_trace_at_every_moving_center_and_every_positive_physical_scale
    (s:PaperSurface){a:ℝ}(ap:0<a)(v:E3)(ψ:E3→ℝ)(sm:ContDiff ℝ ∞ ψ)(cp:HasCompactSupport ψ):
    let Z:=fun p:s.carrier=>a • coordinateToEuclidean (s.position p)-v
    let μ:=s.physicalRiemannianArea
    ∃T:s.carrier→ℝ,Continuous T ∧ Integrable T μ ∧ (∫p,T p ∂μ)=0 ∧
      ∀p,∃u w:E3,inner ℝ u w=0 ∧ ‖u‖=1 ∧ ‖w‖=1 ∧
        T p=fderiv ℝ (fderiv ℝ ψ) (Z p) u u+fderiv ℝ (fderiv ℝ ψ) (Z p) w w:=by
  intro Z μ
  let F:=fun y:E3=>ψ (y-v)
  have smooth:ContDiff ℝ ∞ F:=sm.comp (contDiff_id.sub contDiff_const)
  have proper:IsProperMap (fun y:E3=>y-v):=(Homeomorph.subRight v).isClosedEmbedding.isProperMap
  have compact:HasCompactSupport F:=by
    apply (proper.isCompact_preimage cp).of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ ((isClosed_tsupport ψ).preimage proper.continuous)
    exact fun y hy=>subset_tsupport _ (show y-v∈Function.support ψ from hy)
  obtain ⟨T,ct,int,zero,data⟩:=s.integral_tangential_hessian_trace_at_every_physical_scale ap F smooth compact
  refine ⟨T,ct,int,zero,?_⟩
  intro p
  obtain ⟨u,w,ort,nu,nw,eq⟩:=data p
  refine ⟨u,w,ort,nu,nw,?_⟩
  have hs:=(the_full_second_derivative_of_a_translated_smooth_spatial_test_is_its_actual_hessian_at_the_translated_point ψ sm v).2 (a • coordinateToEuclidean (s.position p))
  change T p=fderiv ℝ (fderiv ℝ F) _ u u+fderiv ℝ (fderiv ℝ F) _ w w at eq
  rwa [hs] at eq
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_full_second_derivative_of_a_translated_smooth_spatial_test_is_its_actual_hessian_at_the_translated_point
#print axioms TwoAxisHelicoid.Paper.PaperSurface.integral_tangential_hessian_trace_at_every_moving_center_and_every_positive_physical_scale
