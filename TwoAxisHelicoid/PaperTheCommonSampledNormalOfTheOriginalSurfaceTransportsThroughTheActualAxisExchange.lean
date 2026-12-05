import TwoAxisHelicoid.PaperPlaneNormalLimitsAtAllPositiveScales
import TwoAxisHelicoid.PaperFiniteRadialTiltConformalEnd
import TwoAxisHelicoid.PaperExchangeAxisCurvature
import TwoAxisHelicoid.PaperDoubleNormalSheetOrientationIndependence
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

theorem originalPlaneNormalLimitAtAllScales.of_linear_isometry_and_pointwise_normal_sign
    {P:Type*}{X W X' W':P→E3}{m:E3}(U:E3≃ₗᵢ[ℝ]E3)
    (pos:∀p,X' p=U (X p))(sign:∀p,W' p=U (W p) ∨ W' p= -U (W p))
    (lim:originalPlaneNormalLimitAtAllScales X W m):
    originalPlaneNormalLimitAtAllScales X' W' (U m):=by
  intro x perp ρ ε rp ep
  have orth:inner ℝ (U.symm x) m=0:=by
    rw [←U.inner_map_map (U.symm x) m,U.apply_symm_apply,perp]
  obtain ⟨δ,dp,close⟩:=lim _ orth ρ ε rp ep
  refine ⟨δ,dp,?_⟩
  intro b small
  obtain ⟨p,near,tilt⟩:=close b small
  refine ⟨p,?_,?_⟩
  · rw [pos,←map_smul,←U.apply_symm_apply x,U.dist_map]
    exact near
  have lo:‖U (W p)-U m‖<ε ∨ ‖U (W p)+U m‖<ε:=by simpa only [←map_sub,←map_add,U.norm_map] using tilt
  rcases sign p with eq|eq
  · rwa [eq]
  · rw [eq]
    rcases lo with left|right
    · right
      rw [show -U (W p)+U m= -(U (W p)-U m) by abel,norm_neg]
      exact left
    · left
      rw [show -U (W p)-U m= -(U (W p)+U m) by abel,norm_neg]
      exact right

/-- The material tangent planes and both choices of the geometric unit
normal are carried to the swapped surface by the actual ambient isometry. -/
theorem the_axis_exchange_preserves_all_original_plane_normal_approximations
    (s:PaperSurface){N N':E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    (normal':IsGeometricUnitNormalField (s.transport exchangeAxisFrame).image N')
    {m:E3}(lim:originalPlaneNormalLimitAtAllScales (coordinateToEuclidean ∘ s.position)
      (N ∘ coordinateToEuclidean ∘ s.position) m):
    let t:=s.transport exchangeAxisFrame
    originalPlaneNormalLimitAtAllScales (coordinateToEuclidean ∘ t.position)
      (N' ∘ coordinateToEuclidean ∘ t.position) (exchangeAxisIsometry m):=by
  intro t
  let X:=coordinateToEuclidean ∘ s.position
  let Z:=coordinateToEuclidean ∘ t.position
  let U:=exchangeAxisIsometry
  have pos(p:s.carrier):Z p=U (X p):=by
    change coordinateToEuclidean ((s.transport exchangeAxisFrame).position p)=exchangeAxisIsometry (coordinateToEuclidean (s.position p))
    simpa only [one_smul] using exchangeAxis_scaled_position s 1 p
  obtain ⟨_,nu,no⟩:=original_geometric_normal_in_physical_chart s rfl normal
  obtain ⟨_,vu,vo⟩:=original_geometric_normal_in_physical_chart t rfl normal'
  apply lim.of_linear_isometry_and_pointwise_normal_sign U pos
  intro p
  let e:=chartAt ℂ p
  let D:=fderiv ℝ (s.position ∘ e.symm) (e p)
  let D':=fderiv ℝ (t.position ∘ e.symm) (e p)
  have dx:DifferentiableAt ℝ (s.position ∘ e.symm) (e p):=(s.regular_charts p _ (e.map_source (mem_chart_source ℂ p))).1.differentiableAt (by simp)
  have d:D'=axisExchangeLinear.toContinuousLinearMap.comp D:=by
    have eq:t.position ∘ e.symm=axisExchangeLinear.toContinuousLinearMap ∘ (s.position ∘ e.symm):=funext fun w=>exchangeAxis_position s _
    rw [show D'=fderiv ℝ (t.position ∘ e.symm) (e p) from rfl,eq]
    exact (axisExchangeLinear.toContinuousLinearMap.hasFDerivAt.comp _ dx.hasFDerivAt).fderiv
  let H:=coordinateToEuclidean.comp D'
  have inj:Injective H:=surfaceCartesianEquiv.symm.injective.comp (t.regular_charts p _ (e.map_source (mem_chart_source ℂ p))).2
  have ort(v:ℂ):inner ℝ (H v) (U (N (X p)))=0:=by
    have h:H v=U (coordinateToEuclidean (D v)):=by dsimp only [H];rw [d];rfl
    rw [h,U.inner_map_map]
    exact no p v
  exact regular_plane_unit_normal_choices inj ((U.norm_map _).trans (nu p)) (vu p) ort (vo p)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.originalPlaneNormalLimitAtAllScales.of_linear_isometry_and_pointwise_normal_sign
#print axioms TwoAxisHelicoid.Paper.the_axis_exchange_preserves_all_original_plane_normal_approximations
