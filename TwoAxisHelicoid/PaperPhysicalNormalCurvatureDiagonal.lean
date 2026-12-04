import TwoAxisHelicoid.MinimalNonpositiveCurvature
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology Metric Manifold Bundle
open scoped Topology ContDiff Manifold RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Riemannian.Geodesic
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- The full physical normal acceleration along any tangent direction,
with the sharp curvature scale of a minimal immersion. -/
theorem minimal_physical_second_form_diagonal_bound
    {M:Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (Y:M→Fin 3→ℝ)
    (smooth:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3→ℝ) ∞ Y)
    (isometric:∀ p v w,inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w)=g.inner p v w)
    (q:M) (reg:RegularImmersionChart Y (chartAt ℂ q))
    (mn:coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0) (v:TangentSpace 𝓘(ℝ,ℂ) q) :
    (fun y:SurfaceEuclideanSpace=>‖y‖) (secondFundamentalFormAmbientAt g (euclideanMetric (E:=SurfaceEuclideanSpace))
      (coordinateToEuclidean ∘ Y) q v v)≤surfaceCurvatureScale Y q*g.inner q v v := by
  let c:=chartAt ℂ q
  let z:=c q
  let F:=Y ∘ c.symm
  let Z:=coordinateToEuclidean ∘ Y
  let D:=coordinateToEuclidean (fderiv ℝ F z v)
  have hz:z∈c.target:=c.map_source (mem_chart_source ℂ q)
  have meas:mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) Z q v=D:=minimal_nonpos_curv_tangent_model smooth q reg v
  have innerD:inner ℝ D D=g.inner q v v:=(congrArg₂ (fun x y:SurfaceEuclideanSpace=>inner ℝ x y) meas.symm meas.symm).trans (isometric q v v)
  have length:‖D‖^2=g.inner q v v:=(real_inner_self_eq_norm_sq D).symm.trans innerD
  have form:=congrArg (fun x:SurfaceEuclideanSpace=>‖x‖) (minimal_nonpos_curv_second_form_chart g smooth isometric q reg v v)
  change _=‖chartScalarSecondFundamentalForm F z v v • euclideanUnitChartNormal F z‖ at form
  have weigh:chartScalarSecondFundamentalForm F z v v= -inner ℝ (fderiv ℝ (euclideanUnitChartNormal F) z v) D:=chart_second_fundamental_weingarten_identity reg hz v v
  rw [norm_smul,Real.norm_eq_abs,euclideanUnitChartNormal_unit (reg z hz).2,mul_one,weigh,abs_neg] at form
  apply form.trans_le
  have h:=abs_real_inner_le_norm (fderiv ℝ (euclideanUnitChartNormal F) z v) D
  have normd:‖fderiv ℝ (euclideanUnitChartNormal F) z v‖=surfaceCurvatureScale Y q*‖D‖:=regular_minimal_chart_normal_derivative_length reg hz mn v
  rw [normd] at h
  rw [mul_assoc,←sq,length] at h
  exact h
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.minimal_physical_second_form_diagonal_bound
