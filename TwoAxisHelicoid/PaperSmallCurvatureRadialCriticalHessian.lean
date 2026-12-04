import TwoAxisHelicoid.PaperPhysicalSquaredRadiusHessian
import TwoAxisHelicoid.MinimalSurfaceCurvatureScale
import TwoAxisHelicoid.MinimalNonpositiveCurvature
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology Metric
open scoped Topology ContDiff RealInnerProductSpace

/-- At a critical point of the physical squared radius on a minimal surface,
curvature times radius at most one half gives a positive definite genuine
chart Hessian. The lower bound uses the actual first fundamental form. -/
theorem critical_squared_radius_hessian_dominates_induced_metric
    {M:Type*} [TopologicalSpace M] (Y:M→Fin 3→ℝ) (e:OpenPartialHomeomorph M ℂ)
    (reg:RegularImmersionChart Y e) {z:ℂ} (hz:z∈e.target)
    (mn:coordinateMeanCurvature (Y ∘ e.symm) z=0) (b:SurfaceEuclideanSpace)
    (small:‖coordinateToEuclidean (Y (e.symm z))-b‖*chartCurvatureScale (Y ∘ e.symm) z≤1/2)
    (crit:fderiv ℝ (fun w=>‖coordinateToEuclidean (Y (e.symm w))-b‖^2) z=0) (v:ℂ) :
    ‖coordinateToEuclidean (fderiv ℝ (Y ∘ e.symm) z v)‖^2≤
      fderiv ℝ (fderiv ℝ (fun w=>‖coordinateToEuclidean (Y (e.symm w))-b‖^2)) z v v := by
  let F:=Y ∘ e.symm
  let y:=coordinateToEuclidean (F z)-b
  let n:=euclideanUnitChartNormal F z
  let D:=fun w=>coordinateToEuclidean (fderiv ℝ F z w)
  let Q:=coordinateToEuclidean (fderiv ℝ (fderiv ℝ F) z v v)
  let k:=chartCurvatureScale F z
  have sm:ContDiffAt ℝ 2 F z:=(reg z hz).1.of_le (by simp)
  have per(w:ℂ):inner ℝ y (D w)=0:=by
    have h:=physical_squared_radius_first_derivative (sm.differentiableAt two_ne_zero) b w
    change fderiv ℝ (fun u=>‖coordinateToEuclidean (Y (e.symm u))-b‖^2) z w=2*inner ℝ y (D w) at h
    rw [crit] at h
    change 0=2*inner ℝ y (D w) at h
    linarith
  have un:‖n‖=1:=euclideanUnitChartNormal_unit (reg z hz).2
  have rep:y=inner ℝ y n • n:=minimal_nonpos_curv_normal_line (chartEuclideanTangent Y e z) n un
    (chartEuclideanTangent_iff_unitNormal (reg z hz).2) y (by rintro _ ⟨w,rfl⟩;exact per w)
  have idn:inner ℝ n Q=chartScalarSecondFundamentalForm F z v v:=by
    rw [real_inner_comm]
    dsimp only [n,Q]
    rw [euclidean_chart_normal_eq_unitCross,minimal_nonpos_curv_euclidean_dot,chartScalarSecondFundamentalForm,iteratedFDeriv_two_apply]
    rfl
  have absn:|inner ℝ n Q|≤k*‖D v‖^2:=by
    rw [idn,chart_second_fundamental_weingarten_identity reg hz,abs_neg]
    have bd:=abs_real_inner_le_norm (fderiv ℝ (euclideanUnitChartNormal F) z v) (D v)
    rw [regular_minimal_chart_normal_derivative_length reg hz mn] at bd
    exact bd.trans_eq (by dsimp only [k,D,F];ring)
  have coeff:|inner ℝ y n|≤‖y‖:=by simpa only [un,mul_one] using abs_real_inner_le_norm y n
  have bound:|inner ℝ y Q|≤‖y‖*(k*‖D v‖^2):=by
    calc |inner ℝ y Q|=|inner ℝ y n*inner ℝ n Q|:=by conv_lhs=>rw [rep,real_inner_smul_left]
         _≤_:=by rw [abs_mul];exact mul_le_mul coeff absn (abs_nonneg _) (norm_nonneg _)
  have half:‖y‖*(k*‖D v‖^2)≤(1/2:ℝ)*‖D v‖^2:=by
    rw [←mul_assoc];exact mul_le_mul_of_nonneg_right small (sq_nonneg _)
  have second:=physical_squared_radius_chart_hessian sm b v
  change _=2*(‖D v‖^2+inner ℝ y Q) at second
  change ‖D v‖^2≤fderiv ℝ (fderiv ℝ (fun w=>‖coordinateToEuclidean (F w)-b‖^2)) z v v
  rw [second]
  linarith only [neg_le_abs (inner ℝ y Q),bound,half]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.critical_squared_radius_hessian_dominates_induced_metric
