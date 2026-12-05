import TwoAxisHelicoid.PaperSmallCurvatureRadialCriticalHessian
import TwoAxisHelicoid.PaperGraphEllipticInteriorMinimum

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology Metric Matrix
open scoped Topology ContDiff RealInnerProductSpace

private theorem determinant_at_nonnegative_quadratic_form (a b c : ℝ)
    (nonneg : ∀ x y : ℝ, 0 ≤ a*x^2+2*b*x*y+c*y^2) : 0 ≤ a*c-b^2 := by
  have ha : 0 ≤ a := by simpa using nonneg 1 0
  by_cases pos : 0 < a
  · apply nonneg_of_mul_nonneg_right _ pos
    nlinarith only [nonneg (-b) a]
  · have az : a=0 := le_antisymm (le_of_not_gt pos) ha
    subst a
    by_cases bz : b=0
    · simp [bz]
    · have h := nonneg (-(c+1)/(2*b)) 1
      have eq : 2*b*(-(c+1)/(2*b))= -(c+1) := by field_simp
      simp only [zero_mul,zero_add,mul_one,one_pow,eq] at h
      linarith

/-- The supporting sphere at a material local minimum controls both
principal curvatures of a minimal immersion in arbitrary regular charts. -/
theorem local_minimum_of_spatial_distance_bounds_radius_times_true_chart_curvature
    {P : Type*} [TopologicalSpace P] {Y : P → Fin 3 → ℝ}
    {e : OpenPartialHomeomorph P ℂ} (reg : RegularImmersionChart Y e)
    {z : ℂ} (hz : z∈e.target) (minimal : coordinateMeanCurvature (Y ∘ e.symm) z=0)
    (b : SurfaceEuclideanSpace)
    (hm : IsLocalMin (fun w => ‖coordinateToEuclidean (Y (e.symm w))-b‖^2) z) :
    ‖coordinateToEuclidean (Y (e.symm z))-b‖ * chartCurvatureScale (Y ∘ e.symm) z ≤ 1 := by
  let F := Y ∘ e.symm
  let y := coordinateToEuclidean (F z)-b
  let n := euclideanUnitChartNormal F z
  let D := fderiv ℝ F z
  let Q := fderiv ℝ (fderiv ℝ F) z
  let A := D 1
  let B := D I
  let E := A ⬝ᵥ A
  let M := A ⬝ᵥ B
  let G := B ⬝ᵥ B
  let H := chartScalarSecondFundamentalForm F z
  let L := H 1 1
  let N := H 1 I
  let S := H I I
  let t := inner ℝ y n
  have sm : ContDiffAt ℝ 2 F z := (reg z hz).1.of_le (by simp)
  have per (w : ℂ) : inner ℝ y (coordinateToEuclidean (D w))=0 := by
    have h := physical_squared_radius_first_derivative (sm.differentiableAt two_ne_zero) b w
    change fderiv ℝ (fun u => ‖coordinateToEuclidean (Y (e.symm u))-b‖^2) z w = _ at h
    rw [hm.fderiv_eq_zero] at h
    change 0=2*inner ℝ y (coordinateToEuclidean (D w)) at h
    linarith
  have un : ‖n‖=1 := euclideanUnitChartNormal_unit (reg z hz).2
  have rep : y=t • n := minimal_nonpos_curv_normal_line (chartEuclideanTangent Y e z) n un
    (chartEuclideanTangent_iff_unitNormal (reg z hz).2) y (by rintro _ ⟨w,rfl⟩;exact per w)
  have hnorm : ‖y‖=|t| := by conv_lhs => rw [rep,norm_smul,un,mul_one,Real.norm_eq_abs]
  have ba : B ⬝ᵥ A=M := dotProduct_comm B A
  have det : 0<E*G-M^2 := by
    have h := spatial_dot_self_pos (surfaceTangentCross_ne_zero_of_injective (reg z hz).2)
    change 0<(A ⨯₃ B) ⬝ᵥ (A ⨯₃ B) at h
    rwa [cross_dot_cross,ba,←pow_two] at h
  have trace : G*L-2*M*N+E*S=0 := by
    change (G*L-2*M*N+E*S)/(2*(E*G-M^2))=0 at minimal
    exact (div_eq_zero_iff.mp minimal).resolve_right (mul_ne_zero two_ne_zero det.ne')
  have hq (v w : ℂ) : H v w=Q v w ⬝ᵥ unitCrossNormal A B := by
    unfold H chartScalarSecondFundamentalForm
    rw [iteratedFDeriv_two_apply]
    rfl
  have hsym (v w : ℂ) : H v w=H w v := by
    rw [hq,hq]
    exact congrArg (fun a => a ⬝ᵥ unitCrossNormal A B) (sm.isSymmSndFDerivAt (by simp) v w)
  have hlin (v w : ℂ) : H v w=v.re*H 1 w+v.im*H I w := by
    simp only [hq]
    rw [real_linear_complex_expansion Q v]
    change (v.re • Q 1 w+v.im • Q I w) ⬝ᵥ unitCrossNormal A B=_
    rw [add_dotProduct,smul_dotProduct,smul_dotProduct]
    rfl
  have hform (v : ℂ) : H v v=L*v.re^2+2*N*v.re*v.im+S*v.im^2 := by
    rw [hlin v v,hsym 1 v,hsym I v,hlin v 1,hlin v I,hsym I 1]
    dsimp only [L,N,S]
    ring
  have normForm (v : ℂ) : ‖coordinateToEuclidean (D v)‖^2=E*v.re^2+2*M*v.re*v.im+G*v.im^2 := by
    rw [←real_inner_self_eq_norm_sq,minimal_nonpos_curv_euclidean_dot,real_linear_complex_expansion D v]
    change (v.re • A+v.im • B) ⬝ᵥ (v.re • A+v.im • B)=_
    simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,ba]
    dsimp only [E,M,G]
    ring
  have nonneg (v : ℂ) : 0≤‖coordinateToEuclidean (D v)‖^2+t*H v v := by
    have sf : ContDiffAt ℝ 2 (fun w=>‖coordinateToEuclidean (F w)-b‖^2) z :=
      ((coordinateToEuclidean.contDiff.contDiffAt.comp z sm).sub contDiffAt_const).norm_sq (𝕜:=ℝ)
    have h := disk_function_hessian_nonnegative_at_local_minimum _ sf hm v
    rw [physical_squared_radius_chart_hessian sm b v] at h
    change 0≤2*(‖coordinateToEuclidean (D v)‖^2+inner ℝ y (coordinateToEuclidean (Q v v))) at h
    have idn : inner ℝ n (coordinateToEuclidean (Q v v))=H v v := by
      rw [real_inner_comm]
      dsimp only [n]
      rw [euclidean_chart_normal_eq_unitCross,minimal_nonpos_curv_euclidean_dot,hq]
    rw [rep,real_inner_smul_left,idn] at h
    linarith
  have psd := determinant_at_nonnegative_quadratic_form (E+t*L) (M+t*N) (G+t*S) (by
    intro x₁ x₂
    let v : ℂ := ⟨x₁,x₂⟩
    have h := nonneg v
    rw [normForm,hform] at h
    change 0≤E*x₁^2+2*M*x₁*x₂+G*x₂^2+t*(L*x₁^2+2*N*x₁*x₂+S*x₂^2) at h
    linarith only [h])
  have numer : t^2*(N^2-L*S)≤E*G-M^2 := by
    calc t^2*(N^2-L*S) = E*G-M^2 - ((E+t*L)*(G+t*S)-(M+t*N)^2) := by
           linear_combination t*trace
         _ ≤ _ := sub_le_self _ psd
  have gauss := regular_minimal_chart_gaussian_nonpositive reg hz minimal
  have sqk : (chartCurvatureScale F z)^2=(N^2-L*S)/(E*G-M^2) := by
    rw [chartCurvatureScale,Real.sq_sqrt (neg_nonneg.mpr gauss)]
    change -((L*S-N^2)/(E*G-M^2))=_
    ring
  change ‖y‖*chartCurvatureScale F z≤1
  apply (sq_le_sq₀ (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) zero_le_one).mp
  change (‖y‖*chartCurvatureScale F z)^2 ≤ 1^2
  rw [mul_pow,hnorm,sq_abs,sqk,one_pow,←mul_div_assoc]
  exact (div_le_one det).mpr numer

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.local_minimum_of_spatial_distance_bounds_radius_times_true_chart_curvature
