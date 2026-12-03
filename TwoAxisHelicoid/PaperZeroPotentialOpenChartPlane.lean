import TwoAxisHelicoid.StableHarmonicPlane

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Matrix Filter InnerProductSpace Function
open scoped ContDiff Topology

/-- If the true Jacobi density of a connected regular conformal minimal chart vanishes throughout the parameter domain, its actual normal and its affine height are constant on that domain. -/
theorem zero_jacobi_density_on_connected_chart_plane {X:ℂ→Fin 3→ℝ}
    {U:Set ℂ} (op:IsOpen U) (connected:IsPreconnected U) {o:ℂ} (origin:o∈U)
    (harmonic:∀ z∈U,∀ j,HarmonicAt (fun w=>X w j) z)
    (conformal:∀ z∈U,ConformalCoordinateDerivatives X z) (regular:∀ z∈U,Injective (fderiv ℝ X z))
    (potentialZero:∀ z∈U,jacobiPotentialDensity X z=0) :
    let N:=harmonicChartNormal X o
    N ⬝ᵥ N=1 ∧ (∀ z∈U,harmonicChartNormal X z=N) ∧ ∀ z∈U,N ⬝ᵥ (X z-X o)=0 := by
  intro N
  have analytic (z:ℂ) (hz:z∈U):AnalyticAt ℝ X z:=
    analyticAt_pi_iff.mpr fun j=>_root_.HarmonicAt.analyticAt (harmonic z hz j)
  have data (z:ℂ) (hz:z∈U):=harmonicChartNormal_data (analytic z hz) (conformal z hz) (regular z hz)
  have expansion (T : ℂ →L[ℝ] (Fin 3 → ℝ)) (v : ℂ) :
      T v=v.re • T 1+v.im • T I := by
    have split : v=v.re • (1:ℂ)+v.im • I := by
      apply Complex.ext <;> simp [Complex.real_smul]
    conv_lhs => rw [split]
    rw [map_add,map_smul,map_smul]
  have normalDerivative (z : ℂ) (hz:z∈U) : fderiv ℝ (harmonicChartNormal X) z=0 := by
    let nx := planePartial 1 (harmonicChartNormal X) z
    let ny := planePartial I (harmonicChartNormal X) z
    have xnonnegative : 0≤nx ⬝ᵥ nx := Finset.sum_nonneg fun j _ => mul_self_nonneg _
    have ynonnegative : 0≤ny ⬝ᵥ ny := Finset.sum_nonneg fun j _ => mul_self_nonneg _
    have sumZero : nx ⬝ᵥ nx+ny ⬝ᵥ ny=0 := potentialZero z hz
    have xzero : nx=0 := dotProduct_self_eq_zero.mp (by linarith)
    have yzero : ny=0 := dotProduct_self_eq_zero.mp (by linarith)
    apply ContinuousLinearMap.ext
    intro v
    rw [expansion (fderiv ℝ (harmonicChartNormal X) z) v]
    change v.re • nx+v.im • ny=0
    rw [xzero,yzero,smul_zero,smul_zero,add_zero]
  have constantNormal (z : ℂ) (hz:z∈U) : harmonicChartNormal X z=N :=
    op.is_const_of_fderiv_eq_zero connected (fun w hw => (data w hw).1.differentiableAt.differentiableWithinAt) normalDerivative hz origin
  have tangent (z : ℂ) (hz:z∈U) (v:ℂ) : N ⬝ᵥ planePartial v X z=0 := by
    rw [←constantNormal z hz]
    obtain ⟨_,_,_,_,_,_,first,second⟩ := data z hz
    change harmonicChartNormal X z ⬝ᵥ (fderiv ℝ X z v)=0
    rw [expansion (fderiv ℝ X z) v,dotProduct_add,
      dotProduct_smul,dotProduct_smul]
    change v.re*(harmonicChartNormal X z ⬝ᵥ planePartial 1 X z)+
      v.im*(harmonicChartNormal X z ⬝ᵥ planePartial I X z)=0
    rw [first,second,mul_zero,mul_zero,add_zero]
  let f := fun z : ℂ => N ⬝ᵥ X z
  have differentiable (z:ℂ) (hz:z∈U) : DifferentiableAt ℝ f z :=
    ((spatialDotBilinear.analyticAt_bilinear _).comp₂ analyticAt_const (analytic z hz)).differentiableAt
  have derivative (z : ℂ) (hz:z∈U) : fderiv ℝ f z=0 := by
    ext v
    change planePartial v f z=0
    rw [planePartial_dot (differentiableAt_const N) (analytic z hz).differentiableAt v]
    have constant : planePartial v (fun _ : ℂ => N) z=0 := by simp [planePartial]
    rw [constant,zero_dotProduct,add_zero]
    exact tangent z hz v
  refine ⟨(data o origin).2.2.2.2.2.1,constantNormal,?_⟩
  intro z hz
  rw [dotProduct_sub]
  exact sub_eq_zero.mpr (op.is_const_of_fderiv_eq_zero connected (fun w hw=>(differentiable w hw).differentiableWithinAt) derivative hz origin)

end TwoAxisHelicoid.Paper
