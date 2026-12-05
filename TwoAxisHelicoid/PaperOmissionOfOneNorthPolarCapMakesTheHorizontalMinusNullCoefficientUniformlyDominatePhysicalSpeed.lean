import TwoAxisHelicoid.PaperGeometricUnitNormalCore
import TwoAxisHelicoid.PaperActualChartWeierstrass
import TwoAxisHelicoid.PaperStereographicGauss
import TwoAxisHelicoid.FiniteGaussChartMetric
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Function Filter Metric Topology Matrix
open scoped Topology Matrix Manifold ContDiff RealInnerProductSpace

/-- At a genuine immersed point the null denominator can vanish only when
the oriented normal is the north pole. This includes horizontal tangencies. -/
theorem oriented_horizontal_minus_ne_zero_away_from_north
    {D:ℂ→L[ℝ]E3} {n:E3} (inj:Injective D) (low:n 2<1)
    (cross:∀v:ℂ,cross3 n (D v)=D (I*v))
    (nul:ComplexNull (fun j=>(D 1 j:ℂ)-I*(D I j:ℂ))) :
    nullHorizontalMinus (fun j=>(D 1 j:ℂ)-I*(D I j:ℂ))≠0 := by
  intro zero
  have h:(D 1 2:ℂ)-I*(D I 2:ℂ)=0:=by
    by_contra non
    exact (null_horizontal_nonzero_of_height nul non).1 zero
  have u2:D 1 2=0:=by simpa using congrArg Complex.re h
  have real:=congrArg Complex.re zero
  have imag:=congrArg Complex.im zero
  simp [nullHorizontalMinus] at real imag
  have hu:cross3 n (D 1)=D I:=by simpa only [mul_one] using cross 1
  have h0:=congrArg (fun x:E3=>x 0) hu
  have h1:=congrArg (fun x:E3=>x 1) hu
  change n 1*D 1 2-n 2*D 1 1=D I 0 at h0
  change n 2*D 1 0-n 0*D 1 2=D I 1 at h1
  rw [u2,mul_zero,zero_sub] at h0
  rw [u2,mul_zero,sub_zero] at h1
  have s0:(1-n 2)*D 1 0=0:=by linarith
  have s1:(1-n 2)*D 1 1=0:=by linarith
  have dn:1-n 2≠0:=(sub_pos.mpr low).ne'
  have u0: D 1 0=0:= (mul_eq_zero.mp s0).resolve_left dn
  have u1: D 1 1=0:= (mul_eq_zero.mp s1).resolve_left dn
  have du:D 1=0:=by ext j;fin_cases j <;> simp [u0,u1,u2]
  exact one_ne_zero (inj (du.trans (map_zero _).symm))

/-- An omitted angular cap bounds the physical slope relative to the single
holomorphic coordinate with derivative Φ₁−iΦ₂, even at south-pole normals. -/
theorem a_north_cap_bound_controls_the_physical_chart_derivative_by_the_horizontal_minus
    {M:Set E3} (raw:IsEmbeddedMinimalPuncturedTorus M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S) :
    letI:=S
    ∀ e∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M,∀ z∈e.target,∀ c:ℝ,c<1 → (N (e.symm z:E3)) 2≤c →
    let Y:=(fun p:M=>WithLp.ofLp (p:E3)) ∘ e.symm
    let X:=fun w=>(e.symm w:E3)
    ContDiffAt ℝ 1 X z ∧ Injective (fderiv ℝ X z) ∧ ∀ v:ℂ,
      ‖fderiv ℝ X z v‖≤(1-c)⁻¹*‖nullHorizontalMinus (immersionComplexCoefficient Y z)*v‖ := by
  let _:=S
  let _:=hS.1
  intro e he z hz c cp low
  let X:ℂ→Fin 3→ℝ:=(fun q:M=>WithLp.ofLp (q:E3)) ∘ e.symm
  intro _ _
  have charts:∀ d∈atlas ℂ M,HarmonicImmersionChart (fun x:M=>WithLp.ofLp (x:E3)) d := by
    intro d hd w hw
    obtain ⟨reg,harm⟩:=paper_induced_atlas_harmonic raw hS normal.continuous normal.unit d hd
    exact ⟨fun j=>(harm w hw).1.comp_CLM (ContinuousLinearMap.proj j),(harm w hw).2,(reg w hw).2⟩
  obtain ⟨harm,conf,reg⟩:=harmonic_immersion_chart_maximal charts he z hz
  have sm : AnalyticAt ℝ X z:=analyticAt_pi_iff.mpr fun j=>_root_.HarmonicAt.analyticAt (harm j)
  have diff:=sm.differentiableAt
  let D:=fderiv ℝ (coordinateToEuclidean ∘ X) z
  have dd:=(coordinateToEuclidean.hasFDerivAt.comp z diff.hasFDerivAt).fderiv
  have inj : Function.Injective D := by
    rw [show D=coordinateToEuclidean.comp (fderiv ℝ X z) from dd]
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3=>ℝ)).symm.injective.comp reg
  have coeff (j : Fin 3) : immersionComplexCoefficient X z j=(D 1 j:ℂ)-I*(D I j:ℂ) := by
    have hj:=((ContinuousLinearMap.proj j : (Fin 3→ℝ) →L[ℝ] ℝ).hasFDerivAt.comp z diff.hasFDerivAt).fderiv
    change fderiv ℝ (fun w=>X w j) z=(ContinuousLinearMap.proj j).comp (fderiv ℝ X z) at hj
    unfold immersionComplexCoefficient scalarComplexCoefficient
    rw [hj]
    dsimp only [D]
    rw [dd]
    rfl
  let p:=immersionComplexCoefficient X z
  let n:=N (e.symm z:E3)
  have nul:ComplexNull p:=immersionComplexCoefficient_null conf
  have below:n 2<1:=low.trans_lt cp
  have cross:=paper_maximal_chart_tangent hS normal.unit e he z hz
  have hl:nullHorizontalMinus p≠0:=by
    change nullHorizontalMinus (immersionComplexCoefficient X z)≠0
    rw [funext coeff]
    exact oriented_horizontal_minus_ne_zero_away_from_north inj below cross ((funext coeff) ▸ nul)
  have gn:stereoGauss n=nullGauss p:=(paper_maximal_chart_weierstrass raw hS normal.continuous normal.unit e he z hz).2
  have north:n≠e3:=by intro h;rw [h] at below;norm_num [e3,coordinateToEuclidean] at below
  have sq:=stereoGauss_norm_sq (normal.unit _ (e.symm z).property) north
  rw [gn,Complex.sq_norm] at sq
  have dn:0<1-n 2:=sub_pos.mpr below
  have slope:(1+normSq (nullGauss p))/2≤(1-c)⁻¹:=by
    rw [sq,show (1+(1+n 2)/(1-n 2))/2=(1-n 2)⁻¹ by field_simp;ring]
    exact (inv_le_inv₀ dn (sub_pos.mpr cp)).mpr (by linarith)
  refine ⟨coordinateToEuclidean.contDiff.contDiffAt.comp z (sm.contDiffAt (n:=1)),inj,?_⟩
  intro v
  have eq:=congrArg (fun H:ℂ→L[ℝ](Fin 3→ℝ)=>H v) (immersionComplexCoefficient_hasFDerivAt diff).fderiv
  have sp:=physical_speed_in_finite_gauss_chart nul hl v
  change ‖D v‖≤_
  rw [show D=coordinateToEuclidean.comp (fderiv ℝ X z) from dd]
  change ‖coordinateToEuclidean (fderiv ℝ X z v)‖≤_
  rw [eq,sp]
  exact mul_le_mul_of_nonneg_right slope (norm_nonneg _)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.oriented_horizontal_minus_ne_zero_away_from_north
#print axioms TwoAxisHelicoid.Paper.a_north_cap_bound_controls_the_physical_chart_derivative_by_the_horizontal_minus
