import TwoAxisHelicoid.PaperUniformBoundedGaussBilipschitz
import TwoAxisHelicoid.ActualNullDifferentialRegularity
import TwoAxisHelicoid.MinimalNonpositiveCurvature
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Metric Topology InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- Undo the positive dilation of an actual finite Gauss chart. This gives
the exact physical speed, conformal frame and injective differential in
the original Euclidean units. -/
theorem affine_finite_gauss_chart_geometry {U:Set ℂ} (op:IsOpen U)
    {X:ℂ→Fin 3→ℝ} {G:ℂ→ℂ} (an:AnalyticOnNhd ℂ G U)
    (der:∀ z∈U,HasFDerivAt X (nullRealDerivative (finiteGaussTriple (G z) 1)) z)
    {a:ℝ} (ap:0<a) (y:SurfaceEuclideanSpace) :
    let Y:=fun z=>a⁻¹ • coordinateToEuclidean (X z)+y
    ContDiffOn ℝ ∞ Y U ∧ ∀ z∈U,
      (⟪fderiv ℝ Y z 1,fderiv ℝ Y z I⟫=0 ∧ ‖fderiv ℝ Y z 1‖=‖fderiv ℝ Y z I‖) ∧
      Injective (fderiv ℝ Y z) ∧
      ∀ v:ℂ,‖fderiv ℝ Y z v‖=((1+normSq (G z))/(2*a))*‖v‖ := by
  intro Y
  have ax:=(actual_finite_gauss_primitive_regular op an der).1
  constructor
  · intro z hz
    have sc:ContDiffAt ℝ ∞ (coordinateToEuclidean ∘ X) z:=coordinateToEuclidean.contDiff.contDiffAt.comp z (ax z hz).contDiffAt
    exact ((sc.const_smul a⁻¹).add contDiffAt_const).contDiffWithinAt
  intro z hz
  let Q:=finiteGaussTriple (G z) 1
  have derivY:HasFDerivAt Y (a⁻¹ • coordinateToEuclidean.comp (nullRealDerivative Q)) z:=
    ((coordinateToEuclidean.hasFDerivAt.comp z (der z hz)).const_smul a⁻¹).add_const y
  have vel (v:ℂ):‖fderiv ℝ Y z v‖=((1+normSq (G z))/(2*a))*‖v‖:=by
    rw [derivY.fderiv]
    change ‖a⁻¹ • coordinateToEuclidean (nullRealDerivative (finiteGaussTriple (G z) 1) v)‖=_
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ap.le),finite_gauss_differential_speed]
    ring
  have nz:Q≠0:=by
    intro h
    have hq:=finiteGaussTriple_horizontal (G z) 1
    change nullHorizontalMinus Q=1 at hq
    rw [h] at hq
    norm_num [nullHorizontalMinus] at hq
  have ab:=(nullRealDerivative_conformal (finiteGaussTriple_null (G z) 1) nz).2.2.2
  have orth:⟪fderiv ℝ Y z 1,fderiv ℝ Y z I⟫=0:=by
    rw [derivY.fderiv]
    change inner ℝ (a⁻¹ • coordinateToEuclidean (nullRealDerivative Q 1))
      (a⁻¹ • coordinateToEuclidean (nullRealDerivative Q I))=0
    rw [real_inner_smul_left,real_inner_smul_right,minimal_nonpos_curv_euclidean_dot]
    simp only [dotProduct] 
    change a⁻¹ * (a⁻¹ * (∑ j,nullRealDerivative Q 1 j*nullRealDerivative Q I j))=0
    rw [ab];ring
  refine ⟨⟨orth,by rw [vel,vel,norm_one,norm_I]⟩,?_,vel⟩
  intro v w h
  have zero:fderiv ℝ Y z (v-w)=0:=by rw [map_sub,h,sub_self]
  have n:=vel (v-w)
  rw [zero,norm_zero] at n
  have pos:0<(1+normSq (G z))/(2*a):=div_pos (by linarith [normSq_nonneg (G z)]) (by positivity)
  exact sub_eq_zero.mp (norm_eq_zero.mp ((mul_eq_zero.mp n.symm).resolve_left pos.ne'))

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.affine_finite_gauss_chart_geometry
