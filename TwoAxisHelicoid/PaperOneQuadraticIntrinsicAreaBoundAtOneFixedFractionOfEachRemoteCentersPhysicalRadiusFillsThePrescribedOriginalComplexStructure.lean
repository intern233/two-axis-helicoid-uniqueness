import TwoAxisHelicoid.PaperOneQuadraticAreaBoundOnAnActualRemoteIntrinsicBallControlsTheCurvatureOfEveryMaterialPointInItsConcentricQuarterBall
import TwoAxisHelicoid.PaperQuadraticCurvatureDecayAloneFillsEveryPrescribedInducedComplexStructureOfTheActualUnmarkedPuncturedTorus
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Bundle MeasureTheory
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- One relative radius per remote material center suffices for quadratic curvature decay.
The chosen positive fraction can be arbitrarily small. -/
theorem one_uniform_quadratic_area_bound_on_relative_intrinsic_balls_implies_quadratic_curvature_decay
    (s:PaperSurface){θ M D:ℝ}(tp:0<θ)(mp:0≤M)
    (area:∀p:s.carrier,D≤‖coordinateToEuclidean (s.position p)‖ →
      let R:=‖coordinateToEuclidean (s.position p)‖
      s.physicalRiemannianArea.real {v|riemannianEDistOf s.physicalInducedMetric p v<ENNReal.ofReal (θ*R)}≤M*R^2):
    ∃C r:ℝ,∀p:s.carrier,r≤‖coordinateToEuclidean (s.position p)‖ →
      ‖coordinateToEuclidean (s.position p)‖*surfaceCurvatureScale s.position p≤C:=by
  let t:=min (θ/4) (1/12)
  have sp:0<t:=lt_min (by positivity) (by norm_num)
  have small:4*t≤θ:=by linarith only [min_le_left (θ/4) (1/12:ℝ)]
  have half:6*t≤1/2:=by linarith only [min_le_right (θ/4) (1/12:ℝ)]
  obtain ⟨B,bp,estimate⟩:=the_area_of_one_remote_true_intrinsic_ball_controls_the_largest_normalized_curvature_on_its_concentric_quarter_ball s
  obtain ⟨C,cur⟩:=estimate (M/(4*t)^2) (div_nonneg mp (sq_nonneg _))
  refine ⟨(|C|+1)/t,max D (2*B),?_⟩
  intro p far
  let R:=‖coordinateToEuclidean (s.position p)‖
  have above:2*B≤R:=(le_max_right _ _).trans far
  have rp:0<R:=by linarith only [above,bp]
  let r:=t*R
  have rpos:0<r:=mul_pos sp rp
  have room:B+6*r≤R:=by
    dsimp only [r]
    linarith only [mul_le_mul_of_nonneg_right half rp.le,above]
  let μ:=s.physicalRiemannianArea
  let V:=fun k:ℝ=>{w|riemannianEDistOf s.physicalInducedMetric p w<ENNReal.ofReal k}
  let _:=s.physical_sigmaCompactSpace
  let _ :MeasurableSpace s.carrier:=borel s.carrier
  let _ :BorelSpace s.carrier:=⟨rfl⟩
  let _ :IsFiniteMeasureOnCompacts μ:=riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I:=𝓘(ℝ,ℂ)) (M:=s.carrier) s.physicalInducedMetric
  have inc:4*r≤θ*R:=by dsimp only [r];rw [←mul_assoc];exact mul_le_mul_of_nonneg_right small rp.le
  have subset:V (4*r)⊆V (θ*R):=fun w h=>(show riemannianEDistOf s.physicalInducedMetric p w<ENNReal.ofReal (4*r) from h).trans_le (ENNReal.ofReal_le_ofReal inc)
  have finite:μ (V (θ*R))≠⊤:=((measure_mono (fun w h=>(show riemannianEDistOf s.physicalInducedMetric p w<ENNReal.ofReal (θ*R) from h).le:V (θ*R)⊆{w|riemannianEDistOf s.physicalInducedMetric p w≤ENNReal.ofReal (θ*R)})).trans_lt (all_closed_intrinsic_balls_for_the_original_physical_metric_are_compact s p (mul_nonneg tp.le rp.le)).measure_lt_top).ne
  have actual:μ.real (V (4*r))≤(M/(4*t)^2)*(4*r)^2:=
    (ENNReal.toReal_mono finite (measure_mono subset)).trans ((area p ((le_max_left _ _).trans far)).trans_eq (by change M*R^2=(M/(4*t)^2)*(4*r)^2;dsimp only [r];field_simp [sp.ne']))
  have sq:=cur p r rpos room actual p (by rw [riemannianEDistOf_self];exact ENNReal.ofReal_pos.mpr rpos)
  have bound:r*surfaceCurvatureScale s.position p≤|C|+1:=by nlinarith only [sq,le_abs_self C,sq_nonneg (r*surfaceCurvatureScale s.position p-1),abs_nonneg C]
  change R*surfaceCurvatureScale s.position p≤(|C|+1)/t
  rw [le_div_iff₀ sp]
  convert bound using 1;dsimp only [r];ring

/-- Construction 2.9(2) follows as soon as one fixed relative intrinsic ball at every far
material point has a quadratic area bound. The complex structure is the prescribed one. -/
theorem paper_construction_2_9_part_2_of_one_quadratic_area_bound_on_relative_intrinsic_balls
    (s:PaperSurface){θ J D:ℝ}(tp:0<θ)(jp:0≤J)
    (area:∀p:s.carrier,D≤‖coordinateToEuclidean (s.position p)‖ →
      let R:=‖coordinateToEuclidean (s.position p)‖
      s.physicalRiemannianArea.real {v|riemannianEDistOf s.physicalInducedMetric p v<ENNReal.ofReal (θ*R)}≤J*R^2)
    {M:Set E3}(hs:s.image=M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S):
    letI:=S
    ∃T:ChartedSpace ℂ (OnePoint M),letI:=T
      IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M):=by
  obtain ⟨_,_,decay⟩:=one_uniform_quadratic_area_bound_on_relative_intrinsic_balls_implies_quadratic_curvature_decay s tp jp area
  exact paper_construction_2_9_part_2_of_quadratic_curvature_decay_on_the_original_unmarked_surface s decay hs normal hS
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_uniform_quadratic_area_bound_on_relative_intrinsic_balls_implies_quadratic_curvature_decay
#print axioms TwoAxisHelicoid.Paper.paper_construction_2_9_part_2_of_one_quadratic_area_bound_on_relative_intrinsic_balls
