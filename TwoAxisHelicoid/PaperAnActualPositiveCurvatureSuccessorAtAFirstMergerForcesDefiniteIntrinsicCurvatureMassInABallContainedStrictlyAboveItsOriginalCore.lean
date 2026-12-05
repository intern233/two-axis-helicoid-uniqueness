import TwoAxisHelicoid.QuantitativeSmallMassCurvature
import TwoAxisHelicoid.PaperBoundingTheCurvatureMassAndTheEnergyOfAnApproximateDistanceConeCostsOnlyAFixedCompactCoreOnTheTrueOriginalSurface
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Bundle MeasureTheory
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

theorem an_original_curvature_mark_of_scale_independent_positive_product_carries_a_fixed_amount_of_true_gaussian_curvature_mass_in_its_physical_intrinsic_ball
    (s:PaperSurface)(q:s.carrier){a t ε:ℝ}(ap:0<a)(tp:0<t)(ep:0<ε)
    (high:ε≤t*surfaceCurvatureScale (fun x=>a • s.position x) q):
    let g:=s.physicalInducedMetric
    let μ:=s.physicalRiemannianArea
    let B:={u:s.carrier|riemannianEDistOf g q u≤ENNReal.ofReal (t/(8*a))}
    smallMassThreshold*min 1 ((ε/16)^2)≤∫ u in B,-2*surfaceGaussianCurvature g u ∂μ := by
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ :PathConnectedSpace s.carrier:=s.topologicalType.symm.pathConnectedSpace
  let _:=s.physical_sigmaCompactSpace
  let _ :MeasurableSpace s.carrier:=borel s.carrier
  let _ :BorelSpace s.carrier:=⟨rfl⟩
  intro g μ B
  let R:=t/(16*a)
  have rp:0<R:=div_pos tp (mul_pos (by norm_num) ap)
  have twice:2*R=t/(8*a):=by dsimp only [R];field_simp;ring
  have sub:ε/16≤R*surfaceCurvatureScale s.position q:=by
    have sc:=positive_surface_dilation_curvature s.regular_charts s.minimal ap 0 q
    simp only [sub_zero] at sc
    rw [sc] at high
    have eq:R*surfaceCurvatureScale s.position q=(t*(surfaceCurvatureScale s.position q/a))/16:=by dsimp only [R];ring
    rw [eq]
    exact div_le_div_of_nonneg_right high (by norm_num)
  let mass:=∫ u in B,-2*surfaceGaussianCurvature g u ∂μ
  change _≤ mass
  by_cases sm:mass<smallMassThreshold
  · have comp:=all_closed_intrinsic_balls_for_the_original_physical_metric_are_compact s q (show 0≤2*R by positivity)
    have bound:=quantitative_small_mass_curvature_estimate g s.smooth (fun _ _ _=>rfl) s.regular_charts s.minimal
      (minimal_nonpos_curv_sectional g s.smooth (fun _ _ _=>rfl) s.regular_charts s.minimal) q rp comp (by rw [twice];exact sm)
    have sq:(ε/16)^2≤(R*surfaceCurvatureScale s.position q)^2:=by nlinarith only [mul_self_le_mul_self (show 0≤ε/16 by positivity) sub]
    have out:=mul_le_mul_of_nonneg_left ((min_le_right 1 _).trans sq) smallMassThreshold_pos.le
    rw [twice] at bound
    exact out.trans bound
  · exact (show smallMassThreshold*min (1:ℝ) ((ε/16)^2)≤ smallMassThreshold by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (min_le_left 1 ((ε/16)^2)) smallMassThreshold_pos.le).trans (le_of_not_gt sm)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_original_curvature_mark_of_scale_independent_positive_product_carries_a_fixed_amount_of_true_gaussian_curvature_mass_in_its_physical_intrinsic_ball
