import TwoAxisHelicoid.PaperEveryConvexLogarithmicWindowOfOverlappingTrueSmallSlopeCartesianMinimalGraphsHasOneDominantHorizontalCoordinateAndOneConsistentlyOrientedHolomorphicGaussMap
import TwoAxisHelicoid.PaperTheActualAnalyticHeightAndPhysicalSteepestSlopeOfEveryContinuousCartesianSectionOfTheOriginalDilatedSurfaceRecoverItsTrueFramedNormalAndSatisfyTheClassicalMinimalGraphEquation
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology
open scoped Topology RealInnerProductSpace ComplexConjugate

theorem the_finite_gauss_value_of_the_dominant_upward_minimal_graph_recovers_its_exact_cartesian_slope
    (p:ℂ):let g:=upwardDominantGauss p
      ‖g‖<1 ∧ 2*conj g/((1-‖g‖^2:ℝ):ℂ)=p:=by
  intro g
  let b:=1+Real.sqrt (1+normSq p)
  have pos:0<b:=by dsimp [b];positivity
  have normg:‖g‖=‖p‖/b:=by
    change ‖conj (p/(b:ℂ))‖=_
    rw [Complex.norm_conj,norm_div,Complex.norm_real,Real.norm_of_nonneg pos.le]
  have bs: b^2-‖p‖^2=2*b:=by
    have r:=Real.sq_sqrt (show 0≤1+normSq p by linarith [Complex.normSq_nonneg p])
    rw [Complex.normSq_eq_norm_sq] at r
    dsimp [b];rw [Complex.normSq_eq_norm_sq];nlinarith only [r]
  have bound:‖g‖<1:=by
    rw [normg,div_lt_one pos]
    have le:‖p‖≤Real.sqrt (1+normSq p):=Real.le_sqrt_of_sq_le (by rw [Complex.normSq_eq_norm_sq];linarith)
    dsimp [b];linarith
  have ratio:1-‖g‖^2=2/b:=by rw [normg,div_pow];field_simp; nlinarith only [bs]
  refine ⟨bound,?_⟩
  rw [ratio]
  change 2*conj (conj (p/(b:ℂ)))/((2/b:ℝ):ℂ)=p
  rw [Complex.conj_conj,Complex.ofReal_div]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr pos.ne']

/-- Physical reconstruction uses the original ambient projection and the
actual signed vertical component.  A positive or negative cap therefore
selects the corresponding orientation once on a connected rectangle. -/
theorem an_actual_normal_with_cartesian_slope_is_recovered_in_its_original_spatial_frame_from_the_dominant_gauss_value
    {m N:E3}(unit:‖m‖=1){p:ℂ}
    (eq:concentrationPlaneProjection unit N= -(inner ℝ N m) • p):
    let g:=upwardDominantGauss p
    N=inner ℝ N m • (m-concentrationPlaneInclusion unit (2*conj g/((1-‖g‖^2:ℝ):ℂ))):=by
  intro g
  rw [(the_finite_gauss_value_of_the_dominant_upward_minimal_graph_recovers_its_exact_cartesian_slope p).2]
  have rebuilt:=(the_signed_true_plane_frame_at_a_column_preserves_every_physical_distance_and_its_radian_fibers_are_exactly_the_colding_minicozzi_band_map unit (Or.inl (rfl:(1:ℝ)=1))).1 N
  rw [eq,map_smul,neg_smul] at rebuilt
  refine rebuilt.symm.trans ?_
  rw [smul_sub];abel
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_finite_gauss_value_of_the_dominant_upward_minimal_graph_recovers_its_exact_cartesian_slope
#print axioms TwoAxisHelicoid.Paper.an_actual_normal_with_cartesian_slope_is_recovered_in_its_original_spatial_frame_from_the_dominant_gauss_value
