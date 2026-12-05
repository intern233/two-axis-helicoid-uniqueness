import TwoAxisHelicoid.PaperUnderQuadraticCurvatureDecayASingleOrderedInitialMultigraphOfSmallSlopeForcesArbitrarilyLargeAreaInALinearTrueIntrinsicBallAndAnExplicitlyLocatedInnerAnchor
import TwoAxisHelicoid.PaperEveryOriginalIntrinsicBallWhoseCenterIsSufficientlyFarInAmbientUnitsHasUniformAtMostTwiceEuclideanAreaUnderQuadraticCurvatureDecay
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology Manifold Bundle MeasureTheory Matrix
open scoped Topology Manifold ContDiff ENNReal RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Integral.Measure

/-- A long, initially ordered minimal multigraph cannot be placed far from
the core at its outer scale. The physical inner and outer radii can both
vary. No relation between their logarithms and the ambient position is assumed. -/
theorem quadratic_curvature_decay_forces_each_long_ordered_small_slope_initial_graph_to_be_within_a_fixed_multiple_of_its_outer_radius_from_the_material_origin
    (S:PaperSurface)(o:S.carrier){C A:ℝ}(c1:1≤C)(a0:0≤A)
    (decay:∀q:S.carrier,A≤‖coordinateToEuclidean (S.position q)‖→
      ‖coordinateToEuclidean (S.position q)‖*surfaceCurvatureScale S.position q≤C):
    let X:=coordinateToEuclidean ∘ S.position
    ∃D>0,∃ε>0,∀ᶠ L:ℝ in atTop,∀x₀:ℝ,∀{y:S.carrier}{N:ℕ}(_hN:2*utsGrowthSheets+24≤(N:ℝ))
    {E:(Fin 3→ℝ)≃L[ℝ](Fin 3→ℝ)}{ψ:ℂ→S.carrier}{u:ℂ→ℝ},
    let r:=Real.exp x₀
    let R:=Real.exp (x₀+L)
    let Ω:=almostFlatLogRegion (r/400) (2048*R) (-(2*Real.pi*(N:ℝ))) N
    ∀(_orth:∀v w,E v ⬝ᵥ E w=v ⬝ᵥ w)
    (_graph:∀z∈Ω,E (S.position (ψ z)-S.position y)=logarithmicGraph u z)
    (_smooth:SublinearSepMinimalGraph u Ω)(_slope:∀z∈Ω,‖utsMgSlope u z‖≤ε)
    (_height:∀z∈Ω,|u z|≤3*(r/100)+ε*Real.exp z.re)
    (_ordered:∀z∈Ω,z+logarithmicGraphStep∈Ω→sublinearSepSeparation u z<0)
    (_clear:2*(A+‖X y‖)≤r ∨ A+3*R≤‖X y‖),
    dist (X y) (X o)<D*R:=by
  intro X
  let _ := S.physical_sigmaCompactSpace
  let _ : MeasurableSpace S.carrier := borel S.carrier
  let _ : BorelSpace S.carrier := ⟨rfl⟩
  let _ : IsFiniteMeasureOnCompacts S.physicalRiemannianArea := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I:=𝓘(ℝ,ℂ)) (M:=S.carrier) S.physicalInducedMetric
  obtain ⟨d,d1,far⟩:=every_ambiently_remote_original_intrinsic_ball_under_quadratic_decay_has_at_most_twice_the_euclidean_disk_area S o decay
  let b:=4*Real.exp 1+2
  have bp:0<b:=by dsimp [b];positivity
  let D:=d*b+2
  have dp:0<D:=by dsimp only [D];nlinarith only [mul_nonneg (zero_le_one.trans d1) bp.le]
  obtain ⟨ε,ep,lower⟩:=quadratic_curvature_decay_and_one_small_slope_initial_ordered_multigraph_force_large_true_intrinsic_ball_area_with_a_physically_located_anchor S c1 a0 decay zero_lt_one
  refine ⟨D,dp,ε,ep,?_⟩
  filter_upwards [lower,eventually_gt_atTop (2*Real.pi*b^2)] with L large lbound
  intro x₀ y N n E ψ u r R Ω orth graph smooth slope height order clear
  obtain ⟨loc,low⟩:=large x₀ n orth graph smooth slope height order clear
  let p:=ψ ⟨x₀,-Real.pi⟩
  have lp:0<L:=(by positivity:0<2*Real.pi*b^2).trans lbound
  have rR:r≤R:=Real.exp_le_exp.mpr (by linarith)
  have rp:0<R:=Real.exp_pos _
  let V:={q|riemannianEDistOf S.physicalInducedMetric p q<ENNReal.ofReal (b*R)}
  have sub:V⊆{q|riemannianEDistOf S.physicalInducedMetric p q≤ENNReal.ofReal (b*R)}:=fun q hq=>(show riemannianEDistOf S.physicalInducedMetric p q<ENNReal.ofReal (b*R) from hq).le
  have finite:S.physicalRiemannianArea V≠⊤:=((measure_mono sub).trans_lt (all_closed_intrinsic_balls_for_the_original_physical_metric_are_compact S p (mul_nonneg bp.le rp.le)).measure_lt_top).ne
  have lower':R^2*L≤ S.physicalRiemannianArea.real V:=by
    change ENNReal.ofReal (1*R^2*L)≤ S.physicalRiemannianArea V at low
    change R^2*L≤(S.physicalRiemannianArea V).toReal
    simpa only [one_mul,ENNReal.toReal_ofReal (mul_nonneg (sq_nonneg R) lp.le)] using ENNReal.toReal_mono finite low
  by_contra! away
  have loc':dist (X y) (X p)≤2*r:=(dist_comm _ _).trans_le loc
  have remote:d*(b*R)≤dist (X p) (X o):=by
    dsimp only [D] at away
    linarith only [dist_triangle (X y) (X p) (X o),loc',rR,away]
  have up:S.physicalRiemannianArea.real V≤2*Real.pi*(b*R)^2:=far _ (mul_pos bp rp) p remote
  have strong:=mul_lt_mul_of_pos_right lbound (sq_pos_of_pos rp)
  nlinarith only [up,lower',strong]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.quadratic_curvature_decay_forces_each_long_ordered_small_slope_initial_graph_to_be_within_a_fixed_multiple_of_its_outer_radius_from_the_material_origin
