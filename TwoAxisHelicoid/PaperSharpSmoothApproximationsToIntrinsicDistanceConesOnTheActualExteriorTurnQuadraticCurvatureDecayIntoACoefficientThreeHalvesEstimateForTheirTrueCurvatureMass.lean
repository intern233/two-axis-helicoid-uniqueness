import TwoAxisHelicoid.PaperBoundingTheCurvatureMassAndTheEnergyOfAnApproximateDistanceConeCostsOnlyAFixedCompactCoreOnTheTrueOriginalSurface
set_option maxHeartbeats 1200000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Bundle MeasureTheory
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- The smooth exterior approximation used for the normalized distance cone.
The inner threshold may be taken arbitrarily large to avoid a prescribed
compact part of the physical surface. -/
def HasSharpSmoothOriginalExteriorDistanceConeApproximations (s:PaperSurface)(o:s.carrier):Prop:=
  let g:=s.physicalInducedMetric
  let d:=fun q=>(riemannianEDistOf g o q).toReal
  let E:=normGradSqFun (I:=𝓘(ℝ,ℂ)) g
  ∃A₀>0,∀A:ℝ,A₀≤A→∀R:ℝ,A+5≤R→∀h:ℝ,h∈Ioo 0 1→∀e:ℝ,e∈Ioo 0 1→
    ∃f:s.carrier→ℝ,ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f ∧ HasCompactSupport f ∧
      (∀q,0≤f q ∧ f q≤1) ∧
      (∀q,|f q-min (max 0 (d q-A)) (max 0 (1-(d q+h)/R))|≤e) ∧
      tsupport f⊆{q|A-1<d q ∧ d q<R} ∧
      (∀q,E f q≤9) ∧ (∀q,A+3<d q→E f q≤((1+e)/R)^2)

/-- Quadratic curvature decay and sharp exterior distance-cone
approximation control the actual cone potential with coefficient 3/2 and
one logarithmic error, uniformly for all sufficiently large intrinsic balls. -/
theorem the_approximate_original_distance_cones_and_quadratic_curvature_decay_bound_the_true_cone_mass_with_coefficient_three_halves
    (s:PaperSurface)(o:s.carrier){C r:ℝ}
    (decay:∀q:s.carrier,r≤‖coordinateToEuclidean (s.position q)‖→
      ‖coordinateToEuclidean (s.position q)‖*surfaceCurvatureScale s.position q≤C)
    (smoothCone:HasSharpSmoothOriginalExteriorDistanceConeApproximations s o):
    let g:=s.physicalInducedMetric
    let μ:=s.physicalRiemannianArea
    ∃J>0,∀ᶠ R:ℝ in atTop,
      let B:={q|riemannianEDistOf g o q<ENNReal.ofReal R}
      (∫q in B,(-surfaceGaussianCurvature g q)*(1-(riemannianEDistOf g o q).toReal/R)^2 ∂μ)≤
        (3/2)*μ.real B/R^2+J*(1+Real.log R):=by
  classical
  intro g μ
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ :PathConnectedSpace s.carrier:=s.topologicalType.symm.pathConnectedSpace
  let _:=s.physical_sigmaCompactSpace
  let _ :MeasurableSpace s.carrier:=borel s.carrier
  let _ :BorelSpace s.carrier:=⟨rfl⟩
  let d:=fun q=>(riemannianEDistOf g o q).toReal
  let X:=coordinateToEuclidean ∘ s.position
  let V:=fun q=> -surfaceGaussianCurvature g q
  let E:=normGradSqFun (I:=𝓘(ℝ,ℂ)) g
  have dn(q:s.carrier):0≤d q:=ENNReal.toReal_nonneg
  have finite(q:s.carrier):riemannianEDistOf g o q≠⊤:=riemannianEDistOf_ne_top g o q
  have cd:Continuous d:=continuous_iff_continuousAt.mpr fun q=>(ENNReal.continuousAt_toReal (finite q)).comp (disk_cut_free_dist_continuous g o).continuousAt
  have vp(q:s.carrier):0≤V q:=neg_nonneg.mpr (minimal_nonpos_curv_gaussian g s.smooth (fun _ _ _=>rfl) s.regular_charts s.minimal q)
  obtain ⟨b,_,half⟩:=all_true_original_exterior_tests_have_a_uniform_logarithmic_defect_in_the_half_stability_inequality s o decay
  obtain ⟨D,pD,st⟩:=half (1/10) (by norm_num)
  obtain ⟨A₀,p₀,sm⟩:=smoothCone
  have emb:IsClosedEmbedding X:=surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  obtain ⟨H,bound⟩:=(emb.isProperMap.isCompact_preimage (isCompact_closedBall (X o) b)).bddAbove_image cd.continuousOn
  let A:=max A₀ (H+2)
  have pA:0<A:=p₀.trans_le (le_max_left _ _)
  have avoid(q:s.carrier)(hq:A-1<d q):b<dist (X q) (X o):=by
    by_contra! low
    have bound':d q≤H:=bound ⟨q,mem_closedBall.mpr low,rfl⟩
    linarith only [hq,bound',show H+2≤A from le_max_right _ _]
  have upper(q:s.carrier):dist (X q) (X o)≤d q:=(dist_comm _ _).trans_le
    (ambient_distance_le_marked_intrinsic_radius g s.smooth (fun _ _ _=>rfl) (dn q) (le_of_eq (ENNReal.ofReal_toReal (finite q)).symm))
  let K:={q|d q≤A+3}
  let Kc:=(∫q in K,V q ∂μ)
  have kz:0≤Kc:=integral_nonneg vp
  let J:=10*μ.real K+Kc+1+D
  have ka:0≤μ.real K:=ENNReal.toReal_nonneg
  have jp:0<J:=by dsimp only [J];linarith
  refine ⟨J,jp,?_⟩
  filter_upwards [eventually_ge_atTop (max (A+5) 16)] with R large
  have hA:A+5≤R:=(le_max_left _ _).trans large
  have hR:16≤R:=(le_max_right _ _).trans large
  have rp:0<R:=by linarith
  have r2:0<R^2:=sq_pos_of_pos rp
  have logP:0≤Real.log R:=Real.log_nonneg (by linarith)
  let B:={q|d q<R}
  have same:{q|riemannianEDistOf g o q<ENNReal.ofReal R}=B:=by
    ext q
    change riemannianEDistOf g o q<ENNReal.ofReal R ↔ d q<R
    nth_rw 1 [←ENNReal.ofReal_toReal (finite q)]
    exact ENNReal.ofReal_lt_ofReal_iff rp
  let P:=(∫q in B,V q ∂μ)
  have Pz:0≤P:=integral_nonneg vp
  let e:=min (1/100:ℝ) (1/(1+4*P))
  have pe:0<e:=lt_min (by norm_num) (by positivity)
  have se:e≤1/100:=min_le_left _ _
  have eb:e∈Ioo 0 1:=⟨pe,by linarith⟩
  have err:4*e*P≤1:=by
    have bound':e*(1+4*P)≤1:=(le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    nlinarith only [bound',pe]
  obtain ⟨f,sf,cf,unit,cl,supp,grad,far⟩:=sm A (le_max_left _ _) R hA e eb e eb
  obtain ⟨cm,ce⟩:=a_bounded_smooth_approximate_distance_cone_controls_true_curvature_mass_and_costs_only_the_fixed_core_and_its_true_intrinsic_ball s o pA (by linarith :1≤R) pe f sf cf unit cl supp grad far
  have test:=st R hR f sf cf (fun q=>by rw [abs_of_nonneg (unit q).1];exact (unit q).2)
    (fun q hq=>⟨avoid q (supp hq).1,(upper q).trans_lt (supp hq).2⟩)
  let N:=(∫q in B,V q*(1-d q/R)^2 ∂μ)
  let G:=(∫q,E f q ∂μ)
  let M:=(∫q,V q*(f q)^2 ∂μ)
  change N≤M+Kc+4*e*P at cm
  change G≤9*μ.real K+((1+e)/R)^2*μ.real B at ce
  change M≤(1+1/10)*G+D*(1+Real.log R) at test
  have coef:(1+1/10:ℝ)*(1+e)^2≤3/2:=by
    have small: (1+e)^2≤(1+1/100:ℝ)^2:=pow_le_pow_left₀ (by linarith) (by linarith) 2
    linarith only [small]
  have kterm:(1+1/10:ℝ)*(((1+e)/R)^2*μ.real B)≤(3/2)*μ.real B/R^2:=by
    rw [div_pow]
    calc
      _=((1+1/10)*(1+e)^2)*(μ.real B/R^2):=by ring
      _≤(3/2)*(μ.real B/R^2):=mul_le_mul_of_nonneg_right coef (div_nonneg ENNReal.toReal_nonneg r2.le)
      _=_:=by ring
  have fixed:(1+1/10:ℝ)*(9*μ.real K)+Kc+1+D*(1+Real.log R)≤J*(1+Real.log R):=by
    dsimp only [J]
    nlinarith only [mul_nonneg ka logP,mul_nonneg kz logP,ka,logP]
  dsimp only
  rw [same]
  change N≤(3/2)*μ.real B/R^2+J*(1+Real.log R)
  linarith only [cm,ce,test,kterm,fixed,err]

/-- The resulting physical curvature estimate yields the intrinsic volume
growth used in the compactification criterion. -/
theorem quadratic_curvature_decay_and_sharp_smooth_original_cones_give_quadratic_times_logarithmic_intrinsic_area_growth
    (s:PaperSurface)(o:s.carrier){C r:ℝ}
    (decay:∀q:s.carrier,r≤‖coordinateToEuclidean (s.position q)‖→
      ‖coordinateToEuclidean (s.position q)‖*surfaceCurvatureScale s.position q≤C)
    (smoothCone:HasSharpSmoothOriginalExteriorDistanceConeApproximations s o):
    ∃L>0,∀ᶠ R:ℝ in atTop,
      s.physicalRiemannianArea.real {q|riemannianEDistOf s.physicalInducedMetric o q<ENNReal.ofReal R}≤
        L*R^2*(1+Real.log R):=by
  obtain ⟨J,pJ,hJ⟩:=the_approximate_original_distance_cones_and_quadratic_curvature_decay_bound_the_true_cone_mass_with_coefficient_three_halves s o decay smoothCone
  exact an_eventual_true_distance_cone_estimate_with_coefficient_strictly_below_two_bounds_original_intrinsic_area_by_quadratic_times_logarithm s o (show (3/2:ℝ)<2 by norm_num) pJ.le hJ
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_approximate_original_distance_cones_and_quadratic_curvature_decay_bound_the_true_cone_mass_with_coefficient_three_halves
#print axioms TwoAxisHelicoid.Paper.quadratic_curvature_decay_and_sharp_smooth_original_cones_give_quadratic_times_logarithmic_intrinsic_area_growth
