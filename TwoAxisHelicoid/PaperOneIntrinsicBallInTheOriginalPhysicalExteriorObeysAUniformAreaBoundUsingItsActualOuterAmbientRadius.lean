import TwoAxisHelicoid.PaperEveryIntrinsicBallInsideOneTrueConformalChartHasSmoothDistanceConesWithTheirSharpGlobalSlope
set_option maxHeartbeats 1000000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Bundle MeasureTheory
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- Absorb the smooth distance cone on a single ball disjoint from a prescribed
core. The constant in the area bound depends only on the logarithmic defect
of the stability inequality that holds on its containing physical annulus. -/
theorem one_original_intrinsic_ball_inside_the_exterior_stability_region_has_a_center_independent_area_bound
    (s:PaperSurface)(y:s.carrier){R T J:ℝ}(large:1≤R)(big:1≤T)
    (Φ:PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ s.carrier ∞)
    {scale:ℂ→ℝ}(sc:ContinuousOn scale Φ.source)(sp:∀z∈Φ.source,0<scale z)
    (metric:∀z∈Φ.source,∀v:ℂ,let w:=mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ z v
      s.physicalInducedMetric.inner (Φ z) w w=(scale z)^2*‖v‖^2):
    let g:=s.physicalInducedMetric
    let μ:=s.physicalRiemannianArea
    let d:=fun q=>(riemannianEDistOf g y q).toReal
    let B:={q|d q<R}
    let V:=fun q=> -surfaceGaussianCurvature g q
    let E:=normGradSqFun (I:=𝓘(ℝ,ℂ)) g
    B⊆Φ.target→
    (∀f:s.carrier→ℝ,ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f→HasCompactSupport f→
      (∀q,|f q|≤1)→tsupport f⊆B→
        (∫q,V q*(f q)^2 ∂μ)≤(1+1/10)*(∫q,E f q ∂μ)+J*(1+Real.log T))→
    μ.real B ≤ (4*Real.pi+2+2*J)*R^2*(1+Real.log T):=by
  classical
  intro g μ d B V E chart stab
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ :PathConnectedSpace s.carrier:=s.topologicalType.symm.pathConnectedSpace
  let _:=s.physical_sigmaCompactSpace
  let _ :MeasurableSpace s.carrier:=borel s.carrier
  let _ :BorelSpace s.carrier:=⟨rfl⟩
  let _ :IsFiniteMeasureOnCompacts μ:=riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I:=𝓘(ℝ,ℂ)) (M:=s.carrier) g
  have finite(q:s.carrier):riemannianEDistOf g y q≠⊤:=riemannianEDistOf_ne_top g y q
  have cd:Continuous d:=continuous_iff_continuousAt.mpr fun q=>(ENNReal.continuousAt_toReal (finite q)).comp (disk_cut_free_dist_continuous g y).continuousAt
  have dn(q:s.carrier):0≤d q:=ENNReal.toReal_nonneg
  have cv:Continuous V:=(surfaceGaussianCurvature_continuous g).neg
  have vp(q:s.carrier):0≤V q:=neg_nonneg.mpr (minimal_nonpos_curv_gaussian g s.smooth (fun _ _ _=>rfl) s.regular_charts s.minimal q)
  have rp:0<R:=by linarith
  have r2:0<R^2:=sq_pos_of_pos rp
  have same:{q|riemannianEDistOf g y q<ENNReal.ofReal R}=B:=by
    ext q
    change riemannianEDistOf g y q<ENNReal.ofReal R ↔ d q<R
    nth_rw 1 [←ENNReal.ofReal_toReal (finite q)]
    exact ENNReal.ofReal_lt_ofReal_iff rp
  let K:={q|riemannianEDistOf g y q≤ENNReal.ofReal R}
  have compact:IsCompact K:=all_closed_intrinsic_balls_for_the_original_physical_metric_are_compact s y rp.le
  have sub:B⊆K:=by
    rw [←same]
    exact fun q h=>(show riemannianEDistOf g y q<ENNReal.ofReal R from h).le
  have mB:MeasurableSet B:=(isOpen_lt cd continuous_const).measurableSet
  have vb:IntegrableOn V B μ:=(cv.continuousOn.integrableOn_compact (μ:=μ) compact).mono_set sub
  let c:=fun q=>1-d q/R
  have cc:Continuous c:=continuous_const.sub (cd.div_const _)
  have mc:IntegrableOn (fun q=>V q*(c q)^2) B μ:=((cv.mul (cc.pow 2)).continuousOn.integrableOn_compact (μ:=μ) compact).mono_set sub
  let P:=(∫q in B,V q ∂μ)
  have pn:0≤P:=integral_nonneg vp
  let e:=min (1/100:ℝ) (1/(1+4*P))
  have ep:0<e:=lt_min (by norm_num) (by positivity)
  have es:e≤1/100:=min_le_left _ _
  have err:4*e*P≤1:=by
    have est:e*(1+4*P)≤1:=(le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    nlinarith only [est,ep]
  obtain ⟨f,sf,cf,supp,unit,cl,grad⟩:=every_true_ball_in_one_conformal_coordinate_admits_smooth_outer_cones_with_the_sharp_global_slope s y Φ sc sp metric rp ep ep chart
  let M:=fun q=>V q*(f q)^2
  have mf:IntegrableOn M B μ:=((cv.mul (sf.continuous.pow 2)).continuousOn.integrableOn_compact (μ:=μ) compact).mono_set sub
  have m0:(∫q in B,M q ∂μ)=∫q,M q ∂μ:=setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq=>by
    have z:f q=0:=image_eq_zero_of_notMem_tsupport fun h=>hq (supp h)
    simp [M,z]
  have close(q:s.carrier)(hb:q∈B):V q*(c q)^2≤M q+4*e*V q:=by
    have bpos:0≤c q ∧ c q≤1:=⟨sub_nonneg.mpr ((div_le_one rp).mpr (show d q<R from hb).le),sub_le_self _ (div_nonneg (dn q) rp.le)⟩
    have ee:e/R≤e:=div_le_self ep.le large
    have pair:=(abs_le.mp (cl q)).1
    have low:=le_max_right 0 (1-(d q+e)/R)
    rw [add_div] at pair low
    have diff:c q-f q≤2*e:=by dsimp only [c];linarith only [pair,low,ee]
    have sq:(c q)^2≤(f q)^2+4*e:=by
      by_cases le:c q≤f q
      · exact (pow_le_pow_left₀ bpos.1 le 2).trans (by linarith only [ep])
      · have du:0≤c q-f q:=sub_nonneg.mpr (le_of_not_ge le)
        nlinarith only [mul_nonneg du (by linarith only [bpos.2,(unit q).2]:0≤2-(c q+f q)),diff]
    dsimp only [M]
    nlinarith only [mul_le_mul_of_nonneg_left sq (vp q)]
  have mass:=setIntegral_mono_on mc (mf.add (vb.const_mul (4*e))) mB close
  change (∫q in B,V q*(c q)^2 ∂μ)≤∫q in B,M q+4*e*V q ∂μ at mass
  rw [integral_add mf (vb.const_mul _),integral_const_mul,m0] at mass
  let a:=((1+e)/R)^2
  have df:IntegrableOn (E f) B μ:=((normGradSqFun_continuous g sf).continuousOn.integrableOn_compact (μ:=μ) compact).mono_set sub
  have ac:IntegrableOn (fun _:s.carrier=>a) B μ:=(continuous_const.continuousOn.integrableOn_compact (μ:=μ) compact).mono_set sub
  have energy:=setIntegral_mono_on df ac mB grad
  have e0:(∫q in B,E f q ∂μ)=∫q,E f q ∂μ:=setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq=>
    image_eq_zero_of_notMem_tsupport fun h=>hq (supp (normGradSqFun_tsupport_subset g f h))
  rw [e0,setIntegral_const,smul_eq_mul] at energy
  have st:=stab f sf cf (fun q=>by rw [abs_of_nonneg (unit q).1];exact (unit q).2) supp
  let N:=∫q in B,V q*(c q)^2 ∂μ
  have gb:=the_true_original_intrinsic_ball_area_is_controlled_by_its_normalized_distance_cone_curvature_mass s y rp
  change 2*μ.real {q|riemannianEDistOf g y q<ENNReal.ofReal R}≤2*Real.pi*R^2+R^2*(_ ) at gb
  rw [same] at gb
  change 2*μ.real B≤2*Real.pi*R^2+R^2*N at gb
  change N≤(∫q,M q ∂μ)+4*e*P at mass
  change (∫q,M q ∂μ)≤(1+1/10)*(∫q,E f q ∂μ)+J*(1+Real.log T) at st
  have coef:(1+1/10:ℝ)*(1+e)^2≤3/2:=by
    have small: (1+e)^2≤(1+1/100:ℝ)^2:=pow_le_pow_left₀ (by linarith) (by linarith) 2
    linarith only [small]
  have acot:(1+1/10)*(μ.real B*a)≤(3/2)*μ.real B/R^2:=by
    dsimp only [a];rw [div_pow]
    calc
      _=((1+1/10)*(1+e)^2)*(μ.real B/R^2):=by ring
      _≤(3/2)*(μ.real B/R^2):=mul_le_mul_of_nonneg_right coef (div_nonneg ENNReal.toReal_nonneg r2.le)
      _=_:=by ring
  have nm:N≤(3/2)*μ.real B/R^2+1+J*(1+Real.log T):=by linarith only [mass,err,st,energy,acot]
  have bound:=mul_le_mul_of_nonneg_left nm r2.le
  rw [mul_add,mul_add,show R^2*((3/2)*μ.real B/R^2)=(3/2)*μ.real B by field_simp] at bound
  have logN:=Real.log_nonneg big
  nlinarith only [bound,gb,mul_nonneg (mul_nonneg (show 0≤4*Real.pi+2 by positivity) r2.le) logN]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_original_intrinsic_ball_inside_the_exterior_stability_region_has_a_center_independent_area_bound
