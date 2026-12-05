import TwoAxisHelicoid.PaperTheTrueIntrinsicBallAreaComparisonOnEveryOriginalSurfaceAbsorbsAnyHalfStabilityConeEstimateWithCoefficientBelowTwo
import TwoAxisHelicoid.PaperEveryOriginalExteriorTestFieldSatisfiesTheHalfStabilityCurvatureInequalityUpToASingleLogarithmicErrorUnderQuadraticDecay
set_option maxHeartbeats 1200000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Bundle MeasureTheory
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- The bounded inner correction costs only the Gaussian curvature and
the true area of a fixed compact core. The outer slope charges exactly the
area of the intrinsic ball supporting the test. -/
theorem a_bounded_smooth_approximate_distance_cone_controls_true_curvature_mass_and_costs_only_the_fixed_core_and_its_true_intrinsic_ball
    (s:PaperSurface)(o:s.carrier){A R e:ℝ}(pa:0<A)(large:1≤R)(pe:0<e)
    (f:s.carrier→ℝ):
    let g:=s.physicalInducedMetric
    let μ:=s.physicalRiemannianArea
    let d:=fun q=>(riemannianEDistOf g o q).toReal
    let E:=normGradSqFun (I:=𝓘(ℝ,ℂ)) g
    let V:=fun q=> -surfaceGaussianCurvature g q
    let B:={q|d q<R}
    let K:={q|d q≤A+3}
    ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f→HasCompactSupport f→
    (∀q,0≤f q ∧ f q≤1)→
    (∀q,|f q-min (max 0 (d q-A)) (max 0 (1-(d q+e)/R))|≤e)→
    tsupport f⊆{q|A-1<d q ∧ d q<R}→
    (∀q,E f q≤9)→(∀q,A+3<d q→E f q≤((1+e)/R)^2)→
    ((∫q in B,V q*(1-d q/R)^2 ∂μ)≤(∫q,V q*(f q)^2 ∂μ)+(∫q in K,V q ∂μ)+4*e*(∫q in B,V q ∂μ)) ∧
    ((∫q,E f q ∂μ)≤9*μ.real K+((1+e)/R)^2*μ.real B):=by
  classical
  intro g μ d E V B K sf cf unit approx supp eg ef
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ :PathConnectedSpace s.carrier:=s.topologicalType.symm.pathConnectedSpace
  let _:=s.physical_sigmaCompactSpace
  let _ :MeasurableSpace s.carrier:=borel s.carrier
  let _ :BorelSpace s.carrier:=⟨rfl⟩
  let _ :IsFiniteMeasureOnCompacts μ:=riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I:=𝓘(ℝ,ℂ)) (M:=s.carrier) g
  have cd:Continuous d:=continuous_iff_continuousAt.mpr fun x=>(ENNReal.continuousAt_toReal (riemannianEDistOf_ne_top g o x)).comp (disk_cut_free_dist_continuous g o).continuousAt
  have dn(q:s.carrier):0≤d q:=ENNReal.toReal_nonneg
  have cv:Continuous V:=(surfaceGaussianCurvature_continuous g).neg
  have vp(q:s.carrier):0≤V q:=neg_nonneg.mpr (minimal_nonpos_curv_gaussian g s.smooth (fun _ _ _=>rfl) s.regular_charts s.minimal q)
  have cmp(t:ℝ)(ht:0≤t):IsCompact {q|d q≤t}:=by
    have same:{q|d q≤t}={q|riemannianEDistOf g o q≤ENNReal.ofReal t}:=by
      ext q
      change d q≤t ↔ riemannianEDistOf g o q≤ENNReal.ofReal t
      rw [show riemannianEDistOf g o q=ENNReal.ofReal (d q) from (ENNReal.ofReal_toReal (riemannianEDistOf_ne_top g o q)).symm]
      exact (ENNReal.ofReal_le_ofReal_iff ht).symm
    rw [same];exact all_closed_intrinsic_balls_for_the_original_physical_metric_are_compact s o ht
  have rp:0<R:=by linarith
  have compactK:IsCompact K:=cmp _ (by linarith)
  have sub:B⊆{q|d q≤R}:=by
    intro q h
    change d q≤R
    exact le_of_lt (show d q<R from h)
  have mB:MeasurableSet B:=(isOpen_lt cd continuous_const).measurableSet
  have mK:MeasurableSet K:=compactK.measurableSet
  have vk:IntegrableOn V K μ:=cv.continuousOn.integrableOn_compact compactK
  have vb:IntegrableOn V B μ:=(cv.continuousOn.integrableOn_compact (μ:=μ) (cmp R rp.le)).mono_set sub
  have df:Integrable (E f) μ:=(normGradSqFun_continuous g sf).integrable_of_hasCompactSupport (normGradSqFun_compact g cf)
  have invol:Continuous (fun q=>V q*(f q)^2):=cv.mul (sf.continuous.pow 2)
  have mf:Integrable (fun q=>V q*(f q)^2) μ:=invol.integrable_of_hasCompactSupport (by
    show HasCompactSupport (fun q=>V q*(f q)^2)
    simp only [pow_two];exact cf.mul_right.mul_left)
  let c:=fun q=>1-d q/R
  have cc:Continuous c:=continuous_const.sub (cd.div_const _)
  have mc:IntegrableOn (fun q=>V q*(c q)^2) B μ:=((cv.mul (cc.pow 2)).continuousOn.integrableOn_compact (μ:=μ) (cmp R rp.le)).mono_set sub
  have bpos(q:s.carrier)(hq:q∈B):0≤c q ∧ c q≤1:=by
    change 0≤1-d q/R ∧ 1-d q/R≤1
    exact ⟨sub_nonneg.mpr ((div_le_one rp).mpr hq.le),sub_le_self _ (div_nonneg (dn q) rp.le)⟩
  have close(q:s.carrier)(hk:q∉K)(hb:q∈B):(c q)^2≤(f q)^2+4*e:=by
    have far:A+3<d q:=lt_of_not_ge hk
    have ee:e/R≤e:=div_le_self pe.le large
    have outer:max 0 (1-(d q+e)/R)≤1:=max_le (by norm_num) (sub_le_self _ (div_nonneg (add_nonneg (dn q) pe.le) rp.le))
    have sel:min (max 0 (d q-A)) (max 0 (1-(d q+e)/R))=max 0 (1-(d q+e)/R):=min_eq_right (outer.trans ((le_max_right _ _).trans' (by linarith only [far])))
    have pair:=abs_le.mp (approx q)
    rw [sel] at pair
    have diff:c q-f q≤2*e:=by
      have bound:=le_max_right 0 (1-(d q+e)/R)
      rw [add_div] at bound pair
      dsimp only [c];linarith only [pair.1,bound,ee]
    have interval:=bpos q hb
    by_cases le:c q≤f q
    · exact (pow_le_pow_left₀ interval.1 le 2).trans (by linarith only [pe])
    · have du:0≤c q-f q:=sub_nonneg.mpr (le_of_not_ge le)
      nlinarith only [mul_nonneg du (by linarith only [interval.2,(unit q).2]:0≤2-(c q+f q)),diff]
  constructor
  · have bound(q:s.carrier):
        B.indicator (fun q=>V q*(c q)^2) q≤(V q*(f q)^2+K.indicator V q)+4*e*B.indicator V q:=by
      have kpos:0≤K.indicator V q:=indicator_nonneg (fun x _=>vp x) _
      have bpos':0≤B.indicator V q:=indicator_nonneg (fun x _=>vp x) _
      by_cases hb:q∈B
      · rw [indicator_of_mem hb,indicator_of_mem hb]
        by_cases hk:q∈K
        · rw [indicator_of_mem hk]
          have cone: (c q)^2≤1:=(pow_le_pow_left₀ (bpos q hb).1 (bpos q hb).2 2).trans_eq (one_pow _)
          nlinarith only [mul_le_mul_of_nonneg_left cone (vp q),mul_nonneg (vp q) (sq_nonneg (f q)),mul_nonneg pe.le (vp q)]
        · rw [indicator_of_notMem hk,add_zero]
          nlinarith only [mul_le_mul_of_nonneg_left (close q hk hb) (vp q)]
      · rw [indicator_of_notMem hb]
        exact add_nonneg (add_nonneg (mul_nonneg (vp q) (sq_nonneg _)) kpos) (mul_nonneg (by positivity) bpos')
    have total:=integral_mono (mc.integrable_indicator mB) ((mf.add (vk.integrable_indicator mK)).add ((vb.integrable_indicator mB).const_mul (4*e))) bound
    change (∫q,B.indicator (fun q=>V q*(c q)^2) q ∂μ)≤∫q,((V q*(f q)^2+K.indicator V q)+4*e*B.indicator V q) ∂μ at total
    have top:Integrable (fun q=>V q*(f q)^2+K.indicator V q) μ:=mf.add (vk.integrable_indicator mK)
    rw [integral_indicator mB,integral_add top ((vb.integrable_indicator mB).const_mul _),
      integral_add mf (vk.integrable_indicator mK),integral_const_mul,integral_indicator mK,integral_indicator mB] at total
    exact total
  · let a:=((1+e)/R)^2
    have ic:IntegrableOn (fun _:s.carrier=>(9:ℝ)) K μ:=continuous_const.continuousOn.integrableOn_compact compactK
    have ib:IntegrableOn (fun _:s.carrier=>a) B μ:=(continuous_const.continuousOn.integrableOn_compact (μ:=μ) (cmp R rp.le)).mono_set sub
    have bound(q:s.carrier):E f q≤K.indicator (fun _=>(9:ℝ)) q+B.indicator (fun _=>a) q:=by
      by_cases hk:q∈K
      · rw [indicator_of_mem hk]
        exact (eg q).trans (le_add_of_nonneg_right (indicator_nonneg (fun _ _=>sq_nonneg _) _))
      · rw [indicator_of_notMem hk,zero_add]
        by_cases hb:q∈B
        · rw [indicator_of_mem hb];exact ef q (lt_of_not_ge hk)
        · rw [indicator_of_notMem hb]
          have out:q∉tsupport f:=fun h=>hb (supp h).2
          have z:=image_eq_zero_of_notMem_tsupport (fun h=>out (normGradSqFun_tsupport_subset g f h))
          exact z.le
    have total:=integral_mono df ((ic.integrable_indicator mK).add (ib.integrable_indicator mB)) bound
    change (∫q,E f q ∂μ)≤∫q,(K.indicator (fun _=>(9:ℝ)) q+B.indicator (fun _=>a) q) ∂μ at total
    rw [integral_add (ic.integrable_indicator mK) (ib.integrable_indicator mB),integral_indicator mK,integral_indicator mB,
      setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul] at total
    dsimp only [a] at total
    linarith only [total]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_bounded_smooth_approximate_distance_cone_controls_true_curvature_mass_and_costs_only_the_fixed_core_and_its_true_intrinsic_ball



