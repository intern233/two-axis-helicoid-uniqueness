import TwoAxisHelicoid.PaperEveryCompactAmbientTestOnEveryRescaledWholeSurfaceHasZeroTotalTangentialHessianTrace
import TwoAxisHelicoid.PaperSmoothLogarithmicAreaTestsCanConfineAllNegativeTwoPlaneTraceToAnArbitrarilyThinPrescribedOuterShell
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter MeasureTheory Manifold Metric Topology InnerProductSpace
open scoped Manifold Topology ContDiff RealInnerProductSpace ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure

/-- On the entire actual surface, the normalized mass of every interior
ball is controlled by the area of any fixed-ratio outer shell. There
is no restriction on the compact core, the center, or the two scales. -/
theorem PaperSurface.every_interior_ball_area_ratio_is_controlled_by_the_whole_outer_shell
    (s:PaperSurface)(c:E3){t:ℝ}(ht:1<t):
    let μ:=s.physicalRiemannianArea
    ∃B:ℝ,0≤B ∧ ∀a r:ℝ,0<a → 0<r → r≤1 →
      let X:=fun p:s.carrier=>a • coordinateToEuclidean (s.position p)
      μ.real (X ⁻¹' ball c r)≤B*r^2*μ.real {p|1≤dist (X p) c ∧ dist (X p) c≤t}:=by
  intro μ
  let _ : MeasurableSpace s.carrier:=borel s.carrier
  let _ : BorelSpace s.carrier:=⟨rfl⟩
  let _:=s.physical_sigmaCompactSpace
  let _ : IsFiniteMeasureOnCompacts μ:=riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I:=𝓘(ℝ,ℂ)) (M:=s.carrier) s.physicalInducedMetric
  obtain ⟨B,bp,tests⟩:=ThinPhysicalShell.compact_physical_log_density_tests_in_any_fixed_outer_shell c zero_lt_one ht
  refine ⟨B,bp,?_⟩
  intro a r ap rp r1 X
  let K:=X ⁻¹' ball c r
  let A:Set s.carrier:={p|1≤dist (X p) c ∧ dist (X p) c≤t}
  have proper:IsProperMap X:=by
    let hom:E3≃ₜE3:=
      {toFun:=fun v=>a • v,invFun:=fun v=>a⁻¹ • v,left_inv:=inv_smul_smul₀ ap.ne',
       right_inv:=smul_inv_smul₀ ap.ne',continuous_toFun:=by fun_prop,continuous_invFun:=by fun_prop}
    exact ((hom.isClosedEmbedding.comp surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding).comp s.closedEmbedding).isProperMap
  have km:MeasurableSet K:=proper.continuous.measurable isOpen_ball.measurableSet
  have kc:=proper.isCompact_preimage (isCompact_closedBall c r)
  have kf:μ K<⊤:=(measure_mono (preimage_mono ball_subset_closedBall)).trans_lt kc.measure_lt_top
  have ac:IsCompact A:=by
    apply (proper.isCompact_preimage (isCompact_closedBall c t)).of_isClosed_subset
    · exact (isClosed_le continuous_const (proper.continuous.dist continuous_const)).inter (isClosed_le (proper.continuous.dist continuous_const) continuous_const)
    · exact fun p hp=>hp.2
  obtain ⟨ψ,sm,_,cp,tr⟩:=tests r rp r1
  obtain ⟨T,_,ti,zero,points⟩:=s.integral_tangential_hessian_trace_at_every_physical_scale ap ψ sm cp
  let f:=K.indicator (fun _=>1/r^2)
  let g:=A.indicator (fun _=>B)
  have fi:Integrable f μ:=(integrableOn_const kf.ne).integrable_indicator km
  have gi:Integrable g μ:=((continuous_const:Continuous (fun _:s.carrier=>B)).continuousOn.integrableOn_compact (μ:=μ) ac).integrable_indicator ac.isClosed.measurableSet
  have pt(p:s.carrier):f p≤T p+g p:=by
    obtain ⟨v,w,ort,nv,nw,eq⟩:=points p
    obtain ⟨low,high,far⟩:=tr (X p) v w ort (nv.trans nw.symm)
    change T p=_ at eq
    rw [←eq,nv,one_pow,mul_one] at low high
    rw [←eq,mul_one] at far
    by_cases inside:dist (X p) c<1
    · have ga:p∉A:=fun h=>inside.not_ge h.1
      rw [show g p=0 from indicator_of_notMem ga _,add_zero]
      by_cases near:p∈K
      · rw [show f p=1/r^2 from indicator_of_mem near _]
        have less:‖X p-c‖<r:=by simpa only [K,mem_preimage,mem_ball,dist_eq_norm] using near
        have r0:=sq_pos_of_pos rp
        have t0:0<r^2+‖X p-c‖^2:=by positivity
        have ble:r^2+‖X p-c‖^2≤2*r^2:=by
          nlinarith [mul_nonneg (sub_nonneg.mpr less.le) (add_nonneg rp.le (norm_nonneg (X p-c)))]
        apply le_trans _ (low inside)
        rw [div_le_div_iff₀ r0 (sq_pos_of_pos t0)]
        nlinarith only [pow_le_pow_left₀ t0.le ble 2]
      · rw [show f p=0 from indicator_of_notMem near _]
        exact (by positivity:0≤4*r^2/(r^2+‖X p-c‖^2)^2).trans (low inside)
    · have nk:p∉K:=fun h=>inside ((mem_ball.mp h).trans_le r1)
      rw [show f p=0 from indicator_of_notMem nk _]
      by_cases sh:dist (X p) c≤t
      · rw [show g p=B from indicator_of_mem (show p∈A from ⟨le_of_not_gt inside,sh⟩) _]
        linarith [high (le_of_not_gt inside)]
      · rw [show g p=0 from indicator_of_notMem (show p∉A from fun h=>sh h.2) _, far (lt_of_not_ge sh),add_zero]
  have bd:=integral_mono fi (ti.add gi) pt
  change (∫p,f p ∂μ)≤∫p,T p+g p ∂μ at bd
  rw [integral_add ti gi,zero,zero_add] at bd
  change (∫p,K.indicator (fun _=>1/r^2) p ∂μ)≤∫p,A.indicator (fun _=>B) p ∂μ at bd
  rw [integral_indicator km,integral_indicator ac.isClosed.measurableSet,setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul] at bd
  change μ.real K≤B*r^2*μ.real A
  have scaled:=mul_le_mul_of_nonneg_right bd (sq_nonneg r)
  field_simp [rp.ne'] at scaled ⊢
  nlinarith only [scaled]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.PaperSurface.every_interior_ball_area_ratio_is_controlled_by_the_whole_outer_shell
