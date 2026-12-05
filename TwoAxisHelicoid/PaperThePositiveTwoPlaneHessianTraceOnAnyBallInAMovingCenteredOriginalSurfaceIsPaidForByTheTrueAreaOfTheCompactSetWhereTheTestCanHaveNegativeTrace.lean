import TwoAxisHelicoid.PaperEveryMovingCenteredPositiveDilationOfTheOriginalMinimalSurfaceHasZeroIntegratedTwoPlaneTraceForEveryCompactAmbientTest
import TwoAxisHelicoid.PaperBoundedPhysicalTestHessian
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter MeasureTheory Manifold Metric Topology InnerProductSpace
open scoped Manifold Topology ContDiff RealInnerProductSpace ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
/-- A localized positive trace imposes a uniform inequality on the
actual masses in a ball and the compact support of all negative traces,
simultaneously for arbitrary physical scales and moving translations. -/
theorem PaperSurface.stationarity_in_every_recentered_original_window_pays_for_the_true_area_of_a_positive_trace_ball_with_the_area_of_the_negative_trace_compact_set
    (s:PaperSurface)(ψ:E3→ℝ)(sm:ContDiff ℝ ∞ ψ)(cp:HasCompactSupport ψ)(K:Set E3)(ck:IsCompact K)
    (x:E3){r c:ℝ}(pos:0<c)
    (high:∀y∈ball x r,∀u w:E3,inner ℝ u w=0→‖u‖=‖w‖→c*‖u‖^2≤fderiv ℝ (fderiv ℝ ψ) y u u+fderiv ℝ (fderiv ℝ ψ) y w w)
    (outside:∀y∉K,∀u w:E3,inner ℝ u w=0→‖u‖=‖w‖→0≤fderiv ℝ (fderiv ℝ ψ) y u u+fderiv ℝ (fderiv ℝ ψ) y w w):
    ∃B:ℝ≥0∞,B≠⊤ ∧ ∀a:ℝ,0<a→∀v:E3,
      let Z:=fun p:s.carrier=>a • coordinateToEuclidean (s.position p)-v
      s.physicalRiemannianArea (Z ⁻¹' ball x r)≤B*s.physicalRiemannianArea (Z ⁻¹' K) := by
  let μ:=s.physicalRiemannianArea
  let _:MeasurableSpace s.carrier:=borel s.carrier
  let _:BorelSpace s.carrier:=⟨rfl⟩
  let _:=s.physical_sigmaCompactSpace
  let _:IsFiniteMeasureOnCompacts μ:=riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I:=𝓘(ℝ,ℂ)) (M:=s.carrier) s.physicalInducedMetric
  obtain ⟨_,_,C,Cp,_,lower⟩:=compact_spatial_test_bounded_with_lower_hessian ψ sm cp
  refine ⟨ENNReal.ofReal (C/c),ENNReal.ofReal_ne_top,?_⟩
  intro a ap v Z
  let U:=Z ⁻¹' ball x r
  let V:=Z ⁻¹' K
  have proper:IsProperMap Z:=(Homeomorph.subRight v).isClosedEmbedding.isProperMap.comp
    (((Homeomorph.smulOfNeZero a ap.ne').isClosedEmbedding.comp (surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding)).isProperMap)
  have um:MeasurableSet U:=(isOpen_ball.preimage proper.continuous).measurableSet
  have vm:MeasurableSet V:=(ck.isClosed.preimage proper.continuous).measurableSet
  have uf:μ U<⊤:=(measure_mono (preimage_mono ball_subset_closedBall)).trans_lt (proper.isCompact_preimage (isCompact_closedBall x r)).measure_lt_top
  have vf:μ V<⊤:=(proper.isCompact_preimage ck).measure_lt_top
  obtain ⟨T,_,ti,zero,pts⟩:=s.integral_tangential_hessian_trace_at_every_moving_center_and_every_positive_physical_scale ap v ψ sm cp
  let F:=U.indicator fun _=>c
  let G:=V.indicator fun _=>C
  have fi:Integrable F μ:=(integrableOn_const uf.ne).integrable_indicator um
  have gi:Integrable G μ:=(integrableOn_const vf.ne).integrable_indicator vm
  have point(q:s.carrier):F q≤T q+G q:=by
    obtain ⟨u,w,orth,nu,nw,eq⟩:=pts q
    have gd:0≤G q:=indicator_nonneg (fun _ _=>Cp.le) _
    by_cases hq:q∈U
    · have h:=high (Z q) hq u w orth (nu.trans nw.symm)
      change c*‖u‖^2≤_ at h
      rw [←eq,nu,one_pow,mul_one] at h
      exact (show F q=c from indicator_of_mem hq _).le.trans (h.trans (le_add_of_nonneg_right gd))
    · rw [show F q=0 from indicator_of_notMem hq _]
      by_cases inK:q∈V
      · have h:=lower (Z q) u w (nu.trans nw.symm)
        rw [←eq,nu,one_pow,mul_one] at h
        rw [show G q=C from indicator_of_mem inK _]
        linarith only [h]
      · have h:=outside (Z q) inK u w orth (nu.trans nw.symm)
        rw [←eq] at h
        exact h.trans (le_add_of_nonneg_right gd)
  have m:=integral_mono fi (ti.add gi) point
  change (∫q,F q ∂μ)≤∫q,T q+G q ∂μ at m
  rw [integral_add ti gi,zero,zero_add] at m
  change (∫q,U.indicator (fun _=>c) q ∂μ)≤∫q,V.indicator (fun _=>C) q ∂μ at m
  rw [integral_indicator um,integral_indicator vm,setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul] at m
  have bound:μ.real U≤(C/c)*μ.real V:=by
    calc
      _≤(μ.real V*C)/c:=(le_div_iff₀ pos).mpr m
      _=(C/c)*μ.real V:=by ring
  have en:=ENNReal.ofReal_le_ofReal bound
  rw [ENNReal.ofReal_mul (div_nonneg Cp.le pos.le),show ENNReal.ofReal (μ.real U)=μ U from ENNReal.ofReal_toReal uf.ne, show ENNReal.ofReal (μ.real V)=μ V from ENNReal.ofReal_toReal vf.ne] at en
  exact en
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.PaperSurface.stationarity_in_every_recentered_original_window_pays_for_the_true_area_of_a_positive_trace_ball_with_the_area_of_the_negative_trace_compact_set
