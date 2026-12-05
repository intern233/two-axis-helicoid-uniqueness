import TwoAxisHelicoid.PaperThePhysicalGradientOfTheOriginalRegularizedLogarithmicRadiusHasSpeedAtMostTwoOverSpatialRadius
import TwoAxisHelicoid.PaperEveryUnmarkedOriginalSurfaceHasInfiniteTrueRadialTiltEnergyEvenOnOriginalMaterialMakingAFixedPositiveRadialNormalAngle
noncomputable section
namespace TwoAxisHelicoid.Paper
open Function Set Filter Topology Manifold InnerProductSpace Metric MeasureTheory
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- For any normalized boundary-length threshold there is a fixed compact
original core on which every smooth nonnegative cutoff must spend more than
that threshold times its transition radius in physical gradient integral. -/
theorem each_smooth_original_cutoff_enclosing_a_large_enough_fixed_core_has_arbitrarily_large_physical_total_gradient_per_transition_radius
    (s:PaperSurface)(A:ℝ):
    let X:=coordinateToEuclidean ∘ s.position
    ∃b>0,∀{R:ℝ},0<R→∀f:s.carrier→ℝ,ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f→HasCompactSupport f→
      (∀p,0≤f p)→(∀p,‖X p‖≤b→f p=1)→
      ∀G:s.carrier→ℝ,Integrable G s.physicalRiemannianArea→(∀p,0≤G p)→
      (∀p,‖X p‖<R→G p=0)→
      (∀p v,let u:E3:=mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) X p v
        let h:ℝ:=mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) f p v
        |h|≤G p*‖u‖)→
      A*R<∫p,G p ∂s.physicalRiemannianArea:=by
  intro X
  let _ : MeasurableSpace s.carrier:=borel s.carrier
  let _ : BorelSpace s.carrier:=⟨rfl⟩
  let _:=s.physical_sigmaCompactSpace
  let μ:=s.physicalRiemannianArea
  let _ : IsFiniteMeasureOnCompacts μ:=riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I:=𝓘(ℝ,ℂ)) (M:=s.carrier) s.physicalInducedMetric
  obtain ⟨N,norm⟩:=raw_punctured_torus_has_geometric_unit_normal (show IsEmbeddedMinimalPuncturedTorus s.image from ⟨s,rfl⟩)
  obtain ⟨nc,nu,orth⟩:=original_geometric_normal_in_physical_chart s rfl norm
  let W:=fun p:s.carrier=>regularizedPhysicalRadialTilt (X p) (N (X p))
  let ν:=μ.withDensity (fun p=>ENNReal.ofReal (W p))
  have cx:Continuous X:=coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous
  have cw:Continuous W:=((continuous_const.add ((cx.inner nc).pow 2)).div
    ((continuous_const.add (cx.norm.pow 2)).pow 2) (fun p=>pow_ne_zero 2 (show 1+‖X p‖^2≠0 by positivity)))
  have wp(p:s.carrier):0≤W p:=by dsimp [W,regularizedPhysicalRadialTilt];positivity
  obtain ⟨_,_,_,whole⟩:=every_original_surface_has_infinite_regularized_radial_tilt_energy_on_material_of_a_fixed_positive_radial_normal_angle s norm
  change ν univ=⊤ at whole
  obtain ⟨b,bp,large⟩:∃b>0,ENNReal.ofReal (|A|+1)<ν {p|‖X p‖≤b}:=by
    by_contra! fail
    have h:=finite_radial_energy_vanishes_on_escaping_original_patches ν X cx.measurable tendsto_id ENNReal.ofReal_lt_top
      ((eventually_gt_atTop (0:ℝ)).mono fun r hr=>fail r hr)
    exact (not_le_of_gt ENNReal.ofReal_lt_top) (whole ▸ h.1)
  let K:Set s.carrier:={p|‖X p‖≤b}
  have proper:=((surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding).isProperMap)
  have ck:IsCompact K:=by
    change IsCompact (X ⁻¹' {x:E3|‖x‖≤b})
    rw [show {x:E3|‖x‖≤b}=closedBall 0 b from Set.ext fun _=>mem_closedBall_zero_iff.symm]
    exact proper.isCompact_preimage (isCompact_closedBall _ _)
  have integ:=cw.continuousOn.integrableOn_compact (μ:=μ) ck
  change ENNReal.ofReal (|A|+1)<μ.withDensity (fun p=>ENNReal.ofReal (W p)) K at large
  rw [withDensity_apply _ ck.isClosed.measurableSet,←ofReal_integral_eq_lintegral_ofReal integ (Eventually.of_forall wp)] at large
  have big:=lt_of_not_ge (fun h=>(not_le_of_gt large) (ENNReal.ofReal_le_ofReal h))
  refine ⟨b,bp,?_⟩
  intro R rp f sf fc fp one G gi gp far bound
  let g:=s.physicalInducedMetric
  let V:=gradG (I:=𝓘(ℝ,ℂ)) g ⟨s.physicalLogRadius,s.physical_log_radius_smooth⟩
  let act:=tangentSectionAction (I:=𝓘(ℝ,ℂ)) V f
  have action(p:s.carrier): -act p≤(2/R)*G p:=by
    let v:=V p
    let u:E3:=mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) X p v
    have h:=bound p v
    change |act p|≤G p*‖u‖ at h
    by_cases lo:‖X p‖<R
    · rw [far p lo,zero_mul] at h
      rw [far p lo,mul_zero]
      exact (neg_le_abs _).trans h
    · have speed:‖u‖≤2/R:=s.physical_speed_of_log_radius_gradient_at_most_two_div_radius p rp (le_of_not_gt lo)
      exact (neg_le_abs _).trans (h.trans (by rw [mul_comm (2/R)];exact mul_le_mul_of_nonneg_left speed (gp p)))
  have ai:Integrable act μ:=by
    have support:HasCompactSupport act:=by
      apply HasCompactSupport.intro fc
      intro p hp
      change mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) f p (V p)=0
      have germ:f=ᶠ[𝓝 p] (fun _=>0):=notMem_tsupport_iff_eventuallyEq.mp hp
      rw [germ.mfderiv_eq];simp
    exact (tangentSectionAction_contMDiff V sf).continuous.integrable_of_hasCompactSupport support
  have left:Integrable (fun p=>f p*(4*W p)) μ:=(sf.continuous.mul (continuous_const.mul cw)).integrable_of_hasCompactSupport fc.mul_right
  have iden:=compact_multiplier_gradient_test g sf s.physical_log_radius_smooth fc
  have iden':(∫p,f p*(4*W p) ∂μ)=∫p,-act p ∂μ:=by
    rw [integral_neg]
    change (∫p,f p*(4*W p) ∂μ)= -(∫p,act p ∂μ)
    have diff(p:s.carrier):ΔG (I:=𝓘(ℝ,ℂ)) g ⟨s.physicalLogRadius,s.physical_log_radius_smooth⟩ p=4*W p:=s.original_log_radius_laplacian _ nu orth p
    simp only [diff] at iden
    exact iden
  have integralBound:4*(∫p in K,W p ∂μ)≤(2/R)*(∫p,G p ∂μ):=by
    calc
      _=∫p,K.indicator (fun q=>4*W q) p ∂μ:=by rw [integral_indicator ck.isClosed.measurableSet,integral_const_mul]
      _≤∫p,f p*(4*W p) ∂μ:=integral_mono ((integrable_indicator_iff ck.isClosed.measurableSet).mpr (integ.const_mul 4)) left (fun p=>by
        by_cases h:p∈K
        · simp [h,one p h]
        · rw [indicator_of_notMem h];positivity [fp p,wp p])
      _=∫p,-act p ∂μ:=iden'
      _≤∫p,(2/R)*G p ∂μ:=integral_mono ai.neg (gi.const_mul _) action
      _=_:=integral_const_mul _ _
  have mul:=mul_le_mul_of_nonneg_right integralBound rp.le
  have sg:((2/R)*(∫p,G p ∂μ))*R=2*(∫p,G p ∂μ):=by field_simp
  rw [sg] at mul
  nlinarith only [mul, mul_lt_mul_of_pos_right big rp, mul_le_mul_of_nonneg_right (le_abs_self A) rp.le, mul_nonneg (abs_nonneg A) rp.le, rp]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.each_smooth_original_cutoff_enclosing_a_large_enough_fixed_core_has_arbitrarily_large_physical_total_gradient_per_transition_radius
