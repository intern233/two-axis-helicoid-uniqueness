import TwoAxisHelicoid.PaperTheRadialTiltOfAnyCompactPartOfOneMarkedBallComponentIsControlledOnlyByTheAreaOfThatComponentsOwnOuterShell
import TwoAxisHelicoid.PaperEveryUnmarkedOriginalSurfaceHasInfiniteTrueRadialTiltEnergyEvenOnOriginalMaterialMakingAFixedPositiveRadialNormalAngle
import TwoAxisHelicoid.PaperExhaustionByDistinguishedBallComponents
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Manifold Topology MeasureTheory Metric
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure

/-- At every large scale, even the part of an arbitrarily thin fixed-ratio
outer shell lying in one marked ball component has superquadratic area.
The outer boundary can be the exact outer sphere of the shell. -/
theorem the_area_of_any_fixed_ratio_shell_in_one_marked_original_ball_component_exceeds_every_quadratic_bound
    (s:PaperSurface)(o:s.carrier){t:ℝ}(ht:1<t)(A:ℝ):
    let X:=coordinateToEuclidean ∘ s.position
    let μ:=s.physicalRiemannianArea
    ∃B>0,∀R≥B,∀H≥t*R,
      A*R^2<μ.real (connectedComponentIn (X ⁻¹' ball 0 H) o ∩ {p|R≤‖X p‖ ∧ ‖X p‖≤t*R}):=by
  classical
  intro X μ
  let _ : MeasurableSpace s.carrier:=borel s.carrier
  let _ : BorelSpace s.carrier:=⟨rfl⟩
  let _:=s.physical_sigmaCompactSpace
  let _ : LocallyConnectedSpace s.carrier:=ChartedSpace.locallyConnectedSpace ℂ _
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ : PathConnectedSpace s.carrier:=s.topologicalType.symm.pathConnectedSpace
  let _ : IsFiniteMeasureOnCompacts μ:=riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I:=𝓘(ℝ,ℂ)) (M:=s.carrier) s.physicalInducedMetric
  have emb:IsClosedEmbedding X:=surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  obtain ⟨N,normal⟩:=raw_punctured_torus_has_geometric_unit_normal (show IsEmbeddedMinimalPuncturedTorus s.image from ⟨s,rfl⟩)
  obtain ⟨nc,nu,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  let W:=fun p:s.carrier=>regularizedPhysicalRadialTilt (X p) (N (X p))
  let ν:=μ.withDensity (fun p=>ENNReal.ofReal (W p))
  let u:=(1+t)/2
  have up:1<u:=by dsimp [u];linarith
  have ut:u<t:=by dsimp [u];linarith
  obtain ⟨C,cn,bound⟩:=s.marked_ball_component_radial_tilt_bounded_by_its_own_transition_shell_area o up (N ∘ X) nu orth
  obtain ⟨_,_,_,inf⟩:=every_original_surface_has_infinite_regularized_radial_tilt_energy_on_material_of_a_fixed_positive_radial_normal_angle s normal
  change ν univ=⊤ at inf
  obtain ⟨b,bp,large⟩:∃b>0,ENNReal.ofReal (C*|A|+1)<ν {p|‖X p‖≤b}:=by
    by_contra! fail
    have h:=finite_radial_energy_vanishes_on_escaping_original_patches ν X emb.continuous.measurable tendsto_id ENNReal.ofReal_lt_top
      ((eventually_gt_atTop (0:ℝ)).mono fun r hr=>fail r hr)
    exact (not_le_of_gt ENNReal.ofReal_lt_top) (inf ▸ h.1)
  let K:=X ⁻¹' closedBall 0 b
  have compact:IsCompact K:=emb.isProperMap.isCompact_preimage (isCompact_closedBall _ _)
  obtain ⟨d,dp,capture⟩:=compact_set_eventually_in_distinguished_ball_component X emb.continuous o compact
  have cw:Continuous W:=((continuous_const.add ((emb.continuous.inner nc).pow 2)).div
    ((continuous_const.add (emb.continuous.norm.pow 2)).pow 2) (fun p=>pow_ne_zero 2 (show 1+‖X p‖^2≠0 by positivity)))
  have wp(p:s.carrier):0≤W p:=by dsimp [W,regularizedPhysicalRadialTilt];positivity
  have large':ENNReal.ofReal (C*|A|+1)<μ.withDensity (fun p=>ENNReal.ofReal (W p)) K:=by
    rw [show K={p|‖X p‖≤b} from Set.ext fun p=>mem_closedBall_zero_iff]
    exact large
  rw [withDensity_apply _ compact.isClosed.measurableSet,←ofReal_integral_eq_lintegral_ofReal
    (cw.continuousOn.integrableOn_compact (μ:=μ) compact) (Eventually.of_forall wp)] at large'
  have big:=lt_of_not_ge (fun h=>(not_le_of_gt large') (ENNReal.ofReal_le_ofReal h))
  refine ⟨max b d,bp.trans_le (le_max_left _ _),?_⟩
  intro R rb H hh
  have rp:=bp.trans_le ((le_max_left _ _).trans rb)
  have rh:R≤H:=le_trans (by nlinarith only [mul_pos (sub_pos.mpr ht) rp]) hh
  let D:=connectedComponentIn (X ⁻¹' ball 0 H) o
  let S(q:ℝ):Set s.carrier:=D∩{p|R≤‖X p‖ ∧ ‖X p‖≤q*R}
  have h:=bound R H rp ((mul_lt_mul_of_pos_right ut rp).trans_le hh) K compact
    (capture _ (((le_max_right _ _).trans rb).trans rh)) (fun p hp=>(mem_closedBall_zero_iff.mp hp).trans ((le_max_left _ _).trans rb))
  change (∫p in K,W p ∂μ)≤(C/R^2)*μ.real (S u) at h
  have fin:μ (S t)≠⊤:=((measure_mono (show S t⊆X ⁻¹' closedBall 0 (t*R) from
    fun p hp=>mem_closedBall_zero_iff.mpr hp.2.2)).trans_lt (emb.isProperMap.isCompact_preimage (isCompact_closedBall _ _)).measure_lt_top).ne
  have mono:μ.real (S u)≤μ.real (S t):=ENNReal.toReal_mono fin
    (measure_mono (fun p hp=>⟨hp.1,hp.2.1,hp.2.2.trans (mul_le_mul_of_nonneg_right ut.le rp.le)⟩ : S u⊆S t))
  have upper:=h.trans (mul_le_mul_of_nonneg_left mono (div_nonneg cn (sq_nonneg _)))
  change A*R^2<μ.real (S t)
  by_contra! bad
  have last:=upper.trans (mul_le_mul_of_nonneg_left bad (div_nonneg cn (sq_nonneg _)))
  rw [show (C/R^2)*(A*R^2)=C*A by field_simp] at last
  linarith only [big,last,mul_le_mul_of_nonneg_left (le_abs_self A) cn]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_area_of_any_fixed_ratio_shell_in_one_marked_original_ball_component_exceeds_every_quadratic_bound
