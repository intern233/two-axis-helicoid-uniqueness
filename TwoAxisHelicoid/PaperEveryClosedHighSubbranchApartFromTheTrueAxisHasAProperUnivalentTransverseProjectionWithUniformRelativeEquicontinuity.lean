import TwoAxisHelicoid.PaperAProperPhysicalBranchOfSublinearAxialHeightHasAProperActualTransverseProjection
import TwoAxisHelicoid.PaperEveryHighMaterialBranchDisjointFromTheTrueAxisHasUniformSublinearHeightAtInfinity
import TwoAxisHelicoid.PaperAnyGenuineBoundedDistortionUnivalentHalfPlaneProjectionHasUniformRelativeOscillationAtTheScaleOfItsHeight
import TwoAxisHelicoid.PaperAProperHorizontalProjectionOfOneHighHalfPlaneBranchIsUnivalentThroughoutItsOpenInterior
import TwoAxisHelicoid.PaperThePhysicalProjectionInAnyUnbranchedHolomorphicUpperHeightCoordinateHasUniformMetricDistortionAtSmallTilt
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace Manifold ContDiff

/-- An actual half-plane branch of the height which avoids the component
of the true positive ray is a proper transverse graph on every sufficiently
high closed halfplane. In particular its physical transverse coordinate is
uniformly relatively equicontinuous on the scale of its true height. -/
theorem a_separate_actual_positive_height_branch_has_a_proper_univalent_puncture_avoiding_transverse_projection_with_uniform_relative_modulus
    (s:PaperSurface){M:Set E3}(hs:s.image=M)(j:s.carrier≃ₜM)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    {N:E3→E3}(normal:IsGeometricUnitNormalField M N){S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)
    (d:OpenPartialHomeomorph M ℂ)(atlas:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    {m:E3}(mu:‖m‖=1)(P:E3→L[ℝ]ℂ)(iso:∀v,‖fixedNormalProjection m v‖=‖P v‖)
    (ray:ℝ→M)
    (attach:∀κ>0,∃R>0,∀p:M,R≤‖(p:E3)‖→κ*‖(p:E3)‖ ≤ inner ℝ (p:E3) m→
      p∈connectedComponentIn {v:M|(κ/2)*‖(p:E3)‖ < inner ℝ (v:E3) m} (ray (inner ℝ (p:E3) m)))
    (tilt:∃δ>0,∃R>0,∀p:M,R≤‖(p:E3)‖→|inner ℝ (‖(p:E3)‖⁻¹ • (p:E3)) m|<δ→
      ‖N p-m‖≤1/2 ∨ ‖N p+m‖≤1/2)
    {B:ℝ}(bp:0<B)(J:ℂ→M)(ij:InjOn J {w:ℂ|B<w.re})
    (proper:∀b:ℝ,B<b→IsProperMap (fun w:{w:ℂ|b≤w.re}=>J w.val))
    (data:∀w:ℂ,B<w.re→J w∈d.source ∧ inner ℝ (J w:E3) m=w.re ∧ AnalyticAt ℂ (d ∘ J) w ∧ deriv (d ∘ J) w≠0)
    (apart:∀w:ℂ,B<w.re→∀t:ℝ,B<t→J w∉connectedComponentIn {p:M|B < inner ℝ (p:E3) m} (ray t)):
    let F:=fun w:ℂ=>P (J w:E3)
    ∃D:ℝ,B<D ∧ IsProperMap (fun w:{w:ℂ|D≤w.re}=>F w.val) ∧ InjOn F {w:ℂ|D<w.re} ∧
      (∀w:ℂ,D<w.re→F w≠0) ∧ (∀ε>0,∃δ>0,∀z w:ℂ,D<z.re→‖w-z‖≤δ*(z.re-D)→‖F w-F z‖<ε*‖F z‖):=by
  intro F
  let X:M→E3:=Subtype.val
  let h:=fun p:M=>inner ℝ (p:E3) m
  let V:=J '' {w:ℂ|B<w.re}
  have nonnegative:∀p∈V,0≤h p:=by rintro _ ⟨w,hw,rfl⟩;change 0 ≤ inner ℝ (J w:E3) m;rw [(data w hw).2.1];exact (bp.trans hw).le
  have distinct:∀p∈V,p∉connectedComponentIn {q:M|B<h q} (ray (h p)):=by
    rintro _ ⟨w,hw,rfl⟩;apply apart w hw;change B < inner ℝ (J w:E3) m;rwa [(data w hw).2.1]
  have small:=all_points_of_an_extra_upper_height_branch_have_uniformly_sublinear_height X h ray attach nonnegative distinct
  obtain ⟨η,ep,r,_,near⟩:=tilt
  obtain ⟨A,_,bound⟩:=small (min η (1/2)) (lt_min ep (by norm_num))
  let D:=max B (max r A)+1
  have bd:B<D:=by dsimp [D];linarith only [le_max_left B (max r A)]
  have dom(w:ℂ)(hw:D≤w.re):B<w.re:=bd.trans_le hw
  have size(w:ℂ)(hw:D≤w.re):w.re≤‖(J w:E3)‖:=by
    have le:=real_inner_le_norm (J w:E3) m
    rw [mu,mul_one,(data w (dom w hw)).2.1] at le
    exact le
  have large(w:ℂ)(hw:D≤w.re):r≤‖(J w:E3)‖ ∧ A≤‖(J w:E3)‖ ∧ 0<‖(J w:E3)‖:=by
    have ext:=size w hw
    have maxle:max r A≤D:=by dsimp [D];linarith only [le_max_right B (max r A)]
    exact ⟨(le_max_left _ _).trans (maxle.trans (hw.trans ext)),(le_max_right _ _).trans (maxle.trans (hw.trans ext)),(bp.trans bd).trans_le (hw.trans ext)⟩
  have geometry(w:ℂ)(hw:D≤w.re):‖N (J w)-m‖≤1/2 ∨ ‖N (J w)+m‖≤1/2:=by
    obtain ⟨far,far',np⟩:=large w hw
    have low:=bound (J w) (mem_image_of_mem J (dom w hw)) far'
    apply near _ far
    rw [real_inner_smul_left,abs_mul,abs_of_pos (inv_pos.mpr np),←div_eq_inv_mul]
    exact (div_lt_iff₀ np).mpr (low.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) np.le))
  have metric(w:ℂ)(hw:D<w.re):ContDiffAt ℝ ∞ F w ∧ Injective (fderiv ℝ F w) ∧
      ∃c:ℝ,0<c ∧ ∀v:ℂ,c/2*‖v‖≤‖fderiv ℝ F w v‖ ∧ ‖fderiv ℝ F w v‖≤c*‖v‖:=by
    have high:∀ᶠ v in 𝓝 w,B<v.re:=(isOpen_lt continuous_const Complex.continuous_re).mem_nhds (bd.trans hw)
    have src:∀ᶠ v in 𝓝 w,J v∈d.source:=high.mono (fun v hv=>(data v hv).1)
    exact the_actual_planar_projection_in_a_noncritical_holomorphic_height_parameter_has_uniform_local_metric_distortion s hs j jp normal hS d atlas mu P iso J src (data w (bd.trans hw)).2.2.1 (data w (bd.trans hw)).2.2.2 (geometry _ hw.le)
  have closedM:IsClosed M:=hs ▸ (surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding).isClosed_range
  let Q:={w:ℂ|D≤w.re}
  let Y:=fun w:Q=>(J w.val:E3)
  have properY:IsProperMap Y:=closedM.isClosedEmbedding_subtypeVal.isProperMap.comp (proper D bd)
  have properF:IsProperMap (fun w:Q=>F w.val):=positional_sublinearity_forces_properness_of_the_true_planar_projection_on_the_closed_material_branch Y properY mu P iso (by
    intro ε pe;obtain ⟨C,cp,ctl⟩:=small ε pe
    exact ⟨C,cp,fun q far=>ctl _ (mem_image_of_mem J (dom _ q.property)) far⟩)
  have zero(v:E3)(pv:P v=0):fixedNormalProjection m v=0:=norm_eq_zero.mp (by rw [iso,pv,norm_zero])
  have embed:InjOn (fun w:ℂ=>(F w,w.re)) {w:ℂ|D≤w.re}:=by
    intro u hu v hv ev
    have proj:P ((J u:E3)-(J v:E3))=0:=by rw [map_sub,show P (J u:E3)=P (J v:E3) from congrArg Prod.fst ev,sub_self]
    have eq:=zero _ proj
    have axial:inner ℝ ((J u:E3)-(J v:E3)) m=0:=by rw [inner_sub_left,(data u (dom u hu)).2.1,(data v (dom v hv)).2.1,show u.re=v.re from congrArg Prod.snd ev,sub_self]
    rw [fixedNormalProjection_apply,projectedTangentVelocity,axial,zero_smul,sub_zero] at eq
    exact ij (dom u hu) (dom v hv) (Subtype.ext (sub_eq_zero.mp eq))
  have single:=a_proper_regular_horizontal_halfplane_projection_is_univalent_if_its_physical_height_is_the_real_part F D properF embed (fun w hw=>(metric w hw).1) (fun w hw=>(metric w hw).2.1)
  have nz(w:ℂ)(hw:D<w.re):F w≠0:=by
    intro no
    have collapse:=zero _ no
    rw [fixedNormalProjection_apply,projectedTangentVelocity,sub_eq_zero] at collapse
    have eq:=congrArg norm collapse
    rw [norm_smul,Real.norm_eq_abs,mu,mul_one] at eq
    have low:=bound (J w) (mem_image_of_mem J (dom w hw.le)) (large _ hw.le).2.1
    change |inner ℝ (J w:E3) m| < min η (1/2)*‖(J w:E3)‖ at low
    linarith only [eq,low,mul_le_mul_of_nonneg_right (min_le_right η (1/2:ℝ)) (norm_nonneg (J w:E3)),norm_nonneg (J w:E3)]
  exact ⟨D,bd,properF,single,nz,a_regular_univalent_halfplane_chart_avoiding_zero_has_uniform_relative_central_oscillation F D single nz (fun w hw=>(metric w hw).1) (fun w hw=>(metric w hw).2.2)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_separate_actual_positive_height_branch_has_a_proper_univalent_puncture_avoiding_transverse_projection_with_uniform_relative_modulus
