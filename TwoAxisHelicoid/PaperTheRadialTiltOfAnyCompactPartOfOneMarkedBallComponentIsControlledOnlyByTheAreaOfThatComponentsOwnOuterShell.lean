import TwoAxisHelicoid.PaperPhysicalThinEnergyBallBound
import TwoAxisHelicoid.PaperOpenBallComponentFrontierRadius
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Manifold Topology MeasureTheory Metric
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

/-- Localize the physical Laplacian test to one marked component. No radial
regularity is needed at the ball boundary. The transition charge includes
only material in the same component as the marked point. -/
theorem PaperSurface.marked_ball_component_radial_tilt_bounded_by_its_own_transition_shell_area
    (s:PaperSurface)(o:s.carrier){t:ℝ}(ht:1<t)(N:s.carrier→E3)
    (unit:∀p,‖N p‖=1)(orth:∀p v,inner ℝ
      (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p) v)) (N p)=0):
    let X:=coordinateToEuclidean ∘ s.position
    let μ:=s.physicalRiemannianArea
    let W:=fun p=>regularizedPhysicalRadialTilt (X p) (N p)
    ∃C:ℝ,0≤C ∧ ∀R H:ℝ,0<R→t*R<H→
      let D:=connectedComponentIn (X ⁻¹' ball 0 H) o
      ∀K:Set s.carrier,IsCompact K→K⊆D→(∀p∈K,‖X p‖≤R)→
        (∫p in K,W p ∂μ)≤(C/R^2)*μ.real (D∩{p|R≤‖X p‖ ∧ ‖X p‖≤t*R}):=by
  classical
  intro X μ W
  let _ : MeasurableSpace s.carrier:=borel s.carrier
  let _ : BorelSpace s.carrier:=⟨rfl⟩
  let _:=s.physical_sigmaCompactSpace
  let _ : LocallyConnectedSpace s.carrier:=ChartedSpace.locallyConnectedSpace ℂ _
  have emb:IsClosedEmbedding X:=surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  obtain ⟨C,cn,bd⟩:=thinRadialProfile_deriv_bound t ht
  refine ⟨C,cn,?_⟩
  intro R H rp gap D K compact inside small
  let B:Set s.carrier:={p|R≤‖X p‖ ∧ ‖X p‖≤t*R}
  have ob:IsOpen D:=(isOpen_ball.preimage emb.continuous).connectedComponentIn
  have cb:IsCompact B:=by
    apply (emb.isProperMap.isCompact_preimage (isCompact_closedBall 0 (t*R))).of_isClosed_subset
    · exact (isClosed_le continuous_const emb.continuous.norm).inter (isClosed_le emb.continuous.norm continuous_const)
    · exact fun p hp=>mem_closedBall_zero_iff.mpr hp.2
  have db:closure D∩B=D∩B:=by
    apply subset_antisymm _ (inter_subset_inter_left _ subset_closure)
    rintro p ⟨cl,hb⟩
    refine ⟨?_,hb⟩
    by_contra outside
    have edge:p∈frontier D:=by rw [frontier,ob.interior_eq];exact ⟨cl,outside⟩
    have eqn:=open_physical_ball_component_frontier_radius X emb.continuous o H edge
    exact (lt_of_le_of_lt hb.2 gap).ne eqn
  have shell:IsCompact (D∩B):=db ▸ cb.inter_left isClosed_closure
  let g:=fun p:s.carrier=>thinRadialProfile t ht (‖X p‖^2/R^2)
  let f:=D.indicator g
  have cut:=s.thin_radial_profile_cutoff rp ht
  have germ(p:s.carrier)(outside:p∉D):f=ᶠ[𝓝 p] (fun _=>0):=by
    by_cases cl:p∈closure D
    · have edge:p∈frontier D:=by rw [frontier,ob.interior_eq];exact ⟨cl,outside⟩
      have far:t*R<‖X p‖:=(open_physical_ball_component_frontier_radius X emb.continuous o H edge).symm ▸ gap
      have off:p∉tsupport g:=fun m=>far.not_ge (mem_closedBall_zero_iff.mp (cut.2.2.2.2 m))
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp off] with q hq
      by_cases h:q∈D
      · exact (indicator_of_mem h _).trans hq
      · exact indicator_of_notMem h _
    · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds cl] with q hq
      exact indicator_of_notMem (fun h=>hq (subset_closure h)) _
  have same(p:s.carrier)(mem:p∈D):f=ᶠ[𝓝 p] g:=by
    filter_upwards [ob.mem_nhds mem] with q hq
    exact indicator_of_mem hq _
  have sf:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f:=by
    intro p
    by_cases mem:p∈D
    · exact (cut.1 p).congr_of_eventuallyEq (same p mem)
    · exact contMDiffAt_const.congr_of_eventuallyEq (germ p mem)
  have fc:HasCompactSupport f:=by
    apply cut.2.1.of_isClosed_subset (isClosed_tsupport _)
    apply closure_mono
    intro p hp
    by_contra van
    apply hp
    by_cases mem:p∈D
    · exact (indicator_of_mem mem _).trans (notMem_support.mp van)
    · exact indicator_of_notMem mem _
  let V:=gradG (I:=𝓘(ℝ,ℂ)) s.physicalInducedMetric ⟨s.physicalLogRadius,s.physical_log_radius_smooth⟩
  have act(p:s.carrier):-(tangentSectionAction (I:=𝓘(ℝ,ℂ)) V f p)≤(D∩B).indicator (fun _=>4*C/R^2) p:=by
    by_cases mem:p∈D
    · have eqn:tangentSectionAction (I:=𝓘(ℝ,ℂ)) V f p=tangentSectionAction (I:=𝓘(ℝ,ℂ)) V g p:=by
        change mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) f p (V p)=mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) g p (V p)
        rw [(same p mem).mfderiv_eq];rfl
      rw [eqn,show (D∩B).indicator (fun _=>4*C/R^2) p=B.indicator (fun _=>4*C/R^2) p by by_cases hb:p∈B <;> simp [mem,hb]]
      exact s.thin_cutoff_shell_action rp ht bd p
    · have eqn:tangentSectionAction (I:=𝓘(ℝ,ℂ)) V f p=0:=by
        change mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) f p (V p)=0
        rw [(germ p mem).mfderiv_eq];simp
      rw [eqn,neg_zero,indicator_of_notMem (fun h=>mem h.1)]
  have strong:=s.original_log_radius_laplacian N unit orth
  have out:=cutoff_shell_bounds_positive_laplacian s.physicalInducedMetric sf s.physical_log_radius_smooth fc compact shell
    (fun p hp=>(indicator_of_mem (inside hp) _).trans (cut.2.2.2.1 p (small p hp)))
    (fun p=>indicator_nonneg (fun q _=>(cut.2.2.1 q).1) p)
    (fun p=>by rw [strong];dsimp [regularizedPhysicalRadialTilt];positivity) (4*C/R^2) act
  simp_rw [strong] at out
  change (∫p in K,4*W p ∂μ)≤μ.real (D∩B)*(4*C/R^2) at out
  rw [integral_const_mul] at out
  change (∫p in K,W p ∂μ)≤(C/R^2)*μ.real (D∩B)
  linarith only [out,show μ.real (D∩B)*(4*C/R^2)=4*((C/R^2)*μ.real (D∩B)) by ring]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.PaperSurface.marked_ball_component_radial_tilt_bounded_by_its_own_transition_shell_area
