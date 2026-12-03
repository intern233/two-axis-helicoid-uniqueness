import TwoAxisHelicoid.PaperNormalGraphNormInstances
import TwoAxisHelicoid.PaperPhysicalFrameJacobiDensity
import TwoAxisHelicoid.PaperPhysicalSecantOnCompact
import TwoAxisHelicoid.PaperOrderedGraphSecantStability
import TwoAxisHelicoid.PaperCompactGraphHessianStabilityLimit
import TwoAxisHelicoid.PaperOrderedMinimalGraphComparison

set_option synthInstance.maxSize 1500
noncomputable section
namespace TwoAxisHelicoid.Paper
open scoped NormalGraphNorms
open Set Function Complex Filter Metric Topology MeasureTheory InnerProductSpace
open scoped Topology ContDiff

private theorem interior_radius_for_compact_graph_test {K:Set ℂ} (kc:IsCompact K) {r:ℝ}
    (rp:0<r) (inside:K⊆ball 0 r) :
    ∃ ρ:ℝ,0<ρ ∧ ρ<r ∧ K⊆ball 0 ρ := by
  rcases K.eq_empty_or_nonempty with e|ne
  · subst K
    exact ⟨r/2,by positivity,by linarith,empty_subset _⟩
  obtain ⟨x,hx,extreme⟩:=kc.exists_isMaxOn ne (show ContinuousOn (fun z:ℂ=>‖z‖) K from continuous_norm.continuousOn)
  have small:‖x‖<r:=mem_ball_zero_iff.mp (inside hx)
  obtain ⟨ρ,h,hr⟩:=exists_between small
  exact ⟨ρ,(norm_nonneg x).trans_lt h,hr,fun z hz=>mem_ball_zero_iff.mpr ((extreme hz).trans_lt h)⟩

/-- Ordered physical solutions of the minimal normal-graph equation with
arbitrarily small height and slope force full Jacobi stability on every
compact test of the fixed harmonic conformal immersion. -/
theorem exact_ordered_physical_area_jacobi_comparison : ExactOrderedAreaJacobiComparison := by
  intro Y r rp geom pairs φ sφ cφ sub
  let Ω:=ball (0:ℂ) r
  obtain ⟨ρ,_,hr,supp⟩:=interior_radius_for_compact_graph_test cφ rp sub
  let V:=ball (0:ℂ) ρ
  let C:=closedBall (0:ℂ) ρ
  have op:IsOpen V:=isOpen_ball
  have bk:C⊆Ω:=closedBall_subset_ball hr
  have vb:V⊆C:=ball_subset_closedBall
  have vo:V⊆Ω:=vb.trans bk
  let F:=physicalConformalFrame Y
  let K:=fun z:ℂ=>heightAreaFamilyHessian (F z) 0
  have cf:=physical_conformal_frame_continuous (U:=Ω) isOpen_ball Y geom
  have km:ContinuousOn K V:=by
    intro z hz
    have h:=height_area_family_hessian_continuous (cf.2 z (vo hz)) (heightGramFamily_zero (cf.2 z (vo hz)))
    exact (h.comp (f:=fun y : ℂ => (F y,(0:PhysicalNormalHeightJet))) (x:=z) ((cf.1.continuousAt (isOpen_ball.mem_nhds (vo hz))).prodMk continuousAt_const)).continuousWithinAt
  have eq (z:ℂ):K z (graphHeightJet φ z) (graphHeightJet φ z)=planeGradientSq φ z-jacobiPotentialDensity Y z*(φ z)^2:=by
    by_cases i:z∈tsupport φ
    · exact physical_jacobi_density_eq_jet_hessian (Filter.eventually_of_mem (isOpen_ball.mem_nhds (sub i)) (fun w hw=>geom w hw)) φ
    · simp [graphHeightJet_zero_off_support φ i,planeGradientSq,planePartial,image_eq_zero_of_notMem_tsupport i,fderiv_of_notMem_tsupport ℝ i]
  simp_rw [←eq]
  apply compact_graph_hessian_stability_limit op K km sφ cφ supp
  intro ε ep
  let η:=min ε (1/2:ℝ)
  have ηp:0<η:=lt_min ep (by norm_num)
  obtain ⟨δ,dp,controls⟩:=physical_secant_close_on_compact isOpen_ball (isCompact_closedBall (0:ℂ) ρ) bk F cf.1 cf.2 ηp
  obtain ⟨u,v,su,sv,zu,zv,small⟩:=pairs δ dp
  have ctrl:=controls u v (fun z hz=>⟨(small z (bk hz)).2.1,(small z (bk hz)).2.2⟩)
  let A:=fun z=>heightAreaFamily (F z)
  let H:=physicalSecantOn F u v
  have seg (z:ℂ) (hz:z∈V):= (ctrl z (vb hz)).1
  have pu (z:ℂ) (hz:z∈V):0<heightGramFamily (F z) (graphHeightJet u z):=by
    simpa [graphJetSegment] using seg z hz 0 ⟨le_rfl,zero_le_one⟩
  have pv (z:ℂ) (hz:z∈V):0<heightGramFamily (F z) (graphHeightJet v z):=by
    simpa [graphJetSegment] using seg z hz 1 ⟨zero_le_one,le_rfl⟩
  have cfV:ContinuousOn F V:=cf.1.mono vo
  have gV:=fun z (hz:z∈V)=>cf.2 z (vo hz)
  have hc:ContinuousOn H V:=continuous_physical_secant_hessian op F cfV gV (su.mono vo) (sv.mono vo) seg
  refine ⟨H,hc,fun z hz=>(ctrl z (vb (supp hz))).2.trans (min_le_left _ _),?_⟩
  apply exact_ordered_graph_secant_nonnegative op A (su.mono vo) (sv.mono vo) (fun z hz=>(small z (vo hz)).1)
    (fun z hz t ht=>physicalNormalGraphArea_smoothAt _ _ _ (seg z hz t ht))
    (continuous_physical_graph_covector op F cfV gV (su.mono vo) pu)
    (continuous_physical_graph_covector op F cfV gV (sv.mono vo) pv) hc _ _ sφ cφ supp
  · intro z hz a
    apply near_conformal_graph_hessian_slope_nonnegative (K:=K z) _ ((ctrl z (vb hz)).2.trans (min_le_right _ _))
    intro b
    simpa [K,heightAreaFamilyHessian,heightAreaFamily] using physical_normal_graph_hessian_zero (F z).1 (F z).2.1 (F z).2.2 (gV z hz) ((0:ℝ),b)
  · intro w hw ψ ss cp support
    rcases Set.mem_insert_iff.mp hw with first|last
    · subst w
      exact weak_physical_first_variation vo zu pu ss cp support
    · have same:w=v:=Set.mem_singleton_iff.mp last
      subst w
      exact weak_physical_first_variation vo zv pv ss cp support

end TwoAxisHelicoid.Paper
