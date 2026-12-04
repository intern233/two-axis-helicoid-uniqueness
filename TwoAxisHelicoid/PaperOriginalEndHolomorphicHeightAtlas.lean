import TwoAxisHelicoid.PaperOriginalRawEndComplexCoordinates
import TwoAxisHelicoid.PaperHeightLevelDomains
import TwoAxisHelicoid.PaperIntrinsicAnalyticHeightPair
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology ContDiff Manifold

/-- The fixed compact topological core works in every spatial frame.
Outside it, a single complex function has the true affine height as its real
part and is holomorphic in actual open charts. Every such germ is nonconstant. -/
theorem PaperSurface.original_end_actual_height_germs (s:PaperSurface) :
    ∃ K:Set s.carrier, IsCompact K ∧ ∀ F:HelicoidSpatialFrame, ∃ W:s.carrier→ℂ,
      (∀q,(W q).re=F.homeo (s.position q) 2) ∧ ContinuousOn W Kᶜ ∧
      ∀ p∉K, ∃ e:OpenPartialHomeomorph s.carrier ℂ, p∈e.source ∧
        AnalyticAt ℂ (W ∘ e.symm) (e p) ∧ ¬∀ᶠ z in 𝓝 (e p), W (e.symm z)=W p := by
  let K := s.topologicalType ⁻¹' puncturedGeneratorCore s.modelTorus
  have compact : IsCompact K := s.topologicalType.isProperMap.isCompact_preimage (puncturedGeneratorCore_isCompact _)
  refine ⟨K,compact,?_⟩
  intro F
  let T := s.transport F
  obtain ⟨_,S,cm,_,W⟩ := T.raw_end_single_valued_complex_coordinates
  let _ := S
  let _ := cm
  obtain ⟨H,realPart,data⟩ := W 2
  have real' (q:s.carrier) : (H q).re=F.homeo (s.position q) 2 := realPart q
  have charts (p:s.carrier) (off:p∉K) :
      ∃ e:OpenPartialHomeomorph s.carrier ℂ, p∈e.source ∧ AnalyticAt ℂ (H ∘ e.symm) (e p) ∧
        ¬∀ᶠ z in 𝓝 (e p), H (e.symm z)=H p := by
    let e : OpenPartialHomeomorph s.carrier ℂ := @chartAt ℂ _ T.carrier _ S p
    have sp : p∈e.source := S.mem_chart_source p
    have et : e p∈e.target := e.map_source sp
    have back : e.symm (e p)=p := e.left_inv sp
    obtain ⟨r,rp,_,law⟩ := data p
    have near : ∀ᶠ z in 𝓝 (e p), e.symm z ∉ K := by
      change e.symm ⁻¹' Kᶜ ∈ 𝓝 (e p)
      apply (e.symm.continuousAt et).preimage_mem_nhds
      rw [back]
      exact compact.isClosed.isOpen_compl.mem_nhds off
    obtain ⟨d,dp,inside⟩ := Metric.mem_nhds_iff.mp (near.and (ball_mem_nhds (e p) rp))
    have an : AnalyticAt ℂ (H ∘ e.symm) (e p) := by
      apply DifferentiableOn.analyticAt _ (isOpen_ball.mem_nhds (mem_ball_self dp))
      exact fun z hz => (law z (inside hz).2 (inside hz).1).differentiableAt.differentiableWithinAt
    refine ⟨e,sp,an,?_⟩
    intro eq
    apply s.frame_height_no_local_max F p
    filter_upwards [(e.continuousAt sp).eventually eq,e.open_source.mem_nhds sp] with q same qs
    change H (e.symm (e q))=H p at same
    rw [e.left_inv qs] at same
    exact (real' q).symm.le.trans (le_of_eq ((congrArg Complex.re same).trans (real' p)))
  refine ⟨H,real',?_,charts⟩
  intro p off
  obtain ⟨e,sp,an,_⟩ := charts p off
  have ce := an.continuousAt.comp (e.continuousAt sp)
  have same : H =ᶠ[𝓝 p] (H ∘ e.symm) ∘ e := by
    filter_upwards [e.open_source.mem_nhds sp] with q qs using (congrArg H (e.left_inv qs)).symm
  exact (ce.congr_of_eventuallyEq same).continuousWithinAt
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.PaperSurface.original_end_actual_height_germs
