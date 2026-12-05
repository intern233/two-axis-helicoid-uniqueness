import TwoAxisHelicoid.PaperNoClosedOriginalEndLiftCanMakeANonzeroTurnAroundItsPhysicalStraightAxis
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Metric Filter Topology Complex
open scoped Topology
/-- An actual exponential section over any path-connected set in the log
plane is injective far out on the original surface. On a compact log
domain it is an embedded physical sheet, no matter how many complete
angular turns it contains. -/
theorem true_end_transverse_exponential_sections_over_arbitrary_connected_log_windows_are_injective
    (s:PaperSurface)(m:E3)(mn:m≠0)(line:∀t:ℝ,t • m∈s.image)
    (P:E3→ℂ)(cp:Continuous P)(ker:∀v:E3,P v=0 ↔ v∈range (fun t:ℝ=>t • m)):
    let X:=coordinateToEuclidean ∘ s.position
    ∃K:Set s.carrier,IsCompact K ∧ ∀(D:Set ℂ),IsPathConnected D →
      ∀(F:C(D,s.carrier))(c:ℂ),c≠0→(∀z:D,F z∉K)→(∀z:D,P (X (F z))=Complex.exp (z:ℂ)*c)→
        Injective F ∧ (IsCompact D→IsClosedEmbedding (X ∘ F)):=by
  intro X
  obtain ⟨K,ck,_,loops⟩:=every_original_end_loop_outside_one_genuine_axis_has_zero_transverse_logarithmic_increment s m mn line P cp ker
  refine ⟨K,ck,?_⟩
  intro D conn F c cn out pr
  let _:PathConnectedSpace D:=isPathConnected_iff_pathConnectedSpace.mp conn
  have inject:Injective F:=by
    intro z w same
    let δ:=PathConnectedSpace.somePath z w
    let path:C(unitInterval,s.carrier):=F.comp δ.toContinuousMap
    let lift:C(unitInterval,ℂ):=⟨fun t=>(δ t:ℂ)+Complex.log c,(continuous_subtype_val.comp δ.continuous).add continuous_const⟩
    have pc(t:unitInterval):Complex.exp (lift t)=P (X (path t)):=by
      change Complex.exp ((δ t:ℂ)+Complex.log c)=P (X (F (δ t)))
      rw [Complex.exp_add,Complex.exp_log cn,pr]
    have ends:path 0=path 1:=by simpa only [path,ContinuousMap.comp_apply,Path.coe_toContinuousMap,δ.source,δ.target] using same
    have e:=loops path lift (fun t=>out (δ t)) pc ends
    change (δ 0:ℂ)+Complex.log c=(δ 1:ℂ)+Complex.log c at e
    exact Subtype.ext (by simpa only [δ.source,δ.target,add_left_inj] using e)
  have xe:IsClosedEmbedding X:=surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  refine ⟨inject,?_⟩
  intro compact
  let _:CompactSpace D:=isCompact_iff_compactSpace.mp compact
  exact (xe.continuous.comp F.continuous).isClosedEmbedding (xe.injective.comp inject)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.true_end_transverse_exponential_sections_over_arbitrary_connected_log_windows_are_injective
