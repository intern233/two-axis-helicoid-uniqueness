import TwoAxisHelicoid.PaperCuttingTheActualOriginalEndAlongJustOneGenuineStraightAxisLeavesSimplyConnectedRegions
import TwoAxisHelicoid.CompactAvoidingLogarithm
import Mathlib.Topology.SeparatedMap
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Metric Filter Topology Complex
open scoped Topology

/-- Each genuine end component off a complete straight line has a single
continuous logarithm of the original transverse projection. Any closed
physical lift consequently has zero total change of logarithm. -/
theorem every_original_end_loop_outside_one_genuine_axis_has_zero_transverse_logarithmic_increment
    (s:PaperSurface)(m:E3)(mn:m≠0)(line:∀t:ℝ,t • m∈s.image)
    (P:E3→ℂ)(cp:Continuous P)(ker:∀v:E3,P v=0 ↔ v∈range (fun t:ℝ=>t • m)):
    let X:=coordinateToEuclidean ∘ s.position
    ∃K:Set s.carrier,IsCompact K ∧
      (∀p∈Kᶜ∩{q:s.carrier|P (X q)≠0},let D:=connectedComponentIn (Kᶜ∩{q:s.carrier|P (X q)≠0}) p
        ∃L:C(D,ℂ),∀z:D,Complex.exp (L z)=P (X z.1)) ∧
      ∀(γ:C(unitInterval,s.carrier))(w:C(unitInterval,ℂ)),(∀t,γ t∉K)→
        (∀t,Complex.exp (w t)=P (X (γ t)))→γ 0=γ 1→w 0=w 1:=by
  intro X
  obtain ⟨K,ck,sc⟩:=cutting_the_original_end_by_one_actual_complete_material_line_gives_simply_connected_regions s m mn line
  let U:=Kᶜ∩{q:s.carrier|P (X q)≠0}
  have same:U=Kᶜ\(X ⁻¹' range (fun t:ℝ=>t • m)):=by ext q; exact and_congr_right fun _=>(not_congr (ker (X q)))
  have cx:Continuous X:=coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous
  let _:LocallyPathConnectedSpace s.carrier:=ChartedSpace.locallyPathConnectedSpace ℂ _
  have op:IsOpen U:=ck.isClosed.isOpen_compl.inter (isOpen_ne_fun (cp.comp cx) continuous_const)
  let V:Type:={z:ℂ//z≠0}
  let π:ℂ→V:=fun z=>⟨Complex.exp z,Complex.exp_ne_zero z⟩
  have cov:IsCoveringMap π:=Complex.isCoveringMap_exp
  have logs(p:s.carrier)(hp:p∈U):let D:=connectedComponentIn U p
      ∃L:C(D,ℂ),∀z:D,Complex.exp (L z)=P (X z.1):=by
    intro D
    let _:SimplyConnectedSpace D:=by change IsSimplyConnected (connectedComponentIn U p);rw [same];exact sc _ (same ▸ hp)
    let _:LocallyPathConnectedSpace D:=op.connectedComponentIn.locallyPathConnectedSpace
    let f:C(D,V):=⟨fun z=>⟨P (X z.1),(connectedComponentIn_subset U p z.2).2⟩,
      ((cp.comp cx).comp continuous_subtype_val).subtype_mk _⟩
    let q:D:=⟨p,mem_connectedComponentIn hp⟩
    obtain ⟨L,⟨_,lift⟩,_⟩:=cov.existsUnique_continuousMap_lifts f q (Complex.log (f q).val) (Subtype.ext (Complex.exp_log (f q).property))
    exact ⟨L,fun z=>congrArg Subtype.val (congrFun lift z)⟩
  refine ⟨K,ck,logs,?_⟩
  intro γ w off proj loop
  have within(t:unitInterval):γ t∈U:=⟨off t,by change P (X (γ t))≠0;rw [←proj t];exact Complex.exp_ne_zero _⟩
  let D:=connectedComponentIn U (γ 0)
  have inc:range γ⊆D:=(isPreconnected_range γ.continuous).subset_connectedComponentIn (mem_range_self 0) (by rintro _ ⟨t,rfl⟩;exact within t)
  let path:unitInterval→D:=fun t=>⟨γ t,inc (mem_range_self t)⟩
  have pathC:Continuous path:=γ.continuous.subtype_mk _
  obtain ⟨L,fact⟩:=logs (γ 0) (within 0)
  let w':unitInterval→ℂ:=fun t=>w t+(L (path 0)-w 0)
  have wC:Continuous w':=w.continuous.add continuous_const
  have eq:(fun t=>L (path t))=w':=(T2Space.isSeparatedMap π).eq_of_comp_eq cov.isLocalHomeomorph.isLocallyInjective
    (L.continuous.comp pathC) wC (by
      funext t
      apply Subtype.ext
      change Complex.exp (L (path t))=Complex.exp (w t+(L (path 0)-w 0))
      rw [Complex.exp_add,Complex.exp_sub,fact (path t),fact (path 0),←proj 0,div_self (Complex.exp_ne_zero _),mul_one,proj t]) 0 (by dsimp [w'];ring)
  have pl:path 0=path 1:=Subtype.ext loop
  have at1:=congrFun eq 1
  rw [←pl] at at1
  dsimp only [w'] at at1
  linear_combination at1
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_original_end_loop_outside_one_genuine_axis_has_zero_transverse_logarithmic_increment
