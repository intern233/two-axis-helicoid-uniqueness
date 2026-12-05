import TwoAxisHelicoid.PaperAHeightPoleHasAllItsRootOfUnityBranchesOnOneCommonActualHighHalfPlane
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.IsLocalHomeomorph
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Filter Topology Function Complex
open scoped Topology
/-- Pass from a noncritical end-coordinate branch to the actual surface.
Every closed half-plane strictly inside its range has a proper material
parametrization if its point at infinity maps to the material end. -/
theorem a_holomorphic_noncritical_branch_at_a_physical_puncture_is_open_and_its_closed_halfplanes_are_proper
    {M:Type*}[TopologicalSpace M][T2Space M][CompactlyCoherentSpace M]
    (E:PuncturedComplexEnd M)(J:ℂ→M){B:ℝ}(escape:Tendsto J (cocompact ℂ) (cocompact M))
    (chart:∀w:ℂ,B<w.re→J w∈E.coord.source ∧ AnalyticAt ℂ (E.coord ∘ J) w ∧ deriv (E.coord ∘ J) w≠0):
    IsLocalHomeomorphOn J {w:ℂ|B<w.re} ∧ ∀b:ℝ,B<b→IsProperMap (fun w:{w:ℂ|b≤w.re}=>J w.val):=by
  let U:Set ℂ:={w|B<w.re}
  have ou:IsOpen U:=isOpen_lt continuous_const Complex.continuous_re
  have loc:IsLocalHomeomorphOn J U:=by
    apply IsLocalHomeomorphOn.mk
    intro w hw
    obtain ⟨src,analytic,nz⟩:=chart w hw
    let g:=E.coord ∘ J
    have strict:=analytic.hasStrictDerivAt.hasStrictFDerivAt_equiv nz
    let e:=strict.toOpenPartialHomeomorph g
    let j:OpenPartialHomeomorph ℂ M:=(e.trans E.coord.symm).restrOpen U ou
    refine ⟨j,?_,?_⟩
    · exact ⟨⟨strict.mem_toOpenPartialHomeomorph_source,E.coord.map_source src⟩,hw⟩
    · intro v hv
      have good:v∈U:=hv.2
      exact (E.coord.left_inv (chart v good).1).symm
  refine ⟨loc,?_⟩
  intro b greater
  let V:Set ℂ:={w|b≤w.re}
  have vc:IsClosed V:=isClosed_le continuous_const Complex.continuous_re
  have vp:IsProperMap ((↑):V→ℂ):=vc.isProperMap_subtypeVal
  apply isProperMap_iff_tendsto_cocompact.mpr
  refine ⟨continuous_iff_continuousAt.mpr (fun w=>(loc.continuousAt (greater.trans_le w.property)).comp continuous_subtype_val.continuousAt),?_⟩
  exact escape.comp (isProperMap_iff_tendsto_cocompact.mp vp).2
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_holomorphic_noncritical_branch_at_a_physical_puncture_is_open_and_its_closed_halfplanes_are_proper
