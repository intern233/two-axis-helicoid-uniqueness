import TwoAxisHelicoid.PaperTransverseLeafProjection
import Mathlib.Topology.Homotopy.Lifting
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric
open scoped Topology unitInterval
/-- Separate existence of controlled lifts with continuously varying initial
points gives one jointly continuous family; every pointwise estimate survives
the construction, with no continuous choice hypothesis. -/
theorem independently_chosen_controlled_physical_lifts_give_a_continuous_family
    {T M E:Type*}[TopologicalSpace T][TopologicalSpace M][T2Space M][TopologicalSpace E]
    (P:M→E){U:Set M}(op:IsOpen U)(loc:IsLocalHomeomorphOn P U)
    (β:C(unitInterval×T,E))(base:T→M)(cb:Continuous base)
    (C:T→unitInterval→M→Prop)
    (lift:∀r:T,∃γ:C(unitInterval,M),γ 0=base r ∧ ∀t:unitInterval,
      γ t∈U ∧ P (γ t)=β (t,r) ∧ C r t (γ t)):
    ∃G:C(unitInterval×T,M),(∀r,G (0,r)=base r) ∧
      ∀t r,G (t,r)∈U ∧ P (G (t,r))=β (t,r) ∧ C r t (G (t,r)):=by
  choose γ root good using lift
  let g:=fun z:unitInterval×T=>(⟨γ z.2 z.1,(good z.2 z.1).1⟩:U)
  have eq:(fun q:U=>P q) ∘ g=β:=funext fun z=>(good z.2 z.1).2.1
  have initial:Continuous (fun r:T=>g (0,r)):=by
    apply Continuous.subtype_mk
    change Continuous (fun r:T=>γ r 0)
    simpa only [root] using cb
  have each(r:T):Continuous (fun t:unitInterval=>g (t,r)):=(γ r).continuous.subtype_mk _
  have con:Continuous g:=(local_homeomorph_on_open_domain op loc).continuous_lift (T2Space.isSeparatedMap _) β eq initial each
  exact ⟨⟨Subtype.val ∘ g,continuous_subtype_val.comp con⟩,root,fun t r=>good r t⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.independently_chosen_controlled_physical_lifts_give_a_continuous_family
