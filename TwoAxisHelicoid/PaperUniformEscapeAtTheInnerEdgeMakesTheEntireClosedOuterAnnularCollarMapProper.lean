import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Filter Function Topology Complex
open scoped Topology
/-- The outer circle is included. The missing inner circle is the genuine
ideal boundary; uniform escape there gives properness of the actual map. -/
theorem an_actual_annular_map_escaping_uniformly_at_its_missing_circle_is_proper
    {E:Type*}[NormedAddCommGroup E][ProperSpace E](f:ℂ→E){r R b:ℝ}(rb:r<b)(bR:b<R)
    (cont:ContinuousOn f {z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (far:∀C:ℝ,∃v>r,∀z:ℂ,r<‖z‖ → ‖z‖<v → C<‖f z‖):
    IsProperMap (fun z:{z:ℂ // r<‖z‖ ∧ ‖z‖≤b}=> f z):=by
  let D:Set ℂ:={z|r<‖z‖ ∧ ‖z‖≤b}
  have c:Continuous (fun z:D=>f z):=
    continuousOn_iff_continuous_domRestrict.mp (cont.mono (show D⊆{z:ℂ|r<‖z‖ ∧ ‖z‖<R} from fun _ h=>⟨h.1,h.2.trans_lt bR⟩))
  refine isProperMap_iff_isCompact_preimage.mpr ⟨c,?_⟩
  intro K compact
  obtain ⟨C,inB⟩:=compact.isBounded.subset_closedBall (0:E)
  obtain ⟨v,vr,esc⟩:=far C
  let a:=min v b
  have ra:r<a:=lt_min vr rb
  let L:Set ℂ:={z|a≤‖z‖ ∧ ‖z‖≤b}
  have cl:IsClosed L:=(isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
  have base:IsCompact L:=(isCompact_closedBall (0:ℂ) b).of_isClosed_subset cl (fun _ hz=>mem_closedBall_zero_iff.mpr hz.2)
  let _ :CompactSpace L:=isCompact_iff_compactSpace.mp base
  have subset:L⊆D:=fun _ h=>⟨ra.trans_le h.1,h.2⟩
  let g:=Set.inclusion subset
  have compactRange:IsCompact (range g):=isCompact_range (continuous_inclusion subset)
  apply compactRange.of_isClosed_subset (compact.isClosed.preimage c)
  intro p hp
  have showA:a≤‖(p:ℂ)‖:=by
    by_contra! small
    exact (esc p p.property.1 (small.trans_le (min_le_left _ _))).not_ge (mem_closedBall_zero_iff.mp (inB hp))
  exact ⟨⟨p,showA,p.property.2⟩,rfl⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_actual_annular_map_escaping_uniformly_at_its_missing_circle_is_proper
