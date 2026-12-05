import TwoAxisHelicoid.PaperDoubledActualHalfGraphsHaveInjectiveOpenInteriorAndContainTheEntireCommonStraightRay
import TwoAxisHelicoid.PaperEveryDoubledMaterialPolarStripHasFiniteSignedDomainsUpToAndAcrossItsCommonZeroEdge
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Function Metric
open scoped Topology unitInterval
/-- Two actual polar charts with a common zero edge form a single
chart containing that edge in its interior. It preserves both nodal
counts and every physical lower radial bound. -/
theorem a_shared_true_zero_ray_is_in_the_interior_of_a_single_injective_polar_double_with_finite_signed_domains
    {Z:Type*}[TopologicalSpace Z]{B:ℝ}(f g:C(unitInterval×Ici B,Z))(h size:Z→ℝ)
    (fi:Injective f)(gi:Injective g)(eq:∀r:Ici B,f (1,r)=g (0,r))(zero:∀r:Ici B,h (f (1,r))=0)
    (disj:∀t u:unitInterval,0<(t:ℝ)→(t:ℝ)<1→0<(u:ℝ)→(u:ℝ)<1→∀r q:Ici B,f (t,r)≠g (u,q))
    (lower:∀(t:unitInterval)(r:Ici B),(r:ℝ) ≤ size (f (t,r)) ∧ (r:ℝ) ≤ size (g (t,r))):
    let W:=openMaterialPolarStrip B
    let D:=fun (j:unitInterval×Ici B→Z)(S:ℝ→Prop)=>{v|S (h (j v))}∩W
    let fin:=fun (j:unitInterval×Ici B→Z)=>(connectedComponentIn (D j (0<·)) '' D j (0<·)).Finite ∧
      (connectedComponentIn (D j (·<0)) '' D j (·<0)).Finite
    fin f→fin g→∃G:C(unitInterval×Ici B,Z),InjOn G W ∧ fin G ∧
      (∀w∈W,(w.2:ℝ) ≤ size (G w)) ∧ ∀r:Ici B,B<(r:ℝ)→f (1,r)∈G '' W:=by
  intro W D fin ff fg
  obtain ⟨G,glue⟩:=two_material_half_strips_with_a_common_edge_glue_continuously f g eq
  obtain ⟨inj,ray⟩:=the_double_of_two_injective_polar_material_sheets_with_disjoint_interiors_is_injective f g G fi gi glue disj
  refine ⟨G,inj,⟨?_,?_⟩,?_,ray⟩
  · exact a_doubled_true_polar_strip_has_finitely_many_components_for_each_sign_avoiding_its_seam f g G (fun p=>0<h p) glue (fun r=>by rw [zero r];exact lt_irrefl _) ff.1 fg.1
  · exact a_doubled_true_polar_strip_has_finitely_many_components_for_each_sign_avoiding_its_seam f g G (fun p=>h p<0) glue (fun r=>by rw [zero r];exact lt_irrefl _) ff.2 fg.2
  · rintro ⟨t,r⟩ hw
    rcases the_two_halves_split_every_interior_material_angle t hw.1 hw.2.1 with ⟨u,_,_,rfl⟩|rfl|⟨u,_,_,rfl⟩
    · rw [(glue u r).1];exact (lower u r).1
    · rw [(glue 1 r).1];exact (lower 1 r).1
    · rw [(glue u r).2];exact (lower u r).2
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_shared_true_zero_ray_is_in_the_interior_of_a_single_injective_polar_double_with_finite_signed_domains
