import TwoAxisHelicoid.PaperInjectiveEscapingHolomorphicBoundaryValuesOnCofinalMaterialJordanLoopsForceMeromorphicExtensionAtTheActualPuncture
import TwoAxisHelicoid.PaperTheActualFlatteningAxisSelectsAMeromorphicPrimitivePoleAndAWeierstrassPoleOfOrderAtLeastTwo
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Complex Function
open scoped Topology

theorem escaping_embedded_jordan_traces_of_a_single_valued_holomorphic_puncture_force_a_genuine_pole_and_eventually_nonzero_meromorphic_derivative
    {ι:Type*}{l:Filter ι}[l.NeBot]{R:ℝ}(pr:0<R)(F:ℂ→ℂ)
    (an:AnalyticOnNhd ℂ F {z:ℂ|0<‖z‖ ∧ ‖z‖<R})
    (U:ι→Set ℂ)(op:∀i,IsOpen (U i))(owns:∀i,(0:ℂ)∈U i)
    (sh:∀δ>0,∀ᶠ i in l,closure (U i)⊆ball 0 δ)
    (emb:∀ᶠ i in l,∃g:sphere (0:ℂ) 1→ℂ,IsEmbedding g ∧ range g=frontier (U i) ∧ IsEmbedding (F ∘ g))
    (esc:∀B:ℝ,∀ᶠ i in l,∀z∈frontier (U i),B<‖F z‖):
    MeromorphicAt F 0 ∧ meromorphicOrderAt F 0<0 ∧
    MeromorphicAt (deriv F) 0 ∧ ∀ᶠ z in 𝓝[≠] (0:ℂ),deriv F z≠0:=by
  have mer:=injective_escaping_holomorphic_boundary_traces_on_shrinking_material_jordan_loops_force_meromorphic_extension_at_the_puncture pr F an U op owns sh emb
    (fun w=>(esc ‖w‖).mono (fun i hi z hz eq=>(hi z hz).ne (congrArg norm eq).symm))
  have negative:meromorphicOrderAt F 0<0:=by
    by_contra! nn
    obtain ⟨v,lim⟩:=tendsto_nhds_of_meromorphicOrderAt_nonneg mer nn
    have sm:=lim.norm.eventually_lt_const (show ‖v‖<‖v‖+1 by linarith)
    obtain ⟨δ,dp,within⟩:=Metric.mem_nhdsWithin_iff.mp sm
    obtain ⟨i,small,large,⟨g,_,edge,_⟩⟩:=((sh δ dp).and ((esc (‖v‖+1)).and emb)).exists
    let t:sphere (0:ℂ) 1:=⟨1,mem_sphere_zero_iff_norm.mpr norm_one⟩
    have front:g t∈frontier (U i):=edge ▸ mem_range_self t
    have nz:g t≠0:=fun eq=>front.2 ((op i).interior_eq.symm ▸ (eq ▸ owns i))
    exact (large _ front).not_gt (within ⟨small (frontier_subset_closure front),nz⟩)
  obtain ⟨k,order⟩:=WithTop.ne_top_iff_exists.mp negative.ne_top
  have kn:k<0:=by exact_mod_cast (order ▸ negative)
  have val:=meromorphicOrderAt_deriv_eq_sub_one (𝕜:=ℂ) (n:=k) (by exact_mod_cast kn.ne : (k:ℂ)≠0) order.symm
  exact ⟨mer,negative,mer.deriv,(meromorphicOrderAt_ne_top_iff_eventually_ne_zero mer.deriv).mp (by rw [val];simp)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.escaping_embedded_jordan_traces_of_a_single_valued_holomorphic_puncture_force_a_genuine_pole_and_eventually_nonzero_meromorphic_derivative
