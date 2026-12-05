import TwoAxisHelicoid.PaperFullPathHeightContinuation
import Mathlib.Topology.MetricSpace.ProperSpace
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric
open scoped unitInterval Topology

/-- Compactness allows both the permitted seed radius and the eventual
set of indices to be chosen uniformly across an entire family of paths. -/
theorem compact_path_families_in_a_regular_physical_region_have_uniform_seeded_height_continuation
    {J K E:Type*}[TopologicalSpace K][CompactSpace K][PseudoMetricSpace E][ProperSpace E]
    (l:Filter J)(β:C(unitInterval×K,E))(plane:Set E)(hit:J→E→ℝ→Prop)
    (onPlane:∀t k,β (t,k)∈plane)(closed:IsClosed plane)
    (localGraph:∀t k,∃O:Set E,IsOpen O ∧ β (t,k)∈O ∧
      ∀F:Set E,IsCompact F→F⊆O→F⊆plane→∀ε>0,∃d>0,∀ᶠ i in l,∀x∈F,∀b:ℝ,|b|<d→hit i x b→
        ∃g:E→ℝ,ContinuousOn g F ∧ g x=b ∧ ∀w∈F,|g w|<ε ∧ hit i w (g w)):
    ∀ε>0,∃d>0,∀ᶠ i in l,∀k:K,∀b:ℝ,|b|<d→hit i (β (0,k)) b→
      ∃g:C(unitInterval,ℝ),g 0=b ∧ ∀t,|g t|<ε ∧ hit i (β (t,k)) (g t):=by
  classical
  intro ε ep
  let Good:=(fun (i:J)(k:K)(d:ℝ)=>∀b:ℝ,|b|<d→hit i (β (0,k)) b→
    ∃g:C(unitInterval,ℝ),g 0=b ∧ ∀t,|g t|<ε ∧ hit i (β (t,k)) (g t))
  have near(k:K):∃d>0,∀ᶠ v:J×K in l ×ˢ 𝓝 k,Good v.1 v.2 d:=by
    apply compact_path_height_continuation (l:=l ×ˢ 𝓝 k) (fun (v:J×K) t b=>hit v.1 (β (t,v.2)) b) _ ε ep
    intro t
    obtain ⟨O,op,inside,win⟩:=localGraph t k
    obtain ⟨ρ,rp,outer⟩:=Metric.mem_nhds_iff.mp (op.mem_nhds inside)
    let x:=β (t,k)
    let U:=(fun s:unitInterval=>β (s,k)) ⁻¹' ball x (ρ/2)
    have cb:Continuous (fun s:unitInterval=>β (s,k)):=β.continuous.comp (continuous_id.prodMk continuous_const)
    refine ⟨U,isOpen_ball.preimage cb,mem_ball_self (half_pos rp),?_⟩
    intro H hc sub η pos
    let F:=(closedBall x (ρ/2))∩plane
    have ck:IsCompact F:=(isCompact_closedBall _ _).inter_right closed
    have inO:F⊆O:=fun _ h=>outer (closedBall_subset_ball (half_lt_self rp) h.1)
    obtain ⟨d,dp,act⟩:=win F ck inO inter_subset_right η pos
    have nd: H ×ˢ ({k}:Set K)⊆β ⁻¹' ball x (ρ/2):=by
      rintro ⟨s,j⟩ ⟨hs,hj⟩
      obtain rfl:j=k:=hj
      exact sub hs
    obtain ⟨_,W,_,wo,ss,sw,all⟩:=generalized_tube_lemma hc isCompact_singleton (isOpen_ball.preimage β.continuous) nd
    have wk:W∈𝓝 k:=wo.mem_nhds (sw (mem_singleton k))
    refine ⟨d,dp,?_⟩
    filter_upwards [(tendsto_fst (g:=𝓝 k)).eventually act,(tendsto_snd (f:=l)).eventually wk] with v vi vk
    intro z hz b small seed
    let f:=fun t:unitInterval=>β (t,v.2)
    have map:MapsTo f H F:=fun a ha=>⟨ball_subset_closedBall (show β (a,v.2)∈ball x (ρ/2) from all ⟨ss ha,vk⟩),onPlane a v.2⟩
    obtain ⟨g,cg,center,val⟩:=vi (f z) (map hz) b small seed
    exact ⟨g ∘ f,cg.comp (β.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn map,center,fun a ha=>val _ (map ha)⟩
  have cover(k:K):∃d>0,∃W:Set K,W∈𝓝 k ∧ ∃inds:Set J,inds∈l ∧ ∀i∈inds,∀w∈W,Good i w d:=by
    obtain ⟨d,dp,h⟩:=near k
    obtain ⟨V,iv,W,wk,law⟩:=mem_prod_iff.mp h
    exact ⟨d,dp,W,wk,V,iv,fun i hi w hw=>law (a:=(i,w)) ⟨hi,hw⟩⟩
  choose d dp W wk V vi good using cover
  obtain ⟨T,_,whole⟩:=isCompact_univ.elim_nhds_subcover W (fun k _=>wk k)
  have positive:∀ᶠ a:ℝ in 𝓝[>] 0,0<a:=self_mem_nhdsWithin
  have small:∀ᶠ a:ℝ in 𝓝[>] 0,∀k∈T,a<d k:=(eventually_all_finset T).mpr fun k _=>(eventually_lt_nhds (dp k)).filter_mono nhdsWithin_le_nhds
  obtain ⟨α,ap,low⟩:=(positive.and small).exists
  refine ⟨α,ap,?_⟩
  filter_upwards [(eventually_all_finset T).mpr (fun k _=>vi k)] with i hi
  intro k b hb seed
  obtain ⟨w,hw⟩:=mem_iUnion.mp (whole (mem_univ k))
  obtain ⟨ws,wk'⟩:=mem_iUnion.mp hw
  exact good w i (hi w ws) k wk' b (hb.trans (low w ws)) seed
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.compact_path_families_in_a_regular_physical_region_have_uniform_seeded_height_continuation
