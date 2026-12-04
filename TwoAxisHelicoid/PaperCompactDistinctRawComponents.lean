import TwoAxisHelicoid.PaperCompactSurfaceSingleSheetNeighborhoods
import Mathlib.Topology.Separation.Regular

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology

/-- Two locally separated portions of an actual spatial limit force distinct
components on each sufficiently late approximant in every prescribed subset
of a fixed compact window. Both tracked points may be chosen arbitrarily
close to their specified limit points. -/
theorem compact_separated_support_portions_yield_distinct_approximating_components
    {X M ι:Type*} [MetricSpace X] [TopologicalSpace M] {l:Filter ι} (Y:ι→M→X) (cont:∀j,Continuous (Y j))
    {L F K:Set X} (sub:F⊆L) (kc:IsCompact K)
    (locallyClosed:∀z∈K,z∈closure F → z∈F)
    (locallyOpen:∀z∈K,z∈F → z∉closure (L\F))
    (hits:∀ y∈L,∀ V∈𝓝 y,∀ᶠ j in l,∃ p:M,Y j p∈V)
    (outside:∀ y∉L,∃ V∈𝓝 y,∀ᶠ j in l,∀ p:M,Y j p∉V)
    {x z:X} (xk:x∈K) (xf:x∈F) (zk:z∈K) (zl:z∈L) (zf:z∉F)
    {ε:ℝ} (ep:0<ε) :
    ∀ᶠ j in l, ∃ u v:M,dist (Y j u) x<ε ∧ dist (Y j v) z<ε ∧
      ∀ U:Set X,U⊆K → v∉connectedComponentIn ((Y j) ⁻¹' U) u :=by
  let C:=K ∩ closure F
  let D:=K ∩ closure (L\F)
  have cd:Disjoint C D:=Set.disjoint_left.mpr (fun y h h'=>locallyOpen y h.1 (locallyClosed y h.1 h.2) h'.2)
  obtain ⟨P,Q,op,oq,cp,dq,dis⟩:=normal_separation (kc.isClosed.inter isClosed_closure) (kc.isClosed.inter isClosed_closure) cd
  let W:=K\(P∪Q)
  have wc:IsCompact W:=kc.inter_right ((op.union oq).isClosed_compl)
  have free(y:X)(hw:y∈W):y∉L:=by
    intro member
    by_cases yf:y∈F
    · exact hw.2 (Or.inl (cp ⟨hw.1,subset_closure yf⟩))
    · exact hw.2 (Or.inr (dq ⟨hw.1,subset_closure ⟨member,yf⟩⟩))
  obtain ⟨O,_,wo,late⟩:=compact_eventual_physical_neighborhood wc
    (H:=fun j y=>∀p:M,Y j p≠y) (by
      intro y hy
      obtain ⟨V,vn,out⟩:=outside _ (free _ hy)
      obtain ⟨r,rp,inc⟩:=Metric.mem_nhds_iff.mp vn
      exact ⟨r,rp,out.mono (fun j hj q hq p eq=>hj p (eq ▸ inc hq))⟩)
  have px:x∈P:=cp ⟨xk,subset_closure xf⟩
  have qz:z∈Q:=dq ⟨zk,subset_closure ⟨zl,zf⟩⟩
  filter_upwards [late,hits x (sub xf) _ (inter_mem (op.mem_nhds px) (ball_mem_nhds x ep)),
    hits z zl _ (inter_mem (oq.mem_nhds qz) (ball_mem_nhds z ep))] with j sep ⟨u,up,ux⟩ ⟨v,vq,vz⟩
  refine ⟨u,v,ux,vz,?_⟩
  intro U uk cv
  let B:=connectedComponentIn ((Y j) ⁻¹' U) u
  have cu:u∈B:=mem_connectedComponentIn (by
    by_contra h
    have empty:=connectedComponentIn_eq_empty h
    exact (show v∉B from by rw [show B=∅ from empty];exact notMem_empty _) cv)
  have con:IsPreconnected (Y j '' B):=isPreconnected_connectedComponentIn.image _ (cont j).continuousOn
  have cover:Y j '' B⊆P∪Q:=by
    rintro _ ⟨w,wb,rfl⟩
    by_contra h
    have wk:Y j w∈K:=uk (connectedComponentIn_subset ((Y j) ⁻¹' U) u wb)
    exact sep _ (wo ⟨wk,h⟩) w rfl
  have left:Y j '' B⊆P:=con.subset_left_of_subset_union op oq dis cover ⟨Y j u,mem_image_of_mem _ cu,up⟩
  exact Set.disjoint_left.mp dis (left (mem_image_of_mem _ cv)) vq
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.compact_separated_support_portions_yield_distinct_approximating_components
