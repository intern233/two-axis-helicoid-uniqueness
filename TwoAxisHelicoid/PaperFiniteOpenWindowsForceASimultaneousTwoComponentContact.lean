import TwoAxisHelicoid.PaperOneOpenWindowMergingSeparatedComponentsTouchesBoth
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Compactness.Compact
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology
open scoped Topology

/-- A fine open cover of any actual joining path supplies a single window
that meets two distinct marked components of the same open set. That set
contains the entire original lower region and stays in the allowed upper region. -/
theorem a_true_upper_path_has_one_window_touching_both_enlarged_lower_components
    {X:Type*}[TopologicalSpace X][LocallyConnectedSpace X]{U V:Set X}
    (uo:IsOpen U)(uv:U⊆V){p q:X}(pu:p∈U)(qu:q∈U)
    (separate:q∉connectedComponentIn U p)(upper:JoinedIn V p q)
    {P:Set X→Prop}(windows:∀z∈V,∃W:Set X,IsOpen W ∧ z∈W ∧ W⊆V ∧ P W):
    ∃H W:Set X, IsOpen H ∧ U⊆H ∧ H⊆V ∧ IsOpen W ∧ W⊆V ∧ P W ∧
      q∉connectedComponentIn H p ∧ (connectedComponentIn H p∩W).Nonempty ∧
      (connectedComponentIn H q∩W).Nonempty ∧ (W\U).Nonempty:=by
  classical
  obtain ⟨γ,stay⟩:=upper
  choose W op contains sub quality using fun z:V=>windows z z.property
  have covers:range γ⊆⋃z:V,W z:=by rintro _ ⟨t,rfl⟩;exact mem_iUnion.mpr ⟨⟨γ t,stay t⟩,contains _⟩
  obtain ⟨F,fin⟩:=(isCompact_range γ.continuous).elim_finite_subcover W op covers
  let H:=fun A:Finset V=>U∪⋃z∈A,W z
  have ho(A:Finset V):IsOpen (H A):=uo.union (isOpen_biUnion (fun j _=>op j))
  have hs(A:Finset V):H A⊆V:=union_subset uv (iUnion₂_subset (fun j _=>sub j))
  have lo(A:Finset V):U⊆H A:=subset_union_left
  have top:q∈connectedComponentIn (H F) p:=by
    apply (isConnected_range γ.continuous).isPreconnected.subset_connectedComponentIn
      (show p∈range γ from ⟨0,γ.source⟩) (fun w hw=>Or.inr (fin hw)) ⟨1,γ.target⟩
  have pick(A:Finset V):q∈connectedComponentIn (H A) p→∃(D:Finset V)(w:V),
      q∉connectedComponentIn (H D) p ∧ q∈connectedComponentIn (H D∪W w) p:=by
    induction A using Finset.induction_on with
    | empty =>
      simpa [H] using (fun h:q∈connectedComponentIn U p=>(separate h).elim :
        q∈connectedComponentIn U p→∃(D:Finset V)(w:V),q∉connectedComponentIn (H D) p ∧ q∈connectedComponentIn (H D∪W w) p)
    | @insert i A _ ih =>
      intro joins
      by_cases old:q∈connectedComponentIn (H A) p
      · exact ih old
      · refine ⟨A,i,old,?_⟩
        have eq:H (insert i A)=H A∪W i:=by
          ext z
          simp only [H,mem_union,mem_iUnion,Finset.mem_insert]
          constructor
          · rintro (zu|⟨k,hk,zw⟩)
            · exact Or.inl (Or.inl zu)
            · rcases hk with rfl|ka
              · exact Or.inr zw
              · exact Or.inl (Or.inr ⟨k,ka,zw⟩)
          · rintro ((zu|⟨k,ka,zw⟩)|zw)
            · exact Or.inl zu
            · exact Or.inr ⟨k,Or.inr ka,zw⟩
            · exact Or.inr ⟨i,Or.inl rfl,zw⟩
        rwa [←eq]
  obtain ⟨A,w,old,join⟩:=pick F top
  obtain ⟨left,right⟩:=a_single_open_window_that_connects_two_marked_components_touches_both (ho A) (op w) (lo A pu) (lo A qu) old join
  have notSmall:(W w\U).Nonempty:=by
    by_contra! empty
    have all:W w⊆H A:=fun z wz=>lo A (by by_contra absent;exact (show z∉W w\U by rw [empty];exact notMem_empty _) ⟨wz,absent⟩)
    have eq:H A∪W w=H A:=union_eq_left.mpr all
    exact old (eq ▸ join)
  exact ⟨H A,W w,ho A,lo A,hs A,op w,sub w,quality w,old,left,right,notSmall⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_true_upper_path_has_one_window_touching_both_enlarged_lower_components
