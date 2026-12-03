import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.Compactness.LocallyFinite
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.Connected.Clopen

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology
open scoped Topology

/-- On a connected locally compact Hausdorff space, paracompactness
gives a countable exhaustion. Starting from one point, at each step take
all members of a locally finite relatively compact cover that meet the
previous compact set. The union is open and closed. -/
theorem sigmaCompact_of_connected_locallyCompact_paracompact (X:Type*)
    [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [WeaklyLocallyCompactSpace X] [ParacompactSpace X] : SigmaCompactSpace X := by
  classical
  choose K kc kn using fun x:X=>exists_compact_mem_nhds x
  have covers : ⋃ x,interior (K x)=univ := iUnion_eq_univ_iff.mpr
    (fun x=>⟨x,mem_interior_iff_mem_nhds.mpr (kn x)⟩)
  obtain ⟨V,vo,vc,finite,sub⟩ := precise_refinement (fun x=>interior (K x))
    (fun _=>isOpen_interior) covers
  have compact (i:X) : IsCompact (closure (V i)) :=
    (kc i).of_isClosed_subset isClosed_closure
      (closure_minimal ((sub i).trans interior_subset) (kc i).isClosed)
  let step (B:Set X) := ⋃ i∈{j | (V j∩B).Nonempty},closure (V i)
  have compactStep {B:Set X} (cb:IsCompact B) : IsCompact (step B) :=
    (finite.finite_nonempty_inter_compact cb).isCompact_biUnion (fun i _=>compact i)
  let p : X := Classical.choice inferInstance
  let T : ℕ→Set X := Nat.rec {p} (fun _ B=>step B)
  have allcompact (n:ℕ) : IsCompact (T n) := by
    induction n with
    | zero => exact isCompact_singleton
    | succ n ih => exact compactStep ih
  let U := ⋃ n,T n
  have contained (i:X) {y:X} (hy:y∈V i) (yu:y∈U) : V i⊆U := by
    obtain ⟨n,hn⟩ := mem_iUnion.mp yu
    intro z hz
    apply mem_iUnion.mpr
    refine ⟨n+1,?_⟩
    change z∈⋃ j∈{j | (V j∩T n).Nonempty},closure (V j)
    exact mem_iUnion₂.mpr ⟨i,⟨y,hy,hn⟩,subset_closure hz⟩
  have pick := iUnion_eq_univ_iff.mp vc
  have ou : IsOpen U := isOpen_iff_mem_nhds.mpr fun y yu=>by
    obtain ⟨i,yi⟩ := pick y
    exact Filter.mem_of_superset ((vo i).mem_nhds yi) (contained i yi yu)
  have cl : IsClosed U := isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr (fun y ny=>by
    obtain ⟨i,yi⟩ := pick y
    apply Filter.mem_of_superset ((vo i).mem_nhds yi)
    exact fun z zi zu=>ny (contained i zi zu yi)))
  have pu : p∈U := mem_iUnion.mpr ⟨0,mem_singleton p⟩
  exact ⟨⟨T,allcompact,(IsClopen.eq_univ ⟨cl,ou⟩ ⟨p,pu⟩)⟩⟩

end TwoAxisHelicoid.Paper
