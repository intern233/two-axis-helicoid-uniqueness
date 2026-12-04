import TwoAxisHelicoid.PaperSpinRealGraphSheets
import Mathlib.Topology.Connected.TotallyDisconnected

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function
open scoped Topology
namespace SpinTwoRealLines
variable {X:Type} [TopologicalSpace X] (G:SpinTwoRealLines X)
def side (x:X) : Bool := (G.covers x).choose

theorem side_eq (x:X) : G.sheet (G.side x) (G.projection x)=x := (G.covers x).choose_spec

theorem meets_of_sheets {i j:Bool} (ne:i≠j) {t:ℝ} (h:G.sheet i t=G.sheet j t) : t∈G.vertices := by
  cases i <;> cases j <;> first | contradiction | exact (G.meets t).mp h | exact (G.meets t).mp h.symm

theorem equal_at_meeting {t:ℝ} (mem:t∈G.vertices) (i j:Bool) : G.sheet i t=G.sheet j t := by
  cases i <;> cases j <;> first | rfl | exact (G.meets t).mpr mem | exact ((G.meets t).mpr mem).symm

def heightSegment (a b:ℝ) (t:unitInterval) : ℝ := (1-(t:ℝ))*a+(t:ℝ)*b

variable [T2Space X]

theorem local_square (c : C(unitInterval,X)) (r:ℝ)
    (isolated : ∀ t,G.projection (c t)∈G.vertices → G.projection (c t)=r) :
    ∃ F : C(unitInterval × unitInterval,X), (∀ s t,F (s,t)=
        G.sheet (G.side (c t)) (heightSegment (G.projection (c t)) r s)) ∧
      ∀ t,F (1,t)=F (1,0) := by
  classical
  let φ := fun (i:Bool) (p:unitInterval × unitInterval)=>G.sheet i (heightSegment (G.projection (c p.2)) r p.1)
  have cont (i:Bool) : Continuous (φ i) := by dsimp [φ,heightSegment];fun_prop
  let f := fun (p:unitInterval × unitInterval)=>φ (G.side (c p.2)) p
  let U := fun i : Bool=>{p : unitInterval × unitInterval | G.sheet i (G.projection (c p.2))=c p.2}
  have closed (i:Bool) : IsClosed (U i) :=
    isClosed_eq ((G.sheet i).continuous.comp (G.projection.continuous.comp (c.continuous.comp continuous_snd))) (c.continuous.comp continuous_snd)
  have onU (i:Bool) : EqOn f (φ i) (U i) := by
    intro p hp
    change G.sheet i (G.projection (c p.2))=c p.2 at hp
    by_cases eq : G.side (c p.2)=i
    · simp [f,eq]
    · have mem:=G.meets_of_sheets eq ((G.side_eq _).trans hp.symm)
      have hr:=isolated p.2 mem
      have same : heightSegment (G.projection (c p.2)) r p.1=r := by rw [hr]; unfold heightSegment;ring
      change G.sheet _ _=G.sheet _ _
      rw [same]
      exact G.equal_at_meeting (hr ▸ mem) _ _
  have union : U false ∪ U true=univ := by
    apply eq_univ_of_forall
    intro p
    rcases G.covers (c p.2) with ⟨i,hi⟩
    cases i
    · exact Or.inl hi
    · exact Or.inr hi
  have cf : Continuous f := by
    apply continuousOn_univ.mp
    rw [←union]
    exact ((cont false).continuousOn.congr (onU false)).union_of_isClosed
      ((cont true).continuousOn.congr (onU true)) (closed false) (closed true)
  let F : C(unitInterval × unitInterval,X):=⟨f,cf⟩
  refine ⟨F,fun _ _=>rfl,?_⟩
  let v : C(unitInterval,X):=F.comp ⟨fun t=>(1,t),continuous_const.prodMk continuous_id⟩
  have finite : (range v).Finite := (Set.finite_range (fun i:Bool=>G.sheet i r)).subset (by
    rintro _ ⟨t,rfl⟩
    refine ⟨G.side (c t),?_⟩
    change _=G.sheet _ (heightSegment _ r 1)
    simp [heightSegment])
  have sub := (isPreconnected_range v.continuous).isDiscrete_iff_subsingleton.mp finite.isDiscrete
  exact fun t=>sub (mem_range_self t) (mem_range_self 0)

end SpinTwoRealLines
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinTwoRealLines.local_square
