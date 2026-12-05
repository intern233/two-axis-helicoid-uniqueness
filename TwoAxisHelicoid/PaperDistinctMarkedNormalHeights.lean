import TwoAxisHelicoid.PaperLargeAreaManyComponents
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology
theorem distinct_marked_component_normal_heights {Y:Type*} [TopologicalSpace Y]
    (Z:Y→E3) (inj:Injective Z) (x n:E3) {δ:ℝ} (U V:Set Y)
    (mark:Y→Prop) (F:Finset (Set Y)) (pc:∀D∈F,∃p∈U,D=connectedComponentIn V p)
    (hit:∀p∈U,∃q∈connectedComponentIn V p,∃t:ℝ,|t|<δ ∧ Z q=x+t • n ∧ mark q):
    ∃T:Finset ℝ,T.card=F.card ∧ ∀t∈T,|t|<δ ∧ ∃q:Y, Z q=x+t • n ∧ mark q:=by
  classical
  have reps(D:{D//D∈F}):∃(p q:Y) (t:ℝ),D.val=connectedComponentIn V p ∧ q∈D.val ∧ |t|<δ ∧ Z q=x+t • n ∧ mark q:=by
    obtain ⟨p,hp,e⟩:=pc D.val D.property
    obtain ⟨q,hq,t,b,h,good⟩:=hit p hp
    exact ⟨p,q,t,e,e.symm ▸ hq,b,h,good⟩
  choose P Q H comp inD bd eq good using reps
  have one:Injective H:=by
    intro i j e
    have ij:Q i=Q j:=inj (by rw [eq i,eq j,e])
    have a:=connectedComponentIn_eq (comp i ▸ inD i:Q i∈connectedComponentIn V (P i))
    have b:=connectedComponentIn_eq (comp j ▸ inD j:Q j∈connectedComponentIn V (P j))
    apply Subtype.ext
    rw [comp i,comp j,a,b,ij]
  refine ⟨Finset.univ.image H,?_,?_⟩
  · rw [Finset.card_image_of_injective _ one,Finset.card_univ,Fintype.card_coe]
  · intro t ht
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp ht
    exact ⟨bd i,⟨Q i,eq i,good i⟩⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.distinct_marked_component_normal_heights
