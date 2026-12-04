import TwoAxisHelicoid.PaperSpinMarkingByClosedPieces
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology
open scoped ContDiff Manifold
local notation "Rp" => 𝓘(ℝ,ℂ)
variable {Y Z H:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [TopologicalSpace Z] [ChartedSpace ℂ Z]

theorem spin_mark_finite_star [Finite H] [CompactSpace Y] [T2Space Z]
    (A:Set Y) (P:H→Set Y) (B:Set Z) (Q:H→Set Z) (c:PartialDiffeomorph Rp Rp Y Z ∞) (d:H→PartialDiffeomorph Rp Rp Y Z ∞)
    (ac:IsClosed A) (pc:∀h,IsClosed (P h)) (asrc:A⊆c.source) (psrc:∀h,P h⊆(d h).source)
    (cover:∀x,x∈A ∨ ∃h,x∈P h) (onto:∀z,z∈B ∨ ∃h,z∈Q h)
    (cb:c '' A=B) (db:∀h,d h '' P h=Q h)
    (dis:∀i j,i≠j→Disjoint (P i) (P j)) (dis':∀i j,i≠j→Disjoint (Q i) (Q j))
    (germs:∀h,∀x∈A∩P h,(c:Y→Z)=ᶠ[𝓝 x] d h) (rims:∀h,c '' (A∩P h)=B∩Q h):Nonempty (Y≃ₘ^∞⟮Rp,Rp⟯Z):=by
  let sets {X:Type} (S:Set X) (T:H→Set X):Option H→Set X:=Option.elim' S T
  let D:Option H→PartialDiffeomorph Rp Rp Y Z ∞:=Option.elim' c d
  have srcCover {X:Type} {S:Set X} {T:H→Set X} (cv:∀x,x∈S ∨ ∃h,x∈T h) (x:X):∃i,x∈sets S T i:=by
    rcases cv x with a|⟨j,b⟩
    · exact ⟨none,a⟩
    · exact ⟨some j,b⟩
  have comp (i j:Option H) (x:Y) (hx:x∈sets A P i∩sets A P j):(D i:Y→Z)=ᶠ[𝓝 x] D j:=by
    cases i <;> cases j
    · rfl
    · exact germs _ x hx
    · exact (germs _ x ⟨hx.2,hx.1⟩).symm
    · rename_i h k
      by_cases e:h=k
      · subst k;rfl
      · exact False.elim (Set.disjoint_left.mp (dis h k e) hx.1 hx.2)
  have hits (i j:Option H):sets B Q i∩sets B Q j⊆D i '' (sets A P i∩sets A P j):=by
    cases i <;> cases j
    · change B∩B⊆c '' (A∩A);rw [inter_self,inter_self,cb]
    · rename_i h;exact (rims h).symm.subset
    · rename_i h
      change Q h∩B⊆d h '' (P h∩A)
      intro z hz
      obtain ⟨x,hx,e⟩:=(rims h).symm.subset ⟨hz.2,hz.1⟩
      exact ⟨x,⟨hx.2,hx.1⟩,((germs h x hx).self_of_nhds).symm.trans e⟩
    · rename_i h k
      by_cases e:h=k
      · subst k;change Q h∩Q h⊆d h '' (P h∩P h);rw [inter_self,inter_self,db]
      · exact fun z hz=>False.elim (Set.disjoint_left.mp (dis' h k e) hz.1 hz.2)
  obtain ⟨F,_⟩:=spin_diffeomorphism_of_finite_closed_pieces (sets A P) (sets B Q) D
    (fun i=>by cases i with | none=>exact ac | some h=>exact pc h)
    (fun i=>by cases i with | none=>exact asrc | some h=>exact psrc h)
    (srcCover cover) (srcCover onto) (fun i=>by cases i with | none=>exact cb | some h=>exact db h) comp hits
  exact ⟨F⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_mark_finite_star
