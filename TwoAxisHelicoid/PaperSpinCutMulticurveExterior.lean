import TwoAxisHelicoid.PaperSpinPairedCircleCuts
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric Function
open scoped Topology ContDiff Manifold
variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]

def spinUntouchedSupport {J:Type} (u:J→SpinEmbeddedCircle Y) (j:Bool→J):Set Y:=
  ⋃k:{k:J // k≠j false ∧ k≠j true},range (u k.val).curve.map

theorem spin_remove_two_arm_components {J:Type} (u:J→SpinEmbeddedCircle Y) (j:Bool→J) (apart:spinEmbeddedFamilyApart u)
    (F S E₀ E₁:Set Y) (cover:(⋃k,range (u k).curve.map)=F)
    (inside:F∩S⊆range (u (j false)).curve.map ∪ range (u (j true)).curve.map)
    (cut:(range (u (j false)).curve.map ∪ range (u (j true)).curve.map) \ (F∩S)=E₀∪E₁):
    F \ S=spinUntouchedSupport u j ∪ (E₀ ∪ E₁) ∧ Disjoint (spinUntouchedSupport u j) (E₀ ∪ E₁) := by
  let A:=range (u (j false)).curve.map ∪ range (u (j true)).curve.map
  let T:=spinUntouchedSupport u j
  have within (k:J):range (u k).curve.map⊆F:=cover ▸ subset_iUnion (fun k=>range (u k).curve.map) k
  have all:T∪A=F:=by
    apply Subset.antisymm
    · rintro x (xt|xa)
      · obtain ⟨k,hk⟩:=mem_iUnion.mp xt;exact within _ hk
      · exact xa.elim (fun hl=>within _ hl) (fun hr=>within _ hr)
    · intro x hx
      obtain ⟨k,hk⟩:=mem_iUnion.mp (cover.symm.subset hx)
      by_cases left:k=j false
      · exact Or.inr (Or.inl (left ▸ hk))
      by_cases right:k=j true
      · exact Or.inr (Or.inr (right ▸ hk))
      exact Or.inl (mem_iUnion.mpr ⟨⟨k,left,right⟩,hk⟩)
  have dis:Disjoint T A := by
    apply disjoint_left.mpr
    intro x ht ax
    obtain ⟨k,hk⟩:=mem_iUnion.mp ht
    exact ax.elim (fun hl=>disjoint_left.mp (apart k.property.1) hk hl) (fun hr=>disjoint_left.mp (apart k.property.2) hk hr)
  have sub:E₀∪E₁⊆A:=cut ▸ sdiff_subset
  refine ⟨?_,dis.mono_right sub⟩
  rw [←cut]
  ext x
  constructor
  · rintro ⟨hx,sx⟩
    rcases all.symm.subset hx with ht|ha
    · exact Or.inl ht
    · exact Or.inr ⟨ha,fun both=>sx both.2⟩
  · rintro (ht|⟨ha,no⟩)
    · have xf:=all.subset (Or.inl ht)
      exact ⟨xf,fun xs=>disjoint_left.mp dis ht (inside ⟨xf,xs⟩)⟩
    · have xf:=all.subset (Or.inr ha)
      exact ⟨xf,fun xs=>no ⟨xf,xs⟩⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_remove_two_arm_components
