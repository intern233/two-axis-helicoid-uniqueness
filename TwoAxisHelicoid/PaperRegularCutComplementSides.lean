import TwoAxisHelicoid.PaperConnectedInteriorOfRegularClosedPatch
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology
theorem regular_cut_has_regular_opposite_side {M:Type*} [TopologicalSpace M] [LocallyConnectedSpace M]
    {C:Set M} (op:IsOpen C) (outside:IsPreconnected Cᶜ)
    (reg:∀x∈frontier C,∃e:OpenPartialHomeomorph M (ℝ×ℝ),x∈e.source ∧ e.IsImage C (Iio 0 ×ˢ univ)):
    let V:=(closure C)ᶜ
    closure V=Cᶜ ∧ frontier V=frontier C ∧ IsPreconnected V ∧
    ∀x∈frontier V,∃e:OpenPartialHomeomorph M (ℝ×ℝ),x∈e.source ∧ e.IsImage V (Iio 0 ×ˢ univ):=by
  intro V
  have cl₀:closure (Iio (0:ℝ) ×ˢ (univ:Set ℝ))=Iic 0 ×ˢ univ:=by rw [closure_prod_eq,closure_Iio,closure_univ]
  have int₀:interior (Iic (0:ℝ) ×ˢ (univ:Set ℝ))=Iio 0 ×ˢ univ:=by rw [interior_prod_eq,interior_Iic,interior_univ]
  have creg:interior (closure C)=C:=by
    apply subset_antisymm _ (op.subset_interior_iff.mpr subset_closure)
    intro x hx
    by_contra bad
    obtain ⟨e,xe,s⟩:=reg x ⟨interior_subset hx,fun hi=>bad (interior_subset hi)⟩
    have si:=s.closure.interior
    rw [cl₀,int₀] at si
    exact bad ((s xe).mp ((si xe).mpr hx))
  have vcl:closure V=Cᶜ:=by rw [show V=(closure C)ᶜ from rfl,closure_compl,creg]
  have vop:IsOpen V:=isClosed_closure.isOpen_compl
  have edge:frontier V=frontier C:=by
    rw [frontier,frontier,vop.interior_eq,op.interior_eq,vcl]
    ext x
    change (x∉C ∧ ¬ x∉closure C)↔(x∈closure C ∧ x∉C)
    simp only [not_not,and_comm]
  have sides(x:M)(ed:x∈frontier V):∃e:OpenPartialHomeomorph M (ℝ×ℝ),x∈e.source ∧ e.IsImage V (Iio 0 ×ˢ univ):=by
    obtain ⟨e,xe,s⟩:=reg x (edge ▸ ed)
    let H:ℝ×ℝ≃ₜℝ×ℝ:=(Homeomorph.neg ℝ).prodCongr (Homeomorph.refl ℝ)
    let d:=e.trans H.toOpenPartialHomeomorph
    refine ⟨d,⟨xe,trivial⟩,?_⟩
    intro y hy
    have closed:=s.closure
    rw [cl₀] at closed
    have l:=closed hy.1
    change ((e y).1≤0 ∧ (e y).2∈(univ:Set ℝ))↔y∈closure C at l
    change (-(e y).1<0 ∧ True)↔y∉closure C
    simp only [and_true,neg_lt_zero]
    simpa only [mem_univ,and_true,not_le] using l.not
  refine ⟨vcl,edge,?_,sides⟩
  apply preconnected_of_local_sides_and_preconnected_closure (vcl.symm ▸ outside)
  intro x hx
  by_cases inV:x∈V
  · let O:=connectedComponentIn V x
    have sub:O⊆V:=connectedComponentIn_subset _ _
    exact ⟨O,vop.connectedComponentIn,mem_connectedComponentIn inV,by rw [inter_eq_left.mpr sub];exact isPreconnected_connectedComponentIn⟩
  · obtain ⟨e,xe,s⟩:=sides x ⟨hx,fun hi=>inV (interior_subset hi)⟩
    obtain ⟨O,oo,xo,_,connected⟩:=boundary_half_plane_has_connected_sides e xe s isOpen_univ (mem_univ x)
    exact ⟨O,oo,xo,connected⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.regular_cut_has_regular_opposite_side

