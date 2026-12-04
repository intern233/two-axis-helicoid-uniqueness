import TwoAxisHelicoid.PaperSpinRealizedComponents
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Bundle
open scoped Topology ContDiff Manifold BigOperators
variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable (E : Y → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y)) (sq : IsSurfaceSpinSquare E μ)

theorem spin_realized_restrict_zero_region {K L S:Set Y} (kc:IsClosed K) (lc:IsClosed L)
    (sep:Disjoint K L) (inside:S⊆K ∪ L)
    (vanish:∀u:SpinEmbeddedCircle Y,range u.curve.map⊆L→u.curve.spinValue E μ sq=0)
    {z:ZMod 2} (h:spinRealizedOn E μ sq S z) : spinRealizedOn E μ sq (K∩S) z := by
  classical
  obtain ⟨J,inst,u,apart,cover,sv⟩ := h
  let P (j:J):=range (u j).curve.map ⊆ K
  have inS (j:J) : range (u j).curve.map ⊆ S := fun _ m=>cover ▸ mem_iUnion.mpr ⟨j,m⟩
  have other {j:J} (n:¬P j) : range (u j).curve.map⊆L :=
    (spin_circle_connected_split (u j) kc lc sep ((inS j).trans inside)).resolve_left n
  refine ⟨{j // P j},inferInstance,fun j=>u j.val,fun i j ne=>apart (ne ∘ Subtype.ext),?_,?_⟩
  · ext y
    constructor
    · intro hy
      obtain ⟨j,m⟩ := mem_iUnion.mp hy
      exact ⟨j.property m,inS j m⟩
    · rintro ⟨yk,ys⟩
      obtain ⟨j,m⟩:=mem_iUnion.mp (cover.symm ▸ ys)
      have pj:P j := by by_contra n;exact disjoint_left.mp sep yk (other n m)
      exact mem_iUnion.mpr ⟨⟨j,pj⟩,m⟩
  · let g (j:J):=(u j).curve.spinValue E μ sq
    have h0:(∑ j:{j // ¬P j},g j.val)=0 := Finset.sum_eq_zero fun j _ => vanish (u j) (other j.property)
    have parts:= Fintype.sum_subtype_add_sum_subtype P g
    rw [h0,add_zero] at parts
    exact parts.trans sv

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_realized_restrict_zero_region
