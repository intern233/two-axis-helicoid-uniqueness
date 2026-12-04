import TwoAxisHelicoid.PaperSpinExtremumLocalParity
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Bundle
open scoped Topology ContDiff Manifold BigOperators
variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable (E : Y → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y)) (sq : IsSurfaceSpinSquare E μ)

def spinRealizedOn (A:Set Y) (z:ZMod 2) : Prop :=
  ∃ (J:Type) (_:Fintype J) (u:J→SpinEmbeddedCircle Y), spinEmbeddedFamilyApart u ∧
    (⋃ j,range (u j).curve.map)=A ∧ spinEmbeddedTotalValue E μ sq u=z

theorem spin_realized_disjoint_union {A B:Set Y} (sep:Disjoint A B) {x y:ZMod 2}
    (ha:spinRealizedOn E μ sq A x) (hb:spinRealizedOn E μ sq B y) : spinRealizedOn E μ sq (A ∪ B) (x+y) := by
  obtain ⟨I,ifin,u,au,cu,su⟩ := ha
  obtain ⟨J,jfin,v,av,cv,sv⟩ := hb
  let w:I⊕J→SpinEmbeddedCircle Y := Sum.elim u v
  have sepUV (i:I) (j:J) : Disjoint (range (u i).curve.map) (range (v j).curve.map) :=
    sep.mono (fun _ hp=>cu ▸ mem_iUnion.mpr ⟨i,hp⟩) (fun _ hp=>cv ▸ mem_iUnion.mpr ⟨j,hp⟩)
  refine ⟨I⊕J,inferInstance,w,?_,?_,?_⟩
  · intro i j ne
    rcases i with i|i <;> rcases j with j|j
    · exact au (fun eq=>ne (congrArg Sum.inl eq))
    · exact sepUV i j
    · exact (sepUV j i).symm
    · exact av (fun eq=>ne (congrArg Sum.inr eq))
  · ext p
    simp only [←cu,←cv,mem_iUnion,mem_union,Sum.exists,w,Sum.elim_inl,Sum.elim_inr]
  · simp only [spinEmbeddedTotalValue,w,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr] at su sv ⊢
    rw [su,sv]

theorem spin_realized_single (u:SpinEmbeddedCircle Y) :
    spinRealizedOn E μ sq (range u.curve.map) (u.curve.spinValue E μ sq) := by
  refine ⟨Unit,inferInstance,fun _=>u,fun i j ne=>False.elim (ne (Subsingleton.elim i j)),?_,?_⟩
  · ext p;exact ⟨fun h=>(mem_iUnion.mp h).choose_spec,fun h=>mem_iUnion.mpr ⟨(),h⟩⟩
  · simp [spinEmbeddedTotalValue]

omit [IsManifold 𝓘(ℂ) ω Y] in
theorem spin_circle_connected_split (u:SpinEmbeddedCircle Y) {A B:Set Y} (ac:IsClosed A) (bc:IsClosed B)
    (sep:Disjoint A B) (cover:range u.curve.map⊆A ∪ B) : range u.curve.map⊆A ∨ range u.curve.map⊆B := by
  by_contra! n
  obtain ⟨p,hp,pa⟩ := not_subset.mp n.1
  obtain ⟨q,hq,qb⟩ := not_subset.mp n.2
  have con:=isPreconnected_range u.curve.map.continuous
  obtain ⟨_,_,a,b⟩ := isPreconnected_closed_iff.mp con A B ac bc cover ⟨q,hq,(cover hq).resolve_right qb⟩ ⟨p,hp,(cover hp).resolve_left pa⟩
  exact disjoint_left.mp sep a b

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_realized_disjoint_union
#print axioms TwoAxisHelicoid.Paper.spin_circle_connected_split
