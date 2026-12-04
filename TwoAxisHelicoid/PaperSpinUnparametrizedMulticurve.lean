import TwoAxisHelicoid.PaperSpinUnparametrizedCircle
import TwoAxisHelicoid.PaperSpinRealizedComponents
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Bundle
open scoped Topology ContDiff Manifold
variable {Y:Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

omit [IsManifold 𝓘(ℂ) ω Y] in
theorem spin_connected_circle_in_finite_union {J:Type} [Finite J] (v:J→SpinEmbeddedCircle Y)
    (apart:spinEmbeddedFamilyApart v) (u:SpinEmbeddedCircle Y) (cover:range u.curve.map⊆⋃ j,range (v j).curve.map) :
    ∃j,range u.curve.map⊆range (v j).curve.map := by
  let x:=u.curve.map 0
  obtain ⟨j,hit⟩:=mem_iUnion.mp (cover (mem_range_self (0:OrientationCircle)))
  let L:=⋃ k:{i:J // i≠j},range (v k.val).curve.map
  have dis:Disjoint (range (v j).curve.map) L := by
    apply disjoint_left.mpr
    intro p pj plo
    obtain ⟨k,pk⟩:=mem_iUnion.mp plo
    exact disjoint_left.mp (apart k.property.symm) pj pk
  have all:range u.curve.map⊆range (v j).curve.map ∪ L := by
    intro p pu
    obtain ⟨k,pk⟩:=mem_iUnion.mp (cover pu)
    by_cases eq:k=j
    · exact Or.inl (eq ▸ pk)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨k,eq⟩,pk⟩)
  have closed (i:J):IsClosed (range (v i).curve.map) := (isCompact_range (v i).curve.map.continuous).isClosed
  exact ⟨j,(spin_circle_connected_split u (closed j) (isClosed_iUnion_of_finite (fun k:{i:J // i≠j}=>closed k.val)) dis all).resolve_right
    (fun bad=>disjoint_left.mp dis hit (bad (mem_range_self (0:OrientationCircle))))⟩

omit [IsManifold 𝓘(ℂ) ω Y] in
theorem spin_multicurve_component_equivalence {I J:Type} [Finite I] [Finite J]
    (u:I→SpinEmbeddedCircle Y) (v:J→SpinEmbeddedCircle Y) (au:spinEmbeddedFamilyApart u) (av:spinEmbeddedFamilyApart v)
    (same:(⋃i,range (u i).curve.map)=⋃j,range (v j).curve.map) :
    ∃ e:I≃J,∀i,range (u i).curve.map=range (v (e i)).curve.map := by
  choose f hf using fun i=>spin_connected_circle_in_finite_union v av (u i) (fun _ m=>same ▸ mem_iUnion.mpr ⟨i,m⟩)
  choose g hg using fun j=>spin_connected_circle_in_finite_union u au (v j) (fun _ m=>same.symm ▸ mem_iUnion.mpr ⟨j,m⟩)
  have gf(i:I):g (f i)=i := by
    by_contra ne
    exact disjoint_left.mp (au ne) (hg _ (hf i (mem_range_self (0:OrientationCircle)))) (mem_range_self (0:OrientationCircle))
  have fg(j:J):f (g j)=j := by
    by_contra ne
    exact disjoint_left.mp (av ne) (hf _ (hg j (mem_range_self (0:OrientationCircle)))) (mem_range_self (0:OrientationCircle))
  refine ⟨⟨f,g,gf,fg⟩,fun i=>Subset.antisymm (hf i) ?_⟩
  change range (v (f i)).curve.map⊆range (u i).curve.map
  simpa only [gf] using hg (f i)

variable (E : Y → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ:Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y)) (sq:IsSurfaceSpinSquare E μ)

theorem spin_realized_total_unique {A:Set Y} {x y:ZMod 2} (hx:spinRealizedOn E μ sq A x) (hy:spinRealizedOn E μ sq A y) : x=y := by
  obtain ⟨I,ii,u,au,cu,su⟩:=hx
  obtain ⟨J,jj,v,av,cv,sv⟩:=hy
  obtain ⟨e,eq⟩:=spin_multicurve_component_equivalence u v au av (cu.trans cv.symm)
  rw [←su,←sv]
  exact Fintype.sum_equiv e _ _ (fun i=>spin_embedded_value_of_same_range E μ sq _ _ (eq i))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_realized_total_unique
