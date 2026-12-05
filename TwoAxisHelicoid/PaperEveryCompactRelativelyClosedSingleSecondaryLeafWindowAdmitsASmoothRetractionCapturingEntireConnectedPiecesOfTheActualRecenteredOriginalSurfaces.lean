import TwoAxisHelicoid.PaperTheImageOfANegativeSecondaryMinimalCoverIsAnOpenPieceOfTheEntireSpatialMaterialTraceAndEveryInteriorBoundaryOffItsOwnLeafIsAnOriginalCurvatureOrAreaConcentration
import TwoAxisHelicoid.PaperSingleLeafCompactFillingRetraction
import TwoAxisHelicoid.PaperEveryPositiveActualLeafOfEveryConcentratingSecondaryZoomAtAFirstMergerWithoutAPositiveUnitSingularityIsProperlyEmbeddedInTheWholeOpenHalfspace
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold
open scoped Topology RealInnerProductSpace ContDiff Manifold
/-- Actual connected material pieces in a compact window on which this
leaf is relatively closed are captured by one true smooth retraction. -/
theorem SecondaryBlowdownAtlas.compact_relatively_closed_windows_of_a_spatially_open_embedded_secondary_leaf_retract_all_nearby_connected_compactly_confined_genuine_material
    {s:PaperSurface}{c:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}{S:Set E3}
    (A:SecondaryBlowdownAtlas s c b l S (secondaryMaterialTrace s c b l))
    {x:E3}(reg:x∈secondaryMaterialTrace s c b l\S)
    (emb:letI:=A.intrinsicLeafTopology reg;IsEmbedding (IntrinsicSecondaryLeaf.position (A:=A) (x:=x)))
    (near:∀y∈A.leaf x,A.leaf x∈𝓝[secondaryMaterialTrace s c b l] y)
    (K:Set E3) (ck:IsCompact K) (closedHere:K∩closure (A.leaf x)⊆A.leaf x) :
    letI:=A.intrinsicLeafTopology reg
    letI:=A.intrinsicLeafChartedSpace reg
    let X:=IntrinsicSecondaryLeaf.position (A:=A) (x:=x)
    ∃ (r:E3→IntrinsicSecondaryLeaf A x) (O U:Set E3),
      IsOpen O ∧ IsOpen U ∧ K∩A.leaf x⊆U ∧ U⊆O ∧
      ContMDiffOn 𝓘(ℝ,E3) 𝓘(ℝ,ℂ) ∞ r O ∧ (∀ p,X p∈O → r (X p)=p) ∧
      ∀ᶠ j in (l:Filter ℕ),∀ H:Set E3,IsPreconnected H → H⊆K →
        H⊆range (fun p:s.carrier=>coordinateToEuclidean (centeredCurvatureDilation s.position (c j) (b j) p)) → (H∩U).Nonempty → H⊆O := by
  let _:=A.intrinsicLeafTopology reg
  let _:=A.intrinsicLeafChartedSpace reg
  let _:=A.intrinsicLeaf_isManifold reg
  let _:Nonempty (IntrinsicSecondaryLeaf A x):=⟨⟨x,A.mem_leaf_self x⟩⟩
  let L:=secondaryMaterialTrace s c b l
  let X:=IntrinsicSecondaryLeaf.position (A:=A) (x:=x)
  have emb':IsEmbedding X:=emb
  have image:X '' (X ⁻¹' K)=K∩closure (A.leaf x):=by
    ext z
    constructor
    · rintro ⟨p,h,rfl⟩
      exact ⟨h,subset_closure p.mem_leaf⟩
    · intro h
      exact ⟨⟨z,closedHere h⟩,h.1,rfl⟩
  have core:IsCompact (X ⁻¹' K):=emb'.isCompact_iff.mpr (image ▸ ck.inter_right isClosed_closure)
  obtain ⟨sx,im⟩:=A.intrinsicLeaf_position_immersion reg
  obtain ⟨r,O,op,includes,sr,fix⟩:=DifferentialGeometry.Geometry.exists_smooth_neighborhood_retraction_of_isCompact sx emb im core
  let C:=K∩closure (A.leaf x)
  let D:=closure ((K∩L)\A.leaf x)
  have sep:Disjoint C D:=Set.disjoint_left.mpr (by
    intro y cy dy
    have yl:=closedHere cy
    obtain ⟨d,dp,inc⟩:=Metric.mem_nhdsWithin_iff.mp (near y yl)
    obtain ⟨v,hv,vd⟩:=Metric.mem_closure_iff.mp dy d dp
    exact hv.2 (inc ⟨mem_ball'.mpr vd,hv.1.2⟩))
  have outside (y:E3)(hy:y∉L):∃V∈𝓝 y,∀ᶠ i in (l:Filter ℕ),∀p:s.carrier,
      coordinateToEuclidean (centeredCurvatureDilation s.position (c i) (b i) p)∉V:=by
    change ¬∀V∈𝓝 y,∀ᶠ i in (l:Filter ℕ),(range (fun p=>coordinateToEuclidean (centeredCurvatureDilation s.position (c i) (b i) p))∩V).Nonempty at hy
    simp only [not_forall] at hy
    obtain ⟨V,vn,avoid⟩:=hy
    refine ⟨V,vn,?_⟩
    filter_upwards [l.eventually_not.mpr avoid] with i reject p pin
    exact reject ⟨_,mem_range_self p,pin⟩
  have union:K∩L⊆C∪D:=fun z h=>by
    by_cases zl:z∈A.leaf x
    · exact Or.inl ⟨h.1,subset_closure zl⟩
    · exact Or.inr (subset_closure ⟨h,zl⟩)
  have contained:C⊆O:=by
    change K∩closure (A.leaf x)⊆O
    rw [← image]
    exact includes
  obtain ⟨U,uo,ku,small,all⟩:=captured_connected_pieces_in_compact_window ck
    (ck.isClosed.inter isClosed_closure) isClosed_closure union sep op contained
    (fun j (p:s.carrier)=>coordinateToEuclidean (centeredCurvatureDilation s.position (c j) (b j) p)) outside
  exact ⟨r,O,U,op,uo,(fun v hv=>ku ⟨hv.1,subset_closure hv.2⟩),small,sr,fix,all⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SecondaryBlowdownAtlas.compact_relatively_closed_windows_of_a_spatially_open_embedded_secondary_leaf_retract_all_nearby_connected_compactly_confined_genuine_material
