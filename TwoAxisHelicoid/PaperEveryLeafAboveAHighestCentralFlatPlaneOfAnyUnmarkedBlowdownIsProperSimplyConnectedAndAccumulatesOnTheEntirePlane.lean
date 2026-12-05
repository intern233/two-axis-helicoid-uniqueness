import TwoAxisHelicoid.PaperAOneSidedGenuineLeafClosedInItsOpenHalfspaceFillsEveryContactPlaneAcrossArbitraryCountableSingularSlices
import TwoAxisHelicoid.PaperAnOmittedPhysicalConeOfAnUnmarkedOriginalSurfaceOrientsAllTrueBlowdownPlanesAndExcludesPositiveSingularOrDoubleLevels
import TwoAxisHelicoid.PaperARegularLeafOfConstantPhysicalHeightFillsItsCompleteAffinePlaneAcrossAnyCountableSingularSlice
import TwoAxisHelicoid.PaperSingleLeafIntrinsicSimplyConnected
import TwoAxisHelicoid.PaperHalfspaceLeafProperAndEnds
import TwoAxisHelicoid.PaperOpenHalfspaceLeafHeightRange
import TwoAxisHelicoid.PaperSingleHalfspaceLeafOfNonconstantHeight
import TwoAxisHelicoid.PaperCoordinateOffPlaneSingleGeometry

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace Manifold

/-- If the central plane is the highest genuine flat level, every leaf
above it is simply connected, proper in that open halfspace and realizes
all positive heights. Even when the core is accompanied by other genuine
singularities its closure contains the entire central plane. -/
theorem each_leaf_above_a_highest_central_flat_plane_of_an_unmarked_original_blowdown_is_simply_connected_proper_and_meets_every_positive_height
    (s:PaperSurface) 
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    (shrinks:Tendsto a atTop (𝓝 0)) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ x∈L,∀ V∈𝓝 x,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ x∉L,∃ V∈𝓝 x,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    {n:E3} (central:IsFlatBlowdownPlane A n 0)
    (top:∀c>0,¬IsFlatBlowdownPlane A n c) {x:E3} (member:x∈L) (xp:0 < inner ℝ x n) :
    ∃reg:x∈L\S,
      (∀y∈A.leaf x,0 < inner ℝ y n) ∧ {y:E3|inner ℝ y n=0} ⊆ closure (A.leaf x) ∧
      (∀t>0,∃y∈A.leaf x,inner ℝ y n=t) ∧
      (letI:=A.intrinsicLeafTopology reg
       SimplyConnectedSpace (IntrinsicBlowdownLeaf A x) ∧
       ∃hp:∀q:IntrinsicBlowdownLeaf A x,0 < inner ℝ q.position n,
         IsClosedEmbedding (({y:E3|0 < inner ℝ y n}:Set E3).codRestrict
           (IntrinsicBlowdownLeaf.position (A:=A) (x:=x)) hp) ∧
         IsProperMap (({y:E3|0 < inner ℝ y n}:Set E3).codRestrict
           (IntrinsicBlowdownLeaf.position (A:=A) (x:=x)) hp)) := by
  have raw : IsEmbeddedMinimalPuncturedTorus s.image := ⟨s,rfl⟩
  obtain ⟨N,normal⟩ := raw_punctured_torus_has_geometric_unit_normal raw
  let N' := N ∘ coordinateToEuclidean ∘ s.position
  obtain ⟨nc,un,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  have nos {y:E3} (yp:0 < inner ℝ y n) : y∉S := by
    intro ys
    have nz : y≠0 := by intro e;rw [e,inner_zero_left] at yp;exact yp.false
    exact top _ yp (a_known_affine_flat_plane_forces_the_entire_parallel_level_at_every_nonzero_singularity
      s finer shrinks A blowup regular hits outside A.closedL central y ys nz)
  have nod {y:E3} (yp:0 < inner ℝ y n) : ¬HasDoubleNormalSheets s N' a l S L y := fun ds=>
    top _ yp (a_known_affine_flat_plane_forces_the_entire_parallel_level_at_every_regular_double_sheet
      s finer shrinks A blowup regular hits outside nc un orth central ds)
  have reg : x∈L\S := ⟨member,nos xp⟩
  have pos := regular_leaf_strictly_above_flat_plane A central reg xp
  have single (y:E3) (hy:y∈A.leaf x) := nod (pos y hy)
  have closed (y:E3) (yc:y∈closure (A.leaf x)) (yp:0 < inner ℝ y n) : y∈A.leaf x := by
    have eq := single_sheet_leaf_closed_in_regular_open_set finer A regular hits outside nc un orth
      (show IsOpen {z:E3|0 < inner ℝ z n} from isOpen_lt continuous_const (continuous_id.inner continuous_const))
      (fun _ hyp=>nos hyp) (fun _ hh=>nod hh.2) (show x∈L∩{q:E3|0 < inner ℝ q n} from ⟨member,xp⟩)
    exact (eq ▸ (show y∈closure (A.leaf x)∩{q:E3|0 < inner ℝ q n} from ⟨yc,yp⟩)).1
  have vary : ∃v∈A.leaf x,inner ℝ v n≠ inner ℝ x n := by
    by_contra! flat
    have count : (S∩{y:E3|inner ℝ y n=inner ℝ x n}).Countable :=
      countable_empty.mono (by intro y hy;exact (nos (hy.2 ▸ xp) hy.1).elim)
    exact top _ xp (an_entire_constant_height_leaf_with_a_countable_singular_slice_gives_a_genuine_flat_blowdown_plane
      s finer A blowup regular hits outside reg central.1 flat count)
  obtain ⟨p,pc,_,off⟩ := A.single_halfspace_leaf_of_nonconstant_height_has_nonzero_boundary finer reg
    (fun v hv=>regular v hv.2) hits N' nc un orth single n central.1
    (fun hz=>by simpa using pos 0 hz) (fun v hv=>(pos v hv).le) vary
  have side : closure (A.leaf x) ⊆ {y:E3|0 ≤ inner ℝ y n} := closure_minimal
    (fun v hv=>(pos v hv).le) (isClosed_le continuous_const (continuous_id.inner continuous_const))
  have atp : inner ℝ p n=0 := le_antisymm (not_lt.mp (fun h=>off (closed p pc h))) (side pc)
  have count := flat_plane_singular_countable paper_unconditional_one_sided_disk_estimate
    s a shrinks finer A blowup regular hits outside central
  have entire := A.a_strictly_one_sided_relatively_closed_leaf_accumulates_on_its_entire_affine_contact_plane_of_countable_singular_slice
    s finer regular hits outside reg central.1 pos closed (by rwa [inter_comm]) ⟨p,pc,atp⟩
  let _:=A.intrinsicLeafTopology reg
  let X := IntrinsicBlowdownLeaf.position (A:=A) (x:=x)
  have imageX : range X=A.leaf x := by
    ext y;exact ⟨fun ⟨q,eq⟩=>eq ▸ q.mem_leaf,fun hy=>⟨⟨y,hy⟩,rfl⟩⟩
  have emb := A.single_leaf_position_isEmbedding finer reg (fun v hv=>regular v hv.2) hits N' nc un orth single
  have hp (q:IntrinsicBlowdownLeaf A x) := pos _ q.mem_leaf
  have out := strict_halfspace_embedding_closure_and_properness (X:=X) emb n central.1 hp
    (by simpa only [imageX] using closed) (by simpa only [imageX] using entire)
  exact ⟨reg,pos,entire,A.proper_open_halfspace_leaf_realizes_positive_heights reg n central.1 pos
    (entire (by simp)) out.2.2.1,
    A.one_sided_single_leaf_intrinsically_simply_connected finer reg regular hits outside N' nc un orth
      single A.positive shrinks n central.1 pos closed,hp,out.2.1,out.2.2.1⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.each_leaf_above_a_highest_central_flat_plane_of_an_unmarked_original_blowdown_is_simply_connected_proper_and_meets_every_positive_height
