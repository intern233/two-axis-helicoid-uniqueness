import TwoAxisHelicoid.PaperEveryOneSidedNonzeroSingularEndpointForcesAnEntireOpenSlabOfRegularSingleSheetsMeetingEveryNearbyHeight
import TwoAxisHelicoid.PaperTrueSingleLeafSlicesEscapingArbitrarySingularHeights
import TwoAxisHelicoid.PaperDoubleNormalConstantOnLeaf
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- In each adjoining horizontal slice of a one-sided singular endpoint
there is a connected section of one actual single leaf, starting inside any
specified ball about that endpoint and reaching every larger sphere. -/
theorem any_true_one_sided_singular_endpoint_of_an_arbitrary_original_surface_forces_unbounded_connected_single_leaf_sections_through_every_adjacent_height
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)

    {N:s.carrier→E3}(nc:Continuous N)(unit:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    {o n:E3}(so:o∈S)(nz:o≠0)(flat:IsFlatBlowdownPlane A n (inner ℝ o n))
    {r:ℝ}(rp:0<r)(terminal:∀w∈S,dist w o<r → inner ℝ w n≤ inner ℝ o n)
    {R:ℝ}(Rp:0<R):
    ∃δ>0,∀t∈Ioo (inner ℝ o n) (inner ℝ o n+δ),∃y∈L \ S,dist y o<R ∧ inner ℝ y n=t ∧
      (∀z∈A.leaf y,¬HasDoubleNormalSheets s N a l S L z) ∧
      ∃U:Set E3,IsConnected U ∧ y∈U ∧ U⊆A.leaf y∩{w|inner ℝ w n=t} ∧
        ∀T:ℝ,‖y‖≤T → ∃w∈U,‖w‖=T := by
  obtain ⟨δ,dp,slab⟩:=a_one_sided_singular_endpoint_of_any_original_blowdown_forces_a_nonempty_open_slab_of_regular_single_sheets_with_material_at_every_intermediate_height
    s finer sh A blow regular hits outside nc unit orth so nz flat rp terminal Rp
  have planes(w:E3)(dw:HasDoubleNormalSheets s N a l S L w):A.leaf w={z:E3|inner ℝ z n=inner ℝ w n}\S:=by
    have fw:=a_known_affine_flat_plane_forces_the_entire_parallel_level_at_every_regular_double_sheet
      s finer sh A blow regular hits outside nc unit orth flat dw
    have cnt:=flat_plane_singular_countable paper_unconditional_one_sided_disk_estimate s a sh finer A blow regular hits outside fw
    exact raw_single_flat_leaf_fills_plane_of_preconnected finer A regular hits outside dw.1 fw.1
      (fw.2.2.2 w dw.1 rfl) (isPathConnected_plane_sdiff_of_countable_slice fw.1 cnt).isConnected.isPreconnected
  refine ⟨δ,dp,?_⟩
  intro t ht
  obtain ⟨_,none,once,y,yr,near,yt⟩:=slab t ht
  have single(z:E3)(zy:z∈A.leaf y):¬HasDoubleNormalSheets s N a l S L z:=fun d=>once y yt
    ((A.double_sheet_equiv_throughout_actual_leaf nc unit orth finer regular hits outside zy).mpr d)
  let _ := (A.removableLeafChartCore finer regular yr).toTopologicalSpace
  let _ := (A.removableLeafChartCore finer regular yr).toChartedSpace
  let _ := A.removableLeaf_isManifold finer regular yr
  let X:=@RemovableLeafPoint.position (A.leaf y) S
  let p:RemovableLeafPoint (A.leaf y) S:=⟨y,Or.inl (A.mem_leaf_self y)⟩
  let K:=connectedComponentIn {q:RemovableLeafPoint (A.leaf y) S|inner ℝ q.position n=inner ℝ p.position n} p
  have pk:p∈K:=mem_connectedComponentIn (show inner ℝ p.position n=inner ℝ p.position n from rfl)
  have cx:Continuous X:=(A.removableLeaf_position_immersion finer regular yr).1.continuous
  have reach:=A.single_filled_slice_missing_singularities_reaches_every_exterior_sphere finer regular hits outside yr N nc unit orth single sh n planes p
    (fun w sw wh=>none w sw (wh.trans yt))
  have kc:IsConnected K:=⟨⟨p,pk⟩,isPreconnected_connectedComponentIn⟩
  refine ⟨y,yr,near,yt,single,X '' K,kc.image X cx.continuousOn,
    ⟨p,pk,rfl⟩,?_,?_⟩
  · rintro _ ⟨q,qk,rfl⟩
    have eq:inner ℝ q.position n=t:=(connectedComponentIn_subset _ _ qk).trans yt
    refine ⟨q.lies.resolve_right (fun bad=>none _ bad.1 eq),eq⟩
  · intro T big
    obtain ⟨q,qk,qr⟩:=reach T big
    exact ⟨X q,⟨q,qk,rfl⟩,qr⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.any_true_one_sided_singular_endpoint_of_an_arbitrary_original_surface_forces_unbounded_connected_single_leaf_sections_through_every_adjacent_height
