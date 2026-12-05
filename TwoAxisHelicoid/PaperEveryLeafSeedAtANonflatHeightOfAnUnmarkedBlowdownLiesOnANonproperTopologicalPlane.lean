import TwoAxisHelicoid.PaperEveryFiniteHeightGapAboveANonzeroSingularEndpointContainsEntireOutwardLogarithmicSingleLeafSheets
import TwoAxisHelicoid.PaperTrueSingleBlowdownLeavesRelativelyClosedInsideASlabOfAllowedHeightsAreSimplyConnected
import TwoAxisHelicoid.PaperHyperbolicPlaneChartForSimplyConnectedHeightGaps
import TwoAxisHelicoid.PaperSingleHalfspaceLeafOfNonconstantHeight
import TwoAxisHelicoid.PaperARegularLeafOfConstantPhysicalHeightFillsItsCompleteAffinePlaneAcrossAnyCountableSingularSlice
import TwoAxisHelicoid.TwoAxisHalfspaceSingleSheetExclusion

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace Manifold
open scoped Topology RealInnerProductSpace

/-- The actual leaf through any nonplanar height of any original blowdown
is a topological plane. Its spatial closure contains a point outside it. -/
theorem every_point_at_a_nonflat_height_of_an_actual_blowdown_lies_in_a_single_topological_plane_with_nonclosed_physical_image
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    (N:s.carrier→E3)(nc:Continuous N)(unit:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    {n y:E3}(fc:IsFlatBlowdownPlane A n 0)(yr:y∈L \ S)(gap:¬IsFlatBlowdownPlane A n (inner ℝ y n)):
    (∀z∈A.leaf y,¬HasDoubleNormalSheets s N a l S L z) ∧
      (∃z∈closure (A.leaf y),z≠0 ∧ z∉A.leaf y) ∧
      (letI:=A.intrinsicLeafTopology yr; Nonempty (ℂ≃ₜ IntrinsicBlowdownLeaf A y)) := by
  let J:={c:ℝ|IsFlatBlowdownPlane A n c}
  let U:={z:E3|inner ℝ z n∉J}
  have jc:IsClosed J:=the_heights_of_the_actual_flat_planes_of_a_true_original_blowdown_form_a_closed_subset_of_the_real_line s finer sh A blow regular hits outside fc.1
  have uo:IsOpen U:=jc.isOpen_compl.preimage (continuous_id.inner continuous_const)
  have ns(z:E3)(zz:z∈U):z∉S:=by
    intro sz
    by_cases eq:z=0
    · exact zz (show IsFlatBlowdownPlane A n (inner ℝ z n) from by simpa only [eq,inner_zero_left] using fc)
    exact zz (a_known_affine_flat_plane_forces_the_entire_parallel_level_at_every_nonzero_singularity
      s finer sh A blow regular hits outside A.closedL fc z sz eq)
  have nd(z:E3)(zz:z∈U):¬HasDoubleNormalSheets s N a l S L z:=fun d=>zz
    (a_known_affine_flat_plane_forces_the_entire_parallel_level_at_every_regular_double_sheet s finer sh A blow regular hits outside nc unit orth fc d)
  have all(z:E3)(zy:z∈A.leaf y):z∈U:=by
    intro eq
    have hne:inner ℝ y n≠ inner ℝ z n:=fun e=>gap (e ▸ eq)
    rcases a_genuine_flat_plane_preserves_every_strict_height_order_on_an_actual_leaf s finer sh A blow regular hits outside eq yr hne with plus|minus
    · exact (plus z zy).false
    · exact (minus z zy).false
  have single(z:E3)(zy:z∈A.leaf y):¬HasDoubleNormalSheets s N a l S L z:=nd _ (all _ zy)
  have close:=single_sheet_leaf_closed_in_regular_open_set finer A regular hits outside nc unit orth uo ns (fun z hz=>nd z hz.2) (show y∈L∩U from ⟨yr.1,gap⟩)
  have vary:∃z∈A.leaf y,inner ℝ z n≠ inner ℝ y n:=by
    by_contra! same
    have empty:S∩{z:E3|inner ℝ z n=inner ℝ y n}⊆∅:=fun z hz=>(ns z (show z∈U from by change ¬IsFlatBlowdownPlane A n (inner ℝ z n);rw [show inner ℝ z n=inner ℝ y n from hz.2];exact gap) hz.1).elim
    exact gap (an_entire_constant_height_leaf_with_a_countable_singular_slice_gives_a_genuine_flat_blowdown_plane
      s finer A blow regular hits outside yr fc.1 same (countable_empty.mono empty))
  have sc:=A.single_leaf_relatively_closed_at_all_its_allowed_heights_is_intrinsically_simply_connected finer yr regular hits outside N nc unit orth single A.positive sh n fc.1 jc fc
    (fun z hz h=>((close ▸ (show z∈closure (A.leaf y)∩U from ⟨hz,by change inner ℝ z n∉J; rwa [real_inner_comm z n] at h⟩))).1)
    (fun z hz=>by rw [real_inner_comm z n]; exact all z hz)
  let _:=A.intrinsicLeafTopology yr
  let _:=A.intrinsicLeafChartedSpace yr
  have select:∃m:E3,‖m‖=1 ∧ (∀z∈A.leaf y,0< inner ℝ z m) ∧ ∃z∈A.leaf y,inner ℝ z m≠ inner ℝ y m:=by
    rcases a_genuine_flat_plane_preserves_every_strict_height_order_on_an_actual_leaf s finer sh A blow regular hits outside fc yr (fun eq=>gap (eq ▸ fc)) with plus|minus
    · exact ⟨n,fc.1,plus,vary⟩
    · obtain ⟨z,zy,ne⟩:=vary
      exact ⟨-n,(norm_neg n).trans fc.1,fun v hv=>by simpa only [inner_neg_right,neg_pos] using minus v hv,z,zy,by simpa only [inner_neg_right,ne_eq,neg_inj] using ne⟩
  obtain ⟨m,mu,side,z,zy,ne⟩:=select
  have bd:=A.single_halfspace_leaf_of_nonconstant_height_has_nonzero_boundary finer yr (fun v hv=>regular v hv.2) hits N nc unit orth single m mu
    (fun hz=>by simpa only [inner_zero_left,lt_self_iff_false] using side 0 hz) (fun v hv=>(side v hv).le) ⟨z,zy,ne⟩
  obtain ⟨e,_⟩:=A.simply_connected_varying_positive_height_has_plane_chart yr (fun v hv=>by simpa only [real_inner_comm m v] using side v hv)
    ⟨z,zy,by simpa only [real_inner_comm m z,real_inner_comm m y] using ne⟩ sc
  exact ⟨single,bd,⟨e⟩⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_point_at_a_nonflat_height_of_an_actual_blowdown_lies_in_a_single_topological_plane_with_nonclosed_physical_image
