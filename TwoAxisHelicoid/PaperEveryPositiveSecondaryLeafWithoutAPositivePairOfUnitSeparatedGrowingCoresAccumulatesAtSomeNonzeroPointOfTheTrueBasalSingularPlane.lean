import TwoAxisHelicoid.PaperEveryPositiveActualLeafOfEveryConcentratingSecondaryZoomAtAFirstMergerWithoutAPositiveUnitSingularityIsProperlyEmbeddedInTheWholeOpenHalfspace
import TwoAxisHelicoid.PaperAnActualMovingSecondaryLeafClosedOutsideTheOriginAndInAClosedHalfspaceHasConstantHeightWhenItsTrueIntrinsicPositionMapIsAnEmbedding
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- Properness in the open side, the punctured-space halfspace barrier and
the nonconstant height of the genuine leaf produce a nonzero basal contact.
This contact is spatially regular even though the original area concentrates. -/
theorem each_positive_secondary_leaf_of_a_concentrating_zoom_without_a_positive_unit_singularity_accumulates_at_a_nonzero_regular_basal_point
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {w n:E3}(nz:w≠0)(wh:inner ℝ w n=0)(flat:IsFlatBlowdownPlane D.atlas n 0)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (c:ℕ→s.carrier){t:ℕ→ℝ}(tp:∀i,0<t i)(tz:Tendsto t (D.l:Filter ℕ) (𝓝 0))
    (none:¬HasPositiveUnitSecondarySingularity D w n):
    let o:=fun i=>a i • coordinateToEuclidean (s.position (c i))
    let b:=fun i=>a i/t i
    let S:=secondaryMaterialSingularSet s c a t D.l
    let L:=secondaryMaterialTrace s c b D.l
    let A:=trueSecondaryLeafAtlas s c a t D.l D.finer D.marks.positive tp
    let H:=fun y:E3=>inner ℝ n y
    Tendsto o (D.l:Filter ℕ) (𝓝 w) →
    Tendsto (fun i=>t i*surfaceCurvatureScale (fun v=>a i • s.position v) (c i)) (D.l:Filter ℕ) atTop →
    ∀x:E3,x∈L\S → 0<H x →
      ∃y∈closure (A.leaf x),y≠0 ∧ H y=0 ∧ y∈L\S:=by
  intro o b S L A H here hot x reg pos
  let _:=A.intrinsicLeafTopology reg
  let X:=IntrinsicSecondaryLeaf.position (A:=A) (x:=x)
  obtain ⟨_,qual⟩:=every_positive_leaf_at_a_concentrating_intermediate_first_merger_zoom_with_no_positive_secondary_unit_singularity_has_only_origin_singular_accumulation_and_nonconstant_positive_height D nz wh flat normal c tp tz none here hot
  obtain ⟨_,_,side,varies⟩:=qual x reg.1 pos
  obtain ⟨_,closed,emb,_,_⟩:=each_positive_secondary_leaf_at_a_contact_without_a_positive_secondary_unit_singularity_is_properly_embedded_in_its_open_halfspace D nz wh flat normal c tp tz none here hot x reg pos
  have image:range X=A.leaf x:=by ext v;exact ⟨fun ⟨p,eq⟩=>eq ▸ p.mem_leaf,fun hv=>⟨⟨v,hv⟩,rfl⟩⟩
  have dis:∃y∈closure (A.leaf x),y≠0 ∧ y∉A.leaf x:=by
    by_contra! all
    have cls:∀z∈closure (range X),z≠0→z∈range X:=by simpa only [image] using all
    have away:0∉A.leaf x:=fun mem=>by have p:=side 0 mem;change 0 < inner ℝ n (0:E3) at p;simp only [inner_zero_right,lt_self_iff_false] at p
    obtain ⟨d,constant⟩:=A.punctured_proper_halfspace_leaf_has_constant_height reg n flat.1 away (fun v mem=>(real_inner_comm v n).symm ▸ (side v mem).le) (compact_radial_shell_of_punctured_closed_embedding emb cls)
    exact varies ⟨d,fun v mem=>(real_inner_comm v n).trans (constant v mem)⟩
  obtain ⟨y,yc,yn,yl⟩:=dis
  have nonneg:closure (A.leaf x)⊆{v:E3|0≤H v}:=closure_minimal (fun v vm=>(side v vm).le) (isClosed_le continuous_const (continuous_const.inner continuous_id))
  have lev:H y=0:=le_antisymm (le_of_not_gt fun hi=>yl (closed ▸ (show y∈closure (A.leaf x)∩{v:E3|0 < inner ℝ n v} from ⟨yc,hi⟩))) (nonneg yc)
  obtain ⟨sing,_,_⟩:=every_concentrating_secondary_zoom_at_a_first_merger_without_a_positive_unit_secondary_singularity_has_exactly_one_curvature_singularity_and_exactly_one_plane_of_original_area_concentration D nz wh flat normal c tp tz none here hot
  refine ⟨y,yc,yn,lev,closure_minimal (fun v vm=>(A.leaf_subset_regular reg vm).1) A.closedL yc,?_⟩
  have sing':S={(0:E3)}:=sing
  rw [sing']
  exact yn
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.each_positive_secondary_leaf_of_a_concentrating_zoom_without_a_positive_unit_singularity_accumulates_at_a_nonzero_regular_basal_point
