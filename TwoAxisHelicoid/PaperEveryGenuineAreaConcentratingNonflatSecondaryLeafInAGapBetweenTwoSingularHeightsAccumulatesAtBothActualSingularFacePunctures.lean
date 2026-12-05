import TwoAxisHelicoid.PaperARegularLeafBetweenTwoConsecutiveGenuineSecondarySingularLevelsStaysInThatSameSlabHasNonconstantHeightAndCanAccumulateAtNoSingularPointOtherThanTheTwoFacePunctures
import TwoAxisHelicoid.PaperAConcentratedNonconstantGenuineSecondaryLeafStrictlyOnOneSideOfAnAffinePlaneThroughAPrescribedSingularityMustAccumulateAtASecondDistinctCurvatureSingularity
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric InnerProductSpace MeasureTheory
open scoped Topology RealInnerProductSpace ENNReal
/-- In a bounded gap of a genuine first-merger zoom, any concentrated
leaf accumulates at both of the actual curvature-singular face punctures.
The assertion concerns one physical leaf and the original moving filter. -/
theorem every_actual_secondary_leaf_with_a_true_original_area_concentration_mark_in_a_gap_between_two_singular_heights_accumulates_at_both_face_singularities
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {w n:E3}(nz:w≠0)(wh:inner ℝ w n=0)(flat:IsFlatBlowdownPlane D.atlas n 0)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (c:ℕ→s.carrier){t:ℕ→ℝ}(tp:∀i,0<t i)(tz:Tendsto t (D.l:Filter ℕ) (𝓝 0)):
    let o:=fun i=>a i • coordinateToEuclidean (s.position (c i))
    let b:=fun i=>a i/t i
    let Z:=fun i v=>coordinateToEuclidean (centeredCurvatureDilation s.position (c i) (b i) v)
    let S:=secondaryMaterialSingularSet s c a t D.l
    let L:=secondaryMaterialTrace s c b D.l
    let A:=trueSecondaryLeafAtlas s c a t D.l D.finer D.marks.positive tp
    let H:=fun v:E3=>inner ℝ n v
    let M:=areaConcentrationSet (fun i U=>(ENNReal.ofReal (b i))^2*s.physicalRiemannianArea (Z i ⁻¹' U)) (D.l:Filter ℕ)
    Tendsto o (D.l:Filter ℕ) (𝓝 w) →
    Tendsto (fun i=>t i*surfaceCurvatureScale (fun v=>a i • s.position v) (c i)) (D.l:Filter ℕ) atTop →
    ∀p∈S,∀q∈S,(∀z∈S,H z∉Ioo (H p) (H q)) → ∀x∈L,H x∈Ioo (H p) (H q) →
    (∃y∈A.leaf x,y∈M) → closure (A.leaf x)∩S={p,q}:=by
  intro o b Z S L A H M here hot p ps q qs gap x xl xi mass
  obtain ⟨regular,side,nonconst,only⟩:=every_true_secondary_leaf_through_an_open_gap_between_actual_singular_heights_has_nonconstant_height_and_only_the_two_face_punctures_as_possible_singular_accumulations D nz wh flat normal c tp tz here hot p ps q qs gap x xl xi
  let T:=innerSL ℝ n
  have norm:‖T‖≤1:=by simpa [T] using flat.1.le
  have top:=an_area_concentrating_one_sided_nonconstant_true_leaf_needs_a_singular_accumulation_distinct_from_any_prescribed_singular_point_of_its_supporting_plane core D.finer D.marks.positive tp c p ps x ⟨xl,regular⟩ T norm (fun v hv=>by change 0 < inner ℝ n (v-p);rw [inner_sub_right];exact sub_pos.mpr (side v hv).1) nonconst mass
  have negc:¬∃d:ℝ,∀v∈A.leaf x,(-T) v=d:=by
    rintro ⟨d,all⟩
    apply nonconst
    refine ⟨-d,?_⟩
    intro v hv
    exact neg_eq_iff_eq_neg.mp (all v hv)
  have bot:=an_area_concentrating_one_sided_nonconstant_true_leaf_needs_a_singular_accumulation_distinct_from_any_prescribed_singular_point_of_its_supporting_plane core D.finer D.marks.positive tp c q qs x ⟨xl,regular⟩ (-T) (by simpa only [norm_neg] using norm) (fun v hv=>by change 0 < -inner ℝ n (v-q);rw [inner_sub_right];exact neg_pos.mpr (sub_neg.mpr (side v hv).2)) negc mass
  obtain ⟨u,uc,us,up⟩:=top
  obtain ⟨v,vc,vs,vq⟩:=bot
  have uq:u=q:=(only ⟨uc,us⟩).resolve_left up
  have vp:v=p:=(only ⟨vc,vs⟩).resolve_right vq
  refine Set.Subset.antisymm only ?_
  intro z hz
  rcases (show z=p ∨ z=q from hz) with rfl|rfl
  · exact vp ▸ ⟨vc,vs⟩
  · exact uq ▸ ⟨uc,us⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_actual_secondary_leaf_with_a_true_original_area_concentration_mark_in_a_gap_between_two_singular_heights_accumulates_at_both_face_singularities
