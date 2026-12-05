import TwoAxisHelicoid.PaperEveryGenuineMaterialCenteredSecondaryZoomCarriesARegularMinimalLeafAtlasOnItsActualSpaceTraceOffExactlyItsTrueCurvatureConcentrations
import TwoAxisHelicoid.PaperAnyPositiveSecondarySingularityOfAnyIntermediateZoomAtTheSameFirstMergerContactCanBeNormalizedToItsUnitSphereUsingTheSameGrowingOriginalCore
import TwoAxisHelicoid.PaperEveryTrueSecondaryLimitDiskIsOneEntireSingularHorizontalLevelOrStaysInASingleRegularHeightGapAndCrossesBothSidesOfEveryAffinePlaneThroughEachOfItsValues
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- In the absence of a positive secondary singularity, every positive actual
leaf stays in the open halfspace, its height is nonconstant and the only
possible singular point of its closure is the origin. -/
theorem every_positive_leaf_at_a_concentrating_intermediate_first_merger_zoom_with_no_positive_secondary_unit_singularity_has_only_origin_singular_accumulation_and_nonconstant_positive_height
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
    (0:E3)∈S ∧ ∀x∈L,0<H x→x∉S ∧ closure (A.leaf x)∩S⊆{0} ∧
      (∀p∈A.leaf x,0<H p) ∧ ¬∃d:ℝ,∀p∈A.leaf x,H p=d:=by
  intro o b S L A H here hot
  have origin:(0:E3)∈S:=by
    intro ε ep K
    filter_upwards [hot.eventually (eventually_gt_atTop K)] with i big
    refine ⟨c i,?_,big⟩
    simpa only [sub_self,smul_zero,dist_self] using ep
  have low(z:E3)(mem:z∈S):H z≤0:=by
    by_contra! pos
    apply none
    exact any_positive_singularity_of_any_secondary_zoom_about_a_growing_core_at_the_same_primary_contact_normalizes_to_an_actual_positive_secondary_unit_sphere_singularity D t tp tz c here hot z mem ((real_inner_comm z n).symm ▸ pos)
  obtain ⟨γ,_,graph⟩:=the_entire_genuine_curvature_concentration_set_in_every_secondary_zoom_about_a_nonzero_flat_level_of_a_first_merger_is_a_single_proper_closed_lipschitz_graph_over_its_normal_heights
  have inj:=(graph D nz wh flat normal (Eventually.of_forall tp) tz here).2.2.1
  have classify:=every_actual_centered_disk_of_a_concentrating_intermediate_first_merger_zoom_is_horizontal_at_a_singular_height_or_lies_in_one_regular_gap_crossing_every_affine_direction_locally D nz wh flat normal c tp tz here hot
  have sign (Q:CenteredOriginalLimitDisk s c b D.l)(u v:ℂ)(iu:u∈ball (0:ℂ) Q.radius)(iv:v∈ball (0:ℂ) Q.radius):
      0<H (coordinateToEuclidean (Q.position u)) ↔ 0<H (coordinateToEuclidean (Q.position v)):=by
    rcases classify Q with ⟨z,_,const⟩|⟨side,_⟩
    · rw [show H (coordinateToEuclidean (Q.position u))=H z from const u iu,show H (coordinateToEuclidean (Q.position v))=H z from const v iv]
    · have h0:H 0=0:=inner_zero_right _
      rcases side 0 origin with left|right
      · have au:=left u iu
        have av:=left v iv
        exact iff_of_false (not_lt.mpr ((h0 ▸ au : H (coordinateToEuclidean (Q.position u))<0).le)) (not_lt.mpr ((h0 ▸ av : H (coordinateToEuclidean (Q.position v))<0).le))
      · exact iff_of_true (h0 ▸ right u iu) (h0 ▸ right v iv)
  have reach (p q:E3)(rel:A.leafRel p q):0<H p↔0<H q:=by
    induction rel with
    | rel u v step =>
      obtain ⟨hu,_,r,rp,rb,_,z,iz,val⟩:=step
      let P:=A.patches u hu
      have id:coordinateToEuclidean (P.disk.position (P.reparam z))=v:=val
      rw [←P.atCenter,←id]
      exact sign P.disk 0 (P.reparam z) (mem_ball_self P.disk.positive) (P.maps (ball_subset_ball rb iz))
    | refl _=>exact Iff.rfl
    | symm _ _ _ ih=>exact ih.symm
    | trans _ _ _ _ _ ih ih'=>exact ih.trans ih'
  refine ⟨origin,?_⟩
  intro x xm pos
  have reg:x∉S:=fun xs=>pos.not_ge (low x xs)
  have positive(p:E3)(pm:p∈A.leaf x):0<H p:=(reach x p pm).mp pos
  have hc:Continuous H:=continuous_const.inner continuous_id
  have cl:closure (A.leaf x)⊆{p:E3|0≤H p}:=closure_minimal (fun p hp=>(positive p hp).le) (isClosed_le continuous_const hc)
  refine ⟨reg,?_,positive,?_⟩
  · intro z iz
    have eq:H z=0:=le_antisymm (low z iz.2) (cl iz.1)
    apply inj iz.2 origin
    change inner ℝ z n=inner ℝ (0:E3) n
    rw [←real_inner_comm z n,inner_zero_left]
    exact eq
  · rintro ⟨d,constant⟩
    let P:=A.patches x ⟨xm,reg⟩
    obtain ⟨r,rp,_,_,part⟩:=A.leaf_contains_patch_nbhd ⟨xm,reg⟩ (A.mem_leaf_self x) P
    have base:(0:ℂ)∈ball (0:ℂ) P.disk.radius:=mem_ball_self P.disk.positive
    rcases classify P.disk with ⟨z,zs,stays⟩|⟨_,cross⟩
    · have height:H x=H z:=P.atCenter ▸ stays 0 base
      exact pos.not_ge (height ▸ low z zs)
    · let V:=P.reparam.symm ⁻¹' ball (0:ℂ) r
      have Vn:V∈𝓝 (0:ℂ):=P.reparam.symm.continuous.continuousAt.preimage_mem_nhds (by simpa only [map_zero] using Metric.ball_mem_nhds (0:ℂ) rp)
      obtain ⟨v,_,v',inside,_,raised⟩:=cross 0 base V Vn n flat.1
      have belongs:coordinateToEuclidean (P.disk.position v')∈A.leaf x:=by
        have id:= (part (P.reparam.symm v') inside.1).1
        simpa only [SecondaryRegularPatch.position,Function.comp_apply,P.reparam.apply_symm_apply] using id
      have eq:H (coordinateToEuclidean (P.disk.position v'))=H (coordinateToEuclidean (P.disk.position 0)):= by rw [P.atCenter,constant _ belongs,constant x (A.mem_leaf_self x)]
      exact raised.ne' eq
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_positive_leaf_at_a_concentrating_intermediate_first_merger_zoom_with_no_positive_secondary_unit_singularity_has_only_origin_singular_accumulation_and_nonconstant_positive_height
