import TwoAxisHelicoid.PaperEveryMaterialSeedWhosePhysicalBufferHasNormalsTransverseToAnArbitraryFixedPlaneHasAnActualSectionAcrossTheEntireComparableProjectedDisk
import TwoAxisHelicoid.PaperARegularTrueNormalLiftOfAStraightProjectedIntervalChangesMaterialHeightByAtMostFourTimesTheOriginalProjectedLengthOnAnySubsegment
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace unitInterval
theorem every_short_straight_segment_above_a_buffered_transverse_material_seed_lifts_to_an_actual_track_with_a_controlled_true_normal_height
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){a:ℝ}(ap:0<a)
    {n:E3}(unit:‖n‖=1){Ω:Set E3}(op:IsOpen Ω){p:s.carrier}{r:ℝ}(rp:0<r)
    {x y:E3}{b:ℝ}(level:inner ℝ x n=inner ℝ y n)(short:dist x y<r):
    let X:=fun q:s.carrier=>a • coordinateToEuclidean (s.position q)
    let A:=fun t:unitInterval=>x+t.val • (y-x)
    X p=x+b • n → closedBall (X p) (4*r)⊆Ω →
    (∀q:s.carrier,X q∈Ω → 1/2≤|inner ℝ n (N (coordinateToEuclidean (s.position q)))|) →
    ∃h:C(unitInterval,ℝ),h 0=b ∧ (∀t,A t+h t • n∈Ω∩range X) ∧
      ∀t k:unitInterval,|h t-h k|≤4*dist x y*dist t k:=by
  intro X A seed buffer angle
  let P:=concentrationPlaneProjection unit
  obtain ⟨F,cf,start,info⟩:=every_material_seed_in_an_open_physical_region_of_uniformly_transverse_normals_has_a_true_projected_section_across_its_whole_buffer_disk s normal ap unit op rp buffer angle
  have emb:IsClosedEmbedding X:=(Homeomorph.smulOfNeZero a ap.ne').isClosedEmbedding.comp (surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding)
  have ac:Continuous A:=continuous_const.add (continuous_subtype_val.smul continuous_const)
  have horiz:P (X p)=P x:=by rw [seed,map_add,map_smul,(concentrationPlaneProjection_properties unit).2.1,smul_zero,add_zero]
  have radius(t:unitInterval):P (A t)∈ball (P (X p)) r:=by
    rw [horiz]
    change dist (P (x+t.val • (y-x))) (P x)<r
    rw [map_add,map_smul,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg t.property.1]
    have bound:= (concentrationPlaneProjection_properties unit).2.2.1 (y-x)
    exact ((mul_le_of_le_one_left (norm_nonneg _) t.property.2).trans bound).trans_lt (by rwa [←dist_eq_norm,dist_comm])
  let f:=fun t:unitInterval=>F (P (A t))
  have fc:Continuous f:=continuousOn_univ.mp (cf.comp (P.continuous.comp ac).continuousOn (fun t _=>radius t))
  let h:C(unitInterval,ℝ):=⟨fun t=>inner ℝ (X (f t)-A t) n,((emb.continuous.comp fc).sub ac).inner continuous_const⟩
  have proj(z:E3):concentrationPlaneInclusion unit (P z)=z-inner ℝ z n • n:=by
    change (((normalReferencePlaneCoordinates unit) ((normalReferencePlaneCoordinates unit).symm
      ((normalReferencePlane n).orthogonalProjectionOnto z)):normalReferencePlane n):E3)=_
    rw [LinearIsometryEquiv.apply_symm_apply,normalReferencePlane_projection unit,fixedNormalProjection_apply]
    rfl
  have old(t:unitInterval):X (f t)=A t+h t • n:=by
    have pr:=congrArg (concentrationPlaneInclusion unit) (info _ (radius t)).2
    change concentrationPlaneInclusion unit (P (X (f t)))=concentrationPlaneInclusion unit (P (A t)) at pr
    rw [proj,proj] at pr
    change X (f t)=A t+inner ℝ (X (f t)-A t) n • n
    rw [inner_sub_left,sub_smul]
    linear_combination (norm := module) pr
  have hits(t:unitInterval):A t+h t • n∈Ω∩range X:=by
    rw [←old t]
    exact ⟨(info _ (radius t)).1,⟨f t,rfl⟩⟩
  have zero:A 0=x:=by simp [A]
  have fzero:f 0=p:=by change F (P (A 0))=p;rw [zero,←horiz,start]
  refine ⟨h,?_,hits,every_original_transverse_material_height_track_above_a_straight_interval_in_a_true_normal_plane_changes_height_by_at_most_four_times_the_projected_length s normal ap unit level h (fun t=>(hits t).2) (fun t q eq=>angle q (by change X q=A t+h t • n at eq;rw [eq];exact (hits t).1))⟩
  change inner ℝ (X (f 0)-A 0) n=b
  rw [fzero,zero,seed,add_sub_cancel_left,real_inner_smul_left,real_inner_self_eq_norm_sq,unit,one_pow,mul_one]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_short_straight_segment_above_a_buffered_transverse_material_seed_lifts_to_an_actual_track_with_a_controlled_true_normal_height
