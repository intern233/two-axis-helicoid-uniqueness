import TwoAxisHelicoid.PaperEveryFiniteLogarithmicWindowAboutTheOriginIncludingInwardAndOutwardTravelHasAnActualJointSameLeafGraphThroughEverySufficientlyShallowExteriorSeed
import TwoAxisHelicoid.PaperEveryContinuousActualPrimaryLeafLogarithmicSectionWithQuarterTiltOverAnyOpenSetAndAnyPhysicalCenterFormsAnOrderedMinimalGraphPairWithItsHorizontalPlane
set_option maxHeartbeats 950000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff
theorem every_finite_logarithmic_window_about_a_shallow_nonflat_exterior_seed_carries_its_same_physical_leaf_height_as_a_genuine_ordered_minimal_graph_on_the_whole_interior
    {s:PaperSurface}{o:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s o a){n:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    {K:Set ℂ}(compact:IsCompact K)(zero:(0:ℂ)∈K){M:ℝ}(mp:0≤M)(lower:∀z∈K,-M≤z.re):
    let P:=concentrationPlaneProjection flat.1
    ∃B>0,∃d>0,∀y∈D.L\D.P,B<‖P y‖ → ¬IsFlatBlowdownPlane D.atlas n (inner ℝ y n) →
    inner ℝ y n∈Ioo (0:ℝ) (d*‖P y‖) →
    let b:=Complex.log (P y)
    ∃Y:ℂ→E3,Y b=y ∧ ContinuousOn Y ((fun z=>z-b) ⁻¹' K) ∧
      (∀z:ℂ,z-b∈K → Y z∈D.atlas.leaf y ∧ P (Y z)=Complex.exp z ∧ 0< inner ℝ (Y z) n) ∧
      CMLogSeparationPair (fun _=>0) (fun z=>inner ℝ (Y z) n) ((fun z=>z-b) ⁻¹' interior K) := by
  classical
  intro P
  have pn:∀v,‖P v‖≤‖v‖:=(concentrationPlaneProjection_properties flat.1).2.2.1
  have dec:=(the_signed_true_plane_frame_at_a_column_preserves_every_physical_distance_and_its_radian_fibers_are_exactly_the_colding_minicozzi_band_map flat.1 (Or.inl (rfl:(1:ℝ)=1))).1
  have split(v:E3):‖v‖≤‖P v‖+|inner ℝ v n|:=by
    calc ‖v‖=‖concentrationPlaneInclusion flat.1 (P v)+inner ℝ v n • n‖:=congrArg norm (dec v).symm
         _≤_ := (norm_add_le _ _).trans_eq (by rw [(concentrationPlaneProjection_properties flat.1).2.2.2,norm_smul,flat.1,mul_one,Real.norm_eq_abs])
  obtain ⟨R,rp,A,a1,d,dp,draw⟩:=every_compact_logarithmic_window_with_bounded_inward_travel_has_a_joint_actual_primary_leaf_section_with_uniform_relative_height_through_each_shallow_nonflat_seed D flat normal P pn split K compact mp lower
  obtain ⟨S,_,κ,κp,quarter⟩:=in_one_fixed_exterior_cone_the_true_tangent_planes_of_every_regular_primary_point_make_at_most_quarter_tilt_with_the_actual_flat_level D flat
  let σ:=Real.exp (-M)
  have sp:0<σ:=Real.exp_pos _
  have ap:=zero_lt_one.trans_le a1
  refine ⟨max R (S/σ),rp.trans_le (le_max_left _ _),min d ((κ*σ)/A),lt_min dp (div_pos (mul_pos κp sp) ap),?_⟩
  intro y yr far nf hy b
  have large:R<‖P y‖:=(le_max_left _ _).trans_lt far
  have yp:0<‖P y‖:=rp.trans large
  have eb:Complex.exp b=P y:=Complex.exp_log (norm_pos_iff.mp yp)
  have low:=hy.2.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg (P y)))
  obtain ⟨F,center,all⟩:=draw y yr large nf ⟨hy.1,low⟩
  have positive:∀q∈D.atlas.leaf y,0< inner ℝ q n:=(a_genuine_flat_plane_preserves_every_strict_height_order_on_an_actual_leaf s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside flat yr hy.1.ne').resolve_right (fun bad=>hy.1.asymm (bad y (D.atlas.mem_leaf_self _)))
  let Y:ℂ→E3:=fun z=>if h:z-b∈K then F ⟨z-b,h⟩ else y
  have yk{z:ℂ}(hz:z-b∈K):Y z=F ⟨z-b,hz⟩:=dite_eq_left hz
  have inleaf(z:ℂ):Y z∈D.atlas.leaf y:=by
    by_cases hz:z-b∈K
    · rw [yk hz];exact (all _).1
    · rw [show Y z=y from dite_eq_right hz];exact D.atlas.mem_leaf_self _
  have cy:ContinuousOn Y ((fun z=>z-b) ⁻¹' K):=by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (F.continuous.comp (Continuous.subtype_mk (continuous_subtype_val.sub continuous_const) (fun z=>z.property))).congr (fun z=>(yk z.property).symm)
  have py{z:ℂ}(hz:z-b∈K):P (Y z)=Complex.exp z:=by
    rw [yk hz,(all _).2.1]
    change Complex.exp (z-b)*P y=Complex.exp z
    rw [←eb,←Complex.exp_add,sub_add_cancel]
  refine ⟨Y,?_,cy,fun z hz=>⟨inleaf z,py hz,positive _ (inleaf _)⟩,?_⟩
  · have bz:b-b∈K:=sub_self b ▸ zero
    exact (yk bz).trans (center _ (sub_self b))
  let U: Set ℂ:=(fun z=>z-b) ⁻¹' interior K
  have op:IsOpen U:=isOpen_interior.preimage (continuous_id.sub continuous_const)
  have inc:U⊆(fun z=>z-b) ⁻¹' K:=preimage_mono interior_subset
  obtain ⟨nc,nu,no⟩:=original_geometric_normal_in_physical_chart s rfl normal
  let N:=fun p:s.carrier=>ν (coordinateToEuclidean (s.position p))
  obtain ⟨single,_,_⟩:=every_point_at_a_nonflat_height_of_an_actual_blowdown_lies_in_a_single_topological_plane_with_nonclosed_physical_image s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside N nc nu no flat yr nf
  let _:=D.atlas.intrinsicLeafTopology yr
  let Z:ℂ→IntrinsicBlowdownLeaf D.atlas y:=fun z=>⟨Y z,inleaf z⟩
  have emb:=D.atlas.single_leaf_position_isEmbedding D.finer yr (fun q hq=>D.regular q hq.2) D.hits N nc nu no single
  have cz:ContinuousOn Z U:=emb.isInducing.continuousOn_iff.mpr (cy.mono inc)
  have hi:A*inner ℝ y n<κ*(σ*‖P y‖):=by
    have q:=hy.2.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) yp.le)
    rw [show ((κ*σ)/A)*‖P y‖=κ*(σ*‖P y‖)/A by ring] at q
    simpa only [mul_comm A] using (lt_div_iff₀ ap).mp q
  have tilt(z:ℂ)(zu:z∈U):∀v∈D.atlas.tangentPlane (Y z),|inner ℝ (coordinateToEuclidean v) n|≤‖coordinateToEuclidean v‖/4:=by
    have zk:z-b∈K:=inc zu
    have scale:σ*‖P y‖≤‖Y z‖:=calc
      _ ≤ ‖Complex.exp (z-b)‖*‖P y‖:=mul_le_mul_of_nonneg_right (by rw [Complex.norm_exp];exact Real.exp_le_exp.mpr (lower _ zk)) yp.le
      _ = ‖P (Y z)‖:=by rw [yk zk,(all _).2.1,norm_mul]
      _ ≤ _ :=pn _
    have sz:S<σ*‖P y‖:=by simpa only [mul_comm σ] using (div_lt_iff₀ sp).mp ((le_max_right _ _).trans_lt far)
    apply quarter _ (D.atlas.leaf_subset_regular yr (inleaf _)) (sz.trans_le scale)
    rw [abs_of_pos (positive _ (inleaf z))]
    have floor:=((all (⟨z-b,zk⟩:K)).2.2.trans_lt hi).trans_le (mul_le_mul_of_nonneg_left scale κp.le)
    rw [yk zk] at *
    exact floor
  simpa only [sub_zero] using D.atlas.the_positive_height_of_a_continuous_actual_leaf_section_in_exponential_plane_coordinates_at_any_physical_center_forms_an_ordered_minimal_logarithmic_pair_with_zero yr flat.1 0 op Z cz (fun z hz=>by simpa only [sub_zero] using py (inc hz)) (fun z _=>by simpa only [sub_zero] using positive _ (inleaf z)) tilt
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_finite_logarithmic_window_about_a_shallow_nonflat_exterior_seed_carries_its_same_physical_leaf_height_as_a_genuine_ordered_minimal_graph_on_the_whole_interior
