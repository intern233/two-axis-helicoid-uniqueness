import TwoAxisHelicoid.PaperEveryContinuousActualPrimaryLeafLogarithmicSectionWithQuarterTiltOverAnyOpenSetAndAnyPhysicalCenterFormsAnOrderedMinimalGraphPairWithItsHorizontalPlane
import TwoAxisHelicoid.PaperOneUniformLogarithmicUnitStepLiftsJointlyFromAnyMovingFamilyOfShallowPointsOnTheSameTruePrimaryLeafWithOneRelativeHeightBound
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff
theorem on_every_genuine_shallow_primary_logarithmic_disk_one_universal_harnack_factor_controls_the_height_on_its_central_fifth_independently_of_its_radius
    {s:PaperSurface}{o:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s o a){n:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν):
    let P:=concentrationPlaneProjection flat.1
    let h:=fun q:E3=>inner ℝ q n
    ∃B>0,∃d>0,∀x∈D.L\D.P,¬IsFlatBlowdownPlane D.atlas n (h x) →
    ∀{L:ℝ},0<L → ∀F:C(closedBall (0:ℂ) L,E3),∀{c:ℂ},c≠0 →
    (∀t,F t∈D.atlas.leaf x ∧ P (F t)=Complex.exp t.val*c ∧ B<‖F t‖ ∧ h (F t)∈Ioo (0:ℝ) (d*‖F t‖)) →
    ∀t u:closedBall (0:ℂ) L,‖t.val‖≤L/5 → ‖u.val‖≤L/5 →
      h (F t)≤ minimalGraphSeparationHarnackConstant*h (F u):=by
  classical
  intro P h
  obtain ⟨B,bp,d,dp,quarter⟩:=in_one_fixed_exterior_cone_the_true_tangent_planes_of_every_regular_primary_point_make_at_most_quarter_tilt_with_the_actual_flat_level D flat
  refine ⟨B,bp,d,dp,?_⟩
  intro x xr nf L lp F c cn all
  let K:=closedBall (0:ℂ) L
  let b:=Complex.log c
  have eb:Complex.exp b=c:=Complex.exp_log cn
  let Y:ℂ→E3:=fun z=>if hz:z-b∈K then F ⟨z-b,hz⟩ else x
  have yk{z:ℂ}(hz:z-b∈K):Y z=F ⟨z-b,hz⟩:=dite_eq_left hz
  have inleaf(z:ℂ):Y z∈D.atlas.leaf x:=by
    by_cases hz:z-b∈K
    · rw [yk hz];exact (all _).1
    · rw [show Y z=x from dite_eq_right hz];exact D.atlas.mem_leaf_self _
  have cy:ContinuousOn Y ((fun z=>z-b) ⁻¹' K):=by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (F.continuous.comp (Continuous.subtype_mk (continuous_subtype_val.sub continuous_const) (fun z=>z.property))).congr (fun z=>(yk z.property).symm)
  let U:=ball b L
  have inc:U⊆(fun z=>z-b) ⁻¹' K:=fun z hz=>by
    change z-b∈closedBall 0 L
    simpa only [mem_closedBall,dist_zero_right,←dist_eq_norm] using (mem_ball.mp hz).le
  obtain ⟨nc,nu,no⟩:=original_geometric_normal_in_physical_chart s rfl normal
  let N:=fun p:s.carrier=>ν (coordinateToEuclidean (s.position p))
  obtain ⟨single,_,_⟩:=every_point_at_a_nonflat_height_of_an_actual_blowdown_lies_in_a_single_topological_plane_with_nonclosed_physical_image s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside N nc nu no flat xr nf
  let _:=D.atlas.intrinsicLeafTopology xr
  let Z:ℂ→IntrinsicBlowdownLeaf D.atlas x:=fun z=>⟨Y z,inleaf z⟩
  have emb:=D.atlas.single_leaf_position_isEmbedding D.finer xr (fun q hq=>D.regular q hq.2) D.hits N nc nu no single
  have cz:ContinuousOn Z U:=emb.isInducing.continuousOn_iff.mpr (cy.mono inc)
  have pair:CMLogSeparationPair (fun _=>0) (fun z=>h (Y z)) U:=by
    have build:=D.atlas.the_positive_height_of_a_continuous_actual_leaf_section_in_exponential_plane_coordinates_at_any_physical_center_forms_an_ordered_minimal_logarithmic_pair_with_zero xr flat.1 0 isOpen_ball Z cz
    simp only [sub_zero] at build
    apply build
    · intro z zu
      rw [show (Z z).position=Y z from rfl,yk (inc zu),(all _).2.1]
      change Complex.exp (z-b)*c=Complex.exp z
      rw [←eb,←Complex.exp_add,sub_add_cancel]
    · intro z zu
      change 0<h (Y z)
      rw [yk (inc zu)]
      exact (all (⟨z-b,inc zu⟩:K)).2.2.2.1
    · intro z zu v vt
      let t:K:=⟨z-b,inc zu⟩
      have yh:Y z=F t:=yk (inc zu)
      have tv:v∈D.atlas.tangentPlane (F t):=yh ▸ vt
      exact quarter _ (D.atlas.leaf_subset_regular xr (all t).1) (all t).2.2.1 (by rw [abs_of_pos (all t).2.2.2.1];exact (all t).2.2.2.2) v tv
  have halfSet:closedBall b (L/2)⊆U:=closedBall_subset_ball (half_lt_self lp)
  have central(t:K)(ht:‖t.val‖≤L/5):t.val+b∈ball b (L/2/2):=by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_right]
    linarith
  have eval(t:K):Y (t.val+b)=F t:=by
    rw [yk (show t.val+b-b∈K by rw [add_sub_cancel_right];exact t.property)]
    exact congrArg F (Subtype.ext (add_sub_cancel_right _ _))
  intro t u ht hu
  have cmp:=sector_harnack_log_ball pair.isOpen pair.lowSmooth pair.highSmooth pair.lowMinimal pair.highMinimal pair.lowSlope pair.highSlope (half_pos lp) halfSet (fun z hz=>pair.ordered z (halfSet (ball_subset_closedBall hz))) (central t ht) (central u hu)
  simpa only [sub_zero,eval] using cmp
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.on_every_genuine_shallow_primary_logarithmic_disk_one_universal_harnack_factor_controls_the_height_on_its_central_fifth_independently_of_its_radius
