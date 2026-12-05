import TwoAxisHelicoid.PaperEveryCompactStarShapedProjectionWindowAvoidingTheUniquePunctureOfARealSecondarySingularHeightCarriesOneGenuineUniformlyShallowOriginalTransverseSection
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Function Topology Filter InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff

/-- A bounded piece of a second affine plane which misses the exceptional
point can be thickened on both sides while its central slice still projects
strictly inside one compact convex patch avoiding the exceptional projection. -/
theorem one_compact_convex_projected_window_disjoint_from_a_puncture_guards_the_entire_middle_of_every_bounded_thin_affine_slice_missing_it
    {n m:E3}(un:‖n‖=1)(mu:‖m‖=1)(z:E3)(c B:ℝ)(diff:inner ℝ m z≠c):
    let H:=fun y:E3=>inner ℝ n y
    let G:=fun y:E3=>inner ℝ m y
    let P:=concentrationPlaneProjection un
    ∃δ>0,∃W:Set ℂ,IsCompact W ∧ Convex ℝ W ∧ P z∉W ∧
      ∀y:E3,‖y‖≤B→|G y-c|<δ→|H y-H z|≤δ→P y∈interior W := by
  intro H G P
  let J:=concentrationPlaneInclusion un
  let d:=|G z-c|/4
  have dp:0<d:=div_pos (abs_pos.mpr (sub_ne_zero.mpr diff)) (by norm_num)
  let k:=inner ℝ m n
  let A:ℂ→L[ℝ]ℝ:=(innerSL ℝ m).comp J
  let v:=c-H z*k
  let W:=closedBall (0:ℂ) (B+1)∩A ⁻¹' closedBall v (3*d)
  have orth(y:E3):J (P y)=y-(H y) • n:=by
    change (((normalReferencePlaneCoordinates un) ((normalReferencePlaneCoordinates un).symm ((normalReferencePlane n).orthogonalProjectionOnto y)):normalReferencePlane n):E3)=_
    rw [LinearIsometryEquiv.apply_symm_apply,normalReferencePlane_projection un,fixedNormalProjection_apply]
    change y-inner ℝ y n • n=y-inner ℝ n y • n
    rw [real_inner_comm n y]
  have law(y:E3):A (P y)-v=(G y-c)-(H y-H z)*k:=by
    change inner ℝ m (J (P y))-(c-H z*k)=_
    rw [orth,inner_sub_right,real_inner_smul_right]
    dsimp only [G,k];ring
  have wc:IsCompact W:=(isCompact_closedBall _ _).inter_right (isClosed_closedBall.preimage A.continuous)
  have conv:Convex ℝ W:=(convex_closedBall _ _).inter ((convex_closedBall _ _).linear_preimage A.toLinearMap)
  have avoid:P z∉W:=by
    intro bad
    have bound:=mem_closedBall.mp bad.2
    rw [Real.dist_eq,law,sub_self,zero_mul,sub_zero] at bound
    dsimp only [d] at bound dp
    linarith
  refine ⟨d,dp,W,wc,conv,avoid,?_⟩
  intro y size gnear hnear
  let O:=ball (0:ℂ) (B+1)∩ A ⁻¹' ball v (3*d)
  have op:IsOpen O:=isOpen_ball.inter (isOpen_ball.preimage A.continuous)
  have sub:O⊆W:=inter_subset_inter ball_subset_closedBall (preimage_mono ball_subset_closedBall)
  apply interior_maximal sub op
  refine ⟨mem_ball_zero_iff.mpr (((concentrationPlaneProjection_properties un).2.2.1 y).trans_lt (size.trans_lt (lt_add_one B))),?_⟩
  apply mem_ball.mpr
  rw [Real.dist_eq,law]
  have kk:|k|≤1:=by simpa only [k,mu,un,one_mul] using abs_real_inner_le_norm m n
  have hprod:|(H y-H z)*k|≤d:=by rw [abs_mul];exact (mul_le_of_le_one_right (abs_nonneg _) kk).trans hnear
  linarith only [abs_sub (G y-c) ((H y-H z)*k),gnear,hprod,dp]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_compact_convex_projected_window_disjoint_from_a_puncture_guards_the_entire_middle_of_every_bounded_thin_affine_slice_missing_it
