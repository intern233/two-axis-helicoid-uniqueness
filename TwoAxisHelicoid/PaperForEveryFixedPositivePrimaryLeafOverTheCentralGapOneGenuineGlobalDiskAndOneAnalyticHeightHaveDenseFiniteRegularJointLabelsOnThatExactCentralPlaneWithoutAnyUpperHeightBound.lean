import TwoAxisHelicoid.PaperEveryConjugateWindowOnEitherFaceOfABoundedNonflatLeafOfAnArbitraryBlowdownHasAnActualRegularFiniteJointContact
import TwoAxisHelicoid.PaperAnyNonflatLeafUnboundedAboveOfAnUnmarkedOriginalBlowdownLiesAboveAGreatestGenuineFlatPlaneAndHasRegularContactsAtDenseFiniteConjugateValues
import TwoAxisHelicoid.PaperPositiveSheetsOfEveryActualPrimaryGapLeafAdmitUniformExactHorizontalGraphDisksWithTwoSidedMultiplicativeHeightControlAtAllRegularPointsOfTheCentralFlatFace
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology InnerProductSpace Complex
open scoped Topology RealInnerProductSpace ContDiff
/-- Bounded and unbounded upper heights yield the same conclusion on the exact central plane when the original primary gap begins at zero. The selected analytic potential is global on one embedded conformal disk parametrizing this physical leaf. -/
theorem FirstMergerRawBlowdown.on_every_fixed_nonflat_positive_gap_leaf_one_genuine_global_conformal_disk_and_one_holomorphic_height_have_dense_finite_regular_joint_contacts_on_its_exact_zero_height_plane
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {n x:E3}(flat:IsFlatBlowdownPlane D.atlas n 0)(xr:x∈D.L\D.P)(xp:0 < inner ℝ x n)
    (gap:∀d∈Ioc (0:ℝ) (inner ℝ x n),¬IsFlatBlowdownPlane D.atlas n d):
    ∃(j:RiemannUnitDisk≃ₜ(D.atlas.leaf x))(Z:ℂ→E3)(F:ℂ→ℂ),(∀w,(j w:E3)=Z (w:ℂ)) ∧
      (∀w∈complexUnitDisk,HarmonicAt Z w ∧ (inner ℝ (fderiv ℝ Z w 1) (fderiv ℝ Z w I)=0 ∧ ‖fderiv ℝ Z w 1‖=‖fderiv ℝ Z w I‖) ∧ Injective (fderiv ℝ Z w)) ∧
      AnalyticOnNhd ℂ F complexUnitDisk ∧ (∀w∈complexUnitDisk,(F w).re=inner ℝ (Z w) n) ∧
      ∀b:ℝ,∀d>0,∃v:ℝ,|v-b|<d ∧ ∃w∈D.L\D.P,inner ℝ w n=0 ∧
        (w,(⟨0,v⟩:ℂ))∈closure ((fun z=>(Z z,F z)) '' complexUnitDisk):=by
  have nf:=gap _ ⟨xp,le_rfl⟩
  by_cases bound:∃H:ℝ,∀q∈D.atlas.leaf x,|inner ℝ q n|≤H
  · obtain ⟨u,_,v,_,fu,_,miss,j,Z,F,eq,geo,an,rep,full,contact⟩:=the_regular_spatial_contacts_of_every_bounded_nonflat_leaf_of_an_unmarked_original_blowdown_are_dense_in_both_conjugate_face_lines s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside flat xr nf bound
    let origin:=j.symm ⟨x,D.atlas.mem_leaf_self x⟩
    have xeq:Z (origin:ℂ)=x:=(eq origin).symm.trans (congrArg Subtype.val (j.apply_symm_apply _))
    have member:F (origin:ℂ)∈closure (F '' complexUnitDisk):=subset_closure (mem_image_of_mem F origin.property)
    rw [full] at member
    change (F (origin:ℂ)).re∈Icc (inner ℝ u n) (inner ℝ v n) at member
    rw [rep _ origin.property,xeq] at member
    have zero:inner ℝ u n=0:=by
      apply le_antisymm
      · by_contra! gt
        exact gap _ ⟨gt,member.1⟩ fu
      · by_contra! lt
        exact miss _ ⟨lt,xp.trans_le member.2⟩ flat
    refine ⟨j,Z,F,eq,geo,an,rep,?_⟩
    exact contact 0 (Or.inl zero.symm)
  · have unbounded:∀H:ℝ,∃q∈D.atlas.leaf x,H < inner ℝ q n:=by
      have positive:=(a_genuine_flat_plane_preserves_every_strict_height_order_on_an_actual_leaf s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside flat xr xp.ne').resolve_right (fun bad=>xp.asymm (bad x (D.atlas.mem_leaf_self _)))
      intro H
      by_contra! fail
      exact bound ⟨H,fun q hq=>by rw [abs_of_pos (positive q hq)];exact fail q hq⟩
    obtain ⟨c,cp,cx,fc,_,_,j,Z,F,eq,geo,an,rep,_,contact⟩:=any_nonflat_actual_leaf_unbounded_above_has_a_highest_genuine_plane_and_dense_finite_joint_contacts_at_regular_points_of_that_plane s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside flat xr nf unbounded
    have zero:c=0:=le_antisymm (le_of_not_gt (fun gt=>gap _ ⟨gt,cx.le⟩ fc)) cp
    exact ⟨j,Z,F,eq,geo,an,rep,zero ▸ contact⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.FirstMergerRawBlowdown.on_every_fixed_nonflat_positive_gap_leaf_one_genuine_global_conformal_disk_and_one_holomorphic_height_have_dense_finite_regular_joint_contacts_on_its_exact_zero_height_plane
