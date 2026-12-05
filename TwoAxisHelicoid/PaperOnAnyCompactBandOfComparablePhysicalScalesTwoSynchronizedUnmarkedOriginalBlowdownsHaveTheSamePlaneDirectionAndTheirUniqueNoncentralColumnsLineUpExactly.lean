import TwoAxisHelicoid.PaperOnEveryUnmarkedOriginalSurfaceAllGenuineFlatHeightsOfEveryActualBlowdownAreExactlyItsSingularHeightsWithAUniqueTrueCurvatureSingularityOnEveryNoncentralPlane
import TwoAxisHelicoid.PaperAllGenuineFlatPlanesInOrdinaryUnmarkedBlowdownsAtTwoComparableObservationScalesHaveTheSameUnorientedNormalAndExactlyTheDilatedHeights
import TwoAxisHelicoid.PaperEveryGenuineUnmarkedEndBlowdownAdmitsASynchronizedRawEndLimitAtEveryComparableOrdinarySequenceOfScalesWithExactlyDilatedPhysicalSupportAndCurvatureSingularSet
import TwoAxisHelicoid.PaperAnyTwoActualDecidedEndBlowdownsAtComparableScalesHaveExactlyHomotheticPhysicalSupportAndCurvatureSingularSetsForEveryPositiveCommonClusterRatio
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

/-- On every compact band of ratios the two actual blowdowns use the same
plane direction. The scale ratio identifies all flat heights, all material
support, and the unique singular column point at each noncentral height. -/
theorem RawEndLimit.on_a_uniform_band_of_comparable_original_scales_the_plane_direction_is_unchanged_and_the_noncentral_singular_column_points_line_up_exactly
    {s:PaperSurface} {a b:ℕ→ℝ} (D:RawEndLimit s a) (E:RawEndLimit s b) (sync:E.l=D.l)
    {lo hi:ℝ} (lp:0<lo) (band:∀ᶠ i in (D.l:Filter ℕ),b i/a i∈Icc lo hi)
    {m:E3} (central:IsFlatBlowdownPlane D.atlas m 0) :
    ∃ k∈Icc lo hi, Tendsto (fun i=>b i/a i) (D.l:Filter ℕ) (𝓝 k) ∧
      (∀x:E3,(x∈D.P ↔ k • x∈E.P) ∧ (x∈D.L ↔ k • x∈E.L)) ∧
      (∀n:E3,∀c:ℝ,IsFlatBlowdownPlane D.atlas n c ↔ IsFlatBlowdownPlane E.atlas n (k*c)) ∧
      (∀n:E3,∀c:ℝ,IsFlatBlowdownPlane E.atlas n c → n=m ∨ n= -m) ∧
      ∀x∈D.P,inner ℝ x m≠0 → ∀y∈E.P,inner ℝ y m=k*inner ℝ x m → y=k • x := by
  obtain ⟨k,inBand,ratio,marks⟩ := D.uniformly_comparable_original_scales_have_a_common_positive_homothety_of_both_actual_singular_sets_and_spatial_supports E D.l D.finer lp band
  have kp := lp.trans_le inBand.1
  cases E with
  | mk shr P L l A fine zero pc lc ins dim bl reg hits off =>
    change l=D.l at sync
    subst l
    have ir : Tendsto (fun i=>a i/b i) (D.l:Filter ℕ) (𝓝 k⁻¹) := by simpa only [inv_div] using ratio.inv₀ kp.ne'
    have transfer (n:E3) (c:ℝ) : IsFlatBlowdownPlane D.atlas n c ↔ IsFlatBlowdownPlane A n (k*c) := by
      constructor
      · exact any_true_flat_plane_transfers_with_its_same_unoriented_normal_and_precisely_rescaled_affine_height_between_comparable_original_scales D.finer D.atlas A D.dimension dim D.regular D.hits D.outside reg hits off kp ratio
      · intro fc
        have back := any_true_flat_plane_transfers_with_its_same_unoriented_normal_and_precisely_rescaled_affine_height_between_comparable_original_scales fine A D.atlas dim D.dimension reg hits off D.regular D.hits D.outside (inv_pos.mpr kp) ir fc
        simpa only [←mul_assoc,inv_mul_cancel₀ kp.ne',one_mul] using back
    have c0 : IsFlatBlowdownPlane A m 0 := by simpa only [mul_zero] using (transfer m 0).mp central
    refine ⟨k,inBand,ratio,marks,transfer,?_,?_⟩
    · intro n c fc
      exact flat_blowdown_planes_parallel paper_unconditional_one_sided_disk_estimate s b shr fine A bl reg hits off fc c0
    intro x xs nh y ys level
    have km : k*inner ℝ x m≠0 := mul_ne_zero kp.ne' nh
    have xk : k • x ∈ P := (marks x).1.mp xs
    have xl : inner ℝ (k • x) m=k*inner ℝ x m := real_inner_smul_left _ _ _
    have nonzero : k • x≠0 := by intro h; rw [h,inner_zero_left] at xl; exact km xl.symm
    have face := a_known_affine_flat_plane_forces_the_entire_parallel_level_at_every_nonzero_singularity s fine shr A bl reg hits off lc c0 _ xk nonzero
    rw [xl] at face
    obtain ⟨_,core,_,_⟩ := (D.singular 0 D.origin univ univ_mem 0).exists
    obtain ⟨_,only⟩ := in_every_unmarked_original_blowdown_every_flat_height_is_a_singular_height_and_each_nonzero_flat_plane_has_exactly_one_curvature_singularity s fine shr A bl reg hits off core lc zero c0
    exact (only _ km face).unique ⟨ys,level⟩ ⟨xk,xl⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.RawEndLimit.on_a_uniform_band_of_comparable_original_scales_the_plane_direction_is_unchanged_and_the_noncentral_singular_column_points_line_up_exactly
