import TwoAxisHelicoid.PaperAtAnyRegularGenuineLimitPointWithAProportionalOriginalCurvatureWindowOneFullSameLeafGaussDiskHasThePrescribedPhysicalScale
import TwoAxisHelicoid.PaperAtEveryNonzeroSingularityOfOneSpecifiedOriginalBlowdownTheSameFullFilterHasUniformCurvatureOnAllProportionalWindowsAboutItsActualEquatorialCone
import TwoAxisHelicoid.PaperUniformLeafPhysicalHeightSlope
import TwoAxisHelicoid.FiniteGaussDifferentialMetric
import TwoAxisHelicoid.PaperFirstMergerBlowdownCarriesTrueNormalizedMarks
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace Manifold ContDiff
/-- The estimate applies to all tangent vectors and every strict supporting
halfspace of the leaf. The window radius and aperture are independent of the
height of the marked leaf. -/
theorem near_each_nonzero_central_singularity_the_equatorial_part_of_any_true_primary_leaf_obeys_a_scale_invariant_logarithmic_height_slope_bound_for_every_supporting_normal
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a):
    ∃η>0,∃C>0,∀{n w:E3},w∈D.P → w≠0 → IsFlatBlowdownPlane D.atlas n (inner ℝ w n) →
      ∀{x:E3},x∈D.L\D.P → x≠w → dist x w<‖w‖/4 → |inner ℝ (x-w) n|<η*dist x w →
      ∀m:E3,∀b:ℝ,(∀v∈D.atlas.leaf x,b< inner ℝ v m) → ∀u∈D.atlas.tangentPlane x,
      dist x w*|inner ℝ (coordinateToEuclidean u) m|≤C*(inner ℝ x m-b)*‖coordinateToEuclidean u‖:=by
  obtain ⟨η,ep,wedge⟩:=every_nonzero_singularity_of_a_specified_unmarked_blowdown_has_proportional_original_curvature_windows_on_its_entire_equatorial_cone_around_the_true_level_normal s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside
  obtain ⟨d,k,dp,ds,kp,patch⟩:=a_proportional_window_of_true_original_material_curvature_gives_a_genuine_same_leaf_normalized_gauss_disk_with_physical_scale_one_fixed_multiple_of_the_window_length s D.finer D.atlas D.singular D.hits D.outside η 48 ep
  let C:=8/(d*k)
  have cp:0<C:=by dsimp only [C];positivity
  refine ⟨η,ep,C,cp,?_⟩
  intro n w ws nz flat x xr ne near narrow m b pos u um
  let t:=dist x w
  have tp:0<t:=dist_pos.mpr ne
  obtain ⟨Q,g,leaf,_,_,der⟩:=patch x xr t tp ((wedge ws nz flat x ne near narrow).2)
  have zero:(0:ℂ)∈ball 0 (1/4096:ℝ):=mem_ball_self (by norm_num)
  rw [←D.atlas.tangentPlane_eq_of_patch xr Q zero Q.center] at um
  obtain ⟨v,rfl⟩:=um
  let Y:=coordinateToEuclidean ∘ Q.position
  let F:=coordinateToEuclidean.comp (fderiv ℝ Q.position 0)
  have dy:HasFDerivAt Y F 0:=coordinateToEuclidean.hasFDerivAt.comp 0 (Q.analytic 0 zero).differentiableAt.hasFDerivAt
  have Fnorm:k*t/2*‖v‖≤‖F v‖:=by
    change _≤‖coordinateToEuclidean (fderiv ℝ Q.position 0 v)‖
    rw [(der 0 (mem_ball_self dp)).fderiv,smul_apply,map_smul,norm_smul,Real.norm_of_nonneg (mul_pos kp tp).le,finite_gauss_differential_speed]
    nlinarith only [mul_nonneg (mul_nonneg (mul_pos kp tp).le (Complex.normSq_nonneg (g 0))) (norm_nonneg v)]
  let T:=innerSL ℝ m
  have action(z:E3):T z=inner ℝ z m:=by change inner ℝ m z=inner ℝ z m;exact real_inner_comm z m
  let h:=fun z:ℂ=>T (Y z)-b
  have harm:HarmonicOnNhd h (ball 0 d):=fun z hz=>(((Q.harmonic z (ball_subset_ball ds.le hz)).comp_CLM coordinateToEuclidean).comp_CLM T).sub (harmonicAt_const (c:=b))
  have h0:h 0=inner ℝ x m-b:=by change T (Y 0)-b=_;rw [action,show Y 0=x from Q.center]
  have hpos:0<h 0:=by rw [h0];exact sub_pos.mpr (pos _ (D.atlas.mem_leaf_self _))
  have bd:=positive_harmonic_disk_gradient dp harm hpos (fun z hz=>by
    change 0≤T (Y z)-b
    rw [action];exact (sub_pos.mpr (pos _ (leaf z (ball_subset_closedBall hz)))).le) v
  have dh:HasFDerivAt h (T.comp F) 0:=(T.hasFDerivAt.comp 0 dy).sub_const b
  rw [dh.fderiv] at bd
  have val:|inner ℝ (F v) m|≤4*(inner ℝ x m-b)/d*‖v‖:=by simpa only [ContinuousLinearMap.comp_apply,action,Real.norm_eq_abs,h0] using bd
  have hx:=sub_pos.mpr (pos _ (D.atlas.mem_leaf_self _))
  have rs:0≤C*(inner ℝ x m-b):=mul_nonneg cp.le hx.le
  change t*|inner ℝ (F v) m|≤C*(inner ℝ x m-b)*‖F v‖
  refine (mul_le_mul_of_nonneg_left val tp.le).trans (le_trans ?_ (mul_le_mul_of_nonneg_left Fnorm rs))
  dsimp only [C]
  field_simp
  ring_nf
  rfl
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.near_each_nonzero_central_singularity_the_equatorial_part_of_any_true_primary_leaf_obeys_a_scale_invariant_logarithmic_height_slope_bound_for_every_supporting_normal
