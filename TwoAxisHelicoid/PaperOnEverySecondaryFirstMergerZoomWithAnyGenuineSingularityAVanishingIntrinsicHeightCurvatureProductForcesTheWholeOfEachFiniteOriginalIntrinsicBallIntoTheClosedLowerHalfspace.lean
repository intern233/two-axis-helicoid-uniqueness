import TwoAxisHelicoid.PaperAVanishingPositiveHeightCurvatureProductOnGrowingTrueIntrinsicWindowsMakesAllMaterialsNearEveryPositiveSecondarySingularityEscapeEveryFiniteWindow
import TwoAxisHelicoid.PaperInASecondaryZoomWithAVanishingIntrinsicPositiveHeightCurvatureProductEveryPositiveRegularHeightIsAbsentFromEveryBoundedTrueIntrinsicWindow
import TwoAxisHelicoid.PaperASecondarySingularLevelBelowTheMaterialOriginBoundsTheHeightReachedByAllFiniteLengthOriginalPathsWhoseIntrinsicWindowsAvoidItsTrueSingularPoint
set_option maxHeartbeats 1000000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- A positive regular height cannot be reached. At a positive singular
height the unique singular point is inaccessible, and the bounded-length
crossing theorem excludes every path to the other side. -/
theorem on_a_secondary_first_merger_zoom_with_one_genuine_singularity_a_vanishing_height_curvature_product_on_all_finite_true_path_windows_forces_uniform_nonpositive_height_on_every_such_window
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {w n:E3}(nz:w≠0)(wh:inner ℝ w n=0)(flat:IsFlatBlowdownPlane D.atlas n 0)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)(p:ℕ→s.carrier){c e:ℕ→ℝ}(grow:Tendsto c (D.l:Filter ℕ) atTop)(ez:Tendsto e (D.l:Filter ℕ) (𝓝 0)):
    let X:=fun i (u:s.carrier)=>a i • coordinateToEuclidean (s.position u)
    let o:=fun i=>X i (p i)
    let Z:=fun i (u:s.carrier)=>c i • (X i u-o i)
    let κ:=fun i=>surfaceCurvatureScale (fun v=>a i • s.position v)
    let S:=ActualSecondaryCurvatureConcentrations s a (fun i=>(c i)⁻¹) o (D.l:Filter ℕ)
    Tendsto o (D.l:Filter ℕ) (𝓝 w)→S.Nonempty→
    (∀M>0,∀ᶠ i in (D.l:Filter ℕ),∀u:s.carrier,HasShortPhysicalPath (X i) (p i) u (M/c i)→inner ℝ (Z i u) n*((c i)⁻¹*κ i u)≤e i)→
    ∀M>0,∀ε>0,∀ᶠ i in (D.l:Filter ℕ),∀u:s.carrier,HasShortPhysicalPath (X i) (p i) u (M/c i)→inner ℝ (Z i u) n<ε := by
  classical
  intro X o Z κ S pw live law M mp ε ep
  let H:=ε/2
  have hp:0<H:=half_pos ep
  by_cases hasLevel:∃x∈S,inner ℝ x n=H
  · obtain ⟨x,xs,level⟩:=hasLevel
    have positive:0< inner ℝ x n:=level ▸ hp
    have avoid:=a_vanishing_positive_height_curvature_bound_on_all_fixed_true_path_windows_forces_every_sheet_near_a_positive_secondary_singularity_to_escape_each_such_window s D.l D.finer p nz D.marks.positive (D.marks.shrinks.mono_left D.finer) grow ez pw law x xs positive
    have neg:IsFlatBlowdownPlane D.atlas (-n) 0:=by simpa only [neg_zero] using flat_plane_neg_normal D.atlas flat
    have ortho:inner ℝ w (-n)=0:=by rw [inner_neg_right,wh,neg_zero]
    have below:inner ℝ x (-n)<0:=by rw [inner_neg_right];linarith only [positive]
    have wall:=a_secondary_singular_level_below_the_material_origin_bounds_from_below_every_finite_true_intrinsic_window_that_stays_away_from_its_singular_point D nz ortho neg normal p grow pw x xs below avoid M mp H hp
    filter_upwards [wall] with i blocked u path
    have h:=blocked u path
    change inner ℝ x (-n)-H< inner ℝ (Z i u) (-n) at h
    rw [inner_neg_right,inner_neg_right,level] at h
    dsimp only [H] at h
    linarith only [h]
  · push Not at hasLevel
    have absent:=under_a_vanishing_height_curvature_product_on_true_intrinsic_windows_every_positive_regular_height_is_omitted_by_each_finite_window_of_a_first_merger_zoom_with_a_true_singularity D nz wh flat normal p grow ez pw live law H hp hasLevel M mp
    filter_upwards [absent] with i miss u path
    by_contra! above
    obtain ⟨γ,k,bound,lip⟩:=path
    let F:=fun t:unitInterval=>inner ℝ (Z i (γ t)) n
    have phys:Continuous (X i):=by dsimp only [X];exact (coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous).const_smul (a i)
    have zc:Continuous (Z i):=by dsimp only [Z];exact (phys.sub continuous_const).const_smul (c i)
    have fc:Continuous F:=(zc.comp γ.continuous).inner continuous_const
    have origin:Z i (p i)=0:=by simp only [Z,o,sub_self,smul_zero]
    have lhs:F 0≤H:=by simpa only [F,γ.source,origin,inner_zero_left] using hp.le
    have rhs:H≤F 1:=by simpa only [F,γ.target] using (show H≤ inner ℝ (Z i u) n from (half_lt_self ep).le.trans above)
    obtain ⟨j,hj⟩:=intermediate_value_univ (f:=F) 0 1 fc (show H∈Icc (F 0) (F 1) from ⟨lhs,rhs⟩)
    exact miss _ (short_original_physical_path_has_a_short_prefix γ k bound lip j) hj
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.on_a_secondary_first_merger_zoom_with_one_genuine_singularity_a_vanishing_height_curvature_product_on_all_finite_true_path_windows_forces_uniform_nonpositive_height_on_every_such_window
