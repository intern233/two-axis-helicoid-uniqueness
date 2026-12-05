import TwoAxisHelicoid.PaperASecondarySingularLevelBelowTheMaterialOriginBoundsTheHeightReachedByAllFiniteLengthOriginalPathsWhoseIntrinsicWindowsAvoidItsTrueSingularPoint
import TwoAxisHelicoid.PaperEveryActualMaterialMarkNearAGenuineSecondarySingularityAboveTheFullUpperVariationalBarrierEscapesEveryFiniteIntrinsicWindowOfTheCoreRegardlessOfItsOwnCurvature
import TwoAxisHelicoid.PaperInTheExactCurvatureNormalizationOfAnUpperVariationalCoreAnyGenuineSecondarySingularityForcesAnotherAtOrBelowMinusTheFullVariationalWeight
set_option maxHeartbeats 800000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- An intermediate negative singular height would trap every bounded
intrinsic window strictly above the variational barrier. All such windows
would then have one curvature bound, so mixed CM packing would rule out
that singularity itself. -/
theorem the_whole_open_horizontal_interval_from_minus_the_full_variational_weight_to_zero_is_free_of_genuine_secondary_singularities_at_the_exact_scale_of_any_upper_variational_first_merger_core
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {w n:E3}(nz:w≠0)(wh:inner ℝ w n=0)(flat:IsFlatBlowdownPlane D.atlas n 0)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (p:ℕ→s.carrier){A:ℝ}(Ap:0<A):
    let X:=fun i (u:s.carrier)=>a i • coordinateToEuclidean (s.position u)
    let κ:=fun i=>surfaceCurvatureScale (fun v=>a i • s.position v)
    let c:=fun i=>κ i (p i)
    let o:=fun i=>X i (p i)
    let h:=fun i (u:s.carrier)=>inner ℝ (X i u-o i) n
    Tendsto o (D.l:Filter ℕ) (𝓝 w)→Tendsto c (D.l:Filter ℕ) atTop→
    (∀M>0,∀e>0,∀ᶠ i in (D.l:Filter ℕ),∀u:s.carrier,HasShortPhysicalPath (X i) (p i) u (M/c i)→(h i u+(A-e)/c i)*κ i u≤A)→
    ∀x∈ActualSecondaryCurvatureConcentrations s a (fun i=>(c i)⁻¹) o (D.l:Filter ℕ),inner ℝ x n≤ -A ∨ 0≤ inner ℝ x n := by
  intro X κ c o h pw grow law x hit
  by_contra! neg
  obtain ⟨above,below⟩:=neg
  let Z:=fun i (u:s.carrier)=>c i • (X i u-o i)
  have az:=D.marks.shrinks.mono_left D.finer
  have avoids:=all_material_marks_near_any_genuine_secondary_singularity_above_the_full_upper_variational_barrier_escape_each_finite_intrinsic_window_regardless_of_their_own_curvature s D.l D.finer p nz Ap flat.1 D.marks.positive az pw grow law x hit above
  have wall:=a_secondary_singular_level_below_the_material_origin_bounds_from_below_every_finite_true_intrinsic_window_that_stays_away_from_its_singular_point D nz wh flat normal p grow pw x hit below avoids
  let e:=(inner ℝ x n+A)/4
  have ep:0<e:=by dsimp only [e];linarith only [above]
  have pos:=(grow.eventually_gt_atTop 0).mono fun i ci=>inv_pos.mpr ci
  obtain ⟨q,cq,_,_⟩:=every_true_curvature_concentration_of_a_moving_secondary_zoom_is_realized_on_the_same_filter_by_actual_cores_with_growing_original_intrinsic_control s core D.finer D.marks.positive pos hit
  have near:Tendsto (fun i=>Z i (q i)) (D.l:Filter ℕ) (𝓝 x):=by simpa only [inv_inv] using cq
  have escape(M:ℝ)(mp:0<M):∀ᶠ i in (D.l:Filter ℕ),¬HasShortPhysicalPath (X i) (p i) (q i) (M/c i):=by
    obtain ⟨r,rp,avoid⟩:=avoids M mp
    filter_upwards [avoid,near.eventually (ball_mem_nhds x rp)] with i blocked loc
    exact blocked (q i) loc
  let T:=‖x‖+1
  have tp:0<T:=by dsimp only [T];positivity
  have window:∀ᶠ i in (D.l:Filter ℕ),dist (X i (q i)) (o i)*c i≤T:=by
    filter_upwards [near.norm.eventually_lt_const (show ‖x‖<T by dsimp only [T];linarith),grow.eventually_gt_atTop 0] with i less ci
    change ‖c i • (X i (q i)-o i)‖<T at less
    rw [norm_smul,Real.norm_of_nonneg ci.le,←dist_eq_norm,mul_comm] at less
    exact less.le
  have controlled(M:ℝ)(mp:0<M):∀ᶠ i in (D.l:Filter ℕ),∀u:s.carrier,HasShortPhysicalPath (X i) (p i) u (M/c i)→
      (c i)⁻¹*κ i u≤A/e:=by
    filter_upwards [wall M mp e ep,law M mp e ep,grow.eventually_gt_atTop 0] with i stand variation ci u path
    have height:=stand u path
    change inner ℝ x n-e< inner ℝ (c i • (X i u-o i)) n at height
    rw [real_inner_smul_left] at height
    change inner ℝ x n-e<c i*h i u at height
    have coeff:e/c i≤h i u+(A-e)/c i:=by
      apply (div_le_iff₀ ci).mpr
      rw [add_mul,div_mul_cancel₀ _ ci.ne',mul_comm (h i u)]
      dsimp only [e] at height ep ⊢
      linarith only [height,ep]
    have limited:=(mul_le_mul_of_nonneg_right coeff (surfaceCurvatureScale_nonnegative (fun z=>a i • s.position z) u)).trans (variation u path)
    apply (le_div_iff₀ ep).mpr
    change e/c i*κ i u≤A at limited
    convert limited using 1;ring
  obtain ⟨_,_,force⟩:=an_intrinsically_escaping_original_sheet_at_bounded_spatial_distance_from_a_remote_curvature_core_forces_a_genuine_secondary_singularity_in_any_closed_region_whose_complement_is_controlled_in_all_fixed_intrinsic_windows tp
  obtain ⟨y,_,empty,_⟩:=force s D.l p q nz D.marks.positive az pw grow window ∅ isClosed_empty
    ⟨A/e,div_pos Ap ep,fun M mp=>(controlled M mp).mono fun _ cap u path _=>cap u path⟩ escape
  exact empty
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_whole_open_horizontal_interval_from_minus_the_full_variational_weight_to_zero_is_free_of_genuine_secondary_singularities_at_the_exact_scale_of_any_upper_variational_first_merger_core
