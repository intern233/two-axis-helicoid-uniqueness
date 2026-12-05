import TwoAxisHelicoid.PaperConnectedMaterialCaptureAtAnOriginalAnnularPointForcesUniformCoverageByAllExactConformalMeridiansInAnyCompactSubarcAwayFromOneExceptionalAngle
import TwoAxisHelicoid.PaperOneGenuineIntermediateZoomAtEveryNonzeroFirstMergerColumnRetainsAllIdealAnglesWithUnboundedExactFiberMultiplicityThroughoutItsEntirePuncturedCentralPlane
import TwoAxisHelicoid.PaperAtEveryIntermediateScaleAroundAnActualOffOriginConcentratingCoreTheWholeOriginalMaterialInEachBoundedWindowIsCapturedAndAnyLargeTransverseSectionIsForcedThroughTheExactCore
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold
/-- Compact, potentially uncountable families of meridians have a single threshold for entering each ball about the actual secondary curvature singularity. -/
theorem FirstMergerRawBlowdown.one_true_concentrating_secondary_column_is_reached_uniformly_by_all_original_exact_meridians_in_each_compact_angular_family_away_from_one_exception
    {s:PaperSurface}{o:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s o a)
    {N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){S:ChartedSpace ℂ s.image}(hS:IsComplexStructureOf s.image N S)
    (j:s.carrier≃ₜs.image)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    (d:OpenPartialHomeomorph s.image ℂ){r R:ℝ}(rp:0<r)(rR:r<R)
    (ad:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω s.image)
    (target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (cofinal:∀K:Set s.image,IsCompact K→∃t>r,∀z:ℂ,r<‖z‖→‖z‖<t→d.symm z∉K)
    (core:IsCompact d.sourceᶜ)(lim:Tendsto (fun p:s.image=>‖d p‖) (cocompact s.image) (𝓝 r))
    {n w:E3}(flat:IsFlatBlowdownPlane D.atlas n 0)(nz:w≠0)(ws:w∈D.P)(level:inner ℝ w n=0):
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    ∃t:ℕ→ℝ,(∀i,0<t i) ∧ Tendsto t (D.l:Filter ℕ) (𝓝 0) ∧ Tendsto (fun i=>a i/t i) (D.l:Filter ℕ) (𝓝 0) ∧
      (0:E3)∈ActualSecondaryCurvatureConcentrations s a t (fun _=>w) (D.l:Filter ℕ) ∧
      ∃e:ℂ,‖e‖=r ∧ ∀U∈𝓝 (0:E3),∀K:Set ℂ,IsCompact K→(∀v∈K,‖v‖=r)→e∉K→
        ∀ᶠ i in (D.l:Filter ℕ),∀u∈K,∃q:s.carrier,(t i)⁻¹ • (X i q-w)∈U ∧ j q∈d.source ∧ ∃h:ℝ,1<h ∧ d (j q)=h • u:=by
  classical
  intro X
  obtain ⟨t,tp,tz,az,sing,marks⟩:=D.some_intermediate_zoom_of_each_true_nonzero_column_has_a_genuine_central_curvature_concentration_and_unbounded_exact_fiber_multiplicity_for_all_ideal_marks_throughout_the_punctured_plane normal hS j jp d rp rR ad target cofinal core lim flat nz ws level
  refine ⟨t,tp,tz,az,sing,?_⟩
  let Z:=fun i (q:s.carrier)=>(t i)⁻¹ • (X i q-w)
  obtain ⟨p,here,high,_⟩:=every_true_curvature_concentration_of_a_moving_secondary_zoom_is_realized_on_the_same_filter_by_actual_cores_with_growing_original_intrinsic_control s o D.finer D.marks.positive (Eventually.of_forall tp) sing
  change Tendsto (fun i=>Z i (p i)) (D.l:Filter ℕ) (𝓝 0) at here
  have unscale(i:ℕ)(q:s.carrier):X i q=t i • Z i q+w:=by dsimp [Z];rw [smul_smul,mul_inv_cancel₀ (tp i).ne',one_smul];abel
  have center:Tendsto (fun i=>X i (p i)) (D.l:Filter ℕ) (𝓝 w):=by
    have z:= (tz.smul here).add_const w
    simpa only [←unscale,zero_smul,zero_add] using z
  let Y:=fun i (q:s.carrier)=>(t i)⁻¹ • (X i q-X i (p i))
  have translate(i:ℕ)(q:s.carrier):Y i q=Z i q-Z i (p i):=by
    calc
      Y i q=(t i)⁻¹ • ((X i q-w)-(X i (p i)-w)):=by dsimp only [Y];congr 1;abel
      _=Z i q-Z i (p i):=smul_sub _ _ _
  obtain ⟨P,pp,cap⟩:=all_material_is_captured_at_every_intermediate_zoom_about_a_nonzero_concentrating_original_core_and_each_sufficiently_wide_transverse_section_is_forced_through_the_core
  have all:=cap s D.marks.positive tp (D.marks.shrinks.mono_left D.finer) tz p nz center high
  let F:=d ∘ j
  let T:=j ⁻¹' d.source
  have Fc:ContinuousOn F T:=d.continuousOn.comp j.continuous.continuousOn (fun _ h=>h)
  apply connected_original_material_capture_forces_exact_radial_meridian_coverage_uniform_on_every_compact_angular_family_disjoint_from_one_fixed_exception D.l Z F T Fc rp 0
  intro U Uw
  obtain ⟨h,hp,inU⟩:=Metric.mem_nhds_iff.mp Uw
  let b:=h/(4*(P+1))
  have bp:0<b:=div_pos hp (by positivity)
  have mul:b*(4*(P+1))=h:=div_mul_cancel₀ _ (by positivity)
  have room:P*b+b<h:=by linarith only [mul,mul_pos pp bp,bp]
  let C:=fun i=>connectedComponentIn ((Y i) ⁻¹' ball 0 (P*b)) (p i)
  let J:=concentrationPlaneInclusion flat.1
  have zer:Tendsto (fun i=>t i*h) (D.l:Filter ℕ) (𝓝 0):=by simpa only [zero_mul] using tz.mul_const h
  have tail:=blowdown_points_away_from_origin_in_collar d core target lim D.marks.positive (D.marks.shrinks.mono_left D.finer) (half_pos (norm_pos_iff.mpr nz)) zero_lt_one
  refine ⟨C,?_,?_⟩
  · filter_upwards [tail,zer.eventually_lt_const (half_pos (norm_pos_iff.mpr nz)),here.eventually (ball_mem_nhds 0 bp)] with i tail' clearance close
    refine ⟨isPreconnected_connectedComponentIn,?_⟩
    intro q qc
    have yball:Y i q∈ball 0 (P*b):=connectedComponentIn_subset ((Y i) ⁻¹' ball 0 (P*b)) (p i) qc
    have zsm:‖Z i q‖<h:=by
      have h₁:=mem_ball_zero_iff.mp yball
      rw [translate,←dist_eq_norm] at h₁
      have tri:=dist_triangle (Z i q) (Z i (p i)) 0
      rw [dist_zero_right,dist_zero_right] at tri
      linarith only [room,h₁,mem_ball_zero_iff.mp close,tri]
    have lower:‖w‖/2≤‖a i • (j q:E3)‖:=by
      rw [jp];change ‖w‖/2≤‖X i q‖
      have tri:=dist_triangle w (X i q) 0
      rw [dist_comm w (X i q),dist_zero_right,dist_zero_right,dist_eq_norm,unscale i q,add_sub_cancel_right,norm_smul,Real.norm_of_nonneg (tp i).le] at tri
      rw [←unscale i q] at tri
      linarith only [tri,mul_lt_mul_of_pos_left zsm (tp i),clearance]
    obtain ⟨src,low,_⟩:=tail' (j q) lower
    exact ⟨inU (mem_ball_zero_iff.mpr zsm),src,low⟩
  · intro v vn V Vv
    obtain ⟨η,ηp,inV⟩:=Metric.mem_nhds_iff.mp Vv
    let β:=b/8
    have βp:0<β:=div_pos bp (by norm_num)
    let z:ℂ:=(β:ℂ)
    have zn:‖z‖=β:=by rw [show z=(β:ℂ) from rfl,Complex.norm_real,Real.norm_of_nonneg βp.le]
    filter_upwards [marks β βp β β βp η ηp 1,all b bp,here.eventually (ball_mem_nhds 0 βp)] with i fibers disk center
    obtain ⟨L,lc,ls⟩:=fibers z zn.ge zn.le (⟨v,vn⟩:RoundEndIdealCircle r)
    obtain ⟨l,hl⟩:=Finset.card_pos.mp (show 0<L.card by omega)
    obtain ⟨le,q,eq,_,ang⟩:=ls l hl
    have normZ:‖Z i q‖<2*β:=by
      change Z i q=J z+l • n at eq
      have tr:=norm_add_le (J z) (l • n)
      rw [(concentrationPlaneProjection_properties flat.1).2.2.2,zn,norm_smul,Real.norm_eq_abs,flat.1,mul_one] at tr
      rw [eq];linarith only [tr,le]
    have near:‖Y i q‖<b:=by
      rw [translate]
      have tr:=norm_sub_le (Z i q) (Z i (p i))
      linarith only [tr,normZ,mem_ball_zero_iff.mp center,show β=b/8 from rfl,bp]
    exact ⟨q,disk.1 q near,inV (mem_ball.mpr ang)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.FirstMergerRawBlowdown.one_true_concentrating_secondary_column_is_reached_uniformly_by_all_original_exact_meridians_in_each_compact_angular_family_away_from_one_exception
