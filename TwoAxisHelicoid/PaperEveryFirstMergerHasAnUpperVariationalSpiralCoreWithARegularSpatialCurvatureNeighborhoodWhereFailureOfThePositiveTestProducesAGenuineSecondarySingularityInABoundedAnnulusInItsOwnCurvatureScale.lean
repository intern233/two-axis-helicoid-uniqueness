import TwoAxisHelicoid.PaperAFiniteIntrinsicControlWindowInAnyRemoteSecondaryNormalizationGivesAFixedAllMaterialCurvatureBoundAndAnOpenNeighborhoodFreeOfSecondaryConcentrationsAtItsLimitPoint
import TwoAxisHelicoid.PaperAtAnUpperVariationalSpiralOfEveryFirstMergerEitherThePositiveSpatialCurvatureTestHoldsOnAllOwnWindowsOrTheSameActualCurvatureCenterHasGoodSmallAndBadLargeWeakChordArcRadiiAtItsCurvatureScale
set_option maxHeartbeats 850000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- At the exact curvature scale of the upper variational spiral core,
all material is uniformly regular near the origin. Failure of the
positive spatial test now places a genuine concentration in a bounded
annulus in this same normalization. -/
theorem every_first_merger_has_an_upper_variational_spiral_core_with_a_regular_curvature_neighborhood_where_failure_of_the_positive_test_forces_a_true_secondary_curvature_singularity_in_a_bounded_annulus_at_the_exact_core_scale:
    ∃δ>0,δ<1/2 ∧ ∃γ>0,∃A>0,∃β>0,∃H>0,∃W:ℝ→ℝ,(∀K>0,0<W K) ∧ ∀{s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {m:E3},IsFlatBlowdownPlane D.atlas m 0→∀{ν:E3→E3},IsGeometricUnitNormalField s.image ν→
    let X:=fun i (u:s.carrier)=>a i • coordinateToEuclidean (s.position u)
    let κ:=fun i=>surfaceCurvatureScale (fun v=>a i • s.position v)
    ∃n:E3,(n=m ∨ n= -m) ∧ IsFlatBlowdownPlane D.atlas n 0 ∧ ∃w∈D.P,inner ℝ w n=0 ∧ ‖w‖=1 ∧
    ∃p:ℕ→s.carrier,
    let d:=fun i (u:s.carrier)=>dist (X i u) (X i (p i))
    let h:=fun i (u:s.carrier)=>inner ℝ (X i u-X i (p i)) n
    let c:=fun i=>κ i (p i)
    Tendsto (fun i=>X i (p i)) (D.l:Filter ℕ) (𝓝 w) ∧ Tendsto c (D.l:Filter ℕ) atTop ∧
    (∃σ L E:ℝ,0<σ ∧ 0<L ∧ 1≤E ∧ ∀ᶠ i in (D.l:Filter ℕ),Nonempty (OppositelyOrientedOriginalInterleavingSheets s ν (a i) (p i) (E/c i) L 24 σ)) ∧
    (∀K>0,∀δ>0,∀ᶠ i in (D.l:Filter ℕ),∀q:s.carrier,HasShortPhysicalPath (X i) (p i) q (K/c i)→(h i q+(A-δ)/c i)*κ i q≤A) ∧
    (∀ᶠ i in (D.l:Filter ℕ),∀u:s.carrier,HasShortPhysicalPath (X i) (p i) u ((A/4)/c i)→κ i u≤2*c i) ∧
    (∃J>0,∃r>0,∀ᶠ i in (D.l:Filter ℕ),∀u:s.carrier,J≤d i u*c i→d i u<r→|h i u|≤γ*d i u→γ*d i u*κ i u<1) ∧
    (∀ᶠ i in (D.l:Filter ℕ),∀u:s.carrier,d i u*c i≤β→(c i)⁻¹*κ i u≤H) ∧
    (∀x∈ActualSecondaryCurvatureConcentrations s a (fun i=>(c i)⁻¹) (fun i=>X i (p i)) (D.l:Filter ℕ),β≤‖x‖) ∧
    ∃C>0,(∀K>0,∀ᶠ i in (D.l:Filter ℕ),∀u:s.carrier,HasShortPhysicalPath (X i) (p i) u (K/c i)→0≤h i u→d i u*κ i u≤C) ∧
      ((∀K>0,∀ᶠ i in (D.l:Filter ℕ),∀u:s.carrier,0≤h i u→d i u*c i≤K→d i u*κ i u≤C) ∨
        ∃K>0,∃q:ℕ→s.carrier,(∀ᶠ i in (D.l:Filter ℕ),0≤h i (q i) ∧ d i (q i)*c i≤K ∧ C<d i (q i)*κ i (q i)) ∧
          (∀M>0,∀ᶠ i in (D.l:Filter ℕ),¬HasShortPhysicalPath (X i) (p i) (q i) (M/c i)) ∧
          (∀ᶠ i in (D.l:Filter ℕ),∀r>0,r≤ min 1 ((A/4)/2)/c i→OriginalWeakChordArcAt s (a i) δ (p i) r) ∧
          (∃x∈ActualSecondaryCurvatureConcentrations s a (fun i=>(c i)⁻¹) (fun i=>X i (p i)) (D.l:Filter ℕ),β≤‖x‖ ∧ ‖x‖≤W K) ∧
          ∃B>0,∀M≥B,∀ᶠ i in (D.l:Filter ℕ),¬OriginalWeakChordArcAt s (a i) δ (p i) (M/c i)) := by
  obtain ⟨δ,dp,half,γ,gp,A,Ap,all⟩:=at_an_upper_variational_spiral_core_of_every_first_merger_either_the_positive_spatial_curvature_test_holds_or_the_same_core_has_good_small_and_bad_large_weak_chord_radii_in_its_own_curvature_units
  obtain ⟨β,bp,H,hp,safe⟩:=a_fixed_intrinsic_curvature_window_at_a_moving_remote_mark_gives_actual_spatial_curvature_control_and_excludes_all_true_secondary_concentrations_in_a_fixed_neighborhood_of_its_limit (show 0<A/4 by positivity)
  classical
  let W:=fun K:ℝ=>if pos:0<K then (an_original_sheet_escaping_all_intrinsic_windows_but_remaining_in_one_bounded_spatial_window_of_a_remote_curvature_core_forces_a_genuine_secondary_concentration_in_a_fixed_larger_ball pos).choose else 1
  have positive(K:ℝ)(kp:0<K):0<W K:=by dsimp only [W];rw [dite_eq_left kp];exact (an_original_sheet_escaping_all_intrinsic_windows_but_remaining_in_one_bounded_spatial_window_of_a_remote_curvature_core_forces_a_genuine_secondary_concentration_in_a_fixed_larger_ball kp).choose_spec.1
  refine ⟨δ,dp,half,γ,gp,A,Ap,β,bp,H,hp,W,positive,?_⟩
  intro s core a D m flat ν normal X κ
  obtain ⟨n,sg,cn,w,ws,wh,wu,p,pw,pc,graphs,affine,full,cone,C,cp,interior,either⟩:=all D flat normal
  let c:=fun i=>κ i (p i)
  let o:=fun i=>X i (p i)
  have nz:w≠0:=norm_ne_zero_iff.mp (by rw [wu];norm_num)
  have centered:Tendsto (fun i=>c i • (X i (p i)-o i)) (D.l:Filter ℕ) (𝓝 0):=by simp only [o,sub_self,smul_zero];exact tendsto_const_nhds
  obtain ⟨cap,away⟩:=safe s D.l p o nz D.marks.positive (D.marks.shrinks.mono_left D.finer) pc pw centered full
  have protect(x:E3)(hit:x∈ActualSecondaryCurvatureConcentrations s a (fun i=>(c i)⁻¹) o (D.l:Filter ℕ)):β≤‖x‖:=by simpa only [dist_zero_right] using away x hit
  refine ⟨n,sg,cn,w,ws,wh,wu,p,pw,pc,graphs,affine,full,cone,?_,protect,C,cp,interior,?_⟩
  · filter_upwards [cap,pc.eventually_gt_atTop 0] with i f ci u near
    apply f u
    rw [dist_zero_right,norm_smul,Real.norm_of_nonneg ci.le,←dist_eq_norm,mul_comm]
    exact near
  · rcases either with good|⟨K,kp,q,found,remote,small,large⟩
    · exact Or.inl good
    · have force:=(an_original_sheet_escaping_all_intrinsic_windows_but_remaining_in_one_bounded_spatial_window_of_a_remote_curvature_core_forces_a_genuine_secondary_concentration_in_a_fixed_larger_ball kp).choose_spec.2
      obtain ⟨x,hit,within⟩:=force s D.l p q nz D.marks.positive (D.marks.shrinks.mono_left D.finer) pw pc (found.mono fun _ a=>a.2.1) remote
      have out:‖x‖≤W K:=by dsimp only [W];rwa [dite_eq_left kp]
      exact Or.inr ⟨K,kp,q,found,remote,small,⟨x,hit,protect x hit,out⟩,large⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_first_merger_has_an_upper_variational_spiral_core_with_a_regular_curvature_neighborhood_where_failure_of_the_positive_test_forces_a_true_secondary_curvature_singularity_in_a_bounded_annulus_at_the_exact_core_scale
