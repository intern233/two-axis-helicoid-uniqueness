import TwoAxisHelicoid.PaperEveryFirstMergerHasAnUpperVariationalMacroscopicSpiralCoreWhereThePositiveCurvatureTestEitherHoldsOnEveryFixedSpatialWindowOrFailsOnlyOnActualSheetsEscapingEveryIntrinsicWindowAtTheExactCoreScale
import TwoAxisHelicoid.PaperAnEscapingPositiveOriginalSheetInOneBoundedSpatialCurvatureWindowForcesFailureOfWeakChordArcAtAllLargeFixedCurvatureRadiiWhileFiniteIntrinsicCurvatureControlProtectsEverySmallRadius
import TwoAxisHelicoid.PaperEveryChosenGrowingControlOriginalCurvatureCoreAtANonzeroFlatLevelOfTheFirstMergerHasAUniformTrueEquatorialConeEstimateInItsOwnCurvatureUnitsOnTheSameFilter
set_option maxHeartbeats 850000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- The same optimal spiral core gives either the positive first-crossing
input on every fixed spatial window or an actual sequence in one bounded
curvature-scale spatial window at unbounded true intrinsic distance. -/
theorem at_an_upper_variational_spiral_core_of_every_first_merger_either_the_positive_spatial_curvature_test_holds_or_the_same_core_has_good_small_and_bad_large_weak_chord_radii_in_its_own_curvature_units:
    ∃δ>0,δ<1/2 ∧ ∃γ>0,∃A>0,∀{s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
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
    ∃C>0,(∀K>0,∀ᶠ i in (D.l:Filter ℕ),∀u:s.carrier,HasShortPhysicalPath (X i) (p i) u (K/c i)→0≤h i u→d i u*κ i u≤C) ∧
      ((∀K>0,∀ᶠ i in (D.l:Filter ℕ),∀u:s.carrier,0≤h i u→d i u*c i≤K→d i u*κ i u≤C) ∨
        ∃K>0,∃q:ℕ→s.carrier,(∀ᶠ i in (D.l:Filter ℕ),0≤h i (q i) ∧ d i (q i)*c i≤K ∧ C<d i (q i)*κ i (q i)) ∧
          (∀M>0,∀ᶠ i in (D.l:Filter ℕ),¬HasShortPhysicalPath (X i) (p i) (q i) (M/c i)) ∧
          (∀ᶠ i in (D.l:Filter ℕ),∀r>0,r≤ min 1 ((A/4)/2)/c i→OriginalWeakChordArcAt s (a i) δ (p i) r) ∧
          ∃B>0,∀M≥B,∀ᶠ i in (D.l:Filter ℕ),¬OriginalWeakChordArcAt s (a i) δ (p i) (M/c i)) := by
  obtain ⟨δ,dp,half,traps⟩:=an_intrinsically_escaping_original_sheet_in_a_bounded_spatial_curvature_window_forces_all_large_fixed_own_radii_to_fail_weak_chord_arc_while_every_small_radius_at_a_controlled_core_succeeds
  obtain ⟨γ,gp,A,Ap,build⟩:=every_first_merger_has_an_upper_variational_spiral_core_with_one_positive_halfspace_reciprocal_curvature_threshold_on_all_intrinsic_windows_and_with_spatial_failures_only_on_genuinely_intrinsically_escaping_sheets
  refine ⟨δ,dp,half,γ,gp,A,Ap,?_⟩
  intro s core a D m flat ν normal X κ
  obtain ⟨n,sg,cn,w,ws,wh,wu,p,pw,pc,graphs,affine,full,cone,C,cp,interior,either⟩:=build D flat normal
  refine ⟨n,sg,cn,w,ws,wh,wu,p,pw,pc,graphs,affine,full,cone,C,cp,interior,?_⟩
  rcases either with good|⟨K,kp,q,found,remote⟩
  · exact Or.inl good
  · have nz:w≠0:=norm_ne_zero_iff.mp (by rw [wu];norm_num)
    have split:=traps s p q nz (show 0<A/4 by positivity) kp D.marks.positive (D.marks.shrinks.mono_left D.finer) pw pc full (found.mono fun _ f=>f.2.1) remote
    exact Or.inr ⟨K,kp,q,found,remote,split⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.at_an_upper_variational_spiral_core_of_every_first_merger_either_the_positive_spatial_curvature_test_holds_or_the_same_core_has_good_small_and_bad_large_weak_chord_radii_in_its_own_curvature_units
