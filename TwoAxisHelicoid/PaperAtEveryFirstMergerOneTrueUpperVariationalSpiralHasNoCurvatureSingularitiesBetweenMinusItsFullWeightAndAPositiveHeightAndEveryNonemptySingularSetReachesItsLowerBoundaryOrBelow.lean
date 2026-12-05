import TwoAxisHelicoid.PaperTheWholeOpenHorizontalIntervalFromMinusTheFullVariationalWeightUpToTheOriginHasNoGenuineSecondarySingularitiesInTheExactScaleOfAnyUpperVariationalFirstMergerCore
import TwoAxisHelicoid.PaperEveryUpperVariationalFirstMergerSpiralHasAnEntireRegularHorizontalSlabAcrossItsExactCurvatureScaleOriginAndEitherAllSingularitiesLieStrictlyBelowOrABoundedAnnularSingularityForcesLargeWeakChordFailure
set_option maxHeartbeats 900000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- The full variational weight is the excluded vertical depth on the
same exact unit-curvature normalization of a genuine first-merger
spiral. Any singular set reaches at least that depth. -/
theorem at_every_first_merger_one_true_variational_spiral_has_an_entire_regular_horizontal_slab_from_minus_its_full_weight_to_positive_height_and_every_nonempty_singular_set_reaches_the_lower_boundary_or_below:
    ∃δ>0,∃A>0,∃β>0,∃H>0,∃W:ℝ→ℝ,(∀K>0,0<W K) ∧ ∀{s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {m:E3},IsFlatBlowdownPlane D.atlas m 0→∀{ν:E3→E3},IsGeometricUnitNormalField s.image ν→
    let X:=fun i (u:s.carrier)=>a i • coordinateToEuclidean (s.position u)
    let κ:=fun i=>surfaceCurvatureScale (fun v=>a i • s.position v)
    ∃n:E3,(n=m ∨ n= -m) ∧ IsFlatBlowdownPlane D.atlas n 0 ∧ ∃w∈D.P,inner ℝ w n=0 ∧ ‖w‖=1 ∧
    ∃p:ℕ→s.carrier,
    let o:=fun i=>X i (p i)
    let d:=fun i (u:s.carrier)=>dist (X i u) (o i)
    let h:=fun i (u:s.carrier)=>inner ℝ (X i u-o i) n
    let c:=fun i=>κ i (p i)
    let S:=ActualSecondaryCurvatureConcentrations s a (fun i=>(c i)⁻¹) o (D.l:Filter ℕ)
    Tendsto o (D.l:Filter ℕ) (𝓝 w) ∧ Tendsto c (D.l:Filter ℕ) atTop ∧
    (∃σ L E:ℝ,0<σ ∧ 0<L ∧ 1≤E ∧ ∀ᶠ i in (D.l:Filter ℕ),Nonempty (OppositelyOrientedOriginalInterleavingSheets s ν (a i) (p i) (E/c i) L 24 σ)) ∧
    (∀K>0,∀e>0,∀ᶠ i in (D.l:Filter ℕ),∀q:s.carrier,HasShortPhysicalPath (X i) (p i) q (K/c i)→(h i q+(A-e)/c i)*κ i q≤A) ∧
    (∀ᶠ i in (D.l:Filter ℕ),∀u:s.carrier,d i u*c i≤β→(c i)⁻¹*κ i u≤H) ∧
    ∃η>0,(∀x∈S,inner ℝ x n≤ -A ∨ η≤ inner ℝ x n) ∧ (S.Nonempty→∃x∈S,inner ℝ x n≤ -A) ∧
      (∀K:Set E3,IsCompact K→(∀x∈K,-A< inner ℝ x n ∧ inner ℝ x n<η)→∃U:Set E3,IsOpen U ∧ K⊆U ∧ ∃B>0,
        ∀ᶠ i in (D.l:Filter ℕ),∀u:s.carrier,c i • (X i u-o i)∈U→(c i)⁻¹*κ i u≤B) ∧
      ∃C>0,(((∀x∈S,inner ℝ x n≤ -A) ∧
        ∀K>0,∀ᶠ i in (D.l:Filter ℕ),∀u:s.carrier,0≤h i u→d i u*c i≤K→d i u*κ i u≤C) ∨
        ∃K>0,∃q:ℕ→s.carrier,(∀ᶠ i in (D.l:Filter ℕ),0≤h i (q i) ∧ d i (q i)*c i≤K ∧ C<d i (q i)*κ i (q i)) ∧
          (∀M>0,∀ᶠ i in (D.l:Filter ℕ),¬HasShortPhysicalPath (X i) (p i) (q i) (M/c i)) ∧
          (∃x∈S,inner ℝ x n≤ -A ∧ ‖x‖≤W K) ∧ ∃B>0,∀M≥B,∀ᶠ i in (D.l:Filter ℕ),¬OriginalWeakChordArcAt s (a i) δ (p i) (M/c i)) := by
  classical
  obtain ⟨δ,dp,A,Ap,β,bp,H,hp,_,_,prior⟩:=at_the_exact_curvature_scale_of_an_upper_variational_spiral_of_every_first_merger_an_entire_horizontal_slab_is_regular_and_either_every_singularity_is_strictly_below_it_or_there_is_an_annular_singularity_and_weak_chord_failure
  let W:=fun K:ℝ=>if pos:0<K then (an_intrinsically_escaping_sheet_in_one_bounded_window_at_an_upper_variational_core_forces_a_genuine_secondary_singularity_at_signed_height_at_most_minus_the_full_variational_weight pos).choose else 1
  have wp(K:ℝ)(kp:0<K):0<W K:=by dsimp only [W];rw [dite_eq_left kp];exact (an_intrinsically_escaping_sheet_in_one_bounded_window_at_an_upper_variational_core_forces_a_genuine_secondary_singularity_at_signed_height_at_most_minus_the_full_variational_weight kp).choose_spec.1
  refine ⟨δ,dp,A,Ap,β,bp,H,hp,W,wp,?_⟩
  intro s core a D m flat ν normal X κ
  obtain ⟨n,sg,cn,w,ws,wh,wu,p,pw,pc,graphs,law,cap,η,ep,gap,_,C,cp,either⟩:=prior D flat normal
  let o:=fun i=>X i (p i)
  let c:=fun i=>κ i (p i)
  let S:=ActualSecondaryCurvatureConcentrations s a (fun i=>(c i)⁻¹) o (D.l:Filter ℕ)
  have nz:w≠0:=norm_ne_zero_iff.mp (by rw [wu];norm_num)
  have az:=D.marks.shrinks.mono_left D.finer
  have sharp(x:E3)(xs:x∈S):inner ℝ x n≤ -A ∨ η≤ inner ℝ x n:=by
    rcases the_whole_open_horizontal_interval_from_minus_the_full_variational_weight_to_zero_is_free_of_genuine_secondary_singularities_at_the_exact_scale_of_any_upper_variational_first_merger_core D nz wh cn normal p Ap pw pc law x xs with low|pos
    · exact Or.inl low
    · exact Or.inr (by simpa only [abs_of_nonneg pos] using gap x xs)
  have low:=any_genuine_secondary_curvature_singularity_in_the_exact_normalization_of_an_upper_variational_core_forces_a_genuine_singularity_at_or_below_minus_its_full_variational_weight s D.l D.finer p nz Ap D.marks.positive az pw pc law
  refine ⟨n,sg,cn,w,ws,wh,wu,p,pw,pc,graphs,law,cap,η,ep,sharp,low,?_,C,cp,?_⟩
  · intro K compact within
    have free(x:E3)(xk:x∈K):x∉S:=fun xs=>(sharp x xs).elim (within x xk).1.not_ge (within x xk).2.not_ge
    obtain ⟨U,op,sub,B,positive,ev⟩:=every_compact_subset_away_from_the_true_curvature_concentrations_of_an_arbitrary_secondary_zoom_has_a_single_open_neighborhood_with_a_uniform_original_material_curvature_bound s a (fun i=>(c i)⁻¹) o D.l compact free
    exact ⟨U,op,sub,B,positive,by simpa only [inv_inv] using ev⟩
  · rcases either with ⟨negative,good⟩|⟨K,kp,q,found,remote,_,bad⟩
    · exact Or.inl ⟨fun x hit=>(sharp x hit).resolve_right (by have h:=negative x hit;linarith only [ep,h]),good⟩
    · have window:∀ᶠ i in (D.l:Filter ℕ),‖c i • (X i (q i)-o i)‖≤K:=by
        filter_upwards [found,pc.eventually_gt_atTop 0] with i f ci
        rw [norm_smul,Real.norm_of_nonneg ci.le,←dist_eq_norm,mul_comm]
        exact f.2.1
      obtain ⟨x,hit,below,outer⟩:=(an_intrinsically_escaping_sheet_in_one_bounded_window_at_an_upper_variational_core_forces_a_genuine_secondary_singularity_at_signed_height_at_most_minus_the_full_variational_weight kp).choose_spec.2 s D.l p q nz Ap D.marks.positive az pw pc law window remote
      have bounded:‖x‖≤W K:=by dsimp only [W];rwa [dite_eq_left kp]
      exact Or.inr ⟨K,kp,q,found,remote,⟨x,hit,below,bounded⟩,bad⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.at_every_first_merger_one_true_variational_spiral_has_an_entire_regular_horizontal_slab_from_minus_its_full_weight_to_positive_height_and_every_nonempty_singular_set_reaches_the_lower_boundary_or_below
