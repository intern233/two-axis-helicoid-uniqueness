import TwoAxisHelicoid.PaperAtAnyRegularButPersistentlyCurvedMaterialOriginOfAFirstMergerSecondaryZoomAWholeInfinitePositiveWidthHorizontalSlabAcrossTheOriginHasNoTrueSecondaryCurvatureSingularities
import TwoAxisHelicoid.PaperAUniformPositiveSideDistanceCurvatureTestAtAMaterialOriginExcludesEveryStrictlyPositiveSecondaryConcentrationAcrossTheWholeUnboundedHalfspace
set_option maxHeartbeats 850000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- A first-merger spiral at its upper variational core has an entire
regular horizontal slab on its exact curvature scale. In the positive
test branch all concentrations lie on the negative side of that slab.
Failure yields an actual annular singularity and large weak chord
failure on the same normalized surface. -/
theorem at_the_exact_curvature_scale_of_an_upper_variational_spiral_of_every_first_merger_an_entire_horizontal_slab_is_regular_and_either_every_singularity_is_strictly_below_it_or_there_is_an_annular_singularity_and_weak_chord_failure:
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
    ∃η>0,(∀x∈S,η≤|inner ℝ x n|) ∧
      (∀K:Set E3,IsCompact K→(∀x∈K,|inner ℝ x n|<η)→∃U:Set E3,IsOpen U ∧ K⊆U ∧ ∃B>0,
        ∀ᶠ i in (D.l:Filter ℕ),∀u:s.carrier,c i • (X i u-o i)∈U→(c i)⁻¹*κ i u≤B) ∧
      ∃C>0,(((∀x∈S,inner ℝ x n≤ -η) ∧
        ∀K>0,∀ᶠ i in (D.l:Filter ℕ),∀u:s.carrier,0≤h i u→d i u*c i≤K→d i u*κ i u≤C) ∨
        ∃K>0,∃q:ℕ→s.carrier,(∀ᶠ i in (D.l:Filter ℕ),0≤h i (q i) ∧ d i (q i)*c i≤K ∧ C<d i (q i)*κ i (q i)) ∧
          (∀M>0,∀ᶠ i in (D.l:Filter ℕ),¬HasShortPhysicalPath (X i) (p i) (q i) (M/c i)) ∧
          (∃x∈S,β≤‖x‖ ∧ ‖x‖≤W K) ∧ ∃B>0,∀M≥B,∀ᶠ i in (D.l:Filter ℕ),¬OriginalWeakChordArcAt s (a i) δ (p i) (M/c i)) := by
  obtain ⟨δ,dp,_,_,_,A,Ap,β,bp,H,hp,W,wp,all⟩:=every_first_merger_has_an_upper_variational_spiral_core_with_a_regular_curvature_neighborhood_where_failure_of_the_positive_test_forces_a_true_secondary_curvature_singularity_in_a_bounded_annulus_at_the_exact_core_scale
  refine ⟨δ,dp,A,Ap,β,bp,H,hp,W,wp,?_⟩
  intro s core a D m flat ν normal X κ
  obtain ⟨n,sg,cn,w,ws,wh,wu,p,pw,pc,graphs,affine,_,_,cap,away,C,cp,_,either⟩:=all D flat normal
  let c:=fun i=>κ i (p i)
  let o:=fun i=>X i (p i)
  let S:=ActualSecondaryCurvatureConcentrations s a (fun i=>(c i)⁻¹) o (D.l:Filter ℕ)
  have nz:w≠0:=norm_ne_zero_iff.mp (by rw [wu];norm_num)
  have pos:= (pc.eventually_gt_atTop 0).mono fun i hi=>inv_pos.mpr hi
  have shr:=tendsto_inv_atTop_zero.comp pc
  have safe:(0:E3)∉S:=by intro hit;have f:=away 0 hit;rw [norm_zero] at f;exact bp.not_ge f
  have low:∀ᶠ i in (D.l:Filter ℕ),1≤(c i)⁻¹*κ i (p i):=(pc.eventually_gt_atTop 0).mono fun _ hi=>(inv_mul_cancel₀ hi.ne').ge
  obtain ⟨η,ep,gap⟩:=at_a_regular_but_persistently_curved_material_origin_of_a_first_merger_secondary_zoom_a_whole_infinite_horizontal_slab_across_the_origin_contains_no_true_secondary_curvature_singularities D nz wh cn normal p pos shr pw safe ⟨1,zero_lt_one,low⟩
  refine ⟨n,sg,cn,w,ws,wh,wu,p,pw,pc,graphs,affine,cap,η,ep,gap,?_,C,cp,?_⟩
  · intro K compact within
    obtain ⟨U,openU,sub,B,positive,event⟩:=every_compact_subset_away_from_the_true_curvature_concentrations_of_an_arbitrary_secondary_zoom_has_a_single_open_neighborhood_with_a_uniform_original_material_curvature_bound s a (fun i=>(c i)⁻¹) o D.l compact (fun y hy yin=>(within y hy).not_ge (gap y yin))
    exact ⟨U,openU,sub,B,positive,by simpa only [inv_inv] using event⟩
  · rcases either with good|⟨K,kp,q,found,far,_,x,bad⟩
    · have below:=a_uniform_positive_side_distance_curvature_test_at_the_material_origin_excludes_all_genuine_strictly_positive_secondary_concentrations s D.l a c o n pc good
      exact Or.inl ⟨fun x hit=>by have f:=gap x hit;rw [abs_of_nonpos (below x hit)] at f;linarith only [f],good⟩
    · exact Or.inr ⟨K,kp,q,found,far,x,bad⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.at_the_exact_curvature_scale_of_an_upper_variational_spiral_of_every_first_merger_an_entire_horizontal_slab_is_regular_and_either_every_singularity_is_strictly_below_it_or_there_is_an_annular_singularity_and_weak_chord_failure
