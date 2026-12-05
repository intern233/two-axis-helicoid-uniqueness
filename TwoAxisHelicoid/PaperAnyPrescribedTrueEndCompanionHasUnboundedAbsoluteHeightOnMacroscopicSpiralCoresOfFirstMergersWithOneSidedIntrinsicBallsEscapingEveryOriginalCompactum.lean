import TwoAxisHelicoid.PaperEveryCompactSetOfNonflatNoncentralHeightsInOneActualBlowdownHasAUniformFinitePackingBoundForAllItsTrueOriginalCompanionValues
import TwoAxisHelicoid.PaperTheScaledScalarEndCompanionOfAnyUnmarkedSurfaceCostsAtMostTheTruePhysicalPathBudgetPlusAVanishingErrorUniformlyForAllExteriorEndpointPairs
import TwoAxisHelicoid.PaperManyEquallySpacedCompanionLabelsWithSmallErrorsCannotAllMoveABoundedCompanionDistanceIntoOneRegionOfSmallerPackingNumber
import TwoAxisHelicoid.PaperOneArbitrarilySmallSpatialWindowAtACoincidentCompanionSingularityCarriesHighCurvatureMacroscopicSpiralCoresAtEveryPrescribedRelativeCompanionHeight
import TwoAxisHelicoid.PaperTheGenuineAxialHalfTurnSwapsMaterialSidesPreservesCurvatureAndShortPaths
import TwoAxisHelicoid.PaperReachingAnyFixedOriginalMaterialBallFromAMacroscopicPointBoundsItsAbsoluteScaledTrueEndCompanionHeightByTheUnrestrictedPhysicalPathBudget
import TwoAxisHelicoid.PaperAmongEquallySpacedRelativeCompanionValuesOneEntirePackingBlockHasLargeAbsoluteHeightAndNoShortAccessToASetOfSmallerPackingNumber
import TwoAxisHelicoid.PaperEveryPrescribedTruePhysicalEndCompanionSeesAllCentralFirstMergerDifferencesOnEveryOrderedPairOfSpatialPoints
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace ContDiff Manifold NNReal

/-- The same actual spirals can be chosen with arbitrarily large absolute companion height. Their entire prescribed intrinsic ball misses every fixed original spatial compactum and stays below the prescribed central ceiling. -/
theorem every_prescribed_true_end_companion_has_arbitrarily_large_absolute_height_on_one_sided_spiral_core_balls_of_a_genuine_first_merger
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {m:E3}(flat:IsFlatBlowdownPlane D.atlas m 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (K:Set s.carrier)(Y R:s.carrier→RawSpatialCoordinates)(kc:IsCompact K)
    (rc:Continuous (coordinateToEuclidean ∘ R))(ru:∀q,‖coordinateToEuclidean (R q)‖=1)
    (ro:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (coordinateToEuclidean (R q))=0)
    (law:∀(p:ℂ→s.carrier)(u:ℂ),p u∉K→DifferentiableAt ℝ (s.position ∘ p) u→
        DifferentiableAt ℝ (Y ∘ p) u ∧ ∀v:ℂ,fderiv ℝ (Y ∘ p) u v= -(R (p u) ⨯₃ fderiv ℝ (s.position ∘ p) u v) ∧
          ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) u v)‖=‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u v)‖):
    let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    let κ:=fun i=>surfaceCurvatureScale (fun p=>a i • s.position p)
    ∃n:E3,(n=m ∨ n= -m) ∧ IsFlatBlowdownPlane D.atlas n 0 ∧
      ∃w∈D.P,inner ℝ w n=0 ∧ ‖w‖=1 ∧
      ∀{M:ℕ},24≤M→∀slope>0,∃σ L C:ℝ,0<σ ∧ σ≤ slope ∧ 0<L ∧ 1≤C ∧
      ∀B>0,∀ε>0,∀ρ>0,∀H A J:ℝ,∀ᶠ i in (D.l:Filter ℕ),∃p:s.carrier,
        X i p∈ball w ρ ∧ H<κ i p ∧ 0<κ i p ∧
        Nonempty (OppositelyOrientedOriginalInterleavingSheets s ν (a i) p (C/κ i p) L M σ) ∧
        J < |inner ℝ (a i • coordinateToEuclidean (Y p)) n| ∧
        ∀q:s.carrier,HasShortPhysicalPath (X i) p q B→A < ‖coordinateToEuclidean (s.position q)‖ ∧ inner ℝ (X i q) n<ε := by
  intro X κ
  obtain ⟨n,sign,cn,w,ws,wl,wu,G,gp,gap,_,_⟩:=every_first_merger_has_a_one_sided_gap_with_regular_nonflat_leaf_points_at_every_small_positive_height_arbitrarily_near_its_unique_unit_contact D flat
  have pairs:=every_prescribed_genuine_physical_companion_of_a_first_merger_realizes_every_difference_at_any_central_pair D cn K Y R kc rc ru ro law
  let Q:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (Y p)
  have wn:w≠0:=norm_ne_zero_iff.mp (by rw [wu];norm_num)
  refine ⟨n,sign,cn,w,ws,wl,wu,?_⟩
  intro M count slope sp
  obtain ⟨σ,L,C,_,pos,small,lp,cb,_,all⟩:=one_tiny_spatial_window_contains_simultaneously_all_prescribed_companion_heights_to_arbitrary_accuracy_on_high_curvature_cores_of_genuine_macroscopic_opposite_spirals s cn.1 normal kc (Y:=Y) (fun p u off dx=>⟨(law p u off dx).1,fun v=>((law p u off dx).2 v).2.le⟩) D.marks.positive D.marks.shrinks D.finer wn (D.singular w ws) (pairs w wl w wl) count slope sp
  refine ⟨σ,L,C,pos,small,lp,cb,?_⟩
  intro B bp ε ep ρ rp H A J
  let t:=min ε G/2
  have tp:0<t:=half_pos (lt_min ep gp)
  have tg:t<G:=by dsimp only [t];linarith only [min_le_right ε G,gp]
  have te:t≤ε:=by dsimp only [t];linarith only [min_le_left ε G,ep]
  let d:=min (1/4:ℝ) (min ρ (t/2))
  have dp:0<d:=lt_min (by norm_num) (lt_min rp (half_pos tp))
  have ds:d≤1/4:=min_le_left _ _
  have dr:d≤ρ:=(min_le_right _ _).trans (min_le_left _ _)
  have dt:d≤t/2:=(min_le_right _ _).trans (min_le_right _ _)
  let E:=closedBall w (B+1) ∩ {v:E3|inner ℝ v n=t}
  have ecomp:IsCompact E:=(isCompact_closedBall _ _).inter_right (isClosed_eq (continuous_id.inner continuous_const) continuous_const)
  have free(v:E3)(ve:v∈E):inner ℝ v n≠0 ∧ ¬IsFlatBlowdownPlane D.atlas n (inner ℝ v n):=by
    have h:inner ℝ v n=t:=ve.2
    rw [h]
    exact ⟨tp.ne',gap _ ⟨tp,tg⟩⟩
  obtain ⟨N,packing⟩:=every_compact_physical_set_at_nonflat_noncentral_heights_in_a_genuine_blowdown_has_uniformly_finite_packing_number_for_its_true_original_companion_values D cn ecomp free kc law (by norm_num : 0<(1:ℝ))
  let e:=min (1/2:ℝ) t
  have epos:0<e:=lt_min (by norm_num) tp
  have costs:=eventually_all_scaled_original_companion_height_chords_between_points_outside_a_fixed_scaled_ball_are_bounded_by_their_unrestricted_physical_path_cost_plus_any_positive_error s D.marks.positive D.marks.shrinks kc law epos (by norm_num : 0<(1:ℝ))
  have toBase:=any_short_path_from_a_macroscopic_original_point_to_a_fixed_unscaled_material_ball_bounds_its_absolute_scaled_end_companion_height s D.marks.positive D.marks.shrinks kc law epos (by norm_num : 0<(1:ℝ)) A
  let V:=max J (B+1)
  have vp:0≤V:=by dsimp only [V];linarith only [le_max_right J (B+1),bp]
  let T:=2*V+2*((N:ℝ)*(2*B+6))+4
  filter_upwards [all d dp H T,packing,costs.filter_mono D.finer,toBase.filter_mono D.finer] with i ⟨u,v,_,data⟩ pack cost costBase
  have close(k:Icc (0:ℝ) T):dist (X i (v k)) w<d:=(data k).1
  have source(k:Icc (0:ℝ) T):e≤‖X i (v k)‖:=by
    have tri:=dist_triangle w (X i (v k)) 0
    rw [dist_zero_right,dist_zero_right,wu,dist_comm w] at tri
    linarith only [tri,close k,ds,min_le_left (1/2:ℝ) t]
  have target(q:s.carrier)(qe:X i q∈E):e≤‖X i q‖:=by
    have bound:=real_inner_le_norm (X i q) n
    rw [cn.1,mul_one,show inner ℝ (X i q) n=t from qe.2] at bound
    exact (min_le_right _ _).trans bound
  have labels(k:Icc (0:ℝ) T):|inner ℝ (Q i (v k)-Q i u) n-k.val|<1:=(data k).2.2.2.1.trans_le (by linarith only [ds])
  obtain ⟨k,away,deny⟩:=arbitrarily_long_relative_companion_intervals_have_a_large_absolute_companion_value_with_no_short_access_to_a_region_of_smaller_packing_number cn.1 (Q i) u ((X i) ⁻¹' E) (fun p q=>HasShortPhysicalPath (X i) p q B) bp.le vp N v labels (fun k q qe h=>cost n cn.1 _ _ (source k) (target q qe) B h) pack
  refine ⟨v k,ball_subset_ball dr (data k).1,(data k).2.1,(data k).2.2.1,(data k).2.2.2.2.1,(le_max_left _ _).trans_lt away,?_⟩
  intro q short
  have freeBase:A < ‖coordinateToEuclidean (s.position q)‖:=by
    by_contra! near
    exact ((le_max_right _ _).trans_lt away).not_ge (costBase n cn.1 _ _ (source k) near B short)
  refine ⟨freeBase,?_⟩
  obtain ⟨γ,k₀,cap,lip⟩:=short
  by_contra! high
  have hbase:inner ℝ (X i (v k)) n<t:=by
    have est:=real_inner_le_norm (X i (v k)-w) n
    rw [inner_sub_left,wl,sub_zero,cn.1,mul_one,←dist_eq_norm] at est
    linarith only [est,close k,dt,tp]
  let h:=fun z:s.carrier=>inner ℝ (X i z) n
  have hc:Continuous h:=((coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous).const_smul (a i)).inner continuous_const
  obtain ⟨j,jval⟩:=intermediate_value_univ (f:=h ∘ γ) 0 1 (hc.comp γ.continuous) (show t∈Icc ((h ∘ γ) 0) ((h ∘ γ) 1) from ⟨by simpa [h] using hbase.le,by simpa [h] using te.trans high⟩)
  have path:=short_original_physical_path_has_a_short_prefix γ k₀ cap lip j
  apply deny (γ j) ⟨mem_closedBall.mpr ?_,jval⟩ path
  exact (dist_triangle _ (X i (v k)) _).trans (by linarith only [path.dist_le,close k,ds])
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_prescribed_true_end_companion_has_arbitrarily_large_absolute_height_on_one_sided_spiral_core_balls_of_a_genuine_first_merger
