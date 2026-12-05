import TwoAxisHelicoid.PaperTheExistenceOfAPositiveSecondaryUnitSingularityAtAnyPhysicalPrimaryContactIsInvariantUnderReversingTheNormalByExchangingTheTwoActualGrowingOriginalCores
import TwoAxisHelicoid.PaperEveryFirstMergerHasASeparationScaleBlowupOfOneActualExpandingEmbeddedDiskWithTwoDistinctCurvatureSingularitiesAndUnboundedIntrinsicDistanceFromItsOriginToAPositiveUnitPointInOneFixedSpatialBall
import TwoAxisHelicoid.PaperTheOriginIsAGenuinelyIsolatedSpatialCurvatureSingularityOfEveryFirstMergerAndAllOfItsOtherSingularitiesFormOneClosedGlobalLipschitzHeightGraph
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- The positive secondary unit singularity is realized at *every prescribed*
nonzero basal singular contact with the prescribed orientation. The two
singular material cores, their scale and their convergence are actual.
The possible reversal of the ordered-core normal is absorbed by exchanging
the two material cores. -/
theorem every_prescribed_nonzero_basal_singularity_of_every_actual_first_merger_has_a_genuine_positive_secondary_unit_curvature_singularity_for_either_orientation
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {m w:E3}(flat:IsFlatBlowdownPlane D.atlas m 0)(ws:w∈D.P)(nz:w≠0)(wh:inner ℝ w m=0):
    HasPositiveUnitSecondarySingularity D w m:=by
  classical
  obtain ⟨ν,normal⟩:=raw_punctured_torus_has_geometric_unit_normal (show IsEmbeddedMinimalPuncturedTorus s.image from ⟨s,rfl⟩)
  obtain ⟨A,_,γ,gp,_,_,all⟩:=every_first_merger_has_a_separation_scale_blowup_of_actual_embedded_disks_with_two_distinct_curvature_concentrations_and_unbounded_intrinsic_distance_to_a_positive_unit_point_in_a_fixed_ball
  obtain ⟨n,sg,_,u,us,uh,un,U,_,_,seeds⟩:=all D flat normal
  have level:inner ℝ u m=0:=by rcases sg with eq|eq <;> simpa only [eq,inner_neg_right,neg_eq_zero] using uh
  obtain ⟨_,_,_,_,C,_,lip,_⟩:=the_origin_is_an_isolated_spatial_curvature_singularity_of_every_genuine_first_merger_and_all_remaining_singular_points_form_one_closed_global_lipschitz_graph D flat
  have unu:u≠0:=by rintro rfl;rw [norm_zero] at un;norm_num at un
  have same:u=w:=dist_le_zero.mp (calc dist u w≤C*|inner ℝ u m-inner ℝ w m|:=lip u ⟨us,unu⟩ w ⟨ws,nz⟩
                                    _=0:=by rw [level,wh,sub_zero,abs_zero,mul_zero])
  subst u
  obtain ⟨_,_,_,_,_,_,_,_,lo,hi,_,e,K,z,zu,zh,zlim,tz,_,_,_,ez,_,kg,_,_,data⟩:=seeds (M:=24) (by norm_num) 1 zero_lt_one
  let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
  let κ:=fun i=>surfaceCurvatureScale (fun q=>a i • s.position q)
  let t:=fun i=>dist (X i (hi i)) (X i (lo i))
  have facts:∀ᶠ i in (D.l:Filter ℕ),0<t i ∧ dist (X i (lo i)) w≤A*e i ∧ K i≤t i*κ i (lo i) ∧ K i≤t i*κ i (hi i):=by
    filter_upwards [data] with i h
    obtain ⟨_,_,_,_,_,_,pack,_,_,both⟩:=h
    obtain ⟨_,bd,_,lcap,_,_⟩:=both (lo i) (Or.inl rfl)
    exact ⟨pack.1,bd,lcap,(both (hi i) (Or.inr rfl)).2.2.2.1⟩
  let T:=fun i=>if 0<t i then t i else 1
  have Teq:T=ᶠ[(D.l:Filter ℕ)] t:=facts.mono (fun i h=>ite_eq_left h.1)
  have Tp(i):0<T i:=by dsimp only [T];split_ifs with h;exact h;exact zero_lt_one
  have Tz:Tendsto T (D.l:Filter ℕ) (𝓝 0):=tz.congr' Teq.symm
  have low:Tendsto (fun i=>X i (lo i)) (D.l:Filter ℕ) (𝓝 w):=by
    rw [tendsto_iff_dist_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa only [mul_zero] using ez.const_mul A) (Eventually.of_forall fun _=>dist_nonneg) (facts.mono fun _ h=>h.2.1)
  have gl:Tendsto (fun i=>T i*κ i (lo i)) (D.l:Filter ℕ) atTop:=tendsto_atTop_mono' _ (by filter_upwards [Teq,facts] with i eq hi;rw [eq];exact hi.2.2.1) kg
  have gh:Tendsto (fun i=>T i*κ i (hi i)) (D.l:Filter ℕ) atTop:=tendsto_atTop_mono' _ (by filter_upwards [Teq,facts] with i eq hi;rw [eq];exact hi.2.2.2) kg
  have lim:Tendsto (fun i=>(T i)⁻¹ • (X i (hi i)-X i (lo i))) (D.l:Filter ℕ) (𝓝 z):=by
    apply zlim.congr'
    filter_upwards [Teq] with i eq
    rw [eq]
    simp only [t,X,map_smul,map_sub]
  have res:HasPositiveUnitSecondarySingularity D w n:=by
    refine ⟨T,Tp,Tz,lo,hi,z,low,gl,lim,gh,zu,gp.trans_le zh,?_⟩
    intro ε ep B
    filter_upwards [Metric.tendsto_nhds.mp lim ε ep,gh.eventually (eventually_gt_atTop B)] with i near big
    exact ⟨hi i,near,big⟩
  rcases sg with eq|eq
  · exact eq ▸ res
  · simpa only [eq,neg_neg] using a_positive_secondary_unit_singularity_at_a_fixed_physical_contact_also_exists_with_the_opposite_normal D res
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_prescribed_nonzero_basal_singularity_of_every_actual_first_merger_has_a_genuine_positive_secondary_unit_curvature_singularity_for_either_orientation
