import TwoAxisHelicoid.PaperTheSameChosenCurvatureCoresWithGrowingIntrinsicControlCarryOppositeMacroscopicOriginalSpiralsOfEveryFiniteTurnCountAndArbitrarilySmallSlopeOnThePrescribedFilter
import TwoAxisHelicoid.PaperAlignedMacroscopicMultigraphsAtAnyNonzeroFlatLevelControlTheReciprocalCurvatureOfAllMaterialInAnEquatorialConeFromTheActualCurvatureScaleToOneFixedMacroscopicRadius
import TwoAxisHelicoid.PaperEveryFirstMergerHasASmallestBadWeakChordArcScaleWithGenuineCurvatureAndUniformNeighboringHalfScalesInTheSameExpandingOneSidedNormalExponentialDiskAsItsMacroscopicSpiral
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace Manifold Bundle
open scoped Topology RealInnerProductSpace ContDiff Manifold ENNReal

/-- A macroscopic graph through the first core detects the signed separation
of two high-curvature cores in the actual plane normal. Only the first
core needs growing control at its own curvature scale. -/
theorem the_signed_normal_height_gap_between_two_cocentrating_original_cores_dominates_their_spatial_distance_if_that_distance_dominates_both_curvature_lengths:
    ∃γ>0,∀{s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a){n w:E3},
    IsFlatBlowdownPlane D.atlas n 0→w≠0→inner ℝ w n=0→∀{ν:E3→E3},IsGeometricUnitNormalField s.image ν→
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    let κ:=fun i=>surfaceCurvatureScale (fun q=>a i • s.position q)
    ∀v z:ℕ→s.carrier,Tendsto (fun i=>X i (v i)) (D.l:Filter ℕ) (𝓝 w)→Tendsto (fun i=>X i (z i)) (D.l:Filter ℕ) (𝓝 w)→
    Tendsto (fun i=>κ i (v i)) (D.l:Filter ℕ) atTop→
    (∀K>0,∀ᶠ i in (D.l:Filter ℕ),∀q:s.carrier,HasShortPhysicalPath (X i) (v i) q (K/κ i (v i))→κ i q≤2*κ i (v i))→
    let d:=fun i=>dist (X i (z i)) (X i (v i))
    Tendsto (fun i=>d i*κ i (v i)) (D.l:Filter ℕ) atTop→Tendsto (fun i=>d i*κ i (z i)) (D.l:Filter ℕ) atTop→
    ∀ᶠ i in (D.l:Filter ℕ),γ*d i < |inner ℝ (X i (z i)-X i (v i)) n| := by
  obtain ⟨γ,gp,angles⟩:=all_original_material_in_the_true_equatorial_cone_of_a_macroscopic_curvature_core_has_reciprocal_curvature_control_down_to_the_inner_graph_scale
  refine ⟨γ,gp,?_⟩
  intro s core a D n w flat nz wh ν normal X κ v z vw zw high cap d h₀ h₁
  let c:=fun i=>max 1 (κ i (v i))
  have pos(i:ℕ):0<c i:=zero_lt_one.trans_le (le_max_left _ _)
  have eq:∀ᶠ i in (D.l:Filter ℕ),κ i (v i)=c i:=(high.eventually_ge_atTop 1).mono (fun i ge=>(max_eq_right ge).symm)
  have cg:Tendsto c (D.l:Filter ℕ) atTop:=tendsto_atTop_mono (fun _=>le_max_right _ _) high
  have controlled(K:ℝ)(kp:0<K):∀ᶠ i in (D.l:Filter ℕ),∀q:s.carrier,HasShortPhysicalPath (X i) (v i) q (K/c i)→κ i q≤2*c i:=by
    filter_upwards [eq,cap K kp] with i same good
    rw [←same];exact good
  obtain ⟨τ,tp,cone⟩:=angles 24 (by norm_num)
  obtain ⟨σ,L,C,U,sp,sm,lp,cb,_,graphs⟩:=all_prescribed_turn_counts_and_slopes_are_realized_by_oppositely_oriented_macroscopic_original_spirals_at_the_same_growing_control_cores s D.marks.positive pos (D.marks.shrinks.mono_left D.finer) cg v nz normal vw eq controlled (m:=24) (by norm_num) τ tp
  obtain ⟨J,jp,r,rp,event⟩:=cone s normal D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside nz wh flat lp sp sm
  have zero:Tendsto d (D.l:Filter ℕ) (𝓝 0):=by simpa only [dist_self] using zw.dist vw
  filter_upwards [event,graphs,eq,Metric.tendsto_nhds.mp vw r rp,zero.eventually_lt_const rp,h₀.eventually_ge_atTop (J*C),h₁.eventually_ge_atTop (1/γ)] with i bounds ⟨G,_⟩ same loc outer lower upper
  have scale:J*(C/c i)≤d i:=by
    rw [←mul_div_assoc,div_le_iff₀ (pos i),←same];exact lower
  have term:1≤γ*d i*κ i (z i):=by
    have ge:1≤(d i*κ i (z i))*γ:=(div_le_iff₀ gp).mp upper
    linarith only [show γ*d i*κ i (z i)=(d i*κ i (z i))*γ by ring,ge]
  exact lt_of_not_ge (fun thin=>term.not_gt (bounds (v i) loc (div_pos (zero_lt_one.trans_le cb) (pos i)) G.first (z i) scale outer thin))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_signed_normal_height_gap_between_two_cocentrating_original_cores_dominates_their_spatial_distance_if_that_distance_dominates_both_curvature_lengths
