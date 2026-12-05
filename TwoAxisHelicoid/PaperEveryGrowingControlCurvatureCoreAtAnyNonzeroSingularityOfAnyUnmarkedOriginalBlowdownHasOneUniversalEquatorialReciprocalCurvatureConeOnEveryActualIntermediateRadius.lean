import TwoAxisHelicoid.PaperTheSameChosenCurvatureCoresWithGrowingIntrinsicControlCarryOppositeMacroscopicOriginalSpiralsOfEveryFiniteTurnCountAndArbitrarilySmallSlopeOnThePrescribedFilter
import TwoAxisHelicoid.PaperAlignedMacroscopicMultigraphsAtAnyNonzeroFlatLevelControlTheReciprocalCurvatureOfAllMaterialInAnEquatorialConeFromTheActualCurvatureScaleToOneFixedMacroscopicRadius
import TwoAxisHelicoid.PaperEveryFirstMergerHasASmallestBadWeakChordArcScaleWithGenuineCurvatureAndUniformNeighboringHalfScalesInTheSameExpandingOneSidedNormalExponentialDiskAsItsMacroscopicSpiral
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace Manifold Bundle
open scoped Topology RealInnerProductSpace ContDiff Manifold ENNReal

/-- The inner cutoff is a fixed multiple of the chosen mark's true
physical curvature length. The cone estimate covers each material
point independently of its curvature or component. -/
theorem every_growing_control_core_at_a_nonzero_singularity_of_any_original_raw_blowdown_controls_every_material_point_in_its_equatorial_cone_in_its_own_curvature_units:
    ∃γ>0,∀{s:PaperSurface}{a:ℕ→ℝ}{l:Ultrafilter ℕ}{S P:Set E3}(A:BlowdownRegularAtlas s a l S P)
    (_ap:∀i,0<a i)(_finer:(l:Filter ℕ)≤atTop)(_shr:Tendsto a atTop (𝓝 0))
    (_sing:∀x∈S,∀V∈𝓝 x,∀K:ℝ,∀ᶠ i in atTop,∃q:s.carrier,a i • coordinateToEuclidean (s.position q)∈V ∧ K<surfaceCurvatureScale (fun p=>a i • s.position p) q)
    (_reg:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (_hits:∀x∈P,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (_outside:∀x∉P,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V){n w:E3},
    IsFlatBlowdownPlane A n (inner ℝ w n)→w≠0→∀{ν:E3→E3},IsGeometricUnitNormalField s.image ν→
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    let κ:=fun i=>surfaceCurvatureScale (fun q=>a i • s.position q)
    ∀v:ℕ→s.carrier,Tendsto (fun i=>X i (v i)) (l:Filter ℕ) (𝓝 w)→Tendsto (fun i=>κ i (v i)) (l:Filter ℕ) atTop→
    (∀K>0,∀ᶠ i in (l:Filter ℕ),∀q:s.carrier,HasShortPhysicalPath (X i) (v i) q (K/κ i (v i))→κ i q≤2*κ i (v i))→
    let d:=fun i (q:s.carrier)=> dist (X i q) (X i (v i))
    ∃J>0,∃r>0,∀ᶠ i in (l:Filter ℕ),∀q:s.carrier,J≤d i q*κ i (v i)→d i q<r→
      |inner ℝ (X i q-X i (v i)) n|≤γ*d i q→γ*d i q*κ i q<1 := by
  obtain ⟨γ,gp,angles⟩:=all_original_material_in_the_true_equatorial_cone_of_a_macroscopic_curvature_core_has_reciprocal_curvature_control_down_to_the_inner_graph_scale
  refine ⟨γ,gp,?_⟩
  intro s a l S P A ap finer shr sing reg hits outside n w flat nz ν normal X κ v vw high cap d
  let c:=fun i=>max 1 (κ i (v i))
  have pos(i:ℕ):0<c i:=zero_lt_one.trans_le (le_max_left _ _)
  have eq:∀ᶠ i in (l:Filter ℕ),κ i (v i)=c i:=(high.eventually_ge_atTop 1).mono (fun i ge=>(max_eq_right ge).symm)
  have cg:Tendsto c (l:Filter ℕ) atTop:=tendsto_atTop_mono (fun _=>le_max_right _ _) high
  have controlled(K:ℝ)(kp:0<K):∀ᶠ i in (l:Filter ℕ),∀q:s.carrier,HasShortPhysicalPath (X i) (v i) q (K/c i)→κ i q≤2*c i:=by
    filter_upwards [eq,cap K kp] with i same good
    rw [←same];exact good
  obtain ⟨τ,tp,cone⟩:=angles 24 (by norm_num)
  obtain ⟨σ,L,C,U,sp,sm,lp,cb,_,graphs⟩:=all_prescribed_turn_counts_and_slopes_are_realized_by_oppositely_oriented_macroscopic_original_spirals_at_the_same_growing_control_cores s ap pos (shr.mono_left finer) cg v nz normal vw eq controlled (m:=24) (by norm_num) τ tp
  obtain ⟨J,jp,r,rp,event⟩:=cone s normal finer shr A sing reg hits outside nz rfl flat lp sp sm
  refine ⟨J*C,mul_pos jp (zero_lt_one.trans_le cb),r,rp,?_⟩
  filter_upwards [event,graphs,eq,Metric.tendsto_nhds.mp vw r rp] with i bounds ⟨G,_⟩ same loc q lower outer thin
  have scale:J*(C/c i)≤d i q:=by rw [←mul_div_assoc,div_le_iff₀ (pos i),←same];exact lower
  exact bounds (v i) loc (div_pos (zero_lt_one.trans_le cb) (pos i)) G.first q scale outer thin
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_growing_control_core_at_a_nonzero_singularity_of_any_original_raw_blowdown_controls_every_material_point_in_its_equatorial_cone_in_its_own_curvature_units
