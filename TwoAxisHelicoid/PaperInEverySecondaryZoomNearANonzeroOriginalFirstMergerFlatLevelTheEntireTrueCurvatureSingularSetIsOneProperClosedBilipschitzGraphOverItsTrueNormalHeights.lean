import TwoAxisHelicoid.PaperActualCurvatureConcentrationsInAnyMovingSecondaryZoomFormAClosedSetAndEachAdmitsNormalizedConvergingOriginalCoresWithGrowingSelfControlledIntrinsicWindowsOnTheSameFilter
import TwoAxisHelicoid.PaperAtTwoCoresConvergingToTheSameNonzeroTrueFlatLevelWhoseSpatialSeparationDominatesBothCurvatureLengthsTheActualSignedNormalHeightGapDominatesTheirPhysicalSeparation
import TwoAxisHelicoid.PaperTheClosureOfAllNonzeroHeightSingularitiesIsAGlobalBilipschitzGraphOverAClosedSetOfRealHeights
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- Every concentration point, including the translated origin when it is
singular, lies on one height graph. The secondary scale and translations
are arbitrary on the given filter. -/
theorem the_entire_genuine_curvature_concentration_set_in_every_secondary_zoom_about_a_nonzero_flat_level_of_a_first_merger_is_a_single_proper_closed_lipschitz_graph_over_its_normal_heights:
    ∃γ>0,∀{s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {w n:E3},w≠0→inner ℝ w n=0→IsFlatBlowdownPlane D.atlas n 0→∀{ν:E3→E3},IsGeometricUnitNormalField s.image ν→
    ∀{t:ℕ→ℝ}{o:ℕ→E3},(∀ᶠ i in (D.l:Filter ℕ),0<t i)→Tendsto t (D.l:Filter ℕ) (𝓝 0)→Tendsto o (D.l:Filter ℕ) (𝓝 w)→
    let S:=ActualSecondaryCurvatureConcentrations s a t o (D.l:Filter ℕ)
    let h:=fun x:E3=>inner ℝ x n
    IsClosed S ∧ (∀x∈S,∀y∈S,γ*dist x y≤ |h x-h y|) ∧ Set.InjOn h S ∧
      IsClosedEmbedding (fun x:S=>h x) ∧ IsProperMap (fun x:S=>h x) ∧ IsClosed (h '' S) := by
  obtain ⟨γ,gp,angle⟩:=the_signed_normal_height_gap_between_two_cocentrating_original_cores_dominates_their_spatial_distance_if_that_distance_dominates_both_curvature_lengths
  refine ⟨γ,gp,?_⟩
  intro s core a D w n nz wh flat ν normal t o tp tz ow S h
  let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
  let κ:=fun i=>surfaceCurvatureScale (fun q=>a i • s.position q)
  let Z:=fun i (q:s.carrier)=>(t i)⁻¹ • (X i q-o i)
  have recover(i:ℕ)(pos:0<t i)(q:s.carrier):X i q=o i+t i • Z i q:=by dsimp only [Z];rw [smul_smul,mul_inv_cancel₀ pos.ne',one_smul];abel
  have curlimit(q:ℕ→s.carrier)(high:Tendsto (fun i=>t i*κ i (q i)) (D.l:Filter ℕ) atTop):Tendsto (fun i=>κ i (q i)) (D.l:Filter ℕ) atTop:=by
    apply tendsto_atTop_mono' _ _ high
    filter_upwards [tz.eventually_lt_const zero_lt_one] with i small
    exact mul_le_of_le_one_left (surfaceCurvatureScale_nonnegative _ _) small.le
  have atw(q:ℕ→s.carrier){z:E3}(lim:Tendsto (fun i=>Z i (q i)) (D.l:Filter ℕ) (𝓝 z)):Tendsto (fun i=>X i (q i)) (D.l:Filter ℕ) (𝓝 w):=by
    have cv:Tendsto (fun i=>o i+t i • Z i (q i)) (D.l:Filter ℕ) (𝓝 w):=by simpa only [zero_smul,add_zero] using ow.add (tz.smul lim)
    exact cv.congr' (tp.mono (fun i positive=>(recover i positive _).symm))
  have lower(x:E3)(xs:x∈S)(y:E3)(ys:y∈S):γ*dist x y≤ |h x-h y|:=by
    by_cases eq:x=y
    · subst y;simp only [dist_self,mul_zero,sub_self,abs_zero,le_refl]
    have rr:0<dist y x:=dist_pos.mpr (Ne.symm eq)
    obtain ⟨v,vw,hv,control⟩:=every_true_curvature_concentration_of_a_moving_secondary_zoom_is_realized_on_the_same_filter_by_actual_cores_with_growing_original_intrinsic_control s core D.finer D.marks.positive tp xs
    obtain ⟨z,zw,hz,_⟩:=every_true_curvature_concentration_of_a_moving_secondary_zoom_is_realized_on_the_same_filter_by_actual_cores_with_growing_original_intrinsic_control s core D.finer D.marks.positive tp ys
    change Tendsto (fun i=>Z i (v i)) (D.l:Filter ℕ) (𝓝 x) at vw
    change Tendsto (fun i=>Z i (z i)) (D.l:Filter ℕ) (𝓝 y) at zw
    let r:=fun i=>dist (Z i (z i)) (Z i (v i))
    let d:=fun i=>dist (X i (z i)) (X i (v i))
    have size:Tendsto r (D.l:Filter ℕ) (𝓝 (dist y x)):=zw.dist vw
    have rel(i:ℕ)(pos:0<t i):d i=t i*r i:=by rw [show d i=dist (o i+t i • Z i (z i)) (o i+t i • Z i (v i)) by rw [←recover i pos,←recover i pos],dist_add_left,dist_smul₀,Real.norm_of_nonneg pos.le]
    have prod(q:ℕ→s.carrier)(high:Tendsto (fun i=>t i*κ i (q i)) (D.l:Filter ℕ) atTop):Tendsto (fun i=>d i*κ i (q i)) (D.l:Filter ℕ) atTop:=by
      apply tendsto_atTop_mono' _ _ (high.const_mul_atTop (half_pos rr))
      filter_upwards [tp,size.eventually_const_lt (half_lt_self rr)] with i pos bd
      rw [rel i pos]
      nlinarith only [mul_le_mul_of_nonneg_right bd.le (mul_nonneg pos.le (surfaceCurvatureScale_nonnegative (fun q=>a i • s.position q) (q i)))]
    have comparison:=angle D flat nz wh normal v z (atw v vw) (atw z zw) (curlimit v hv) control (prod v hv) (prod z hz)
    have bounded:∀ᶠ i in (D.l:Filter ℕ),γ*r i ≤ |h (Z i (z i))-h (Z i (v i))|:=by
      filter_upwards [comparison,tp] with i bd pos
      change γ*d i< |inner ℝ (X i (z i)-X i (v i)) n| at bd
      rw [rel i pos,recover i pos (z i),recover i pos (v i),add_sub_add_left_eq_sub,←smul_sub,real_inner_smul_left,abs_mul,abs_of_pos pos,inner_sub_left] at bd
      apply (mul_le_mul_iff_right₀ pos).mp
      dsimp only [h]
      nlinarith only [bd]
    have hc:Continuous h:=continuous_id.inner continuous_const
    have lb:Tendsto (fun i=>γ*r i) (D.l:Filter ℕ) (𝓝 (γ*dist y x)):=size.const_mul γ
    have ub:=((hc.continuousAt.tendsto.comp zw).sub (hc.continuousAt.tendsto.comp vw)).abs
    have endBound:γ*dist y x≤ |h y-h x|:=le_of_tendsto_of_tendsto lb ub bounded
    simpa only [dist_comm y x,abs_sub_comm (h y)] using endBound
  have closed:IsClosed S:=the_actual_secondary_curvature_concentration_set_is_closed _ _ _ _ _
  have inj:Set.InjOn h S:=by
    intro x hx y hy eq
    have bd:=lower x hx y hy
    rw [eq,sub_self,abs_zero] at bd
    apply dist_le_zero.mp
    exact le_of_not_gt (fun positive=>(mul_pos gp positive).not_ge bd)
  have lh:h=(innerSL ℝ n:E3→ℝ):=by funext x;exact real_inner_comm _ _
  have uc:UniformContinuous h:=lh ▸ (innerSL ℝ n).uniformContinuous
  have pack:=a_uniformly_continuous_height_bounding_pairwise_distances_is_a_proper_closed_embedding_on_the_entire_closure S h uc γ⁻¹ (inv_pos.mpr gp) (fun x xs y ys=>by
    rw [←div_eq_inv_mul,le_div_iff₀ gp,mul_comm]
    exact lower x xs y ys)
  rw [closed.closure_eq] at pack
  exact ⟨closed,lower,inj,pack.2.1,pack.2.2.1,pack.2.2.2⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_entire_genuine_curvature_concentration_set_in_every_secondary_zoom_about_a_nonzero_flat_level_of_a_first_merger_is_a_single_proper_closed_lipschitz_graph_over_its_normal_heights
