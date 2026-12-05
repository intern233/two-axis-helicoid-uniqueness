import TwoAxisHelicoid.PaperActualCurvatureConcentrationsInAnyMovingSecondaryZoomFormAClosedSetAndEachAdmitsNormalizedConvergingOriginalCoresWithGrowingSelfControlledIntrinsicWindowsOnTheSameFilter
import TwoAxisHelicoid.PaperAtTwoCoresConvergingToTheSameNonzeroTrueFlatLevelWhoseSpatialSeparationDominatesBothCurvatureLengthsTheActualSignedNormalHeightGapDominatesTheirPhysicalSeparation
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold
/-- A single sequence of original cores works for all tolerances and turn
counts. Their graphs extend past every bounded secondary test window. -/
theorem every_true_secondary_singularity_has_same_filter_original_cores_with_aligned_macroscopic_graphs_of_all_slopes_and_arbitrarily_many_turns_on_all_secondary_scales
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {w n:E3}(nz:w≠0)(wh:inner ℝ w n=0)(flat:IsFlatBlowdownPlane D.atlas n 0)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    {t:ℕ→ℝ}{o:ℕ→E3}(tp:∀ᶠ i in (D.l:Filter ℕ),0<t i)(tz:Tendsto t (D.l:Filter ℕ) (𝓝 0))(ow:Tendsto o (D.l:Filter ℕ) (𝓝 w))
    {x:E3}(xs:x∈ActualSecondaryCurvatureConcentrations s a t o (D.l:Filter ℕ)):
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    let Z:=fun i (q:s.carrier)=>(t i)⁻¹ • (X i q-o i)
    ∃v:ℕ→s.carrier, Tendsto (fun i=>Z i (v i)) (D.l:Filter ℕ) (𝓝 x) ∧ ∀m:ℕ,24 ≤ m → ∀ η > 0,
      ∃σ L:ℝ, ∃ρ:ℕ→ℝ, 0<σ ∧ σ≤η ∧ 0<L ∧ (∀i,0<ρ i) ∧
        Tendsto (fun i=>ρ i/t i) (D.l:Filter ℕ) (𝓝 0) ∧
        (∀ᶠ i in (D.l:Filter ℕ),∃G:OriginalAnchoredBlowupGraph (X i) (fun p=>a i • s.position p) (v i) (ρ i) L m σ 0,
          ‖graphFrameHorizontal G.T n‖≤σ*(4+2*Real.pi*(m:ℝ)) ∧
          ∀ d : E3, inner ℝ d n = 0 → |G.T (surfaceCartesianEquiv d) 2|≤(σ*(4+2*Real.pi*(m:ℝ)))*‖d‖) := by
  intro X Z
  let κ:=fun i=>surfaceCurvatureScale (fun q=>a i • s.position q)
  obtain ⟨v,vw,hv,cap⟩:=every_true_curvature_concentration_of_a_moving_secondary_zoom_is_realized_on_the_same_filter_by_actual_cores_with_growing_original_intrinsic_control s core D.finer D.marks.positive tp xs
  change Tendsto (fun i=>Z i (v i)) (D.l:Filter ℕ) (𝓝 x) at vw
  change Tendsto (fun i=>t i*κ i (v i)) (D.l:Filter ℕ) atTop at hv
  have recover(i:ℕ)(pos:0<t i)(q:s.carrier):X i q=o i+t i • Z i q:=by
    dsimp only [Z];rw [smul_smul,mul_inv_cancel₀ pos.ne',one_smul];abel
  have vw₀:Tendsto (fun i=>X i (v i)) (D.l:Filter ℕ) (𝓝 w):=by
    have cv:Tendsto (fun i=>o i+t i • Z i (v i)) (D.l:Filter ℕ) (𝓝 w):=by simpa only [zero_smul,add_zero] using ow.add (tz.smul vw)
    exact cv.congr' (tp.mono (fun i pos=>(recover i pos _).symm))
  have high:Tendsto (fun i=>κ i (v i)) (D.l:Filter ℕ) atTop:=by
    apply tendsto_atTop_mono' _ _ hv
    filter_upwards [tz.eventually_lt_const zero_lt_one] with i small
    exact mul_le_of_le_one_left (surfaceCurvatureScale_nonnegative _ _) small.le
  let c:=fun i=>max 1 (κ i (v i))
  have cp(i:ℕ):0<c i:=zero_lt_one.trans_le (le_max_left _ _)
  have eq:∀ᶠ i in (D.l:Filter ℕ),κ i (v i)=c i:=(high.eventually_ge_atTop 1).mono (fun i ge=>(max_eq_right ge).symm)
  have cg:Tendsto c (D.l:Filter ℕ) atTop:=tendsto_atTop_mono (fun _=>le_max_right _ _) high
  have controlled(K:ℝ)(kp:0<K):∀ᶠ i in (D.l:Filter ℕ),∀q:s.carrier,HasShortPhysicalPath (X i) (v i) q (K/c i)→κ i q≤2*c i:=by
    filter_upwards [eq,cap K kp] with i same good
    rw [←same];exact good
  refine ⟨v,vw,?_⟩
  intro m count η ep
  obtain ⟨τ,τp,_,align⟩:=all_original_anchored_macroscopic_graphs_have_the_same_horizontal_tangent_plane_at_every_nonzero_point_of_a_true_flat_level
  obtain ⟨σ,L,C,U,sp,sm,lp,cb,_,graphs⟩:=all_prescribed_turn_counts_and_slopes_are_realized_by_oppositely_oriented_macroscopic_original_spirals_at_the_same_growing_control_cores s D.marks.positive cp (D.marks.shrinks.mono_left D.finer) cg v nz normal vw₀ eq controlled count (min η τ) (lt_min ep τp)
  obtain ⟨δ,δp,aligned⟩:=align s normal D.finer D.atlas D.singular D.regular D.hits D.outside nz wh flat lp sp (sm.trans (min_le_right _ _)) (n:=m) (by omega) D.marks.shrinks
  have crt:Tendsto (fun i=>t i*c i) (D.l:Filter ℕ) atTop:=hv.congr' (eq.mono fun i he=>by rw [he])
  have ratio:Tendsto (fun i=>C/(t i*c i)) (D.l:Filter ℕ) (𝓝 0):=tendsto_const_nhds.div_atTop crt
  have innerZero:Tendsto (fun i=>C/c i) (D.l:Filter ℕ) (𝓝 0):=tendsto_const_nhds.div_atTop cg
  have pos(i:ℕ):0<C/c i:=div_pos (zero_lt_one.trans_le cb) (cp i)
  refine ⟨σ,L,fun i=>C/c i,sp,sm.trans (min_le_left _ _),lp,pos,ratio.congr (fun i=>by ring),?_⟩
  filter_upwards [graphs,aligned,innerZero.eventually_lt_const δp,Metric.tendsto_nhds.mp vw₀ δ δp] with i ⟨pair,_⟩ good small loc
  exact ⟨pair.first,good _ (pos i) small loc.le pair.first⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_true_secondary_singularity_has_same_filter_original_cores_with_aligned_macroscopic_graphs_of_all_slopes_and_arbitrarily_many_turns_on_all_secondary_scales
