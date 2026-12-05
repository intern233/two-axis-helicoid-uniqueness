import TwoAxisHelicoid.PaperAtEveryNonzeroFirstMergerFlatLevelEachIntermediatePositiveCurvatureMarkAndItsWholePositiveMassIntrinsicBallBelongToTheSameControlledSpatialBallComponentAsTheGivenOriginalCore
import TwoAxisHelicoid.PaperActualCurvatureConcentrationsInAnyMovingSecondaryZoomFormAClosedSetAndEachAdmitsNormalizedConvergingOriginalCoresWithGrowingSelfControlledIntrinsicWindowsOnTheSameFilter
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Bundle MeasureTheory InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

theorem if_the_origin_is_a_genuine_secondary_curvature_concentration_at_a_moving_original_mark_near_a_first_merger_column_every_fixed_positive_height_band_carries_definite_compact_material_curvature_mass_joined_to_the_same_mark_in_a_proportional_spatial_ball :
    ∃K>0,∀{s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {w n:E3},w≠0→inner ℝ w n=0→IsFlatBlowdownPlane D.atlas n 0→
    ∀{ν:E3→E3},IsGeometricUnitNormalField s.image ν→
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    ∀(p:ℕ→s.carrier)(c:ℕ→ℝ),Tendsto (fun i=>X i (p i)) (D.l:Filter ℕ) (𝓝 w)→
    Tendsto c (D.l:Filter ℕ) atTop→(0:E3)∈ActualSecondaryCurvatureConcentrations s a (fun i=>(c i)⁻¹) (fun i=>X i (p i)) (D.l:Filter ℕ)→
    let Z:=fun i (z:s.carrier)=>c i • (X i z-X i (p i))
    ∃e>0,∀b>0,∀ᶠ i in (D.l:Filter ℕ),∃B:Set s.carrier,IsCompact B ∧
      (∀z∈B,JoinedIn ((Z i) ⁻¹' ball 0 (K*b)) (p i) z ∧ b/8< inner ℝ (Z i z) n ∧ inner ℝ (Z i z) n<4*b) ∧
      e≤∫ z in B,-2*surfaceGaussianCurvature s.physicalInducedMetric z ∂s.physicalRiemannianArea:=by
  obtain ⟨C,cp,rows⟩:=at_each_intermediate_scale_above_a_remote_first_merger_core_the_curved_material_mark_and_its_entire_positive_mass_intrinsic_ball_are_joined_to_that_same_core_inside_one_controlled_spatial_ball
  obtain ⟨P,pp,capture⟩:=a_large_original_curvature_center_captures_every_sheet_meeting_the_smaller_ball
  refine ⟨P+C+2,by linarith,?_⟩
  intro s core a D w n nz wh flat ν normal X p c pw cg hit Z
  obtain ⟨M,mp,ρ,rp,e,ep,ε,_,rows⟩:=rows D nz wh flat normal
  obtain ⟨A,ap,capture⟩:=capture s
  let _ : LocallyPathConnectedSpace s.carrier:=ChartedSpace.locallyPathConnectedSpace ℂ s.carrier
  have wn:=norm_pos_iff.mpr nz
  refine ⟨e,ep,?_⟩
  intro b bp
  let t:=fun i=>b/c i
  have tz:Tendsto t (D.l:Filter ℕ) (𝓝 0):=by simpa only [t,div_eq_mul_inv,mul_zero,Function.comp_def] using (tendsto_inv_atTop_zero.comp cg).const_mul b
  have vanish:Tendsto (fun i=>a i*A+P*t i) (D.l:Filter ℕ) (𝓝 0):=by simpa only [zero_mul,mul_zero,add_zero] using ((D.marks.shrinks.mono_left D.finer).mul_const A).add (tz.const_mul P)
  have pw':Tendsto (fun i=>dist (X i (p i)) w) (D.l:Filter ℕ) (𝓝 0):=by simpa only [dist_self] using pw.dist (tendsto_const_nhds (x:=w))
  have hits:=hit (b/64) (by positivity) ((max M 1)/b)
  filter_upwards [rows,hits,cg.eventually_gt_atTop 0,tz.eventually_lt_const (half_pos rp),tz.eventually_lt_const (show 0<‖w‖/4 by positivity),vanish.eventually_lt_const (half_pos wn),pw'.eventually_lt_const (half_pos rp),pw'.eventually_lt_const (show 0<‖w‖/4 by positivity)] with i row ⟨u,close,high⟩ pos rt wt atiny wr wsmall
  have tp:0<t i:=div_pos bp pos
  have mult:c i*t i=b:=by dsimp only [t];field_simp
  have normZ(v:s.carrier):‖Z i v‖=c i*dist (X i v) (X i (p i)):=by
    change ‖c i • (X i v-X i (p i))‖=_
    rw [norm_smul,Real.norm_of_nonneg pos.le,dist_eq_norm]
  change dist ((c i)⁻¹⁻¹ • (X i u-X i (p i))) 0 < b/64 at close
  rw [inv_inv,dist_zero_right] at close
  change ‖Z i u‖<b/64 at close
  have du:dist (X i u) (X i (p i))<t i:=by
    rw [normZ] at close
    exact (mul_lt_mul_iff_right₀ pos).mp (show c i*dist (X i u) (X i (p i))<c i*t i by linarith only [close,mult,bp])
  have uw:dist (X i u) w<ρ:=by linarith only [dist_triangle (X i u) (X i (p i)) w,du,rt,wr]
  have far:a i*A+P*t i≤‖X i u‖:=by
    have diff:=norm_sub_norm_le w (X i u)
    rw [←dist_eq_norm,dist_comm w (X i u)] at diff
    linarith only [diff,dist_triangle (X i u) (X i (p i)) w,du,wt,wsmall,atiny]
  let κ:=surfaceCurvatureScale (fun z=>a i • s.position z)
  have bigger:max M 1<t i*κ u:=by
    have h:=(div_lt_iff₀ bp).mp high
    change max M 1 < (c i)⁻¹*κ u*b at h
    convert h using 1
    dsimp [t]
    ring
  obtain ⟨q,_,within,mass⟩:=row u uw (t i) tp (by linarith only [rt,rp]) ((le_max_left _ _).trans_lt bigger)
  let B:={z:s.carrier|riemannianEDistOf s.physicalInducedMetric q z≤ENNReal.ofReal (t i/(8*a i))}
  have bc:IsCompact B:=all_closed_intrinsic_balls_for_the_original_physical_metric_are_compact s q (div_nonneg tp.le (mul_pos (by norm_num) (D.marks.positive i)).le)
  refine ⟨B,bc,?_,mass⟩
  let U:=(X i) ⁻¹' ball (X i u) (P*t i)
  let O:=(Z i) ⁻¹' ball 0 ((P+C+2)*b)
  have inside(v:s.carrier){L:ℝ}(lb:L≤P+C+1)(vv:dist (X i v) (X i u)<L*t i):v∈O:=by
    change dist (Z i v) 0 < _
    rw [dist_zero_right,normZ]
    have tri:=dist_triangle (X i v) (X i u) (X i (p i))
    have Lv:=mul_le_mul_of_nonneg_right lb tp.le
    have step:dist (X i v) (X i (p i)) < (P+C+2)*t i:=by linarith only [tri,vv,du,Lv]
    calc c i*dist (X i v) (X i (p i)) < c i*((P+C+2)*t i):=mul_lt_mul_of_pos_left step pos
         _ = (P+C+2)*b:=by rw [←mult];ring
  have uc:u∈U:=mem_ball_self (mul_pos pp tp)
  have op:IsOpen U:=isOpen_ball.preimage (show Continuous (X i) from (surfaceCartesianEquiv.symm.continuous.comp s.closedEmbedding.continuous).const_smul (a i))
  have con:IsPathConnected (connectedComponentIn U u):=op.connectedComponentIn.isConnected_iff_isPathConnected.mp (isConnected_connectedComponentIn_iff.mpr uc)
  have pc:=capture (a i) (D.marks.positive i) (t i) tp u far ((le_max_right _ _).trans bigger.le) (p i) ((dist_comm _ _).trans_lt du)
  have pu:JoinedIn O (p i) u:=(con.joinedIn _ pc _ (mem_connectedComponentIn uc)).mono (fun v hv=>inside v (show P≤P+C+1 by linarith) (connectedComponentIn_subset U u hv))
  have hu:=abs_real_inner_le_norm (Z i u) n
  rw [flat.1,mul_one] at hu
  have sh:=abs_lt.mp (hu.trans_lt close)
  intro z bz
  obtain ⟨⟨β,stay⟩,lo,hi⟩:=within z bz
  have uz:JoinedIn O u z:=⟨β,fun v=>inside _ (show C≤P+C+1 by linarith) (stay v)⟩
  have split:inner ℝ (Z i z) n=c i*inner ℝ n (X i z-X i u)+inner ℝ (Z i u) n:=by
    dsimp only [Z]
    rw [real_inner_smul_left,real_inner_smul_left,←real_inner_comm n (X i z-X i u),←mul_add,←inner_add_left,show X i z-X i u+(X i u-X i (p i))=X i z-X i (p i) by abel]
  refine ⟨pu.trans uz,?_,?_⟩
  · nlinarith only [split,mult,mul_lt_mul_of_pos_left lo pos,sh.1,bp]
  · nlinarith only [split,mult,mul_lt_mul_of_pos_left hi pos,sh.2,bp]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.if_the_origin_is_a_genuine_secondary_curvature_concentration_at_a_moving_original_mark_near_a_first_merger_column_every_fixed_positive_height_band_carries_definite_compact_material_curvature_mass_joined_to_the_same_mark_in_a_proportional_spatial_ball
