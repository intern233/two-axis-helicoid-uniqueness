import TwoAxisHelicoid.PaperLargeOriginalCurvatureTrapsEverySheetMeetingItsScaledBall
import TwoAxisHelicoid.PaperAnActualPositiveCurvatureSuccessorAtAFirstMergerForcesDefiniteIntrinsicCurvatureMassInABallContainedStrictlyAboveItsOriginalCore
import TwoAxisHelicoid.PaperAtEveryNonzeroFirstMergerFlatLevelOneSetOfThresholdsForcesOriginalPositiveCurvatureOnThePositiveSideOfEveryNearbyCoreAtEveryIntermediateScale
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Bundle MeasureTheory InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

theorem at_each_intermediate_scale_above_a_remote_first_merger_core_the_curved_material_mark_and_its_entire_positive_mass_intrinsic_ball_are_joined_to_that_same_core_inside_one_controlled_spatial_ball :
    ∃C>0,∀{s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {w n:E3},w≠0→inner ℝ w n=0→IsFlatBlowdownPlane D.atlas n 0→
    ∀{ν:E3→E3},IsGeometricUnitNormalField s.image ν→
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    let κ:=fun i=>surfaceCurvatureScale (fun q=>a i • s.position q)
    let g:=s.physicalInducedMetric
    let μ:=s.physicalRiemannianArea
    ∃M>0,∃ρ>0,∃e>0,∃ε>0,∀ᶠ i in (D.l:Filter ℕ),∀p:s.carrier,dist (X i p) w<ρ → ∀t:ℝ,0<t→t<ρ→M<t*κ i p→
      ∃q:s.carrier,let B:={z:s.carrier|riemannianEDistOf g q z≤ENNReal.ofReal (t/(8*a i))}
        ε≤t*κ i q ∧ (∀z∈B,(∃β:Path p z,∀u:unitInterval,dist (X i (β u)) (X i p)<C*t) ∧ t/4< inner ℝ n (X i z-X i p) ∧ inner ℝ n (X i z-X i p)<3*t) ∧
        e≤∫ z in B,-2*surfaceGaussianCurvature g z ∂μ := by
  obtain ⟨C,cp,all⟩:=all_original_material_centers_near_each_nonzero_first_merger_flat_level_have_a_positive_curvature_successor_of_definite_normal_height_at_every_intermediate_scale_with_common_constants
  obtain ⟨P,pp,capture⟩:=a_large_original_curvature_center_captures_every_sheet_meeting_the_smaller_ball
  refine ⟨P*(C+1),mul_pos pp (by linarith),?_⟩
  intro s core a D w n nz wh flat ν normal X κ g μ
  obtain ⟨M,mp,ρ,rp,ε,ep,ok⟩:=all D nz wh flat normal
  obtain ⟨B,bp,capture⟩:=capture s
  let _ : LocallyPathConnectedSpace s.carrier:=ChartedSpace.locallyPathConnectedSpace ℂ s.carrier
  have masspos:0<smallMassThreshold*min 1 ((ε/16)^2):=mul_pos smallMassThreshold_pos (lt_min zero_lt_one (sq_pos_of_pos (div_pos ep (by norm_num))))
  let δ:=min ρ (‖w‖/(4*(P*(C+1)+1)))
  have wn:=norm_pos_iff.mpr nz
  have cp1:0<C+1:=by linarith
  have pf:0<P*(C+1)+1:=by positivity
  have dp:0<δ:=lt_min rp (div_pos wn (mul_pos (by norm_num) pf))
  have size:(4*(P*(C+1)+1))*δ≤‖w‖:=by
    rw [mul_comm];exact (le_div_iff₀ (mul_pos (by norm_num) pf)).mp (min_le_right _ _)
  have decay:Tendsto (fun i=>a i*B) (D.l:Filter ℕ) (𝓝 0):=by simpa only [zero_mul] using (D.marks.shrinks.mono_left D.finer).mul_const B
  refine ⟨max M 1,mp.trans_le (le_max_left _ _),δ,dp,_,masspos,ε,ep,?_⟩
  filter_upwards [ok,decay.eventually_lt_const (show 0<‖w‖/4 by positivity)] with i test budget
  
  intro p close t tp near high
  obtain ⟨q,rad,lo,hi,curve⟩:=test p (close.trans_le (min_le_left _ _)) t tp (near.trans_le (min_le_left _ _)) ((le_max_left _ _).trans_lt high)
  have ap:=D.marks.positive i
  refine ⟨q,curve,?_,an_original_curvature_mark_of_scale_independent_positive_product_carries_a_fixed_amount_of_true_gaussian_curvature_mass_in_its_physical_intrinsic_ball s q ap tp ep curve⟩
  intro z member
  have rr:0<t/(8*a i):=div_pos tp (mul_pos (by norm_num) ap)
  have orig:=ambient_distance_le_marked_intrinsic_radius s.physicalInducedMetric s.smooth (fun _ _ _=>rfl) rr.le member
  have step:dist (X i q) (X i z)≤t/8:=by
    change dist (a i • _) (a i • _)≤t/8
    rw [dist_smul₀,Real.norm_of_nonneg ap.le]
    have mul:=mul_le_mul_of_nonneg_left orig ap.le
    convert mul using 1
    field_simp
  have part:=dist_triangle (X i z) (X i q) (X i p)
  rw [dist_comm (X i z) (X i q)] at part
  have osc:=abs_real_inner_le_norm n (X i z-X i q)
  rw [flat.1,one_mul,←dist_eq_norm,dist_comm (X i z) (X i q)] at osc
  have o:=abs_le.mp (osc.trans step)
  have add:inner ℝ n (X i z-X i p)=inner ℝ n (X i z-X i q)+inner ℝ n (X i q-X i p):=by rw [←inner_add_right];congr 1;abel
  have within:dist (X i z) (X i p)<(C+1)*t:=by linarith only [part,step,rad,tp]
  have far:a i*B+P*((C+1)*t)≤‖X i p‖:=by
    have tri:=(norm_sub_norm_le w (X i p))
    rw [←dist_eq_norm,dist_comm w (X i p)] at tri
    have mult:=mul_le_mul_of_nonneg_left near.le (mul_pos pp cp1).le
    nlinarith only [tri,close,budget,size,mult,dp,mul_nonneg (mul_pos pp cp1).le dp.le]
  have threshold:1≤((C+1)*t)*κ i p:=by
    have one:1<t*κ i p:=(le_max_right M 1).trans_lt high
    nlinarith only [one,mul_nonneg cp.le (le_of_lt (zero_lt_one.trans one))]
  have room:=mul_pos cp1 tp
  let U:=(X i) ⁻¹' ball (X i p) (P*((C+1)*t))
  have center:p∈U:=mem_ball_self (mul_pos pp room)
  have op:IsOpen U:=isOpen_ball.preimage (show Continuous (X i) from (surfaceCartesianEquiv.symm.continuous.comp s.closedEmbedding.continuous).const_smul (a i))
  have con:IsPathConnected (connectedComponentIn U p):=op.connectedComponentIn.isConnected_iff_isPathConnected.mp (isConnected_connectedComponentIn_iff.mpr center)
  have reached:=capture (a i) ap ((C+1)*t) room p far threshold z within
  obtain ⟨β,stay⟩:=con.joinedIn p (mem_connectedComponentIn center) z reached
  refine ⟨⟨β,fun u=>?_⟩,by linarith only [add,o.1,lo,tp],by linarith only [add,o.2,hi,tp]⟩
  simpa only [mul_assoc] using (mem_ball.mp (connectedComponentIn_subset U p (stay u)))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.at_each_intermediate_scale_above_a_remote_first_merger_core_the_curved_material_mark_and_its_entire_positive_mass_intrinsic_ball_are_joined_to_that_same_core_inside_one_controlled_spatial_ball
