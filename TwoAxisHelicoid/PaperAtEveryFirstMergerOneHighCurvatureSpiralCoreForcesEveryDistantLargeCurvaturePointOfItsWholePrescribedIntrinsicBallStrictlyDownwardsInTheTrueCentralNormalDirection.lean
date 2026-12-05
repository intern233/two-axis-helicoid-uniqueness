import TwoAxisHelicoid.PaperAlignedMacroscopicMultigraphsAtAnyNonzeroFlatLevelControlTheReciprocalCurvatureOfAllMaterialInAnEquatorialConeFromTheActualCurvatureScaleToOneFixedMacroscopicRadius
import TwoAxisHelicoid.PaperEveryFirstMergerHasArbitrarilyHighCurvatureMacroscopicSpiralCoresWhoseEntirePrescribedIntrinsicBallStaysBelowAnyPositiveHeightAboveItsGenuineUnitContact
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- In the full prescribed intrinsic ball at the selected first-merger core, every
material point whose distance times curvature is large lies quantitatively below the
contact plane, down to the larger of the original inner graph scale and the freely
prescribed distance cutoff. All constants precede that cutoff and the path budget. -/
theorem every_first_merger_has_actual_spiral_cores_whose_whole_prescribed_intrinsic_ball_forces_strict_descent_at_every_intermediate_point_of_large_radius_times_curvature
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {m:E3}(flat:IsFlatBlowdownPlane D.atlas m 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν):
    let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    let κ:=fun i=>surfaceCurvatureScale (fun p=>a i • s.position p)
    ∃γ>0,∃n:E3,(n=m ∨ n= -m) ∧ IsFlatBlowdownPlane D.atlas n 0 ∧
      ∃w∈D.P,inner ℝ w n=0 ∧ ‖w‖=1 ∧
      ∀{M:ℕ},24≤M→∀slope>0,∃σ L C K r:ℝ,0<σ ∧ σ≤ slope ∧ 0<L ∧ 1≤C ∧ 0<K ∧ 0<r ∧
      ∀B>0,∀ε>0,∀ρ>0,∀H:ℝ,∀ᶠ i in (D.l:Filter ℕ),∃p:s.carrier,
        X i p∈ball w ρ ∧ H<κ i p ∧ 0<κ i p ∧
        Nonempty (OppositelyOrientedOriginalInterleavingSheets s ν (a i) p (C/κ i p) L M σ) ∧
        ∀v:s.carrier,HasShortPhysicalPath (X i) p v B→
          inner ℝ (X i v) n<ε ∧
          let d:=dist (X i v) (X i p)
          K/κ i p≤d → ε≤d → d<r → 1≤γ*d*κ i v → inner ℝ (X i v) n < -(γ/2)*d:=by
  intro X κ
  obtain ⟨γ,gp,angle⟩:=all_original_material_in_the_true_equatorial_cone_of_a_macroscopic_curvature_core_has_reciprocal_curvature_control_down_to_the_inner_graph_scale
  obtain ⟨n,sign,plane,w,ws,wh,wu,all⟩:=every_first_merger_has_high_curvature_macroscopic_spiral_cores_arbitrarily_near_its_unit_contact_whose_entire_prescribed_intrinsic_ball_stays_below_every_fixed_positive_height D flat normal
  refine ⟨γ,gp,n,sign,plane,w,ws,wh,wu,?_⟩
  intro M count slope sp
  obtain ⟨τ,tp,cone⟩:=angle M (by omega)
  obtain ⟨σ,L,C,σp,σs,lp,c1,find⟩:=all count (min slope τ) (lt_min sp tp)
  have nz:w≠0:=norm_ne_zero_iff.mp (by rw [wu];norm_num)
  obtain ⟨J,jp,r,rp,event⟩:=cone s normal D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside nz wh plane lp σp (σs.trans (min_le_right _ _))
  refine ⟨σ,L,C,J*C,r,σp,σs.trans (min_le_left _ _),lp,c1,mul_pos jp (zero_lt_one.trans_le c1),rp,?_⟩
  intro B bp ε ep ρ ρp H
  let e:=min ε (γ*ε/4)
  have epos:0<e:=lt_min ep (by positivity)
  let window:=min ρ (min r e)
  have wp:0<window:=lt_min ρp (lt_min rp epos)
  filter_upwards [event,find B bp e epos window wp H] with i control got
  obtain ⟨p,near,high,kp,⟨G⟩,roof⟩:=got
  have dr:dist (X i p) w<r:=(mem_ball.mp near).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have de:dist (X i p) w<e:=(mem_ball.mp near).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hp:|inner ℝ (X i p) n|<e:=by
    have bd:=abs_real_inner_le_norm (X i p-w) n
    rw [inner_sub_left,wh,sub_zero,plane.1,mul_one,←dist_eq_norm] at bd
    exact bd.trans_lt de
  refine ⟨p,ball_subset_ball (min_le_left ρ (min r e)) near,high,kp,⟨G⟩,?_⟩
  intro v path
  have hv:=roof v path
  change inner ℝ (X i v) n<e at hv
  refine ⟨hv.trans_le (min_le_left _ _),?_⟩
  intro d small cutoff outer cur
  have innerScale:J*(C/κ i p)≤d:=by simpa only [mul_div_assoc] using small
  have cannot:¬|inner ℝ (X i v-X i p) n|≤γ*d:=fun inside=>
    cur.not_gt (control p dr (div_pos (zero_lt_one.trans_le c1) kp) G.first v innerScale outer inside)
  rw [inner_sub_left,not_le,lt_abs] at cannot
  have eg:e≤γ*ε/4:=min_le_right _ _
  have budget:=mul_le_mul_of_nonneg_left cutoff gp.le
  rcases cannot with up|down
  · exfalso
    nlinarith only [up,hv,(abs_lt.mp hp).1,eg,budget,mul_pos gp ep]
  · nlinarith only [down,(abs_lt.mp hp).2,eg,budget,mul_pos gp ep]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_first_merger_has_actual_spiral_cores_whose_whole_prescribed_intrinsic_ball_forces_strict_descent_at_every_intermediate_point_of_large_radius_times_curvature

