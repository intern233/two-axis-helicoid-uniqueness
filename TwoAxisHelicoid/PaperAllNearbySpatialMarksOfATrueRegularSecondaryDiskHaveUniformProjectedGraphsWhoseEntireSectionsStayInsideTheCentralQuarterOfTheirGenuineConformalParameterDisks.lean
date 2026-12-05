import TwoAxisHelicoid.PaperTheActualTangentHeightSlopeOfAnyCenteredGenuineLimitDiskAtAnyParameterIsAtMostEveryUniformBoundForTheOriginalUnorientedNormalTiltAtThatMark
import TwoAxisHelicoid.PaperEveryBilipschitzSpatialDiskWhoseTangentsAreCloseToAFixedPlaneAdmitsAQuantitativeGenuineInverseGraphWithSmallHeightSlopeOnOneUniformDiskThroughItsCenter
import TwoAxisHelicoid.PaperCompactUltrafilterLimitsOfConnectedMaterialSets
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff Manifold
/-- Every true trace point in one fixed regular window is the center of a
genuine common-filter disk graph with a uniform footprint and any prescribed
small height slope over the original disk's own tangent plane. -/
theorem CenteredOriginalLimitDisk.all_nearby_true_material_trace_points_have_genuine_graphs_of_one_projected_radius_inside_the_central_quarters_of_their_conformal_parameter_disks
    {s:PaperSurface}{q:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}(Q:CenteredOriginalLimitDisk s q b l)
    (finer:(l:Filter ℕ)≤atTop)(bp:∀i,0<b i){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    {u:ℂ}(iu:u∈ball (0:ℂ) Q.radius):
    let Y:=fun i=>centeredCurvatureDilation s.position (q i) (b i)
    let Z:=fun i v=>coordinateToEuclidean (Y i v)
    let x:=coordinateToEuclidean (Q.position u)
    let n:=euclideanUnitChartNormal Q.position u
    let P:=concentrationPlaneProjection (euclideanUnitChartNormal_unit (Q.regular u iu))
    let L:=materialSetTrace l (fun i=>range (Z i))
    (∃R>0,∃B:ℝ,∀ᶠ i in (l:Filter ℕ),∀v:s.carrier,dist (Z i v) x<R → surfaceCurvatureScale (Y i) v≤B) →
    ∀e>0,∃h>0,∃k>0,∀y∈L,dist y x<h →
      ∃G:CenteredOriginalLimitDisk s q b l,let X:=coordinateToEuclidean ∘ G.position
      X 0=y ∧ ∃d>0,4*d<G.radius ∧ InjOn (P ∘ X) (closedBall (0:ℂ) d) ∧
      ∃T:C(ball (P y) k,ℂ),(∀z:ball (P y) k,z.val=P y → T z=0) ∧
        (∀z,T z∈ball (0:ℂ) d ∧ P (X (T z))=z.val) ∧
        ∀v w:ball (P y) k,|inner ℝ n (X (T v))-inner ℝ n (X (T w))|≤e*dist v.val w.val := by
  classical
  intro Y Z x n P L reg e ep
  let σ:=min (e/160) (1/320)
  have sp:0<σ:=lt_min (by positivity) (by norm_num)
  have se:σ≤e/160:=min_le_left _ _
  have ss:σ≤1/320:=min_le_right _ _
  obtain ⟨v,vp,angles⟩:=Q.all_nearby_material_normals_approach_its_actual_unoriented_normal_under_a_physical_curvature_bound finer bp normal iu reg σ sp
  obtain ⟨R,rp,B,cap⟩:=reg
  let K:=max B 1
  have Kp:0<K:=zero_lt_one.trans_le (le_max_right _ _)
  let h:=min (R/8) (v/8)
  have he:0<h:=lt_min (by positivity) (by positivity)
  have hR:h≤R/8:=min_le_left _ _
  have hv:h≤v/8:=min_le_right _ _
  let r:=min h (1/K)
  have pp:0<r:=lt_min he (one_div_pos.mpr Kp)
  have rh:r≤h:=min_le_left _ _
  have small:r*K≤1:=(le_div_iff₀ Kp).mp (min_le_right _ _)
  obtain ⟨δ,δp,δs,build⟩:=prescribed_moving_material_marks_are_the_original_centers_of_one_true_analytic_disk_with_chord_bounds_proportional_to_the_window_length
  let d:=δ/4
  let k:=(r/4)*d/2
  have kp:0<k:=by dsimp only [k,d];positivity
  refine ⟨h,he,k,kp,?_⟩
  intro y hit close
  obtain ⟨f,fl,fs⟩:=eventually_hit_metric_balls_admit_convergent_choice finer (fun i=>range (Z i)) y (by
    intro η ηp
    filter_upwards [hit (ball y η) (ball_mem_nhds y ηp)] with i ⟨p,hp,pc⟩
    exact ⟨p,hp,by simpa only [dist_comm] using mem_ball.mp pc⟩)
  let m:=fun i=>if a:f i∈range (Z i) then a.choose else q i
  have cv:Tendsto (fun i=>Z i (m i)) (l:Filter ℕ) (𝓝 y):=fl.congr' (fs.mono (fun i fi=>by dsimp [m];rw [dite_eq_left fi];exact fi.choose_spec.symm))
  obtain ⟨G,rad,origin,_,bi⟩:=build s l q m b pp cv (by
    filter_upwards [cap,Metric.tendsto_nhds.mp cv h he] with i bd pc
    refine ⟨bp i,?_⟩
    intro w near
    have tr1:=dist_triangle (Z i w) (Z i (m i)) y
    have tr2:=dist_triangle (Z i w) y x
    exact (bd w (by linarith)).trans ((le_max_left _ _).trans ((le_div_iff₀ pp).mpr (by linarith only [small,mul_comm K r]))))
  let X:=coordinateToEuclidean ∘ G.position
  have dpr:0<d:=by dsimp only [d];positivity
  have dδ:d<δ:=by dsimp only [d];linarith only [δp]
  have dg:d<G.radius:=rad ▸ dδ.trans δs
  have c:0<r/4:=by positivity
  have C:0<20*r:=by positivity
  have trans:σ*(20*r)≤(r/4)/2:=by
    calc
      _=(σ*20)*r:=by ring
      _≤(1/8)*r:=mul_le_mul_of_nonneg_right (by linarith only [ss]) pp.le
      _=_:=by ring
  have bi':∀z∈closedBall (0:ℂ) δ,∀w∈closedBall (0:ℂ) δ,
      (r/4)*dist z w≤dist (X z) (X w) ∧ dist (X z) (X w)≤(20*r)*dist z w:=by
    intro z iz w iw
    have h:=bi z iz w iw
    exact ⟨(show r/4*dist z w=r*(dist z w/4) by ring).trans_le h.1,h.2.trans_eq (by ring)⟩
  have tilt(z:ℂ)(iz:z∈closedBall (0:ℂ) d):∀w:ℂ,|inner ℝ n (fderiv ℝ X z w)|≤σ*‖fderiv ℝ X z w‖:=by
    have zg:=closedBall_subset_ball dg iz
    have zc:dist (X z) y≤r:=by
      have h':=(bi z (closedBall_subset_closedBall dδ.le iz) 0 (mem_closedBall_self δp.le)).2
      rw [origin] at h'
      exact h'.trans (by nlinarith only [mul_le_mul_of_nonneg_left (show 20*dist z 0≤1 by linarith only [mem_closedBall.mp iz,dδ,δs]) pp.le])
    have lim:Tendsto (fun i=>Z i (G.parameter i z)) (l:Filter ℕ) (𝓝 (X z)):=coordinateToEuclidean.continuous.continuousAt.tendsto.comp (G.values.tendsto_at zg)
    apply G.all_its_spatial_tangent_height_slopes_are_controlled_by_the_original_unoriented_normal_tilt_on_its_material_parameters bp normal zg n σ
    filter_upwards [angles,Metric.tendsto_nhds.mp lim h he] with i ang yes
    have step:=dist_triangle (Z i (G.parameter i z)) (X z) y
    have last:=dist_triangle (Z i (G.parameter i z)) y x
    exact (ang _ (by linarith)).imp le_of_lt le_of_lt
  obtain ⟨inj,T,st,sec,lip⟩:=a_bilipschitz_spatial_disk_with_uniformly_small_tangent_tilt_has_a_genuine_inverse_graph_with_quantitatively_small_height_slope_on_a_uniform_projected_disk X (euclideanUnitChartNormal_unit (Q.regular u iu)) dpr dδ c C sp.le trans bi'
    (fun z iz=>coordinateToEuclidean.differentiableAt.comp z (G.analytic z (closedBall_subset_ball dg iz)).differentiableAt) tilt
  have origin':X 0=y:=origin
  subst y
  refine ⟨G,rfl,d,dpr,(by rw [rad];dsimp only [d];linarith only [δs]),inj,T,fun z hz=>(congrArg T (Subtype.ext hz)).trans st,sec,?_⟩
  intro u v
  exact (lip u v).trans (mul_le_mul_of_nonneg_right (by rw [show 2*σ*(20*r)/(r/4)=160*σ by field_simp [pp.ne'];ring];linarith only [se]) dist_nonneg)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.CenteredOriginalLimitDisk.all_nearby_true_material_trace_points_have_genuine_graphs_of_one_projected_radius_inside_the_central_quarters_of_their_conformal_parameter_disks
