import TwoAxisHelicoid.PaperOmittingAnyFixedOrientedNormalCapOnAnExteriorPhysicalBallUniformlyBoundsItsCentralOriginalCurvature
import TwoAxisHelicoid.SurfacePositiveDilation
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Function Filter Metric Topology
open scoped Topology Manifold ContDiff RealInnerProductSpace

/-- Every cap is represented on every fixed spatial neighborhood of an
actual curvature concentration point, eventually on the very filter and
scales that define that point. -/
theorem the_entire_oriented_normal_sphere_is_seen_near_every_actual_curvature_singularity_on_the_original_selected_blowdown_filter
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    {ι:Type*} (l:Filter ι) (a:ι→ℝ) (ap:∀i,0<a i) (shrink:Tendsto a l (𝓝 0))
    (x:E3) (blowup:∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in l,∃p:s.carrier,
      a i • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (n:E3) (unit:‖n‖=1) (V:Set E3) (vn:V∈𝓝 x) (ε:ℝ) (ep:0<ε):
    ∀ᶠ i in l,∃q:s.carrier,a i • coordinateToEuclidean (s.position q)∈V ∧ dist (N (coordinateToEuclidean (s.position q))) n<ε:=by
  let X:=coordinateToEuclidean ∘ s.position
  by_cases zero:x=0
  · subst x
    obtain ⟨q,_,close⟩:=arbitrarily_far_material_normals_of_every_unmarked_original_minimal_punctured_torus_approach_every_prescribed_unit_vector
      s hs normal hS n unit 0 ε ep
    have conv:Tendsto (fun i=>a i • X q) l (𝓝 0):=by simpa only [zero_smul] using shrink.smul (tendsto_const_nhds (x:=X q))
    exact (conv.eventually vn).mono fun i h=>⟨q,h,close⟩
  obtain ⟨δ,dp,dv⟩:=Metric.mem_nhds_iff.mp vn
  let t:=min (‖x‖/4) (δ/4)
  have tp:0<t:=lt_min (by positivity) (by positivity)
  have tx:4*t≤‖x‖:=by linarith only [min_le_left (‖x‖/4) (δ/4)]
  have td:4*t≤δ:=by linarith only [min_le_right (‖x‖/4) (δ/4)]
  obtain ⟨A,B,_,_,estimate⟩:=an_exterior_ambient_ball_omitting_any_prescribed_oriented_normal_cap_has_a_uniform_inverse_radius_curvature_bound s hs normal hS n unit ε ep
  have small:∀ᶠ i in l,a i*A<t:=by
    have conv:Tendsto (fun i=>a i*A) l (𝓝 0):=by simpa only [zero_mul] using shrink.mul_const A
    exact conv.eventually (gt_mem_nhds tp)
  filter_upwards [small,blowup (ball x t) (ball_mem_nhds _ tp) (B/t)] with i ai hit
  obtain ⟨p,near,big⟩:=hit
  have scale:surfaceCurvatureScale (fun q=>a i • s.position q) p=surfaceCurvatureScale s.position p/(a i):=by
    simpa only [sub_zero] using positive_surface_dilation_curvature s.regular_charts s.minimal (ap i) 0 p
  have center:dist (a i • X p) x<t:=mem_ball.mp near
  have tri:=dist_triangle x (a i • X p) 0
  rw [dist_zero_right,dist_zero_right,dist_comm x,norm_smul,Real.norm_of_nonneg (ap i).le] at tri
  let r:=t/(a i)
  have rp:0<r:=div_pos tp (ap i)
  have ar:r*(a i)=t:=div_mul_cancel₀ _ (ap i).ne'
  have outside:A+r<‖X p‖:=by
    apply (mul_lt_mul_iff_left₀ (ap i)).mp
    rw [add_mul,ar]
    linarith only [ai,center,tri,tx,tp]
  have seek:∃q:s.carrier,dist (X q) (X p)≤r ∧ dist (N (X q)) n<ε:=by
    by_contra! miss
    have up:=estimate p r rp outside miss
    rw [scale] at big
    have low: B< surfaceCurvatureScale s.position p/(a i)*t:=(div_lt_iff₀ tp).mp big
    have eq:r*surfaceCurvatureScale s.position p=surfaceCurvatureScale s.position p/(a i)*t:=by dsimp [r];ring
    linarith only [eq,up,low]
  obtain ⟨q,qnear,angle⟩:=seek
  refine ⟨q,dv (mem_ball.mpr ?_),angle⟩
  have distScaled:dist (a i • X q) (a i • X p)=a i*dist (X q) (X p):=by
    rw [dist_eq_norm,←smul_sub,norm_smul,Real.norm_of_nonneg (ap i).le,dist_eq_norm]
  have qq:=mul_le_mul_of_nonneg_left qnear (ap i).le
  change dist (a i • X q) x<δ
  nlinarith only [dist_triangle (a i • X q) (a i • X p) x,distScaled,qq,ar,center,td,tp]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_entire_oriented_normal_sphere_is_seen_near_every_actual_curvature_singularity_on_the_original_selected_blowdown_filter
