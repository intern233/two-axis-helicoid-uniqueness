import TwoAxisHelicoid.PaperEverySufficientlyLargeOriginalCurvatureRadiusProductAllowsShortMaterialPathsToAllOrientedNormalCapsSimultaneously
import TwoAxisHelicoid.PaperNonzeroRawSingularityForcesCurvatureNearEverySampleInIntrinsicPhysicalLength
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Function Filter Metric Topology
open scoped Topology Manifold ContDiff RealInnerProductSpace

/-- Every sufficiently near material sample reaches a high-curvature
point and, through that one point, every requested oriented normal within
the original prescribed path budget at that very blowdown scale. -/
theorem every_sample_near_a_nonzero_actual_singularity_reaches_one_high_curvature_seed_and_all_normals_on_short_physical_paths_at_the_same_selected_scale
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (a:ℕ→ℝ) (ap:∀i,0<a i) (shrink:Tendsto a atTop (𝓝 0))
    (x:E3) (nz:x≠0) (blowup:∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,
      a i • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (d ε H:ℝ) (dp:0<d) (ep:0<ε):
    ∃h>0,∀ᶠ i in atTop,
      let X:=fun q=>a i • coordinateToEuclidean (s.position q)
      let Y:=fun q=>a i • s.position q
      ∀p:s.carrier,X p∈ball x h → ∃v:s.carrier,HasShortPhysicalPath X p v (d/2) ∧ H<surfaceCurvatureScale Y v ∧
        ∀n:E3,‖n‖=1 → ∃q:s.carrier,HasShortPhysicalPath X v q (d/2) ∧ HasShortPhysicalPath X p q d ∧
          dist (N (coordinateToEuclidean (s.position q))) n<ε:=by
  obtain ⟨A,B,_,_,all⟩:=a_single_exterior_seed_with_large_curvature_radius_product_has_short_material_paths_to_every_oriented_normal_cap
    s hs normal hS ε ep
  let t:=min (d/2) (‖x‖/8)
  have tp:0<t:=lt_min (half_pos dp) (by positivity)
  have td:t≤d/2:=min_le_left _ _
  have tx:8*t≤‖x‖:=by linarith only [min_le_right (d/2) (‖x‖/8)]
  obtain ⟨h,hp,core⟩:=nonzero_raw_singularities_have_arbitrarily_large_curvature_intrinsically_near_every_true_sample
    s ap shrink x nz blowup t tp (max H (B/t))
  have small:∀ᶠ i in atTop,a i*A<t:=by
    have l:Tendsto (fun i=>a i*A) atTop (𝓝 0):=by simpa only [zero_mul] using shrink.mul_const A
    exact l.eventually (gt_mem_nhds tp)
  refine ⟨min h t,lt_min hp tp,?_⟩
  filter_upwards [small,core] with i ai centers
  intro X Y p near
  obtain ⟨v,pv,high⟩:=centers p (ball_subset_ball (min_le_left _ _) near)
  have first:HasShortPhysicalPath X p v (d/2):=pv.mono td
  refine ⟨v,first,(le_max_left _ _).trans_lt high,?_⟩
  intro n un
  let r:=t/(a i)
  have rp:0<r:=div_pos tp (ap i)
  have ar:r*(a i)=t:=div_mul_cancel₀ _ (ap i).ne'
  have center:dist (X p) x<t:=mem_ball.mp (ball_subset_ball (min_le_right _ _) near)
  have vc:dist (X v) x<2*t:=by linarith only [dist_triangle (X v) (X p) x,pv.dist_le,center]
  have tri:=dist_triangle x (X v) 0
  change dist x 0≤dist x (X v)+dist (a i • coordinateToEuclidean (s.position v)) 0 at tri
  rw [dist_zero_right,dist_zero_right,dist_comm x,norm_smul,Real.norm_of_nonneg (ap i).le] at tri
  have outside:A+r<‖coordinateToEuclidean (s.position v)‖:=by
    apply (mul_lt_mul_iff_left₀ (ap i)).mp
    rw [add_mul,ar];linarith only [ai,vc,tri,tx,tp]
  have scale:surfaceCurvatureScale Y v=surfaceCurvatureScale s.position v/(a i):=by
    simpa only [sub_zero] using positive_surface_dilation_curvature s.regular_charts s.minimal (ap i) 0 v
  have large:B/t<surfaceCurvatureScale Y v:=(le_max_right _ _).trans_lt high
  rw [scale] at large
  have big:B<r*surfaceCurvatureScale s.position v:=by
    have lo: B<surfaceCurvatureScale s.position v/(a i)*t:=(div_lt_iff₀ tp).mp large
    convert lo using 1
    dsimp only [r]
    ring
  obtain ⟨q,vq,angle⟩:=all v r rp outside big n un
  have metric(w z:s.carrier):dist (X w) (X z)=a i*dist (coordinateToEuclidean (s.position w)) (coordinateToEuclidean (s.position z)):=by
    change dist (a i • _) (a i • _)=_
    rw [dist_eq_norm,←smul_sub,norm_smul,Real.norm_of_nonneg (ap i).le,dist_eq_norm]
  have second:HasShortPhysicalPath X v q (d/2):=(HasShortPhysicalPath.of_dist_scale (ap i) metric vq).mono
    (by rw [mul_comm,ar];exact td)
  exact ⟨q,second,(first.trans_double second).mono (by linarith),angle⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_sample_near_a_nonzero_actual_singularity_reaches_one_high_curvature_seed_and_all_normals_on_short_physical_paths_at_the_same_selected_scale
