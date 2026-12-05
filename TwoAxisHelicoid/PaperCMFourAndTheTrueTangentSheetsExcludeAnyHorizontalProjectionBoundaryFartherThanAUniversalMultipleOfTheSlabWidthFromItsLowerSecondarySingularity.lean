import TwoAxisHelicoid.PaperAUniformlySubverticalOriginalTangentHeightBoundMakesTheOrthogonalProjectionOfEveryGenuineCenteredLimitDiskOpenOnItsWholeTestPatch
import TwoAxisHelicoid.PaperEveryOpenProjectedAnalyticDiskInASpatialSlabFillsTheEntirePlanarBallGivenByItsPhysicalRimChordMinusTheSlabWidth
import TwoAxisHelicoid.PaperEveryCenteredMaterialDiskThroughTwoOrderedSecondarySingularLevelsStaysStrictlyBetweenThemAndPerScaleCurvatureControlGivesUniformProportionalPhysicalChordRadii
import TwoAxisHelicoid.PaperInEachExactAffineSliceOfTheSecondarySpatialSupportTheComponentContainingAnyMarkCanReachEveryRadiusWithoutPassingAnyNonincidentSingularHeight
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff Manifold unitInterval

/-- Every support point strictly inside a singular slab, sufficiently far in
projection from the lower puncture compared with slab width, has an entire
projected disk of uniformly proportional size realized by the same true
analytic sheet at strict interior heights. -/
theorem every_true_slab_support_mark_far_from_its_projected_lower_puncture_fills_an_entire_uniformly_proportional_horizontal_disk_at_strict_interior_heights
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {w n:E3}(nz:w≠0)(wh:inner ℝ w n=0)(flat:IsFlatBlowdownPlane D.atlas n 0)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (p:ℕ→s.carrier){t:ℕ→ℝ}(tp:∀i,0<t i)(tz:Tendsto t (D.l:Filter ℕ) (𝓝 0)):
    let o:=fun i=>a i • coordinateToEuclidean (s.position (p i))
    let b:=fun i=>a i/t i
    let Y:=fun i=>centeredCurvatureDilation s.position (p i) (b i)
    let Z:=fun i q=>coordinateToEuclidean (Y i q)
    let S:=ActualSecondaryCurvatureConcentrations s a t o (D.l:Filter ℕ)
    let H:=fun y:E3=>inner ℝ n y
    let P:=concentrationPlaneProjection flat.1
    let L:=materialSetTrace D.l (fun i=>range (Z i))
    Tendsto o (D.l:Filter ℕ) (𝓝 w) → ∃A:ℝ,0<A ∧ A≤1 ∧ ∀lo∈S,∀hi∈S,∀x∈L,
      H x∈Ioo (H lo) (H hi) → ∀r>0,8*r<dist (P lo) (P x) → H hi-H lo<A*r →
      ball (P x) (A*r)⊆P '' {v:E3|v∈L ∧ H v∈Ioo (H lo) (H hi)} := by
  intro o b Y Z S H P L here
  obtain ⟨e,ep,e1,cones⟩:=every_true_secondary_singular_plane_controls_all_sheet_curvature_in_a_uniform_cone_exterior_to_its_unique_puncture
    D nz wh flat normal p tp tz here
  obtain ⟨d,dp,_,tilts⟩:=every_original_unit_tangent_has_arbitrarily_small_primary_normal_height_component_in_a_sufficiently_thin_cone_over_each_genuine_secondary_singular_plane
    D nz wh flat normal p tp tz here (1/2) (by norm_num)
  obtain ⟨δ,δp,δr,patches⟩:=a_curvature_window_at_changing_material_centers_has_one_uniform_analytic_disk_whose_physical_chord_bounds_are_proportional_to_the_prescribed_length
  let c:=min e d/100
  have cp:0<c:=div_pos (lt_min ep dp) (by norm_num)
  have ce:100*c≤e:=by dsimp only [c];linarith only [min_le_left e d]
  have cd:100*c≤d:=by dsimp only [c];linarith only [min_le_right e d]
  let A:=c*δ/16
  have Ap:0<A:=by dsimp only [A];positivity
  have Ac:A≤c:=by dsimp only [A];nlinarith only [δr,cp,(mul_lt_mul_of_pos_left δr cp)]
  refine ⟨A,Ap,by linarith only [Ac,ce,e1,cp],?_⟩
  intro lo low hi high x xl slab r rp far thin
  let y:=x+(H lo-H x) • n
  have hy:H y=H lo:=by
    dsimp only [H,y];rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,flat.1,one_pow,mul_one];ring
  have py:P y=P x:=by change P (x+_ • n)=P x;rw [map_add,map_smul,(concentrationPlaneProjection_properties flat.1).2.1,smul_zero,add_zero]
  have xy:dist x y=H x-H lo:=by
    dsimp only [y]
    rw [dist_comm,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,flat.1,mul_one,abs_of_neg (sub_neg.mpr slab.1),neg_sub]
  let f:=c*r
  have fp:0<f:=mul_pos cp rp
  have boundC:100*f≤e*r:=by dsimp only [f];linarith only [mul_le_mul_of_nonneg_right ce rp.le]
  have boundD:100*f≤d*r:=by dsimp only [f];linarith only [mul_le_mul_of_nonneg_right cd rp.le]
  have arr:A*r≤f:=mul_le_mul_of_nonneg_right Ac rp.le
  have far':8*r<dist (P lo) (P y):=by rwa [py]
  have bp(i:ℕ):0<b i:=div_pos (D.marks.positive i) (tp i)
  have cl(i:ℕ):IsClosed (range (Z i)):=surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp (centeredCurvatureDilation_closedEmbedding s.closedEmbedding (p i) (bp i)) |>.isClosed_range
  obtain ⟨q,hit⟩:=a_material_trace_of_nonempty_closed_images_selects_a_marked_sequence_at_every_one_of_its_points D.l Z p cl xl
  obtain ⟨Q,qr,at0,chords⟩:=patches s D.l p q b fp hit (by
    filter_upwards [cones lo low y hy r rp far',Metric.tendsto_nhds.mp hit f fp] with i cur near
    refine ⟨bp i,?_⟩
    intro v nearv
    have t1:=dist_triangle (Z i v) (Z i (q i)) x
    have effective:dist (Z i v) y<e*r:=(dist_triangle _ _ _).trans_lt (by linarith only [t1,nearv,near,xy,slab.2,thin,arr,boundC,fp])
    exact (cur v effective).trans (by
      rw [one_div,one_div];exact inv_anti₀ fp (by dsimp only [f];nlinarith only [mul_le_mul_of_nonneg_right ce rp.le,mul_le_mul_of_nonneg_right e1 rp.le,cp,rp])))
  let F:=fun z=>coordinateToEuclidean (Q.position z)
  have q0:F 0=x:=at0
  have all:=every_centered_material_disk_whose_center_is_strictly_between_two_true_secondary_singular_levels_stays_strictly_between_them_on_its_entire_domain
    D nz wh flat normal p tp tz here lo low hi high Q (by change H (F 0)∈Ioo (H lo) (H hi);rwa [q0])
  have small:closedBall (0:ℂ) δ⊆ball 0 Q.radius:=closedBall_subset_ball (δr.trans_eq qr.symm)
  have iz:(0:ℂ)∈closedBall 0 δ:=mem_closedBall_self δp.le
  have center(z:ℂ)(inside:z∈closedBall 0 δ):dist (F z) y<d*r:=by
    have chord:dist (F z) x≤f*(20*dist z 0):=q0 ▸ (chords z inside 0 iz).2
    have dz:dist z (0:ℂ)≤δ:=inside
    have cd':f*(20*dist z 0)≤f*(20*δ):=mul_le_mul_of_nonneg_left (by linarith only [dz]) fp.le
    exact (dist_triangle _ _ _).trans_lt (by nlinarith only [chord,cd',mul_lt_mul_of_pos_left δr fp,xy,slab.2,thin,arr,boundD,fp])
  have op:IsOpen ((P ∘ F) '' ball (0:ℂ) δ):=by
    apply Q.orthogonal_projection_is_open_on_every_open_patch_with_a_strict_uniform_original_tangential_height_cap
      bp normal n flat.1 (ball 0 δ) isOpen_ball (ball_subset_closedBall.trans small) (k:=1/2) (by norm_num)
    intro z iz'
    have cv:Tendsto (fun i=>Z i (Q.parameter i z)) (D.l:Filter ℕ) (𝓝 (F z)):=
      coordinateToEuclidean.continuous.continuousAt.tendsto.comp (Q.values.tendsto_at (small (ball_subset_closedBall iz')))
    filter_upwards [tilts lo low y hy r rp far',cv.eventually (isOpen_ball.mem_nhds (center z (ball_subset_closedBall iz')))] with i slope posi
    exact fun u uu=>(slope (Q.parameter i z) posi u uu).le
  have cover:=a_disk_in_a_spatial_slab_with_open_projection_covers_the_entire_projected_ball_of_its_boundary_chord_minus_the_slab_width
    F flat.1 δp ((coordinateToEuclidean.continuous.comp_continuousOn Q.analytic.continuousOn).mono small) op
    (fun z iz'=>⟨(all z (small iz')).1.le,(all z (small iz')).2.le⟩) (B:=f*(δ/4)) (by
      intro z zr
      have k:dist z (0:ℂ)=δ:=mem_sphere.mp zr
      simpa only [k] using (chords z (sphere_subset_closedBall zr) 0 iz).1)
  have wide:A*r≤f*(δ/4)-(H hi-H lo):=by
    have w4:f*(δ/4)=4*(A*r):=by dsimp only [f,A];ring
    linarith only [w4,thin,mul_pos Ap rp]
  intro v inside
  obtain ⟨z,iz',proj⟩:=cover (show v∈ball (P (F 0)) (f*(δ/4)-(H hi-H lo)) by rw [q0];exact ball_subset_ball wide inside)
  have zR:=small (ball_subset_closedBall iz')
  have cv:Tendsto (fun i=>Z i (Q.parameter i z)) (D.l:Filter ℕ) (𝓝 (F z)):=
    coordinateToEuclidean.continuous.continuousAt.tendsto.comp (Q.values.tendsto_at zR)
  have Lz:F z∈L:=by
    intro V Vn
    exact (cv.eventually Vn).mono (fun i mark=>⟨Z i (Q.parameter i z),mem_range_self _,mark⟩)
  exact ⟨F z,⟨Lz,all z zR⟩,proj⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_true_slab_support_mark_far_from_its_projected_lower_puncture_fills_an_entire_uniformly_proportional_horizontal_disk_at_strict_interior_heights
