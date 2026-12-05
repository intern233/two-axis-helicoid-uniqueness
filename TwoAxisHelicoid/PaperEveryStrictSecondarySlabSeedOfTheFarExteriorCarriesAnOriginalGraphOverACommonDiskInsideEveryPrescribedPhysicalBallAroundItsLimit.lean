import TwoAxisHelicoid.PaperEveryPointOfAGenuineLimitDiskWithLocallyCoLipschitzProjectionIsApproachedOnItsVerySameExactProjectedFiberByOriginalMaterialMarks
import TwoAxisHelicoid.PaperEveryStrictInteriorSeedOfASecondarySlabExtendsOnTheSameOriginalMaterialThroughAUniformProjectionDiskThroughoutTheExteriorBeyondAUniversalMultipleOfItsFullThickness
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff
theorem every_original_mark_of_a_strict_point_in_the_secondary_slab_exterior_generates_a_uniform_projected_material_disk_inside_any_prescribed_spatial_ball_around_that_point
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
    Tendsto o (D.l:Filter ℕ) (𝓝 w) → ∀lo∈S,∀hi∈S,
    H lo<H hi →
    ∃r>0,∀ε>0,∃ρ>0,∀y:E3,H y=H lo → 8*r<dist (P lo) (P y) →
    ∀x:E3,P x=P y → H x∈Ioo (H lo) (H hi) → ∀q:ℕ→s.carrier,
      Tendsto (fun i=>Z i (q i)) (D.l:Filter ℕ) (𝓝 x) →
      (∀ᶠ i in (D.l:Filter ℕ),P (Z i (q i))=P y) → ∀ᶠ i in (D.l:Filter ℕ),∃g:ℂ→s.carrier,
        ContinuousOn g (ball (P y) ρ) ∧ g (P y)=q i ∧ ∀z∈ball (P y) ρ,
          P (Z i (g z))=z ∧ dist (Z i (g z)) x<ε ∧ H (Z i (g z))∈Ioo (H lo) (H hi) := by
  intro o b Y Z S H P here lo low hi high order
  obtain ⟨e,ep,e1,cones⟩:=every_true_secondary_singular_plane_controls_all_sheet_curvature_in_a_uniform_cone_exterior_to_its_unique_puncture
    D nz wh flat normal p tp tz here
  obtain ⟨δ,δp,δr,patches⟩:=prescribed_moving_material_marks_are_the_original_centers_of_one_true_analytic_disk_with_chord_bounds_proportional_to_the_window_length
  let W:=H hi-H lo
  have wp:0<W:=sub_pos.mpr order
  let r:=134217728*W/e
  have rp:0<r:=div_pos (mul_pos (by norm_num) wp) ep
  let f:=e*r/16
  have fp:0<f:=by dsimp only [f];positivity
  have fr:f≤r:=by dsimp only [f];linarith only [mul_le_mul_of_nonneg_right e1 rp.le,rp]
  let m:=f/4
  let d:=δ/4
  have mp:0 < m:=div_pos fp (by norm_num)
  have dd:0<d:=div_pos δp (by norm_num)
  refine ⟨r,rp,?_⟩
  intro ε ep
  let h:=min d (ε/(40*f))
  have hp:0<h:=lt_min dd (div_pos ep (mul_pos (by norm_num) fp))
  have hd:h≤d:=min_le_left _ _
  have eh:40*f*h≤ε:=by
    have hh:h≤ε/(40*f):=min_le_right _ _
    simpa only [mul_comm h (40*f)] using (le_div_iff₀ (mul_pos (by norm_num) fp)).mp hh
  refine ⟨((m/2)/2)*h,mul_pos (half_pos (half_pos mp)) hp,?_⟩
  intro y yh far x xpy xK q hit exactp
  have er:e*r=134217728*W:=by dsimp only [r];field_simp
  have feq:f=8388608*W:=by dsimp only [f];rw [er];ring
  have meq:m=2097152*W:=by dsimp only [m];rw [feq];ring
  have base:|H x-H lo|<W:=by rw [abs_of_pos (sub_pos.mpr xK.1)];exact sub_lt_sub_right xK.2 _
  have xy:dist x y<W:=by
    have tri:=the_distance_between_two_spatial_samples_is_at_most_their_orthogonal_projected_chord_plus_their_absolute_height_difference flat.1 x y
    change dist x y≤dist (P x) (P y)+|H x-H y| at tri
    rw [xpy,dist_self,zero_add,yh] at tri
    exact tri.trans_lt base
  have τf:W≤f:=by rw [feq];linarith
  have bp(i:ℕ):0<b i:=div_pos (D.marks.positive i) (tp i)
  obtain ⟨Q,qr,at0,seeds,chord⟩:=patches s D.l p q b fp hit (by
    filter_upwards [cones lo low y yh r rp far,Metric.tendsto_nhds.mp hit f fp] with i cur mark
    refine ⟨bp i,?_⟩
    intro u near
    have tri:=dist_triangle (Z i u) (Z i (q i)) x
    have close:dist (Z i u) y<e*r:=(dist_triangle _ _ _).trans_lt (by
      have er:e*r=16*f:=by dsimp only [f];ring
      linarith only [tri,mark,xy,τf,near,er,fp])
    exact (cur u close).trans (by rw [one_div,one_div];exact inv_anti₀ fp fr))
  let F:=fun u=>coordinateToEuclidean (Q.position u)
  have q0:F 0=x:=at0
  have all:=every_centered_material_disk_whose_center_is_strictly_between_two_true_secondary_singular_levels_stays_strictly_between_them_on_its_entire_domain
    D nz wh flat normal p tp tz here lo low hi high Q (by change H (F 0)∈Ioo (H lo) (H hi);rw [q0];exact xK)
  have dc:d≤δ:=by dsimp only [d];linarith
  have dR:d≤Q.radius/4:=by rw [qr];dsimp only [d];linarith
  let g:=fun u=>H (F u)-H lo
  have hH:HarmonicOnNhd (fun u=>H (F u)) (ball 0 Q.radius):=fun u hu=>(Q.harmonic u hu).comp_CLM ((innerSL ℝ n).comp coordinateToEuclidean)
  have harm:HarmonicOnNhd g (ball 0 Q.radius):=fun z hz=>(hH z hz).sub (harmonicAt_const _)
  have pos:∀z∈ball 0 Q.radius,0<g z:=fun z hz=>sub_pos.mpr (all z hz).1
  have near:64*g 0/Q.radius ≤ m/2:=by
    dsimp only [g];rw [qr,q0,meq]
    have bd:H x-H lo<W:=sub_lt_sub_right xK.2 _
    linarith only [bd,wp]
  have limits:=positive_harmonic_disk_quarter_height_chords Q.positive harm pos
  have lower:∀u∈closedBall (0:ℂ) d,∀v∈closedBall (0:ℂ) d,m/2*dist u v≤dist (P (F u)) (P (F v)):=by
    intro u hu v hv
    have err:=the_distance_between_two_spatial_samples_is_at_most_their_orthogonal_projected_chord_plus_their_absolute_height_difference flat.1 (F u) (F v)
    change dist (F u) (F v)≤dist (P (F u)) (P (F v))+|H (F u)-H (F v)| at err
    have h:=(limits.2 v (closedBall_subset_closedBall dR hv) u (closedBall_subset_closedBall dR hu)).trans (mul_le_mul_of_nonneg_right near dist_nonneg)
    change |(H (F u)-H lo)-(H (F v)-H lo)|≤ m/2*dist u v at h
    rw [sub_sub_sub_cancel_right] at h
    have bd:=(chord u (closedBall_subset_closedBall dc hu) v (closedBall_subset_closedBall dc hv)).1
    change f*(dist u v/4)≤dist (F u) (F v) at bd
    change m/2*dist u v≤dist (P (F u)) (P (F v))
    dsimp only [m]
    linarith only [err,h,bd,show m/2*dist u v=(f/4)/2*dist u v by rfl]
  let U:=ball x ε ∩ H ⁻¹' Ioo (H lo) (H hi)
  have contH:Continuous H:=continuous_const.inner continuous_id
  have openU:IsOpen U:=isOpen_ball.inter (isOpen_Ioo.preimage contH)
  have small:h<Q.radius:=hd.trans_lt (by linarith only [dR,Q.positive])
  have inside(u:ℂ)(hu:u∈closedBall (0:ℂ) h):F u∈U:=by
    have bound:=(chord u (closedBall_subset_closedBall (hd.trans dc) hu) 0 (mem_closedBall_self δp.le)).2
    have norm:dist u 0≤h:=hu
    have upper:dist (F u) (F 0)≤f*(20*h):=bound.trans (mul_le_mul_of_nonneg_left (by linarith only [norm]) fp.le)
    refine ⟨?_,all u (closedBall_subset_ball small hu)⟩
    change dist (F u) x<ε
    rw [←q0]
    linarith only [upper,eh,ep,show f*(20*h)=(40*f*h)/2 by ring]
  have graphs:=Q.one_true_disk_with_a_lower_projected_chord_bound_supplies_original_sections_in_every_open_spatial_neighborhood_of_its_closed_subdisk bp flat.1 hp small (half_pos mp) U openU inside
    (fun u hu v hv=>lower u (closedBall_subset_closedBall hd hu) v (closedBall_subset_closedBall hd hv))
  filter_upwards [graphs,seeds,exactp] with i ⟨g,cg,own,law⟩ seed center
  have eq:P (Z i (Q.parameter i 0))=P y:=by rwa [seed]
  change ContinuousOn g (ball (P (Z i (Q.parameter i 0))) (((m/2)/2)*h)) at cg
  change g (P (Z i (Q.parameter i 0)))=Q.parameter i 0 at own
  change ∀z∈ball (P (Z i (Q.parameter i 0))) (((m/2)/2)*h),_ at law
  rw [eq] at cg own law
  exact ⟨g,cg,own.trans seed,law⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_original_mark_of_a_strict_point_in_the_secondary_slab_exterior_generates_a_uniform_projected_material_disk_inside_any_prescribed_spatial_ball_around_that_point
