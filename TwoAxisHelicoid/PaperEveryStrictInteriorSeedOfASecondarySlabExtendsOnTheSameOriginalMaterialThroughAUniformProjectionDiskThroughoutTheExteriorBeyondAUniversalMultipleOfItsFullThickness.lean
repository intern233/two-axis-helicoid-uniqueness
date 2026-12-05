import TwoAxisHelicoid.PaperOnBothPuncturedFacesOfEveryNonemptySecondarySingularHeightGapTheOriginalSurfacesHaveWholeProjectedDisksInArbitrarilyThinStrictInteriorHeightBands
import TwoAxisHelicoid.PaperPrescribedOriginalMarksAreTheCentersOfUniformAnalyticDisksWhosePhysicalLowerChordBoundsAreProportionalToAnyGivenTrueCurvatureWindowRadius
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff
/-- Uniform continuation of a prescribed material mark in the same sheet
throughout an annular exterior. The projection radius and the initial
height tolerance are independent of the chosen base point. -/
theorem all_strict_interior_material_seeds_of_a_secondary_slab_have_same_sheet_uniform_projected_disks_at_every_exterior_position_sufficiently_far_relative_to_the_full_slab_width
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
    ∃r>0,∃ρ>0,∀y:E3,H y=H lo → 8*r<dist (P lo) (P y) →
    ∀x:E3,P x=P y → H x∈Ioo (H lo) (H hi) →
    ∀q:ℕ→s.carrier,Tendsto (fun i=>Z i (q i)) (D.l:Filter ℕ) (𝓝 x) →
      (∀ᶠ i in (D.l:Filter ℕ),P (Z i (q i))=P y) →
      ∃a₀>0,∀ᶠ i in (D.l:Filter ℕ),∃g:ℂ→s.carrier,
        ContinuousOn g (ball (P y) ρ) ∧ g (P y)=q i ∧ ∀z∈ball (P y) ρ,
          P (Z i (g z))=z ∧ H (Z i (g z))∈Ioo (H lo+a₀) (H hi-a₀) := by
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
  let ρ:=m*d/32
  have mp:0 < m:=div_pos fp (by norm_num)
  have dd:0<d:=div_pos δp (by norm_num)
  have ρp:0<ρ:=by dsimp only [ρ];positivity
  refine ⟨r,rp,ρ,ρp,?_⟩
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
  have near:64*|H (F 0)-H lo|/Q.radius ≤ m/2:=by rw [qr,q0,meq];linarith only [base,wp]
  have fit:8*|H (F 0)-H lo|<9*W:=by rw [q0];linarith only [base,wp]
  obtain ⟨a₀,ap,graphs⟩:=Q.near_either_face_of_a_strict_slab_its_own_original_projected_material_sections_remain_entirely_inside_the_prescribed_thin_open_band
    bp flat.1 (Or.inl rfl) dd dR mp all (by
      intro u hu v hv
      have bound:=(chord u (closedBall_subset_closedBall dc hu) v (closedBall_subset_closedBall dc hv)).1
      change m*dist u v≤dist (F u) (F v)
      dsimp only [m];linarith only [bound]) near fit
  refine ⟨a₀,ap,?_⟩
  filter_upwards [graphs,seeds,exactp] with i ⟨g,cg,own,law⟩ seed center
  have eq:P (Z i (Q.parameter i 0))=P y:=by rwa [seed]
  change ContinuousOn g (ball (P (Z i (Q.parameter i 0))) (((m/2)/2)*d)) at cg
  change g (P (Z i (Q.parameter i 0)))=Q.parameter i 0 at own
  change ∀z∈ball (P (Z i (Q.parameter i 0))) (((m/2)/2)*d),_ at law
  rw [eq] at cg own law
  have small:ρ≤((m/2)/2)*d:=by dsimp only [ρ];linarith only [mul_pos mp dd]
  exact ⟨g,cg.mono (ball_subset_ball small),own.trans seed,fun z hz=>⟨(law z (ball_subset_ball small hz)).1,(law z (ball_subset_ball small hz)).2.1⟩⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.all_strict_interior_material_seeds_of_a_secondary_slab_have_same_sheet_uniform_projected_disks_at_every_exterior_position_sufficiently_far_relative_to_the_full_slab_width
