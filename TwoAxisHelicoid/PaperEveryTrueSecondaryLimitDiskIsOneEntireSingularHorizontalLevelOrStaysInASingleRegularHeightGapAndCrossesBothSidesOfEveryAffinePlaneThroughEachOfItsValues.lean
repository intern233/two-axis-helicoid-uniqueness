import TwoAxisHelicoid.PaperAnyActualLimitDiskMeetingAPuncturedGenuineHorizontalFlatLevelLiesEntirelyInThatPlaneEvenWhenItsOnlySpecifiedContactIsTheExceptionalSingularPoint
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff

/-- At an intermediate concentrating scale, each real minimal disk of the
common original sequence either lies in one actual singular height, or stays
strictly on the same side of each singular height throughout its domain.
In the second case every neighborhood of every parameter crosses every affine
plane through its value. The first alternative includes contact at the puncture. -/
theorem every_actual_centered_disk_of_a_concentrating_intermediate_first_merger_zoom_is_horizontal_at_a_singular_height_or_lies_in_one_regular_gap_crossing_every_affine_direction_locally
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {w n:E3}(nz:w≠0)(wh:inner ℝ w n=0)(flat:IsFlatBlowdownPlane D.atlas n 0)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (p:ℕ→s.carrier){t:ℕ→ℝ}(tp:∀i,0<t i)(tz:Tendsto t (D.l:Filter ℕ) (𝓝 0)):
    let o:=fun i=>a i • coordinateToEuclidean (s.position (p i))
    let b:=fun i=>a i/t i
    let κ:=fun i=>surfaceCurvatureScale (fun v=>a i • s.position v)
    let S:=ActualSecondaryCurvatureConcentrations s a t o (D.l:Filter ℕ)
    let H:=fun y:E3=>inner ℝ n y
    Tendsto o (D.l:Filter ℕ) (𝓝 w)→Tendsto (fun i=>t i*κ i (p i)) (D.l:Filter ℕ) atTop →
    ∀Q:CenteredOriginalLimitDisk s p b D.l,
    let U:=ball (0:ℂ) Q.radius
    let X:=fun v=>coordinateToEuclidean (Q.position v)
    (∃z∈S,∀v∈U,H (X v)=H z) ∨
    ((∀z∈S,(∀v∈U,H (X v)<H z) ∨ (∀v∈U,H z<H (X v))) ∧
      ∀u∈U,∀V∈𝓝 u,∀m:E3,‖m‖=1→
        ∃v∈V∩U,∃v'∈V∩U,inner ℝ m (X v) < inner ℝ m (X u) ∧ inner ℝ m (X u) < inner ℝ m (X v')) := by
  intro o b κ S H here blow Q U X
  by_cases hit:∃z∈S,∃u∈U,H (X u)=H z
  · obtain ⟨z,zs,u,inside,level⟩:=hit
    exact Or.inl ⟨z,zs,a_true_immersed_centered_limit_disk_meeting_a_plane_covered_by_flat_germs_away_from_one_point_is_entirely_in_that_plane (fun i=>div_pos (D.marks.positive i) (tp i)) Q n z inside level (at_every_actual_secondary_curvature_singularity_of_a_first_merger_genuine_horizontal_minimal_limit_germs_fill_its_whole_punctured_affine_plane D nz wh flat normal p tp tz here z zs)⟩
  right
  have no(z:E3)(zs:z∈S)(u:ℂ)(hu:u∈U):H (X u)≠H z:=fun eq=>hit ⟨z,zs,u,hu,eq⟩
  have hc:ContinuousOn (fun v=>H (X v)) U:=continuous_const.continuousOn.inner (coordinateToEuclidean.continuous.comp_continuousOn Q.analytic.continuousOn)
  constructor
  · intro z zs
    by_cases all:∀v∈U,H (X v)<H z
    · exact Or.inl all
    right
    push Not at all
    obtain ⟨v,iv,above⟩:=all
    intro u iu
    by_contra! below
    obtain ⟨r,ir,rh⟩:=(convex_ball (0:ℂ) Q.radius).isPreconnected.intermediate_value iu iv hc (show H z∈Icc (H (X u)) (H (X v)) from ⟨below,above⟩)
    exact no z zs r ir rh
  · intro u iu V Vn m mu
    have ex:¬(IsLocalMin (fun z=>inner ℝ m (X z)) u ∨ IsLocalMax (fun z=>inner ℝ m (X z)) u):=by
      intro ext
      obtain ⟨z,zs,level⟩:=every_genuine_planar_germ_of_any_orientation_at_an_intermediate_first_merger_zoom_has_a_true_curvature_singularity_at_its_exact_primary_normal_height D nz wh flat normal p tp tz here blow mu (Q.a_local_height_extremum_gives_an_actual_planar_germ m iu ext)
      exact no z zs u iu level.symm
    have box:V∩U∈𝓝 u:=inter_mem Vn (isOpen_ball.mem_nhds iu)
    have lo:∃v∈V∩U,inner ℝ m (X v) < inner ℝ m (X u):=by
      by_contra! none
      exact ex (Or.inl (Filter.mem_of_superset box none))
    have hi:∃v∈V∩U,inner ℝ m (X u) < inner ℝ m (X v):=by
      by_contra! none
      exact ex (Or.inr (Filter.mem_of_superset box none))
    obtain ⟨v,iv,low⟩:=lo
    obtain ⟨v',iv',high⟩:=hi
    exact ⟨v,iv,v',iv',low,high⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_actual_centered_disk_of_a_concentrating_intermediate_first_merger_zoom_is_horizontal_at_a_singular_height_or_lies_in_one_regular_gap_crossing_every_affine_direction_locally
