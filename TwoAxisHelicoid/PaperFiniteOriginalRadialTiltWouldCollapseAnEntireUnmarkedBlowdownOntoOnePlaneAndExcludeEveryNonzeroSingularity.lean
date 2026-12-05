import TwoAxisHelicoid.PaperTheCentralPlaneAndEveryPhysicalConcentrationLevelOfEveryUnmarkedBlowdownHaveUnboundedGenuineMaterialMultiplicity
import TwoAxisHelicoid.PaperEverySmallBallAboutANonzeroTrueSingularityRealizesAPhysicalOpenIntervalOfExactMaterialHeights
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric MeasureTheory InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold ENNReal

/-- Radial tangency first collapses all full levels and all singular
points onto the central physical concentration plane. Its countable singular
slice then extends each remaining radial leaf to a whole plane. A nonzero
singularity cannot have such one-sided support. -/
theorem radial_tangency_at_every_regular_point_collapses_the_original_blowdown_to_one_central_plane_and_rules_out_nonzero_singularities
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    (radial:∀(y:E3)(hy:y∈L\S),y≠0 → inner ℝ y (euclideanUnitChartNormal (A.patches y hy).position 0)=0):
    ∃m:E3,IsFlatBlowdownPlane A m 0 ∧ L={y:E3|inner ℝ y m=0} ∧ S⊆{0}:=by
  obtain ⟨m,J,_,_,j0,_,all,_,_⟩:=every_actual_blowdown_of_an_arbitrary_original_surface_has_a_central_plane_of_unbounded_material_multiplicity_and_closed_parallel_concentration_levels s finer sh A blow regular hits outside
  obtain ⟨central,slice⟩:=all 0 j0
  have allzero(c:ℝ)(flat:IsFlatBlowdownPlane A m c):c=0:=by
    obtain ⟨y,hy,lev⟩:=flat.2.2.1
    by_cases yz:y=0
    · simpa only [yz,inner_zero_left] using lev.symm
    have sign:=A.given_normal_eq_chart_sign hy flat.1 (flat.2.2.2 y hy lev y (A.mem_leaf_self y))
    have ort:=radial y hy yz
    rcases sign with e|e
    · rw [e,ort] at lev;exact lev.symm
    · rw [e,inner_neg_right,ort,neg_zero] at lev;exact lev.symm
  have splane:S⊆{y:E3|inner ℝ y m=0}:=by
    intro y sy
    by_cases yz:y=0
    · simp [yz]
    exact allzero _ (a_known_affine_flat_plane_forces_the_entire_parallel_level_at_every_nonzero_singularity s finer sh A blow regular hits outside A.closedL central y sy yz)
  have countS:S.Countable:=slice.mono (show S⊆S∩{y:E3|inner ℝ y m=0} from fun _ sy=>⟨sy,splane sy⟩)
  have allL:L={y:E3|inner ℝ y m=0}:=by
    refine Subset.antisymm ?_ central.2.1
    intro y yl
    by_cases sy:y∈S
    · exact splane sy
    let yr:y∈L\S:=⟨yl,sy⟩
    obtain ⟨n,un,pos,_⟩:=A.radially_tangent_leaf_affine_through_origin yr (fun w hw nz=>radial w (A.leaf_subset_regular yr hw) nz)
    have flat:=an_entire_constant_height_leaf_with_a_countable_singular_slice_gives_a_genuine_flat_blowdown_plane s finer A blow regular hits outside yr un (c:=0)
      (fun w hw=>(real_inner_comm _ _).trans (pos w hw)) (countS.mono inter_subset_left)
    have line:=flat_blowdown_planes_parallel paper_unconditional_one_sided_disk_estimate s a sh finer A blow regular hits outside flat central
    have here:=pos y (A.mem_leaf_self y)
    change inner ℝ y m=0
    rcases line with e|e
    · simpa only [e,real_inner_comm m y] using here
    · simpa only [e,inner_neg_left,neg_eq_zero,real_inner_comm m y] using here
  refine ⟨m,central,allL,?_⟩
  intro o so
  by_contra no
  have nz:o≠0:=fun e=>no (show o∈({0}:Set E3) from e)
  obtain ⟨d,dp,_,both⟩:=the_physical_support_and_every_sufficiently_late_original_surface_fill_a_height_interval_in_any_ball_about_a_nonzero_singularity s A.positive sh outside nz (blow o so) m central.1 (R:=1) one_pos
  obtain ⟨y,yl,_,positive⟩:=both d ⟨by linarith,le_rfl⟩
  have zy:inner ℝ y m=0:=(Set.ext_iff.mp allL y).mp yl
  have zo:inner ℝ o m=0:=splane so
  change inner ℝ (y-o) m=d at positive
  rw [inner_sub_left,zy,zo,sub_zero] at positive
  exact dp.ne' positive.symm

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.radial_tangency_at_every_regular_point_collapses_the_original_blowdown_to_one_central_plane_and_rules_out_nonzero_singularities
