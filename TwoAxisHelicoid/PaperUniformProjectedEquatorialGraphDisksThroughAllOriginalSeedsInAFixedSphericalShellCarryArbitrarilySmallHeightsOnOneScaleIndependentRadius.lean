import TwoAxisHelicoid.PaperOneFixedOpenSpatialEquatorialConeOfEveryUnmarkedOriginalSurfaceSupportsArbitrarilySmallRescaledCurvatureAndGaussTiltAtAllSufficientlyLargeRadiiWithApertureIndependentOfAccuracy
import TwoAxisHelicoid.PaperEveryMaterialSeedWhosePhysicalBufferHasNormalsCloseToEitherPoleCarriesAWholeProjectedOriginalDiskWithAUniformlySmallLipschitzHeightAndGenuineMaterialCenter

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

/-- Both the angular range of the seeds and the disk radius are fixed once
for the surface. At all sufficiently large scales every such seed lies on a
genuine disk of that radius having any prescribed small height slope. -/
theorem all_far_original_material_seeds_in_one_fixed_spherical_shell_and_equatorial_cone_carry_true_continuous_graph_disks_of_one_fixed_relative_radius_with_arbitrarily_small_lipschitz_height
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {u:ℝ→E3}(choice:SamplesOriginalCentralPlanesAtVanishingScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) u):
    ∃d>0,d≤1/64 ∧ ∀ε>0,∃δ>0,∀a∈Ioo (0:ℝ) δ,∀p:s.carrier,
      let Y:=fun q:s.carrier=>a • coordinateToEuclidean (s.position q)
      let P:=concentrationPlaneProjection (choice.1 a)
      let h:=fun v:E3=>inner ℝ v (u a)
      ‖Y p‖∈Icc 1 (3/2:ℝ) → |h (Y p)|≤d →
      ∃F:ℂ→s.carrier,ContinuousOn F (ball (P (Y p)) d) ∧ F (P (Y p))=p ∧
        (∀z∈ball (P (Y p)) d,dist (Y (F z)) (Y p)<5*d ∧ P (Y (F z))=z) ∧
        ∀z∈ball (P (Y p)) d,∀w∈ball (P (Y p)) d,|h (Y (F z))-h (Y (F w))|≤ε*dist z w := by
  obtain ⟨θ,tp,flat⟩:=every_unmarked_original_surface_has_one_fixed_positive_spatial_equatorial_aperture_independent_of_accuracy_on_which_all_material_curvatures_and_gauss_line_tilts_flatten_at_all_far_scales s normal choice
  let d:=min (θ/16) (1/64:ℝ)
  have dp:0<d:=lt_min (by positivity) (by norm_num)
  have ds:d≤1/64:=min_le_right _ _
  have dt:d≤θ/16:=min_le_left _ _
  refine ⟨d,dp,ds,?_⟩
  intro ε ep
  let η:=min (1/4:ℝ) (ε/4)
  have np:0<η:=lt_min (by norm_num) (by positivity)
  have ns:η≤1/4:=min_le_left _ _
  have ne:4*η≤ε:=by linarith only [show η≤ε/4 from min_le_right _ _]
  obtain ⟨δ,δp,tilt⟩:=flat (1/2) (by norm_num) 2 η np
  refine ⟨δ,δp,?_⟩
  intro a bound p Y P h unit near
  have align(q:s.carrier)(distq:dist (Y q) (Y p)<5*d) :
      ‖N (coordinateToEuclidean (s.position q))-u a‖≤η ∨ ‖N (coordinateToEuclidean (s.position q))+u a‖≤η := by
    have qlo:=dist_triangle (Y p) (Y q) (0:E3)
    rw [dist_comm (Y p) (Y q),dist_zero_right,dist_zero_right] at qlo
    have qhi:=dist_triangle (Y q) (Y p) (0:E3)
    rw [dist_zero_right,dist_zero_right] at qhi
    have shell:‖Y q‖∈Icc (1/2:ℝ) 2:=⟨by linarith [unit.1],by linarith [unit.2]⟩
    have lip:|h (Y q)-h (Y p)|≤dist (Y q) (Y p) := by
      simpa only [h,←inner_sub_left,dist_eq_norm,choice.1,mul_one] using abs_real_inner_le_norm (Y q-Y p) (u a)
    have hq:|h (Y q)|≤|h (Y q)-h (Y p)|+|h (Y p)|:=by simpa only [sub_add_cancel] using abs_add_le (h (Y q)-h (Y p)) (h (Y p))
    have wide:θ*(1/2)≤θ*‖Y q‖:=mul_le_mul_of_nonneg_left shell.1 tp.le
    have eq:|h (Y q)|≤θ*‖Y q‖:=by linarith
    exact (tilt a bound q shell eq).2.imp le_of_lt le_of_lt
  obtain ⟨F,fc,f0,graph,slope⟩:=a_physical_buffer_with_small_true_gauss_line_tilt_yields_a_projected_original_disk_through_its_material_seed_whose_entire_height_is_lipschitz_with_four_times_that_tilt s normal bound.1 (choice.1 a) p dp np ns align
  exact ⟨F,fc,f0,graph,fun z hz w hw=>(slope z hz w hw).trans (mul_le_mul_of_nonneg_right ne dist_nonneg)⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.all_far_original_material_seeds_in_one_fixed_spherical_shell_and_equatorial_cone_carry_true_continuous_graph_disks_of_one_fixed_relative_radius_with_arbitrarily_small_lipschitz_height
