import TwoAxisHelicoid.PaperUniformProjectedEquatorialGraphDisksThroughAllOriginalSeedsInAFixedSphericalShellCarryArbitrarilySmallHeightsOnOneScaleIndependentRadius

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

private theorem across_two_unoriented_steps {x n m:E3}{t:ℝ}
    (one:‖x-n‖≤t ∨ ‖x+n‖≤t)(two:‖n-m‖≤t ∨ ‖n+m‖≤t):
    ‖x-m‖≤2*t ∨ ‖x+m‖≤2*t:=by
  rcases one with h|h <;> rcases two with w|w
  · left;calc
      ‖x-m‖=‖(x-n)+(n-m)‖:=by congr 1;abel
      _≤_ :=(norm_add_le _ _).trans (by linarith)
  · right;calc
      ‖x+m‖=‖(x-n)+(n+m)‖:=by congr 1;abel
      _≤_ :=(norm_add_le _ _).trans (by linarith)
  · right;calc
      ‖x+m‖=‖(x+n)-(n-m)‖:=by congr 1;abel
      _≤_ :=(norm_sub_le _ _).trans (by linarith)
  · left;calc
      ‖x-m‖=‖(x+n)-(n+m)‖:=by congr 1;abel
      _≤_ :=(norm_sub_le _ _).trans (by linarith)

private theorem abs_height_of_unoriented_tilt (x:E3){n m:E3}{t:ℝ}(two:‖n-m‖≤t ∨ ‖n+m‖≤t):
    |inner ℝ x n|≤|inner ℝ x m|+‖x‖*t:=by
  rcases two with w|w
  · have cs:=abs_real_inner_le_norm x (n-m)
    have tri:=abs_add_le (inner ℝ x n-inner ℝ x m) (inner ℝ x m)
    rw [inner_sub_right] at cs
    rw [sub_add_cancel] at tri
    linarith only [cs,tri,mul_le_mul_of_nonneg_left w (norm_nonneg x)]
  · have cs:=abs_real_inner_le_norm x (n+m)
    have tri:=abs_add_le (inner ℝ x n+inner ℝ x m) (-inner ℝ x m)
    rw [inner_add_right] at cs
    rw [←sub_eq_add_neg,add_sub_cancel_right,abs_neg] at tri
    linarith only [cs,tri,mul_le_mul_of_nonneg_left w (norm_nonneg x)]

/-- The frame is fixed for this disk even though the flattening estimate is
given by an independently moving plane. The disk radius does not shrink with
the chosen normal accuracy. -/
theorem one_fixed_plane_close_to_the_true_sampled_plane_carries_actual_equatorial_original_graph_disks_with_uniform_relative_radius_and_height_slope_at_most_eight_times_the_frame_tolerance
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {u:ℝ→E3}(choice:SamplesOriginalCentralPlanesAtVanishingScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) u):
    let X:=coordinateToEuclidean ∘ s.position
    ∃d>0,d≤1/64 ∧ ∀ε∈Ioc (0:ℝ) (d/64),∃δ>0,∀a∈Ioo (0:ℝ) δ,∀m:E3,∀mu:‖m‖=1,
      (‖u a-m‖≤ε ∨ ‖u a+m‖≤ε) → ∀p:s.carrier,
      let Y:=fun q:s.carrier=>a • X q
      let P:=concentrationPlaneProjection mu
      let H:=fun q:s.carrier=>inner ℝ (Y q) m
      ‖Y p‖∈Icc 1 (3/2:ℝ) → |H p|≤d →
      ∃F:ℂ→s.carrier,ContinuousOn F (ball (P (Y p)) d) ∧ F (P (Y p))=p ∧
        (∀z∈ball (P (Y p)) d,dist (Y (F z)) (Y p)<5*d ∧ P (Y (F z))=z) ∧
        ∀z∈ball (P (Y p)) d,∀w∈ball (P (Y p)) d,|H (F z)-H (F w)|≤8*ε*dist z w := by
  intro X
  obtain ⟨θ,tp,flat⟩:=every_unmarked_original_surface_has_one_fixed_positive_spatial_equatorial_aperture_independent_of_accuracy_on_which_all_material_curvatures_and_gauss_line_tilts_flatten_at_all_far_scales s normal choice
  let d:=min (θ/32) (1/64:ℝ)
  have dp:0<d:=lt_min (by positivity) (by norm_num)
  have ds:d≤1/64:=min_le_right _ _
  have dt:d≤θ/32:=min_le_left _ _
  refine ⟨d,dp,ds,?_⟩
  intro ε eb
  have ep:=eb.1
  have es:=eb.2
  obtain ⟨δ,δp,tilt⟩:=flat (1/2) (by norm_num) 2 ε ep
  refine ⟨δ,δp,?_⟩
  intro a ab m mu near p Y P H shell low
  have small:2*ε≤1/4:=by linarith
  have align(q:s.carrier)(close:dist (Y q) (Y p)<5*d):
      ‖N (X q)-m‖≤2*ε ∨ ‖N (X q)+m‖≤2*ε:=by
    have lo:=dist_triangle (Y p) (Y q) (0:E3)
    rw [dist_comm (Y p) (Y q),dist_zero_right,dist_zero_right] at lo
    have hi:=dist_triangle (Y q) (Y p) (0:E3)
    rw [dist_zero_right,dist_zero_right] at hi
    have window:‖Y q‖∈Icc (1/2:ℝ) 2:=⟨by linarith [shell.1],by linarith [shell.2]⟩
    have diff:|H q-H p|≤dist (Y q) (Y p):=by simpa only [H,←inner_sub_left,dist_eq_norm,mu,mul_one] using abs_real_inner_le_norm (Y q-Y p) m
    have tri:=abs_add_le (H q-H p) (H p)
    rw [sub_add_cancel] at tri
    have shift:=abs_height_of_unoriented_tilt (Y q) near
    change |inner ℝ (Y q) (u a)|≤|H q|+‖Y q‖*ε at shift
    have wide:=mul_le_mul_of_nonneg_left window.1 tp.le
    have paid:=mul_le_mul_of_nonneg_right window.2 ep.le
    have cone:|inner ℝ (Y q) (u a)|≤θ*‖Y q‖:=by linarith
    exact across_two_unoriented_steps ((tilt a ab q window cone).2.imp le_of_lt le_of_lt) near
  obtain ⟨F,fc,f0,graph,slope⟩:=a_physical_buffer_with_small_true_gauss_line_tilt_yields_a_projected_original_disk_through_its_material_seed_whose_entire_height_is_lipschitz_with_four_times_that_tilt s normal ab.1 mu p dp (by positivity:0<2*ε) small align
  exact ⟨F,fc,f0,graph,fun z hz w hw=>by simpa only [H,Y,X,Function.comp_apply,←mul_assoc,show (4:ℝ)*2=8 from by norm_num] using slope z hz w hw⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_fixed_plane_close_to_the_true_sampled_plane_carries_actual_equatorial_original_graph_disks_with_uniform_relative_radius_and_height_slope_at_most_eight_times_the_frame_tolerance
