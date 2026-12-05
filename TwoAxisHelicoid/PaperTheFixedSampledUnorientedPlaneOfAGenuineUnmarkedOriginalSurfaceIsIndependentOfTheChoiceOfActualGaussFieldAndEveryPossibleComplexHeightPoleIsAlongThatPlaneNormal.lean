import TwoAxisHelicoid.PaperForEveryOriginalEmbeddedMinimalPuncturedTorusAnyPhysicalDirectionWhoseComplexHeightHasAPoleInAnyActualPunctureIsNecessarilyTheUniqueFixedPlaneNormalOfItsGenuineInfiniteSpirals
import TwoAxisHelicoid.PaperOnEveryOriginalUnmarkedSurfaceAllPointsInAnyFixedBoundedRescaledWindowStrictlyAboveAPositiveOrZeroHeightFloorAreInOneTrueOriginalSuperlevelComponentAtEveryLargeScale
import TwoAxisHelicoid.PaperTwoAffinePlanesMeetOffOrigin
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology RealInnerProductSpace

/-- The common plane is intrinsic to the physical unmarked surface, even
if separate Gauss fields were used to sample its all-scale material. -/
theorem two_all_scale_sampled_plane_normals_of_the_same_unmarked_original_surface_with_any_two_genuine_gauss_fields_are_on_the_same_line
    (s:PaperSurface){N V:E3→E3}(normal:IsGeometricUnitNormalField s.image N)(other:IsGeometricUnitNormalField s.image V)
    {m n:E3}(mu:‖m‖=1)(nu:‖n‖=1)
    (fixed:originalPlaneNormalLimitAtAllScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) m)
    (alt:originalPlaneNormalLimitAtAllScales (coordinateToEuclidean ∘ s.position) (V ∘ coordinateToEuclidean ∘ s.position) n):
    n=inner ℝ n m • m:=by
  let scale(i:ℕ):ℝ:=1/((i:ℝ)+1)
  obtain ⟨_,_,⟨D⟩⟩:=exists_raw_end_limit_on_subsequence s scale (fun i=>by dsimp only [scale];positivity) tendsto_one_div_add_atTop_nhds_zero_nat
  have mf:IsFlatBlowdownPlane D.atlas m 0:=D.every_cluster_of_the_moving_sampled_unit_normals_of_an_unmarked_original_surface_gives_its_actual_central_plane normal (a_fixed_unit_plane_physically_sampled_at_all_scales_is_itself_a_constant_choice_of_the_original_sampled_plane _ _ mu fixed) tendsto_const_nhds
  have nf:IsFlatBlowdownPlane D.atlas n 0:=D.every_cluster_of_the_moving_sampled_unit_normals_of_an_unmarked_original_surface_gives_its_actual_central_plane other (a_fixed_unit_plane_physically_sampled_at_all_scales_is_itself_a_constant_choice_of_the_original_sampled_plane _ _ nu alt) tendsto_const_nhds
  obtain ⟨x,nz,xm,xn⟩:=two_real_normal_planes_have_nonzero_common_direction m n mu
  have closureEq(y:E3)(flat:IsFlatBlowdownPlane D.atlas y 0)(xy:inner ℝ x y=0):
      closure (D.atlas.leaf x)={z:E3|inner ℝ z y=0}:=by
    obtain ⟨_,_,_,_,_,_,_,each⟩:=D.every_unmarked_raw_end_limit_fills_space_and_its_one_entire_curvature_column_is_a_proper_bilipschitz_graph_over_all_real_heights flat
    have uniq(z:E3)(zs:z∈D.P)(zh:inner ℝ z y=0):z=0:=(each 0).unique ⟨zs,zh⟩ ⟨D.origin,inner_zero_left _⟩
    exact (every_flat_level_with_one_singularity_is_one_dense_punctured_leaf D.finer D.atlas D.regular D.hits D.outside flat D.origin (inner_zero_left _) uniq x xy nz).2.2.1
  let v:=n-inner ℝ n m • m
  have perp:inner ℝ v m=0:=by dsimp only [v];rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,mu];ring
  have pin:v∈closure (D.atlas.leaf x):=by rw [closureEq m mf xm];exact perp
  have perp':inner ℝ v n=0:=by rw [closureEq n nf xn] at pin;exact pin
  apply sub_eq_zero.mp
  have van:inner ℝ v v=0:=by
    change inner ℝ v (n-inner ℝ n m • m)=0
    rw [inner_sub_right,real_inner_smul_right,perp,perp'];ring
  exact inner_self_eq_zero.mp van

theorem for_every_all_scale_sampled_normal_in_any_chosen_actual_gauss_field_every_meromorphic_height_primitive_on_an_unmarked_original_surface_has_parallel_physical_direction
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){m:E3}(mu:‖m‖=1)
    (fixed:originalPlaneNormalLimitAtAllScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) m)
    (E:PuncturedComplexEnd s.image)(v:E3)(H:ℂ→ℂ)(mer:MeromorphicAt H 0)(neg:meromorphicOrderAt H 0<0)
    (measure:∀ᶠ z in 𝓝[≠] (0:ℂ),(H z).re=inner ℝ (E.coord.symm z:E3) v):v=inner ℝ v m • m:=by
  obtain ⟨V,n,other,nu,alt,rigid⟩:=on_every_original_unmarked_surface_the_real_physical_height_of_any_genuine_pole_must_point_in_its_fixed_actual_spiral_axis s
  have a:=rigid E v H mer neg measure
  have b:=two_all_scale_sampled_plane_normals_of_the_same_unmarked_original_surface_with_any_two_genuine_gauss_fields_are_on_the_same_line s normal other mu nu fixed alt
  calc v=inner ℝ v n • n:=a
       _=inner ℝ v n • (inner ℝ n m • m):=congrArg (fun w:E3=>inner ℝ v n • w) b
       _=inner ℝ v m • m:=by rw [smul_smul];congr 1;exact (real_inner_smul_left _ _ _).symm.trans (congrArg (fun w:E3=>inner ℝ w m) a.symm)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.two_all_scale_sampled_plane_normals_of_the_same_unmarked_original_surface_with_any_two_genuine_gauss_fields_are_on_the_same_line
#print axioms TwoAxisHelicoid.Paper.for_every_all_scale_sampled_normal_in_any_chosen_actual_gauss_field_every_meromorphic_height_primitive_on_an_unmarked_original_surface_has_parallel_physical_direction
