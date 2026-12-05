import TwoAxisHelicoid.PaperTheIntrinsicPrincipalCurvatureOfAPrimaryLeafInAScaleInvariantOriginalWindowAboveASupportingPlaneIsBoundedByItsHeightOverSquaredPhysicalWindowLength
import TwoAxisHelicoid.PaperEveryUnmarkedOriginalBlowdownHasAnExteriorEquatorialConeWithScaleInvariantOriginalCurvatureControl
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace Manifold ContDiff

theorem every_bounded_height_primary_leaf_has_a_common_inverse_squared_radius_principal_curvature_estimate_at_every_point_of_its_spatial_exterior
    {s:PaperSurface}{core:s.carrier}{a:ℕ → ℝ}(D:FirstMergerRawBlowdown s core a):
    ∃C>0,∀n:E3,IsFlatBlowdownPlane D.atlas n 0 → ∀H>0,∃R>0,∀x:E3,∀xr:x∈D.L\D.P,
      R<‖x‖ → (∀y∈D.atlas.leaf x,|inner ℝ y n|≤H) →
      letI:=D.atlas.intrinsicLeafTopology xr
      letI:=D.atlas.intrinsicLeafChartedSpace xr
      ‖x‖^2*surfaceCurvatureScale (IntrinsicBlowdownLeaf.cartesian D.atlas (x:=x)) ⟨x,D.atlas.mem_leaf_self x⟩≤C*H:=by
  obtain ⟨m,_,_,B,η,cm,_,bp,ep,wedge⟩:=every_unmarked_blowdown_has_an_exterior_equatorial_cone_on_which_all_original_material_satisfies_a_scale_invariant_curvature_bound
    s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside
  obtain ⟨C,cp,estimate⟩:=for_any_regular_primary_leaf_a_proportional_original_curvature_window_and_a_true_supporting_affine_plane_bound_its_actual_principal_curvature_by_height_over_squared_window_length D ep 48
  refine ⟨3*C,by positivity,?_⟩
  intro n flat H hp
  let R:=max B (H/η)
  have rp:0<R:=bp.trans_le (le_max_left _ _)
  refine ⟨R,rp,?_⟩
  intro x xr far cap
  let _:=D.atlas.intrinsicLeafTopology xr
  let _:=D.atlas.intrinsicLeafChartedSpace xr
  have parallel:=flat_blowdown_planes_parallel paper_unconditional_one_sided_disk_estimate s a D.marks.shrinks D.finer D.atlas D.singular D.regular D.hits D.outside cm flat
  have same(v:E3):|inner ℝ v m|=|inner ℝ v n|:=by
    rcases parallel with rfl|neg
    · rfl
    · rw [neg,inner_neg_right,abs_neg]
  have narrow:|inner ℝ x m|<η*‖x‖:=by
    rw [same]
    exact (cap _ (D.atlas.mem_leaf_self x)).trans_lt (by simpa only [mul_comm η] using (div_lt_iff₀ ep).mp ((le_max_right B _).trans_lt far))
  have actual:=estimate x xr ‖x‖ (rp.trans far) ((wedge x ((le_max_left _ _).trans_lt far) narrow).2) n flat.1 (-2*H) (by
    intro y hy
    rw [real_inner_comm]
    linarith only [(abs_le.mp (cap y hy)).1,hp])
  rw [real_inner_comm x n] at actual
  have b:inner ℝ x n-(-2*H)≤3*H:=by linarith only [(abs_le.mp (cap x (D.atlas.mem_leaf_self _))).2]
  exact actual.trans ((mul_le_mul_of_nonneg_left b cp.le).trans_eq (by ring))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_bounded_height_primary_leaf_has_a_common_inverse_squared_radius_principal_curvature_estimate_at_every_point_of_its_spatial_exterior
