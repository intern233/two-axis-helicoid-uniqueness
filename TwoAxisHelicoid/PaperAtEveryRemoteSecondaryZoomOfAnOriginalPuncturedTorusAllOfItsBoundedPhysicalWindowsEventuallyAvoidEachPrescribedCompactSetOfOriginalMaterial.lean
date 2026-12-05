import TwoAxisHelicoid.PaperEachFixedSecondarySpatialWindowAtANonzeroPrimaryLimitEventuallyClearsEveryFixedOriginalCoreWithExactDistanceScaling
import TwoAxisHelicoid.PaperTheTangentNormalAndAllNearbyActualMaterialNormalsOfAnySmoothImmersedSecondaryLeafParameterAreDeterminedByItsGenuineCenteredDiskGerms
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology
/-- Physical observation balls of any fixed finite radius lie off each
fixed compact original core, even when the secondary dilations themselves
do not tend to zero. -/
theorem on_a_secondary_center_tending_to_a_nonzero_primary_point_every_bounded_secondary_window_eventually_avoids_each_compact_original_material_set
    (s:PaperSurface){a t:ℕ→ℝ}{l:Filter ℕ}(ap:∀i,0<a i)(tp:∀i,0<t i)
    (az:Tendsto a l (𝓝 0))(tz:Tendsto t l (𝓝 0))(q:ℕ→s.carrier){w:E3}(nz:w≠0)
    (ow:Tendsto (fun i=>a i • coordinateToEuclidean (s.position (q i))) l (𝓝 w))
    (K:Set s.carrier)(ck:IsCompact K):
    let Z:=fun i v=>coordinateToEuclidean (centeredCurvatureDilation s.position (q i) (a i/t i) v)
    ∀x:E3,∀r:ℝ,∀ᶠ i in l,∀v:s.carrier,dist (Z i v) x<r → v∉K := by
  intro Z x r
  let P:=coordinateToEuclidean ∘ s.position
  let o:=fun i=>a i • P (q i)
  let c:=fun i=>o i+t i • x
  obtain ⟨B,bound⟩:=(ck.image (coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous)).isBounded.subset_ball (0:E3)
  have le(v:s.carrier)(iv:v∈K):‖P v‖≤B:=(mem_ball_zero_iff.mp (bound (mem_image_of_mem P iv))).le
  have expr(i:ℕ)(v:s.carrier):Z i v=(t i)⁻¹ • (a i • P v-o i):=by
    dsimp only [Z,centeredCurvatureDilation,P,Function.comp_apply,o]
    rw [map_smul,map_sub,←smul_sub,smul_smul,div_eq_inv_mul]
  obtain ⟨_,distance,threshold⟩:=every_fixed_secondary_window_at_a_nonzero_primary_limit_has_exact_relative_scaling_and_eventually_clears_the_genus_core P tp az tz nz (o:=o) ow x
  filter_upwards [threshold B r] with i lower v near ik
  have orig:‖a i • P v‖≤a i*B:=by rw [norm_smul,Real.norm_of_nonneg (ap i).le];exact mul_le_mul_of_nonneg_left (le v ik) (ap i).le
  have diff:dist (a i • P v) (c i)=t i*dist (Z i v) x:=by rw [expr];exact distance i v
  have short:t i*dist (Z i v) x<t i*r:=mul_lt_mul_of_pos_left near (tp i)
  have upper:=dist_triangle (0:E3) (a i • P v) (c i)
  rw [dist_zero_left,dist_zero_left,diff] at upper
  exact (not_lt_of_ge lower) (upper.trans_lt (add_lt_add_of_le_of_lt orig short))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.on_a_secondary_center_tending_to_a_nonzero_primary_point_every_bounded_secondary_window_eventually_avoids_each_compact_original_material_set
