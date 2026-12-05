import TwoAxisHelicoid.PaperEveryOriginalMaterialSequenceAtANonzeroCurvatureSingularityHasOnePointedBlowupWithUniformStrongLocalChordArcBoundsOnAllMaterialPairsInEveryFixedSpatialWindow
import TwoAxisHelicoid.PaperTangentDiskBoundsPhysicalComponent
import TwoAxisHelicoid.PaperSingleTangentGraphUniqueNearest
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Bundle
open scoped Topology Manifold ContDiff RealInnerProductSpace

/-- Unit-scale curvature control constructs a true tangent graph at the given material center
in the actual dilated position. -/
theorem unit_spatial_curvature_control_gives_a_fixed_raw_tangent_graph_at_any_original_material_center
    (s:PaperSurface){b:ℝ}(bp:0<b)(N:s.carrier→E3)(nc:Continuous N)(unit:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    (p:s.carrier)(bound:∀v:s.carrier,dist (b • coordinateToEuclidean (s.position v)) (b • coordinateToEuclidean (s.position p))≤1 →
      surfaceCurvatureScale (fun w=>b • s.position w) v≤2):
    Nonempty (UniformTangentGraph (fun w=>b • s.position w) N p 2 (1/32)):=by
  let Y:s.carrier→Fin 3→ℝ:=fun w=>b • s.position w
  have emb:IsClosedEmbedding Y:=(Homeomorph.smulOfNeZero b bp.ne').isClosedEmbedding.comp s.closedEmbedding
  have reg:∀w,RegularImmersionChart Y (chartAt ℂ w):=fun w=>by simpa only [sub_zero] using regular_chart_positive_dilation (s.regular_charts w) bp 0
  have minimal:∀w,coordinateMeanCurvature (Y ∘ (chartAt ℂ w).symm) ((chartAt ℂ w) w)=0:=fun w=>by
    simpa only [Y,Function.comp_def,sub_zero] using coordinate_minimal_dilation_translation bp.ne' 0 (s.minimal w)
  have tangent(w:s.carrier)(v:ℂ):inner ℝ (coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ w).symm) ((chartAt ℂ w) w) v)) (N w)=0:=by
    have eq:fderiv ℝ (Y ∘ (chartAt ℂ w).symm) ((chartAt ℂ w) w)=b • fderiv ℝ (s.position ∘ (chartAt ℂ w).symm) ((chartAt ℂ w) w):=
      (((s.regular_charts w ((chartAt ℂ w) w) ((chartAt ℂ w).map_source (mem_chart_source ℂ w))).1.differentiableAt (by simp)).hasFDerivAt.const_smul b).fderiv
    rw [eq,smul_apply,map_smul,real_inner_smul_left,orth,mul_zero]
  apply minimal_curvature_ball_uniform_tangent_graph (R:=1) emb reg minimal nc unit tangent p (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa only [Y,map_smul] using bound

/-- Around every material center of the entire bounded spatial window, one true tangent graph
covers the whole original surface in a uniform ball. Each preimage coordinate has length at
most its own spatial chord to the center. -/
theorem every_material_point_of_a_bounded_pointed_window_has_a_single_actual_tangent_graph_covering_the_entire_uniform_spatial_subball
    (s:PaperSurface)(q:ℕ→s.carrier)(b:ℕ→ℝ)(bp:∀i,0<b i){l:Filter ℕ}
    (N:s.carrier→E3)(nc:Continuous N)(unit:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    (curv:∀R>0,∀ᶠ i in l,∀w:s.carrier,‖b i • (coordinateToEuclidean (s.position w)-coordinateToEuclidean (s.position (q i)))‖<R →
      surfaceCurvatureScale (fun v=>b i • (s.position v-s.position (q i))) w≤2):
    let X:=coordinateToEuclidean ∘ s.position
    let W:=fun i (v:s.carrier)=>b i • X v
    let Z:=fun i (v:s.carrier)=>b i • (X v-X (q i))
    (∀T>0,∃δ>0,∀ᶠ i in l,∀w v:s.carrier,‖Z i w‖<T → ‖Z i v‖<T → dist (Z i v) (Z i w)<δ →
      HasShortPhysicalPath (Z i) w v (80*dist (Z i v) (Z i w))) →
    ∀T>0,∃ρ>0,∀ᶠ i in l,∀p:s.carrier,‖Z i p‖<T →
      ∃G:UniformTangentGraph (fun w=>b i • s.position w) N p 2 (1/32),
      ∀v:s.carrier,dist (W i v) (W i p)<ρ →
        ∃z∈ball (0:ℂ) (1/32),G.complexParameter (unit p) z=v ∧ ‖z‖≤dist (W i v) (W i p):=by
  intro X W Z chord T tp
  obtain ⟨d,dp,paths⟩:=chord (T+2) (by positivity)
  let ρ:=min d (1/16384)
  have rp:0<ρ:=lt_min dp (by norm_num)
  have small:ρ≤1/16384:=min_le_right _ _
  have eq(i:ℕ)(w v:s.carrier):dist (Z i w) (Z i v)=dist (W i w) (W i v):=by
    change dist (b i • (X w-X (q i))) (b i • (X v-X (q i)))=_
    rw [smul_sub,smul_sub,dist_sub_right]
  refine ⟨ρ,rp,?_⟩
  filter_upwards [paths,curv (T+2) (by positivity)] with i path bounded p hp
  have room(v:s.carrier)(h:dist (W i v) (W i p)≤1):‖Z i v‖<T+2:=by
    have tr:=dist_triangle (Z i v) (Z i p) 0
    rw [eq,dist_zero_right,dist_zero_right] at tr
    linarith only [tr,h,hp]
  have cb(v:s.carrier)(hv:dist (W i v) (W i p)≤1):surfaceCurvatureScale (fun w=>b i • s.position w) v≤2:=by
    have c:=bounded v (room v hv)
    have raw:=positive_surface_dilation_curvature s.regular_charts s.minimal (bp i) 0 v
    simp only [sub_zero] at raw
    rwa [raw,←positive_surface_dilation_curvature s.regular_charts s.minimal (bp i) (s.position (q i))]
  obtain ⟨G⟩:=unit_spatial_curvature_control_gives_a_fixed_raw_tangent_graph_at_any_original_material_center s (bp i) N nc unit orth p cb
  refine ⟨G,?_⟩
  intro v hv
  have ph:=path p v (by linarith) (room v (by linarith)) ((eq i v p).trans_lt (hv.trans_le (min_le_left _ _)))
  have back(w v:s.carrier):dist (W i w) (W i v)=1*dist (Z i w) (Z i v):=by rw [one_mul,eq]
  have pw:HasShortPhysicalPath (W i) p v (80*dist (W i v) (W i p)):=by simpa only [one_mul,eq] using ph.of_dist_scale zero_lt_one back
  have comp:=a_short_original_material_path_stays_in_the_true_centered_ball_component pw (show 80*dist (W i v) (W i p)<2*(1/256) by linarith)
  have trap:=raw_tangent_disk_traps_connected_component (bp i) G (unit p) (x:=W i p) (ρ:=1/256) (by norm_num) (by norm_num) (by change dist (W i p) (W i p)<_;rw [dist_self];norm_num)
  obtain ⟨z,hz,h⟩:=trap comp
  have inside:z∈ball (0:ℂ) (1/32):=closedBall_subset_ball (by norm_num:4*(1/256:ℝ)<1/32) hz
  refine ⟨z,inside,h,?_⟩
  have low:=(actual_tangent_graph_chord_and_quadratic_remainder G (unit p) (by norm_num) (mem_ball_self (by norm_num:0<(1/32:ℝ))) inside).1
  rw [sub_zero,G.complexPosition_zero,←dist_eq_norm] at low
  have zz:G.complexPosition (unit p) z=W i v:=by rw [←h];exact map_smul _ _ _
  rw [zz,map_smul] at low
  exact low
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.unit_spatial_curvature_control_gives_a_fixed_raw_tangent_graph_at_any_original_material_center
#print axioms TwoAxisHelicoid.Paper.every_material_point_of_a_bounded_pointed_window_has_a_single_actual_tangent_graph_covering_the_entire_uniform_spatial_subball
