import TwoAxisHelicoid.PaperSingleTangentGraphInducedArea
import TwoAxisHelicoid.PaperUniformBoundedActualGaussPatch
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology InnerProductSpace MeasureTheory Manifold
open scoped Topology Manifold ContDiff RealInnerProductSpace ENNReal
open DifferentialGeometry.Integral.Measure
noncomputable section

/-- Uniform curvature in a fixed ball produces a fixed size true tangent disk at each
nearby source point and along the same scale filter. -/
theorem local_curvature_in_windows_with_moving_centers_gives_uniform_tangent_disks
    (s:PaperSurface) {l:Filter ℕ} {a:ℕ→ℝ} (ap:∀j,0<a j) (x:ℕ→E3)
    (regular:∃R:ℝ,0<R ∧ ∃ B:ℝ,∀ᶠ j in l,∀p:s.carrier,dist (a j • coordinateToEuclidean (s.position p)) (x j)<R →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (N:s.carrier→E3) (continuous:Continuous N) (unit:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0):
    ∃B D:ℝ,0≤B ∧ 0<D ∧ 4*B*D≤1/4 ∧ ∀ᶠ j in l,∀p:s.carrier,
      dist (a j • coordinateToEuclidean (s.position p)) (x j)<D/8→Nonempty (UniformTangentGraph (fun q=>a j • s.position q) N p B D):=by
  obtain ⟨R,Rp,B₀,bound⟩:=regular
  let B:=max B₀ 1
  have Bp:0<B:=zero_lt_one.trans_le (le_max_right _ _)
  let D:=min (R/16) (1/(32*B))
  have Dp:0<D:=lt_min (div_pos Rp (by norm_num)) (one_div_pos.mpr (mul_pos (by norm_num) Bp))
  have DR:D≤R/16:=min_le_left _ _
  have DB:D*(32*B)≤1:=(le_div_iff₀ (mul_pos (by norm_num) Bp)).mp (min_le_right _ _)
  refine ⟨B,D,Bp.le,Dp,by nlinarith only [DB],?_⟩
  filter_upwards [bound] with j bj
  intro p center
  let Y:s.carrier→Fin 3→ℝ:=fun q=>a j • s.position q
  have emb:IsClosedEmbedding Y:=(Homeomorph.smulOfNeZero (a j) (ap j).ne').isClosedEmbedding.comp s.closedEmbedding
  have reg:∀ q,RegularImmersionChart Y (chartAt ℂ q):=fun q=>by
    simpa only [sub_zero] using regular_chart_positive_dilation (s.regular_charts q) (ap j) 0
  have minimal:∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0:=fun q=>by
    simpa only [Y,Function.comp_def,sub_zero] using coordinate_minimal_dilation_translation (ap j).ne' 0 (s.minimal q)
  have tangent:∀ q v,⟪coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v),N q⟫_ℝ=0:=by
    intro q v
    have deq:fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=a j • fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q):=
      (((s.regular_charts q ((chartAt ℂ q) q) ((chartAt ℂ q).map_source (mem_chart_source ℂ q))).1.differentiableAt (by simp)).hasFDerivAt.const_smul (a j)).fderiv
    rw [deq,smul_apply,map_smul,real_inner_smul_left,orth q v,mul_zero]
  have curvature:∀ q,dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y p))≤R/2 →
      surfaceCurvatureScale Y q≤B:=by
    intro q hq
    have tri:=dist_triangle (a j • coordinateToEuclidean (s.position q)) (a j • coordinateToEuclidean (s.position p)) (x j)
    simp only [Y,map_smul] at hq
    apply (bj q (by linarith)).trans (le_max_left _ _)
  obtain ⟨G⟩:=minimal_curvature_ball_uniform_tangent_graph emb reg minimal continuous unit tangent p Bp.le Dp (show 4*D≤R/2 by linarith) (by nlinarith only [DB]) curvature
  exact ⟨G⟩
end
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.local_curvature_in_windows_with_moving_centers_gives_uniform_tangent_disks
