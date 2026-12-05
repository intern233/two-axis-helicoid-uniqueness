import TwoAxisHelicoid.PaperEveryNonzeroSingularityOfTheUnmarkedOriginalSurfaceHasOneMaterialBlowupWithExactPrincipalCurvatureConvergenceOnEveryApproachingSequenceThroughItsEntireEmbeddedPointedPlane
import TwoAxisHelicoid.PaperNormalizedIntrinsicPath
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Bundle
open scoped Topology ContDiff Manifold ENNReal RealInnerProductSpace NNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- The radial geodesic itself realizes a true original path of physical Lipschitz speed
at most the parameter norm in the specified zoom, including at cut points. -/
theorem each_radial_parameter_of_an_original_pointed_exponential_has_an_actual_material_path_with_speed_at_most_its_norm_in_the_same_zoom
    (s:PaperSurface)(p:s.carrier){b:ℝ}(bp:0<b)(u:ℂ):
    let X:=coordinateToEuclidean ∘ s.position
    let Z:=fun v:s.carrier=>b • (X v-X p)
    HasShortPhysicalPath Z p (framedExpMap s.physicalInducedMetric p (b⁻¹ • u)) ‖u‖:=by
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ : PathConnectedSpace s.carrier:=s.topologicalType.symm.pathConnectedSpace
  let _:=s.physical_sigmaCompactSpace
  intro X Z
  let g:=s.physicalInducedMetric
  let z:=b⁻¹ • u
  let R:=‖z‖+1
  have compact:=all_closed_intrinsic_balls_for_the_original_physical_metric_are_compact s p (show 0≤R by dsimp only [R];positivity)
  have inside:z∈ball (0:ℂ) R:=mem_ball_zero_iff.mpr (by dsimp only [R];linarith)
  let Γ:=fun t:unitInterval=>framedExpMap g p ((t:ℝ) • z)
  have con:Continuous Γ:=by
    apply continuous_iff_continuousAt.mpr
    intro t
    have sm:Continuous (fun v:unitInterval=>(v:ℝ) • z):=continuous_subtype_val.smul continuous_const
    exact (disk_cut_free_continuousAt g p compact (smul_mem_centered_ball_of_mem_unit_interval inside t.property)).comp (f:=fun v:unitInterval=>(v:ℝ) • z) sm.continuousAt
  let γ:Path p (framedExpMap g p z):=⟨⟨Γ,con⟩,by change framedExpMap g p ((0:ℝ) • z)=p;simp only [zero_smul,framedExpMap_apply,map_zero,expMap_zero],by change framedExpMap g p ((1:ℝ) • z)=_;rw [one_smul]⟩
  have bd(t v:unitInterval)(tv:t≤v):dist (X (Γ t)) (X (Γ v))≤((v:ℝ)-(t:ℝ))*‖z‖:=by
    have sep:=(isometric_immersion_edist_le_pullback g s.physical_position_smooth_immersion.1 (fun _ _=>rfl) (Γ t) (Γ v)).trans (disk_cut_free_segment_dist g p compact inside t.property.1 tv v.property.2)
    rw [edist_dist] at sep
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sub_nonneg.mpr tv) (norm_nonneg _))).mp sep
  have raw:HasShortPhysicalPath X p (framedExpMap g p z) ‖z‖:=by
    refine ⟨γ,⟨‖z‖,norm_nonneg _⟩,le_rfl,LipschitzWith.of_dist_le_mul ?_⟩
    intro t v
    change dist (X (Γ t)) (X (Γ v))≤‖z‖*dist t v
    rcases le_total t v with tv|vt
    · rw [show dist t v=(v:ℝ)-(t:ℝ) from by change |(t:ℝ)-(v:ℝ)|=_;rw [abs_of_nonpos (sub_nonpos.mpr (show (t:ℝ)≤(v:ℝ) from tv))];ring,mul_comm]
      exact bd t v tv
    · rw [dist_comm (X (Γ t)),dist_comm t v,show dist v t=(t:ℝ)-(v:ℝ) from by change |(v:ℝ)-(t:ℝ)|=_;rw [abs_of_nonpos (sub_nonpos.mpr (show (v:ℝ)≤(t:ℝ) from vt))];ring,mul_comm]
      exact bd v t vt
  have scale(v w:s.carrier):dist (Z v) (Z w)=b*dist (X v) (X w):=by simp only [Z,dist_smul₀,Real.norm_of_nonneg bp.le,dist_sub_right]
  have length:b*‖z‖=‖u‖:=by rw [show z=b⁻¹ • u from rfl,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr bp.le),←mul_assoc,mul_inv_cancel₀ bp.ne',one_mul]
  exact length ▸ raw.of_dist_scale bp scale
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.each_radial_parameter_of_an_original_pointed_exponential_has_an_actual_material_path_with_speed_at_most_its_norm_in_the_same_zoom

