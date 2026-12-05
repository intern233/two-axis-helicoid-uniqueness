import TwoAxisHelicoid.PaperAnchoredMacroscopicMultigraphHasSharpSmallSlopeHeightAtEveryIntermediateRadius
import TwoAxisHelicoid.EmbeddedSurfaceParameterDiffeomorph
import TwoAxisHelicoid.LogarithmicGraphRegularity
import TwoAxisHelicoid.RegularGraphCoordinates
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex Matrix Manifold
open scoped Topology ContDiff Manifold RealInnerProductSpace

theorem OriginalAnchoredBlowupGraph.isOpen_material_log_patch
    {M:Type}[TopologicalSpace M][ChartedSpace ℂ M][IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {X:M→E3}{Y:M→Fin 3→ℝ}{q:M}{ℓ L σ b:ℝ}{N:ℕ}(G:OriginalAnchoredBlowupGraph X Y q ℓ L N σ b)
    (emb:IsEmbedding Y)(reg:∀p,RegularImmersionChart Y (chartAt ℂ p))
    {U:Set ℂ}(op:IsOpen U)(sub:U⊆almostFlatLogRegion (ℓ/4) L G.α N):IsOpen (G.Ψ '' U):=by
  let F:=fun z:ℂ=>G.T.symm (logarithmicGraph G.u z)+Y q
  have eq(z:ℂ)(h:z∈U):(Y ∘ G.Ψ)=ᶠ[𝓝 z] F:=by
    filter_upwards [op.mem_nhds h] with w hw
    have r:=congrArg G.T.symm (G.graph.graph w (sub hw))
    simp only [ContinuousLinearEquiv.symm_apply_apply] at r
    change Y (G.Ψ w)=G.T.symm (logarithmicGraph G.u w)+Y q 
    rw [←r,sub_add_cancel]
  have jet(z:ℂ)(h:z∈U):HasFDerivAt F (G.T.symm.toContinuousLinearMap.comp (fderiv ℝ (logarithmicGraph G.u) z)) z:=
    (G.T.symm.hasFDerivAt.comp z ((logarithmicGraph_contDiffAt (G.graph.smooth z (sub h))).differentiableAt (by simp)).hasFDerivAt).add_const _
  have sm(z:ℂ)(h:z∈U):ContDiffAt ℝ ∞ (Y ∘ G.Ψ) z:=
    ((G.T.symm.contDiff.contDiffAt.comp z (logarithmicGraph_contDiffAt (G.graph.smooth z (sub h)))).add contDiffAt_const).congr_of_eventuallyEq (eq z h)
  have imm(z:ℂ)(h:z∈U):Injective (fderiv ℝ (Y ∘ G.Ψ) z):=by
    rw [(eq z h).fderiv_eq,(jet z h).fderiv]
    exact G.T.symm.injective.comp (logarithmicGraph_immersion ((G.graph.smooth z (sub h)).differentiableAt (by simp)))
  have loc:=embedded_surface_parameter_local_diffeomorph emb reg op sm imm
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z,hz,rfl⟩
  rw [←loc.isLocalHomeomorphOn.map_nhds_eq hz]
  exact Filter.mem_map_iff_exists_image.mpr ⟨U,op.mem_nhds hz,subset_rfl⟩

theorem log_polar_quarter_circle_boundary_has_horizontal_gap (a w:ℂ)(edge:dist w a=1/4):
    (3/16:ℝ)*‖exp a‖≤‖exp w-exp a‖:=by
  have t:‖w-a‖=1/4:=by simpa only [dist_eq_norm] using edge
  have rem:=Complex.norm_exp_sub_one_sub_id_le (show ‖w-a‖≤1 by rw [t];norm_num)
  have tri:=norm_sub_norm_le (w-a) (exp (w-a)-1)
  rw [norm_sub_rev (w-a) (exp (w-a)-1),t] at tri
  rw [t] at rem
  have low:(3/16:ℝ)≤‖exp (w-a)-1‖:=by linarith
  rw [show exp w-exp a=(exp (w-a)-1)*exp a by rw [sub_mul,←Complex.exp_add,sub_add_cancel,one_mul],norm_mul]
  exact mul_le_mul_of_nonneg_right low (norm_nonneg _)

theorem first_two_cartesian_coordinates_norm_le_physical_norm (v:Fin 3→ℝ):
    ‖spatialGraphProjection 0 1 v‖≤‖coordinateToEuclidean v‖:=by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_coord_sq,←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  change v 0*v 0+v 1*v 1≤_
  nlinarith only [sq_nonneg (v 2)]

theorem orthogonal_frame_horizontal_distance_not_larger_than_spatial_distance
    (T:(Fin 3→ℝ)≃L[ℝ](Fin 3→ℝ))(orth:∀u v,T u ⬝ᵥ T v=u ⬝ᵥ v)(u v:Fin 3→ℝ):
    ‖spatialGraphProjection 0 1 (T u)-spatialGraphProjection 0 1 (T v)‖≤dist (coordinateToEuclidean u) (coordinateToEuclidean v):=by
  rw [←map_sub,←map_sub,dist_eq_norm,←map_sub]
  exact (first_two_cartesian_coordinates_norm_le_physical_norm (T (u-v))).trans_eq (orthogonal_coord_norm_eq orth _)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.OriginalAnchoredBlowupGraph.isOpen_material_log_patch
#print axioms TwoAxisHelicoid.Paper.log_polar_quarter_circle_boundary_has_horizontal_gap
#print axioms TwoAxisHelicoid.Paper.orthogonal_frame_horizontal_distance_not_larger_than_spatial_distance

