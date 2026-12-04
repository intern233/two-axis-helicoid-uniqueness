import TwoAxisHelicoid.PaperLocalPhysicalProjectionInverseFromDerivative
import TwoAxisHelicoid.PaperTransverseLeafProjection
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Manifold
open scoped Topology ContDiff RealInnerProductSpace Manifold
theorem original_uniformly_transverse_projection_is_proper
    (s:PaperSurface) {N:E3→E3} (normal:IsGeometricUnitNormalField s.image N)
    {n:E3} (un:‖n‖=1) {R δ:ℝ} (dp:0<δ)
    (angle:∀p:s.carrier,R<‖coordinateToEuclidean (s.position p)‖→δ≤|inner ℝ n (N (coordinateToEuclidean (s.position p)))|):
    let X:=coordinateToEuclidean ∘ s.position
    let G:=concentrationPlaneProjection un ∘ X
    IsProperMap G ∧ IsLocalHomeomorphOn G {p|R<‖X p‖} ∧
    ∃B≥0,∀p:s.carrier,‖X p‖≤B+(1+1/δ+1)*(B+‖G p‖):=by
  intro X G
  let U₀:={p:s.carrier|R<‖X p‖}
  let C:=1+1/δ
  have cp:0≤C:=by dsimp [C];positivity
  have cl:IsClosedEmbedding X:=surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  have cg:Continuous G:=(concentrationPlaneProjection un).continuous.comp cl.continuous
  obtain ⟨_,unit,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  have disks(U:Set s.carrier)(op:IsOpen U)(incl:U⊆U₀)(q:s.carrier)(hq:q∈U):
      (∃b:OpenPartialHomeomorph s.carrier ℂ,q∈b.source ∧ EqOn G b b.source) ∧
      ∃r>0,∃D:PhysicalProjectionInverseDisk G X U (C+1) q r,∀ᶠ y in 𝓝 q,D.sectionMap (G y)=y:=by
    have charts:=scaled_original_surface_smooth_normal_chart s orth (show (0:ℝ)<1 from zero_lt_one) q
    simp only [one_smul] at charts
    apply transverse_physical_chart_has_bounded_inverse X (concentrationPlaneProjection un) (chartAt ℂ q) (mem_chart_source ℂ q) op hq cp (charts.1.of_le (by simp)) charts.2.1
    intro v
    exact uniform_transverse_tangent_projection_bound un (unit q) dp (angle q (incl hq)) _ (charts.2.2 v)
  have op₀:IsOpen U₀:=isOpen_lt continuous_const cl.continuous.norm
  have loc:IsLocalHomeomorphOn G U₀:=IsLocalHomeomorphOn.mk G U₀ (fun q hq=>(disks U₀ op₀ Subset.rfl q hq).1)
  let _ : T2Space s.carrier:=s.closedEmbedding.isEmbedding.t2Space
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ : PathConnectedSpace s.carrier:=s.topologicalType.symm.pathConnectedSpace
  let p₀:s.carrier:=Classical.choice inferInstance
  let B:=max R ‖X p₀‖
  let U:={p:s.carrier|B<‖X p‖}
  have bp:0≤B:=(norm_nonneg _).trans (le_max_right _ _)
  have op:IsOpen U:=isOpen_lt continuous_const cl.continuous.norm
  have incl:U⊆U₀:=fun q (h:B<‖X q‖)=>lt_of_le_of_lt (le_max_left R ‖X p₀‖) h
  have notin:p₀∉U:=not_lt.mpr (le_max_right R ‖X p₀‖)
  have cp':0≤C+1:=by linarith only [cp]
  have bound:=physical_projection_is_coercive_from_end_inverse_disks G X cg cl.isProperMap op notin
    (local_homeomorph_on_open_domain op (loc.mono incl)) bp cp'
    (fun q (h:¬ B<‖X q‖)=>⟨not_lt.mp h,((concentrationPlaneProjection_properties un).2.2.1 (X q)).trans (not_lt.mp h)⟩)
    (fun q h=>(disks U op incl q h).2)
  refine ⟨isProperMap_iff_isCompact_preimage.mpr ⟨cg,?_⟩,loc,B,bp,bound⟩
  intro K compact
  obtain ⟨b,sub⟩:=compact.isBounded.subset_closedBall (0:ℂ)
  apply (cl.isProperMap.isCompact_preimage (isCompact_closedBall (0:E3) (B+(C+1)*(B+b)))).of_isClosed_subset (compact.isClosed.preimage cg)
  intro q hq
  have bg:‖G q‖≤b:=by simpa only [mem_closedBall,dist_zero_right] using sub hq
  simpa only [mem_preimage,mem_closedBall,dist_zero_right] using
    (bound q).trans (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_right bg B) cp') B)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.original_uniformly_transverse_projection_is_proper

