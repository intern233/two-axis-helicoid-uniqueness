import TwoAxisHelicoid.PaperEachIntrinsicallyControlledOriginalBlowupCoreExhibitsItsActualCapturedDiskItsMacroscopicCutRadiusAndOneWholeOrderedInterleavingSpiralGapInOneFrame
import TwoAxisHelicoid.PaperOriginalCenteredEndDisksCarryTheirIntrinsicBlowupGraphsAtFixedOuterRadius
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace Matrix Manifold
open scoped Matrix Topology RealInnerProductSpace ContDiff Manifold ENNReal
theorem every_captured_original_spiral_turn_gap_is_an_anchored_blowup_graph_with_exactly_its_ordered_frame_and_actual_material_parameterization
    (s:PaperSurface){a:ℝ}(ap:0<a){q:s.carrier}{ℓ R:ℝ}{n:ℕ}{σ C₁ C₂ C₃:ℝ}
    (W:OriginalCapturedSpiralGapWitness s a q ℓ R n σ C₁ C₂ C₃):
    let X:=fun p:s.carrier=>a • coordinateToEuclidean (s.position p)
    let Y:=fun p:s.carrier=>a • s.position p
    ∃G:OriginalAnchoredBlowupGraph X Y q ℓ (R/(2*C₂)) n σ C₃,
      G.T=W.band.frame ∧ G.Ψ=W.graph.Ψ ∧ G.u=W.band.u ∧ G.α=W.graph.α:=by
  intro X Y
  let Z:=fun p:s.carrier=>Y p-Y q
  have reg(p:s.carrier):RegularImmersionChart Y (chartAt ℂ p):=by
    simpa only [sub_zero] using regular_chart_positive_dilation (s.regular_charts p) ap 0
  have minimal(p:s.carrier):coordinateMeanCurvature (Y ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p)=0:=by
    simpa only [Y,comp_def,sub_zero] using coordinate_minimal_dilation_translation ap.ne' 0 (s.minimal p)
  have cur:surfaceCurvatureScale Z=surfaceCurvatureScale Y:=funext (surfaceCurvatureScale_sub reg minimal q)
  have center:Z q=0:=sub_self _
  have eq(p:s.carrier):(coordinateToEuclidean ∘ Z) p=X p-X q:=by
    simp only [X,Y,Z,Function.comp_apply,map_sub,map_smul]
  have pos:=W.pointPair.s_pos
  have graph:=W.band.primary
  change AlmostFlatMultigraph (fun w:s.carrier=>Z w-Z q) (surfaceCurvatureScale Z) _ _ _ _ _ _ _ _ at graph
  rw [show (fun w:s.carrier=>Z w-Z q)=Z by funext w;rw [center,sub_zero],cur] at graph
  obtain ⟨θ,start,finish,near⟩:=W.graph.near_center
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ : PathConnectedSpace s.carrier:=s.topologicalType.symm.pathConnectedSpace
  let _ : T2Space s.carrier:=s.closedEmbedding.isEmbedding.t2Space
  have near':HasShortPhysicalPath (coordinateToEuclidean ∘ Z) q (W.graph.Ψ ((Real.log ℓ:ℂ)+(θ:ℂ)*I)) (3*ℓ):=
    thin_slab_intrinsic_distance_gives_a_short_original_physical_path W.disk (by positivity) (near.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity:0<3*ℓ)).mpr (by linarith)))
  have path:HasShortPhysicalPath X q (W.graph.Ψ ((Real.log ℓ:ℂ)+(θ:ℂ)*I)) (3*ℓ):=by
    simpa only [one_mul] using near'.of_dist_scale (by norm_num:0<(1:ℝ)) (fun i j=>by rw [eq,eq,dist_sub_right,one_mul])
  have sep(w:ℂ)(h₁:w∈almostFlatLogRegion (ℓ/4) (R/(2*C₂)) W.graph.α n)
      (h₂:w+logarithmicGraphStep∈almostFlatLogRegion (ℓ/4) (R/(2*C₂)) W.graph.α n)(re:w.re=Real.log ℓ):
      C₃*ℓ≤|sublinearSepSeparation W.band.u w|:=by
    have raw:=W.graph.sep_inner w h₁ h₂ re
    obtain ⟨_,same⟩|⟨_,flip⟩:=W.band.choice
    · rwa [same]
    · rw [flip]
      simpa only [sublinearSepSeparation,neg_sub_neg,abs_sub_comm] using raw
  exact ⟨⟨W.band.frame,W.graph.Ψ,W.band.u,W.graph.α,graph,W.graph.injOn,sep,θ,start,finish,path⟩,rfl,rfl,rfl,rfl⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_captured_original_spiral_turn_gap_is_an_anchored_blowup_graph_with_exactly_its_ordered_frame_and_actual_material_parameterization
