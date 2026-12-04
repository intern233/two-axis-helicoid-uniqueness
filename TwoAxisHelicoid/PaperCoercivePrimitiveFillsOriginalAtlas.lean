import TwoAxisHelicoid.PaperActualPrescribedAtlasEndPrimitives
import TwoAxisHelicoid.PaperRawHeightCompactification
import TwoAxisHelicoid.ComplexEndCompactification
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Function Metric
open scoped Topology Manifold ContDiff

/-- A proper scalar primitive on the actual induced complex surface
yields the literal one-point compactification and a genuine pole in a
holomorphic end coordinate. No extension across the compact core is needed. -/
theorem actual_escaping_scalar_gives_conformal_fill_and_pole {M:Set E3}
    (hM:IsEmbeddedMinimalPuncturedTorus M) {N:E3→E3}
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S) :
    letI:=S
    ∀W:M→ℂ,(∀ᶠ p in cocompact M,ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ) ω W p) →
      Tendsto (fun p=>‖W p‖) (cocompact M) atTop →
        (∃T:ChartedSpace ℂ (OnePoint M),letI:=T
          IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M)) ∧
        ∃E:PuncturedComplexEnd M,E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M ∧
          MeromorphicAt (W ∘ E.coord.symm) 0 ∧ meromorphicOrderAt (W ∘ E.coord.symm) 0<0 := by
  let _:=S
  let _:=hS.1
  intro W hol esc
  obtain ⟨s,hs⟩:=hM
  have emb:IsEmbedding (coordinateToEuclidean ∘ s.position):=surfaceCartesianEquiv.symm.toHomeomorph.isEmbedding.comp s.closedEmbedding.isEmbedding
  let j:s.carrier≃ₜM:=emb.toHomeomorph.trans (Homeomorph.setCongr hs)
  obtain ⟨E,atlas⟩:=punctured_torus_conformal_puncture_of_escaping_holomorphic_function s.modelTorus
    (j.symm.trans s.topologicalType) W hol esc
  have target:E.coord.target∈𝓝[≠] (0:ℂ) := by
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0:ℂ) E.radius_pos),self_mem_nhdsWithin] with z zb zn
    exact E.mem_target_of_ball_ne zb zn
  have differentiable : ∀ᶠ z in 𝓝[≠] (0:ℂ),DifferentiableAt ℂ (W ∘ E.coord.symm) z := by
    filter_upwards [target,E.from_zero.eventually hol] with z zt hz
    exact (contMDiffAt_iff_contDiffAt.mp (hz.comp z (contMDiffAt_symm_of_mem_maximalAtlas atlas zt))).differentiableAt (by simp)
  obtain ⟨mer,pole,_⟩:=escaping_holomorphic_puncture_pole differentiable (esc.comp E.from_zero)
  exact ⟨⟨compactifiedEndAtlas E,compactifiedEndAtlas_isManifold E atlas,compactifiedEnd_inclusion_contMDiff E⟩,
    E,atlas,mer,pole⟩

/-- Each complex linear projection of the true three end primitives
satisfies the analytic hypotheses of the scalar compactification criterion. -/
theorem actual_end_projection_is_holomorphic {M:Set E3} [ChartedSpace ℂ M]
    {K:Set M} (ck:IsCompact K) (W:Fin 3→M→ℂ)
    (hol:∀k,∀p∉K,ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ) ω (W k) p) (a:Fin 3→ℂ) :
    ∀ᶠ p in cocompact M,ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ) ω (fun q=>∑k,a k*W k q) p := by
  filter_upwards [ck.compl_mem_cocompact] with p hp
  exact contMDiffAt_finsetSum (fun k _=>contMDiffAt_const.mul (hol k p hp))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actual_escaping_scalar_gives_conformal_fill_and_pole
#print axioms TwoAxisHelicoid.Paper.actual_end_projection_is_holomorphic

