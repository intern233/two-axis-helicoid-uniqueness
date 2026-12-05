import TwoAxisHelicoid.PaperUniformLocalExpansionRelativeToAnyProperPositionForcesAScalarEndCoordinateToEscape
import TwoAxisHelicoid.PaperOmissionOfOneNorthPolarCapMakesTheHorizontalMinusNullCoefficientUniformlyDominatePhysicalSpeed
import TwoAxisHelicoid.PaperActualPrescribedAtlasEndPrimitives
import TwoAxisHelicoid.PaperCoercivePrimitiveFillsOriginalAtlas
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Function Filter Metric Topology
open scoped Topology Manifold ContDiff RealInnerProductSpace

/-- Omission of a single one-sided north-polar cap forces the original
horizontal-minus primitive to escape and makes the prescribed unmarked
conformal structure fillable. No puncture or end parametrization is an input. -/
theorem one_missing_north_normal_cap_forces_a_proper_original_horizontal_minus_primitive_and_filling
    {M:Set E3} (raw:IsEmbeddedMinimalPuncturedTorus M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (c:ℝ) (cp:c<1) (omission:∀ᶠ p:M in cocompact M, (N (p:E3)) 2≤c):
    letI:=S
    ∃W:Fin 3→M→ℂ, (∀ k p,(W k p).re=(p:E3) k) ∧
      let H:=fun p=>W 0 p-I*W 1 p
      Tendsto (fun p=>‖H p‖) (cocompact M) atTop ∧
      (∃T:ChartedSpace ℂ (OnePoint M),letI:=T
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M)) ∧
      ∃E:PuncturedComplexEnd M,E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M ∧
        MeromorphicAt (H ∘ E.coord.symm) 0 ∧ meromorphicOrderAt (H ∘ E.coord.symm) 0<0 := by
  let _:=S
  let _:=hS.1
  obtain ⟨s,hs⟩:=raw
  have emb:=surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  have cm:IsClosed M:=hs ▸ emb.isClosed_range
  let j:s.carrier≃ₜM:=emb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hs)
  let top:=j.symm.trans s.topologicalType
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ : PathConnectedSpace M:=top.symm.pathConnectedSpace
  obtain ⟨K,compact,W,real,forms⟩:=actual_end_primitives_for_prescribed_induced_structure ⟨s,hs⟩ normal hS
  let H:=fun p=>W 0 p-I*W 1 p
  have hol (p:M) (out:p∉K):ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ) ω H p:=
    (forms 0 p out).1.sub (contMDiffAt_const.mul (forms 1 p out).1)
  obtain ⟨K₀,ck₀,away⟩:=mem_cocompact.mp omission
  let core:=K∪K₀
  have ck:IsCompact core:=compact.union ck₀
  have esc:Tendsto (fun p=>‖H p‖) (cocompact M) atTop:=by
    apply a_uniformly_expanding_end_coordinate_on_a_properly_positioned_surface_escapes (Subtype.val:M→E3) cm.isClosedEmbedding_subtypeVal.isProperMap H ck
      (fun p out=>(hol p (fun k=>out (Or.inl k))).continuousAt.continuousWithinAt) (C:=(1-c)⁻¹) (inv_nonneg.mpr (sub_pos.mpr cp).le)
    intro p out
    have pk:p∉K:=fun k=>out (Or.inl k)
    let e:=chartAt ℂ p
    have ep:p∈e.source:=mem_chart_source ℂ p
    have ev:e p∈e.target:=e.map_source ep
    have eh:e∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M:=IsManifold.subset_maximalAtlas (chart_mem_atlas ℂ p)
    have cap:(N (e.symm (e p):E3)) 2≤c:=by rw [e.left_inv ep];exact away (fun k=>out (Or.inr k))
    obtain ⟨smooth,inj,bound⟩:=a_north_cap_bound_controls_the_physical_chart_derivative_by_the_horizontal_minus ⟨s,hs⟩ normal hS e eh (e p) ev c cp cap
    let Y:=(fun q:M=>WithLp.ofLp (q:E3)) ∘ e.symm
    let L:=nullHorizontalMinus (immersionComplexCoefficient Y (e p))
    have d:HasDerivAt (H ∘ e.symm) L (e p) := by
      apply (forms 0 p pk).2.sub ((forms 1 p pk).2.const_mul I)
    have pw:∀v:ℂ,fderiv ℝ (H ∘ e.symm) (e p) v=v*L:=fun v=>congrArg (fun T:ℂ→L[ℝ]ℂ=>T v) (d.hasFDerivAt.restrictScalars ℝ).fderiv
    have hcomp:ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ) ω (H ∘ e.symm) (e p):=(e.left_inv ep ▸ hol p pk).comp _ (contMDiffAt_symm_of_mem_maximalAtlas eh ev)
    have cd:ContDiffAt ℝ 1 (H ∘ e.symm) (e p):=(contMDiffAt_iff_contDiffAt.mp hcomp).restrict_scalars ℝ |>.of_le (by simp)
    refine ⟨e,ep,smooth,inj,cd,?_⟩
    intro v
    rw [pw,mul_comm v L]
    exact bound v
  exact ⟨W,real,esc,actual_escaping_scalar_gives_conformal_fill_and_pole ⟨s,hs⟩ hS H (Filter.mem_of_superset compact.compl_mem_cocompact (fun p hp=>hol p hp)) esc⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_missing_north_normal_cap_forces_a_proper_original_horizontal_minus_primitive_and_filling
