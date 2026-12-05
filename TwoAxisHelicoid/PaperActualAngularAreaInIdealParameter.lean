import TwoAxisHelicoid.PaperMarkedNormalizedAreaConcentration
import TwoAxisHelicoid.PaperRawDirichletParameter
import TwoAxisHelicoid.PaperActualConformalParameterAreaIdentity
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Complex Topology MeasureTheory Function InnerProductSpace
open scoped Topology ContDiff Manifold ENNReal RealInnerProductSpace
/-- Exact area (including its blowdown factor and angular label), read as the
actual squared derivative density of the scaled maximal holomorphic chart. -/
theorem actual_marked_rescaled_area_eq_ideal_parameter_energy
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) (j:s.carrier≃ₜM)
    (jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    {N:E3→E3} (normal:IsGeometricUnitNormalField M N) {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (d:OpenPartialHomeomorph M ℂ) (hd:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    (a:ℕ→ℝ) (i:ℕ) (ai:0<a i) {W:Set ℂ} (mw:MeasurableSet W) {U:Set E3} (mu:MeasurableSet U):
    let X:=fun z:ℂ=>a i • (d.symm z:E3)
    let B:={z:ℂ|(z∈d.target ∧ z∈W) ∧ X z∈U}
    s.rescaledAreaFrom {p:s.carrier|j p∈d.source ∧ d (j p)∈W} a i U =
      ∫⁻z in B,ENNReal.ofReal (‖fderiv ℝ X z 1‖^2):=by
  intro X B
  let Y:=fun z:ℂ=>(d.symm z:E3)
  obtain ⟨Φ,pr,dom,sm,_,conf,_⟩:=raw_dirichlet_parameter s hs j jp normal hS d hd
  have phys:(coordinateToEuclidean ∘ s.position) ∘ Φ=Y:=by
    funext z
    change coordinateToEuclidean (s.position (Φ z))=_
    rw [←jp,pr]
    exact congrArg Subtype.val (j.apply_symm_apply _)
  have mB:MeasurableSet B:=by
    let V:Set d.target:={w|w.val∈W ∧ X w.val∈U}
    have cm:Continuous (fun w:d.target=>X w.val):=
      (continuous_subtype_val.comp (continuousOn_iff_continuous_domRestrict.mp d.continuousOn_symm)).const_smul (a i)
    have me:MeasurableSet V:=(mw.preimage continuous_subtype_val.measurable).inter (mu.preimage cm.measurable)
    have eq:B=Subtype.val '' V:=by
      ext z
      constructor
      · rintro ⟨⟨zU,zw⟩,zu⟩
        exact ⟨⟨z,zU⟩,⟨zw,zu⟩,rfl⟩
      · rintro ⟨w,⟨zw,zu⟩,rfl⟩;exact ⟨⟨w.property,zw⟩,zu⟩
    rw [eq]
    exact d.open_target.isOpenEmbedding_subtypeVal.measurableEmbedding.measurableSet_image.mpr me
  have equiv: {p:s.carrier|j p∈d.source ∧ d (j p)∈W} ∩ (fun p=>a i • coordinateToEuclidean (s.position p)) ⁻¹' U=Φ '' B:=by
    ext p
    constructor
    · rintro ⟨⟨ins,win⟩,sp⟩
      refine ⟨d (j p),⟨⟨d.map_source ins,win⟩,?_⟩,?_⟩
      · change a i • ((d.symm (d (j p))):E3)∈U
        rwa [d.left_inv ins,jp]
      · rw [pr];change j.symm (d.symm (d (j p)))=p
        rw [d.left_inv ins,j.symm_apply_apply]
    · rintro ⟨z,⟨⟨zt,zw⟩,zu⟩,rfl⟩
      have eq:j (Φ z)=d.symm z:=by rw [pr];exact j.apply_symm_apply _
      refine ⟨⟨eq ▸ d.map_target zt,?_⟩,?_⟩
      · rwa [eq,d.right_inv zt]
      · change a i • coordinateToEuclidean (s.position (Φ z))∈U
        rwa [←jp,eq]
  have src:B⊆Φ.source:=fun z hz=>dom.symm ▸ hz.1.1
  have base:=actual_conformal_parameter_area_identity s Φ mB src Y phys (fun z hz=>conf z hz.1.1)
  change (ENNReal.ofReal (a i))^2*s.physicalRiemannianArea _=_
  rw [equiv,base,←lintegral_const_mul]
  · apply setLIntegral_congr_fun mB
    intro z hz
    have dx:DifferentiableAt ℝ Y z:=(sm.contDiffAt (d.open_target.mem_nhds hz.1.1)).differentiableAt (by simp)
    have eq:fderiv ℝ X z=(a i) • fderiv ℝ Y z:=(dx.hasFDerivAt.const_smul (a i)).fderiv
    change (ENNReal.ofReal (a i))^2 * ENNReal.ofReal (‖fderiv ℝ Y z 1‖^2)=ENNReal.ofReal (‖fderiv ℝ X z 1‖^2)
    rw [eq,smul_apply,norm_smul,Real.norm_of_nonneg ai.le,mul_pow,ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_pow ai.le]
  · exact ENNReal.measurable_ofReal.comp (((measurable_fderiv_apply_const ℝ Y (1:ℂ)).norm).pow_const 2)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actual_marked_rescaled_area_eq_ideal_parameter_energy
