import TwoAxisHelicoid.PaperIdealAngularHessianTraceBound
import TwoAxisHelicoid.PaperRawPhysicalCollarHarmonicity
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology MeasureTheory InnerProductSpace Metric Laplacian
open scoped Topology ContDiff Manifold
/-- Weak stationarity of each actual angle patch along the original surface
blowdowns, with a bounded (scale independent) angular cutoff error. The
physical smooth test may be supported anywhere away from the origin. -/
theorem original_ideal_angular_spatial_test_has_scale_independent_action
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (d:OpenPartialHomeomorph M ℂ) (hd:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    (core:IsCompact d.sourceᶜ) {r R:ℝ} (target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (lim:Tendsto (fun p:M=>‖d p‖) (cocompact M) (𝓝 r))
    {a:ℕ→ℝ} {l:Filter ℕ} (pos:∀i,0<a i) (shr:Tendsto a l (𝓝 0))
    (ψ:E3→ℝ) (sm:ContDiff ℝ ∞ ψ) (cp:HasCompactSupport ψ) (zero:(0:E3)∉tsupport ψ)
    (b:ℝ) (bd:∀y,|ψ y|≤b) (η:ℂ→ℝ) (se:ContDiff ℝ ∞ η) (ce:HasCompactSupport η):
    ∀ᶠ i in l,let X:=fun z:ℂ=>a i • (d.symm z:E3)
      let D:=fun z:ℂ=>fderiv ℝ X z
      let H:=fun z:ℂ=>fderiv ℝ (fderiv ℝ ψ) (X z)
      |∫z in d.target,η z*(H z (D z 1) (D z 1)+H z (D z I) (D z I))|≤b*∫z,|(Δ η) z|:=by
  have closed:IsClosed M:=hs ▸ (surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding).isClosed_range
  have emb:IsEmbedding (coordinateToEuclidean ∘ s.position):=surfaceCartesianEquiv.symm.toHomeomorph.isEmbedding.comp s.closedEmbedding.isEmbedding
  let j:s.carrier≃ₜM:=emb.toHomeomorph.trans (Homeomorph.setCongr hs)
  have jp(q:s.carrier):(j q).val=coordinateToEuclidean (s.position q):=rfl
  obtain ⟨_,_,_,sy,_,_,_⟩:=raw_dirichlet_parameter s hs j jp normal hS d hd
  have Yharm:=original_holomorphic_parameter_has_harmonic_physical_position ⟨s,hs⟩ normal hS d hd
  obtain ⟨ε,ep,near⟩:=Metric.mem_nhds_iff.mp (isClosed_tsupport ψ |>.isOpen_compl.mem_nhds zero)
  have radial:=blowdown_points_away_from_origin_in_collar d core target lim pos shr ep (show (0:ℝ)<1 by norm_num)
  filter_upwards [radial] with i rad
  let Z:=fun p:M=>a i • (p:E3)
  let hom:E3≃ₜE3:=
    { toFun:=fun v=>a i • v
      invFun:=fun v=>(a i)⁻¹ • v
      left_inv:=inv_smul_smul₀ (pos i).ne'
      right_inv:=smul_inv_smul₀ (pos i).ne'
      continuous_toFun:=continuous_id.const_smul (a i)
      continuous_invFun:=continuous_id.const_smul ((a i)⁻¹) }
  have proper:IsProperMap Z:=hom.isProperMap.comp closed.isClosedEmbedding_subtypeVal.isProperMap
  have har(z:ℂ)(hz:z∈d.target):HarmonicAt (Z ∘ d.symm) z:=(Yharm z hz).const_smul (c:=a i)
  exact actual_parameter_uniform_angular_hessian_trace d Z proper
    (sy.const_smul (a i))
    (fun z hz=>(har z hz).2.self_of_nhds) ψ sm cp (by
      intro p hp
      apply (rad p ?_).1
      exact le_of_not_gt (fun small=>near (mem_ball_zero_iff.mpr small) hp))
    b bd η se ce
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.original_ideal_angular_spatial_test_has_scale_independent_action
