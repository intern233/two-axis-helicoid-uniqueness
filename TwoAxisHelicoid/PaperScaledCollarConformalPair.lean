import TwoAxisHelicoid.PaperRawDirichletParameter
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Complex Topology
open scoped Topology ContDiff Manifold RealInnerProductSpace
theorem scaled_original_collar_tangent_pair
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) (j:s.carrier≃ₜM)
    (jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    {N:E3→E3} (normal:IsGeometricUnitNormalField M N) {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (d:OpenPartialHomeomorph M ℂ) (hd:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M) (a:ℝ):
    let X:=fun z:ℂ=>a • (d.symm z:E3)
    ∀z∈d.target,inner ℝ (fderiv ℝ X z 1) (fderiv ℝ X z I)=0 ∧ ‖fderiv ℝ X z 1‖=‖fderiv ℝ X z I‖:=by
  intro X z hz
  let Y:=fun z:ℂ=>(d.symm z:E3)
  obtain ⟨_,_,_,sm,_,conf,_⟩:=raw_dirichlet_parameter s hs j jp normal hS d hd
  have dy:DifferentiableAt ℝ Y z:=(sm.contDiffAt (d.open_target.mem_nhds hz)).differentiableAt (by simp)
  have df:fderiv ℝ X z=a • fderiv ℝ Y z:=(dy.hasFDerivAt.const_smul a).fderiv
  obtain ⟨orth,equal⟩:=conf z hz
  change inner ℝ (fderiv ℝ Y z 1) (fderiv ℝ Y z I)=0 at orth
  change ‖fderiv ℝ Y z 1‖=‖fderiv ℝ Y z I‖ at equal
  rw [df]
  simp only [smul_apply,real_inner_smul_left,real_inner_smul_right,orth,mul_zero,norm_smul,equal,and_self]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.scaled_original_collar_tangent_pair
