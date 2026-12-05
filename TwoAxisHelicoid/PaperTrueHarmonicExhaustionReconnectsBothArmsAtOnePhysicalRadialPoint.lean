import TwoAxisHelicoid.PaperTinySeparationOfFirstCriticalHeightsForAnActualHarmonicExhaustion
import TwoAxisHelicoid.PaperBothOriginalMaterialArmsForceRadialNormalAndCurvatureAtTheirCommonGerm
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric
open scoped Topology ContDiff Manifold

/-- The compact exhaustion, harmonic charts, properness, and physical
tangent estimates here all come from the original minimal punctured torus. -/
theorem PaperSurface.one_common_radial_mark_of_arbitrarily_close_harmonic_reconnection
    (s:PaperSurface)(p q:s.carrier){h ε:ℝ}(ep:0<ε):
    let X:=coordinateToEuclidean ∘ s.position
    let f:=fun w=>‖X w‖^2
    f p<h-3*ε→f q<h-3*ε→q∉connectedComponentIn {w|f w<h} p→
    (∀b:ℝ,h<b→q∈connectedComponentIn {w|f w<b} p)→
    ∃(g:s.carrier→ℝ)(c:ℝ)(o:s.carrier),Continuous g ∧ (∀w,|g w-f w|<ε) ∧ h-2*ε≤c ∧ c<h+2*ε ∧
      g o=c ∧ q∉connectedComponentIn {w|g w<c} p ∧ o∈closure (connectedComponentIn {w|g w<c} p) ∧
      o∈closure (connectedComponentIn {w|g w<c} q) ∧ 1/2<‖X o‖*surfaceCurvatureScale s.position o ∧
      ∀N:E3→E3,IsGeometricUnitNormalField s.image N→N (X o)=‖X o‖⁻¹ • X o ∨ N (X o)= -(‖X o‖⁻¹ • X o):=by
  intro X f p0 q0 separated joined
  have emb:IsClosedEmbedding X:=surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  let _ : T4Space s.carrier:=emb.t4Space
  let _ : LocallyPathConnectedSpace s.carrier:=ChartedSpace.locallyPathConnectedSpace ℂ _
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ : PathConnectedSpace s.carrier:=s.topologicalType.symm.pathConnectedSpace
  have sf:Continuous f:=emb.continuous.norm.pow 2
  have compact(b:ℝ):IsCompact {w|f w≤b}:=by
    apply (emb.isProperMap.isCompact_preimage (isCompact_closedBall (0:E3) (|b|+1))).of_isClosed_subset
      (isClosed_le sf continuous_const)
    intro w hw
    apply mem_closedBall_zero_iff.mpr
    change ‖X w‖^2≤b at hw
    by_contra! neg
    nlinarith only [hw,le_abs_self b,abs_nonneg b,neg,sq_nonneg (‖X w‖-1)]
  obtain ⟨S,man,charts⟩:=punctured_torus_minimal_induced_harmonic_atlas s.topologicalType s.smooth s.immersion s.minimal
  have aux:∃(g:s.carrier→ℝ)(c:ℝ)(o:s.carrier)(k:ℝ),Continuous g ∧ (∀w,|g w-f w|<ε) ∧ h-2*ε≤c ∧ c<h+2*ε ∧
      g o=c ∧ g=ᶠ[𝓝 o] (fun w=>f w+k) ∧ q∉connectedComponentIn {w|g w<c} p ∧ o∈closure (connectedComponentIn {w|g w<c} p) ∧
      o∈closure (connectedComponentIn {w|g w<c} q) ∧ o∈closure ({w|g w≤c}\closure (connectedComponentIn {w|g w<c} p)):=by
    let _:=S
    let _:=man
    obtain ⟨g,c,o,k,ct,bound,low,up,eq,germ,_,_,apart,left,right,out⟩:=
      harmonic_first_reconnection_has_two_specified_arms_at_a_genuine_critical_germ s.position charts p q ep compact p0 q0 separated joined
    exact ⟨g,c,o,k,ct,bound,low,up,eq,germ,apart,left,right,out⟩
  obtain ⟨g,c,o,k,ct,bound,low,up,eq,germ,apart,left,right,out⟩:=aux
  have model:g=ᶠ[𝓝 o] (fun w=>1*‖coordinateToEuclidean (s.position w)‖^2+k):=by simpa only [one_mul,f,X,comp_apply] using germ
  have both:=physical_radial_normal_and_curvature_at_a_shifted_true_attachment s p o g zero_lt_one eq model left out
  exact ⟨g,c,o,ct,bound,low,up,eq,apart,left,right,both⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.PaperSurface.one_common_radial_mark_of_arbitrarily_close_harmonic_reconnection

