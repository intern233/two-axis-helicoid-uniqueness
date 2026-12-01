import TwoAxisHelicoid.PaperRotationHeightAlignment
import TwoAxisHelicoid.PaperRotationOmega

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter
open scoped Topology Manifold ContDiff

/-- Literal rotation-alignment lemma: for the rotation supplied by the
end construction, the actual vertical axis is preserved up to one sign,
and BOTH actual pulled-back Weierstrass forms have that same sign.
The end construction's meromorphic rotated height is the only part of
its conclusion used. The other assumptions are the original standard
surface and its given induced normal/complex structure. -/
theorem paper_lemma_5_3 {M:Set E3} {p:ℝ}
    (standard:InStandardPosition M p) {N:E3 → E3}
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (normal:ContinuousOn N M) (unit:∀ x∈M,‖N x‖=1) :
    letI:=S
    ∀ E:PuncturedComplexEnd M,E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
    ∀ R:E3 ≃ₗᵢ[ℝ] E3,paperRotationDeterminant R=1 →
    MeromorphicAt (fun z=>paperHeightDifferentialAmbient (R (N (E.coord.symm z)))
      (R (fderiv ℝ (fun w=>(E.coord.symm w:E3)) z 1))) 0 →
    ∃ ε:ℝ,(ε=1 ∨ ε= -1) ∧ R e3=ε • e3 ∧
      (∀ n v:E3,paperHeightDifferentialAmbient (R n) (R v)=(ε:ℂ)*paperHeightDifferentialAmbient n v) ∧
      ∀ c∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M,∀ z∈c.target,
        paperChartRotatedOmega N R c =ᶠ[𝓝[≠] z] fun w=>(ε:ℂ)*paperChartOmega N c w := by
  let _:=S
  let _:=hS.1
  intro E hE R proper mer
  obtain ⟨ε,sign,axis,height⟩:=paper_rotation_height_alignment standard hS normal unit E hE R proper mer
  refine ⟨ε,sign,axis,height,?_⟩
  intro c hc z hz
  exact paper_aligned_rotation_omega unit R proper sign axis c
    (paper_chart_forms_regular standard.1.1 hS normal unit c hc z hz).2.1

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_lemma_5_3
