import TwoAxisHelicoid.PaperAxisNormal
import TwoAxisHelicoid.PaperGeometricUnitNormal

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Real Set Filter Bornology
open scoped Topology

/-- Literal Lemma 5.2 with only the stated standard-position surface
and its actual continuous unit normal: the auxiliary induced complex
structure is constructed, rather than an additional input. -/
theorem paper_lemma_5_2_geometric {M:Set E3} {p:ℝ} (standard:InStandardPosition M p)
    {N:E3 → E3} (normal:IsGeometricUnitNormalField M N) :
    ∃ ε:ℝ,(ε=1 ∨ ε= -1) ∧
      Tendsto (fun s:ℝ => N (coordinateToEuclidean ![0,0,s])-
        (ε*Real.sign p) • coordinateToEuclidean ![sin (s/p),-cos (s/p),0])
        (cobounded ℝ) (𝓝 0) := by
  obtain ⟨S,hS⟩:=standard_geometric_unit_normal_has_induced_atlas standard normal
  exact paper_lemma_5_2 standard hS normal.continuous normal.unit

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_lemma_5_2_geometric
