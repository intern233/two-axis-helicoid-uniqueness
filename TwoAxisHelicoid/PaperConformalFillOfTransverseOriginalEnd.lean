import TwoAxisHelicoid.PaperTransverseOriginalEndArea
import TwoAxisHelicoid.PaperSparsePhysicalAreaConformalEnd
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold
open scoped Topology ContDiff RealInnerProductSpace Manifold
/-- Uniform transversality of the genuine tangent planes outside a spatial
ball suffices to compactify the original complex structure by one point. -/
theorem paper_construction_2_9_part_2_of_original_transverse_end
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    {n:E3} (un:‖n‖=1) {δ R:ℝ} (dp:0<δ)
    (angle:∀p:s.carrier,R<‖coordinateToEuclidean (s.position p)‖→δ≤|inner ℝ n (N (coordinateToEuclidean (s.position p)))|):
    letI:=S
    ∃T:ChartedSpace ℂ (OnePoint M),letI:=T
      IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M):=by
  obtain ⟨K,area⟩:=original_uniformly_transverse_end_has_quadratic_shell_area s (hs.symm ▸ normal) un dp angle
  exact paper_construction_2_9_part_2_of_sparse_bounded_area_shells s hs normal hS (C:=K) (show (1:ℝ)<2 by norm_num) area.frequently
/-- Every fixed plane normal has actual arbitrarily far original tangent
planes nearly containing it if the end cannot be filled. -/
theorem raw_original_escaping_normals_approach_every_equator_of_no_fill
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (no:letI:=S
        ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
          IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M)):
    ∀n:E3,‖n‖=1→∀R δ:ℝ,0<δ→∃p:s.carrier,R<‖coordinateToEuclidean (s.position p)‖ ∧
      |inner ℝ n (N (coordinateToEuclidean (s.position p)))|<δ:=by
  intro n un R δ dp
  by_contra! miss
  exact no (paper_construction_2_9_part_2_of_original_transverse_end s hs normal hS un dp (R:=R) miss)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_construction_2_9_part_2_of_original_transverse_end
#print axioms TwoAxisHelicoid.Paper.raw_original_escaping_normals_approach_every_equator_of_no_fill

