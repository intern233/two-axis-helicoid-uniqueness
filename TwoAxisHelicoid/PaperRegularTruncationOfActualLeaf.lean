import TwoAxisHelicoid.PaperDenseRegularSurfaceTruncation
import TwoAxisHelicoid.PaperActualLeafCoverParameter
import TwoAxisHelicoid.PaperLeafRadialCompleteAboutAnyPoint

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Function Set Topology Metric Filter Manifold
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- Every compact core of an actual blowdown leaf, including an intrinsic
closed ball for any complete smooth metric, lies in a relatively compact
regular superlevel set. The physical surface, its own atlas and the compact
core are the only inputs. -/
theorem BlowdownRegularAtlas.intrinsicLeaf_has_regular_compact_truncation
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) {x:E3} (reg:x∈L\S) :
    letI:=A.intrinsicLeafTopology reg
    letI:=A.intrinsicLeafChartedSpace reg
    ∀ K:Set (IntrinsicBlowdownLeaf A x), IsCompact K →
    ∃ ρ:IntrinsicBlowdownLeaf A x→ℝ,ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ) ∞ ρ ∧ K⊆{q|0<ρ q} ∧
      IsCompact (closure {q|0<ρ q}) ∧ ∀ q,ρ q=0→mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ) ρ q≠0 := by
  let _:=A.intrinsicLeafTopology reg
  let _:=A.intrinsicLeafChartedSpace reg
  let _:=A.intrinsicLeaf_isManifold reg
  let _:=A.intrinsicLeaf_hausdorff reg
  let _:=(A.intrinsicLeaf_countability reg).1
  intro K ck
  let Y:=IntrinsicBlowdownLeaf.cartesian A (x:=x)
  have sy:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3→ℝ) ∞ Y:=surfaceCartesianEquiv.toContinuousLinearMap.contDiff.contMDiff.comp
    (A.intrinsicLeaf_position_immersion reg).1
  apply regular_compact_core_of_conformal_immersed_atlas Y sy (chartAt ℂ) (mem_chart_source ℂ) _ ck
  intro p z hz
  let e:=chartAt ℂ p
  have geo:=(A.intrinsicLeaf_chart_geometry reg e (chart_mem_atlas ℂ p)).2 z hz
  exact ⟨contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) hz,
    analyticAt_pi_iff.mpr (fun j=>_root_.HarmonicAt.analyticAt (geo.1 j)),geo.2⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.intrinsicLeaf_has_regular_compact_truncation
