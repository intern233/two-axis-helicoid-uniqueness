import TwoAxisHelicoid.PaperActualLeafSmoothManifold
import TwoAxisHelicoid.ImmersionAtlasMap
import TwoAxisHelicoid.EuclideanChartNormalEnergy

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Manifold Bundle
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) {x:E3} (regular:x∈L\S)

/-- The position on the intrinsic leaf is a smooth immersion in the
ordinary manifold sense, even when the leaf is not closed in space. -/
theorem BlowdownRegularAtlas.intrinsicLeaf_position_immersion :
    letI := A.intrinsicLeafTopology regular
    letI := A.intrinsicLeafChartedSpace regular
    let X:=IntrinsicBlowdownLeaf.position (A:=A) (x:=x)
    ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) ∞ X ∧ ∀ q,Function.Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) X q) := by
  let _ := A.intrinsicLeafTopology regular
  let _ := A.intrinsicLeafChartedSpace regular
  let X:=IntrinsicBlowdownLeaf.position (A:=A) (x:=x)
  let Y:=IntrinsicBlowdownLeaf.cartesian A (x:=x)
  have global : Continuous X := A.intrinsicLeaf_position_continuous regular
  have edata (q:IntrinsicBlowdownLeaf A x) :
      RegularImmersionChart X (chartAt ℂ q) := by
    let e:=chartAt ℂ q
    intro z hz
    obtain ⟨sf,inj⟩ := (A.intrinsicLeaf_chart_geometry regular e (chart_mem_atlas ℂ q)).1 z hz
    have eq : X ∘ e.symm=coordinateToEuclidean ∘ (Y ∘ e.symm) := by
      funext w
      exact (surfaceEuclidean_toCartesian (X (e.symm w))).symm
    rw [eq]
    refine ⟨coordinateToEuclidean.contDiff.contDiffAt.comp z sf,?_⟩
    rw [fderiv_comp z coordinateToEuclidean.differentiableAt (sf.differentiableAt (by simp)),
        coordinateToEuclidean.fderiv]
    exact surfaceCartesianEquiv.symm.injective.comp inj
  constructor
  · intro q
    have hz:chartAt ℂ q q∈(chartAt ℂ q).target := (chartAt ℂ q).map_source (mem_chart_source ℂ q)
    apply contMDiffAt_iff.mpr
    refine ⟨global.continuousAt,?_⟩
    simpa only [mfld_simps] using! (edata q _ hz).1.contDiffWithinAt (s:=range 𝓘(ℝ,ℂ))
  · intro q
    let e:=chartAt ℂ q
    obtain ⟨sf,inj⟩ := edata q _ (e.map_source (mem_chart_source ℂ q))
    have hd := (sf.differentiableAt (by simp)).hasFDerivAt
    have D : HasMFDerivAt 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) X q (fderiv ℝ (X ∘ e.symm) (e q)) := by
      refine ⟨global.continuousAt,?_⟩
      simpa only [e,writtenInExtChartAt,mfld_simps] using! hd.hasFDerivWithinAt (s:=range 𝓘(ℝ,ℂ))
    rw [D.mfderiv]
    exact inj

/-- First fundamental form on the actual leaf, induced by the spatial
inclusion. Both smoothness and injectivity of its differential are proved. -/
def BlowdownRegularAtlas.intrinsicLeafInducedMetric :
    letI := A.intrinsicLeafTopology regular
    letI := A.intrinsicLeafChartedSpace regular
    letI := A.intrinsicLeaf_isManifold regular
    SmoothRiemannianMetric 𝓘(ℝ,ℂ) (IntrinsicBlowdownLeaf A x) := by
  let _ := A.intrinsicLeafTopology regular
  let _ := A.intrinsicLeafChartedSpace regular
  let _ := A.intrinsicLeaf_isManifold regular
  let _ := A.intrinsicLeaf_hausdorff regular
  obtain ⟨sm,im⟩ := A.intrinsicLeaf_position_immersion regular
  exact euclideanMetric.pullback (IntrinsicBlowdownLeaf.position (A:=A) (x:=x)) sm im

end TwoAxisHelicoid.Paper
