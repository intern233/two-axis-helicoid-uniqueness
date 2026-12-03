import TwoAxisHelicoid.PaperHalfspaceParameterGeometry
import TwoAxisHelicoid.PaperActualCompleteStableLeafCurvature
import TwoAxisHelicoid.PaperFCSGroundStateEnergy
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Metric Filter Topology Matrix Manifold Bundle InnerProductSpace
open scoped Topology Manifold ContDiff RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- Ambient translation preserves the local normal and the exact scalar Jacobi density at every parameter. -/
theorem normal_and_jacobi_density_invariant_under_translation (Y:ℂ→Fin 3→ℝ) (b:Fin 3→ℝ) :
    harmonicChartNormal (fun z=>Y z-b)=harmonicChartNormal Y ∧
      jacobiPotentialDensity (fun z=>Y z-b)=jacobiPotentialDensity Y := by
  have normal:harmonicChartNormal (fun z=>Y z-b)=harmonicChartNormal Y:=by
    funext z
    simp only [harmonicChartNormal,planePartial,fderiv_sub_const]
  refine ⟨normal,?_⟩
  funext z
  unfold jacobiPotentialDensity
  rw [normal]

/-- Independent of a Euclidean choice of origin, the translated spatial coordinates induce the exact first fundamental form of a regular blowdown leaf. -/
theorem BlowdownRegularAtlas.translated_position_induces_leaf_metric
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) {x:E3} (reg:x∈L \ S) (o:E3) :
    letI:=A.intrinsicLeafTopology reg
    letI:=A.intrinsicLeafChartedSpace reg
    letI:=A.intrinsicLeaf_isManifold reg
    let X:=fun p:IntrinsicBlowdownLeaf A x=>p.position-o
    ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) ∞ X ∧
    ∀ q v w,(A.intrinsicLeafInducedMetric reg).inner q v w=
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) X q v) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) X q w) := by
  let _:=A.intrinsicLeafTopology reg
  let _:=A.intrinsicLeafChartedSpace reg
  let _:=A.intrinsicLeaf_isManifold reg
  let P:=IntrinsicBlowdownLeaf.position (A:=A) (x:=x)
  let X:=fun p:IntrinsicBlowdownLeaf A x=>P p-o
  have sp:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) ∞ P:=(A.intrinsicLeaf_position_immersion reg).1
  refine ⟨sp.sub contMDiff_const,?_⟩
  intro q v w
  have der:mvfderiv 𝓘(ℝ,ℂ) X q=mvfderiv 𝓘(ℝ,ℂ) P q:=by
    change mvfderiv 𝓘(ℝ,ℂ) (P-(fun _=>o)) q=_
    rw [mvfderiv_sub ((sp q).mdifferentiableAt (by simp)) mdifferentiableAt_const,mvfderiv_const,sub_zero]
  change _=inner ℝ (mvfderiv 𝓘(ℝ,ℂ) X q v) (mvfderiv 𝓘(ℝ,ℂ) X q w)
  rw [der]
  rfl

end TwoAxisHelicoid.Paper
