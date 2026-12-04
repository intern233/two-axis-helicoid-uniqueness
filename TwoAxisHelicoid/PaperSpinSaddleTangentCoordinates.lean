import TwoAxisHelicoid.PaperSpinAntipodalLoopParity
import TwoAxisHelicoid.PaperSpinSmoothDiskParity
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Bundle Manifold SmoothPlanarSpin
open scoped Topology ContDiff Manifold SmoothPlanarSpin
local notation "Rplane" => 𝓘(ℝ,ℂ)
variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

def spinCoordinateTangentLinear (c:PartialDiffeomorph Rplane Rplane Y ℂ ∞) (z:c.target) : ℂ ≃L[ℝ] TangentSpace 𝓘(ℂ) (c.symm z.val) :=
  (c.symm.isLocalDiffeomorphAt _ _ _ z.2).mfderivToContinuousLinearEquiv (by simp)

def spinCoordinateTangentInsertion (c:PartialDiffeomorph Rplane Rplane Y ℂ ∞) :
    C(c.target × PuncturedComplexSpinFiber, SurfaceNonzeroTangent Y) := by
  let A:=spinCoordinateTangentLinear c
  let G (q:c.target × PuncturedComplexSpinFiber):TangentBundle Rplane ℂ :=
    (tangentBundleModelSpaceHomeomorph Rplane).symm (q.1.val,q.2.val)
  have cg:Continuous G := (tangentBundleModelSpaceHomeomorph Rplane).symm.continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
  let F (q:c.target × PuncturedComplexSpinFiber):SurfaceNonzeroTangent Y :=
    ⟨⟨c.symm q.1.val,A q.1 q.2.val⟩,fun e=>q.2.2 ((A q.1).injective (e.trans (A q.1).map_zero.symm))⟩
  have cu (q:c.target × PuncturedComplexSpinFiber):ContinuousAt (tangentMap Rplane Rplane c.symm) (G q) :=
    ((c.contMDiffOn_invFun q.1.val q.1.2).contMDiffAt (c.open_target.mem_nhds q.1.2)).continuousAt_tangentMap (by simp)
  refine ⟨F,Continuous.subtype_mk ?_ _⟩
  apply continuous_iff_continuousAt.mpr
  intro q
  exact (surfaceRealTangentHomeomorph (Y:=Y)).symm.continuous.continuousAt.comp ((cu q).comp cg.continuousAt)

@[simp] theorem spin_coordinate_tangent_insertion_apply (c:PartialDiffeomorph Rplane Rplane Y ℂ ∞)
    (z:c.target) (v:PuncturedComplexSpinFiber) :
    ((spinCoordinateTangentInsertion c) (z,v)).val=⟨c.symm z.val,spinCoordinateTangentLinear c z v.val⟩ := rfl
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinCoordinateTangentInsertion
