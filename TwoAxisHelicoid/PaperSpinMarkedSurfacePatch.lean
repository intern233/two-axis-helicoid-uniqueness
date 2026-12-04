import TwoAxisHelicoid.PaperSpinMarkedDeformationPatch
import TwoAxisHelicoid.PaperSpinBeltramiUniformCoordinateDisk
import Mathlib.Geometry.Manifold.IsManifold.Basic

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology
open scoped ContDiff ComplexConjugate

variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]

structure SpinMarkedSurfacePatch (F : X → Z) where
  src : OpenPartialHomeomorph X ℂ
  tgt : OpenPartialHomeomorph Z ℂ
  maps : MapsTo F src.source tgt.source
  center : X
  inside : center ∈ src.source
  zero : src center = 0
  smooth : ContDiffOn ℝ ∞ (fun z => tgt (F (src.symm z))) src.target
  positive : ∀ z∈src.target, let L := fderiv ℝ (fun x => tgt (F (src.symm x))) z
                             0 < (conj (L 1) * L Complex.I).im

variable {F : X → Z} (A B : SpinMarkedSurfacePatch F)

def SpinMarkedSurfacePatch.read (z : ℂ) : ℂ := A.tgt (F (A.src.symm z))

theorem SpinMarkedSurfacePatch.zero_inside : (0:ℂ)∈A.src.target :=
  A.zero ▸ A.src.map_source A.inside

theorem SpinMarkedSurfacePatch.path {p : ℝ} (hp : p∈Icc 0 1) :
    Nonempty (SpinLocalBeltramiFamily (spinMarkedPathCoefficient A.read) p) :=
  spinMarkedPath_patch A.src.open_target A.zero_inside A.smooth A.positive hp

def SpinMarkedSurfacePatch.sourceChange : OpenPartialHomeomorph ℂ ℂ := A.src.symm.trans B.src

def SpinMarkedSurfacePatch.targetChange : OpenPartialHomeomorph ℂ ℂ := A.tgt.symm.trans B.tgt

theorem SpinMarkedSurfacePatch.squares_commute {z : ℂ} (hz : z∈(A.sourceChange B).source) :
    (A.targetChange B) ∘ A.read =ᶠ[𝓝 z] B.read ∘ (A.sourceChange B) := by
  filter_upwards [(A.sourceChange B).open_source.mem_nhds hz] with w hw
  change B.tgt (A.tgt.symm (A.tgt (F (A.src.symm w)))) =
    B.tgt (F (B.src.symm (B.src (A.src.symm w))))
  rw [A.tgt.left_inv (A.maps (A.src.map_target hw.1)),B.src.left_inv (show A.src.symm w ∈ B.src.source from hw.2)]

theorem SpinMarkedSurfacePatch.targetChange_inside {z : ℂ} (hz : z∈(A.sourceChange B).source) :
    A.read z ∈ (A.targetChange B).source := by
  refine ⟨A.tgt.map_source (A.maps (A.src.map_target hz.1)),?_⟩
  change A.tgt.symm (A.tgt (F (A.src.symm z)))∈B.tgt.source
  rw [A.tgt.left_inv (A.maps (A.src.map_target hz.1))]
  exact B.maps hz.2

theorem SpinMarkedSurfacePatch.coefficient_change {z s v : ℂ} (hz : z∈(A.sourceChange B).source)
    (ds : HasDerivAt (A.sourceChange B) s z)
    (dt : HasDerivAt (A.targetChange B) v (A.read z)) (hv : v≠0) (t : ℝ) :
    spinMarkedPathCoefficient B.read (t,A.sourceChange B z) * conj s =
      spinMarkedPathCoefficient A.read (t,z)*s := by
  have ha : DifferentiableAt ℝ A.read z :=
    (A.smooth.contDiffAt (A.src.open_target.mem_nhds hz.1)).differentiableAt (by simp)
  have hb : DifferentiableAt ℝ B.read ((A.sourceChange B) z) :=
    (B.smooth.contDiffAt (B.src.open_target.mem_nhds (B.src.map_source hz.2))).differentiableAt (by simp)
  exact spinMarkedPathCoefficient_overlap t ds dt hv ha hb (A.squares_commute B hz)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinMarkedSurfacePatch.coefficient_change
#print axioms TwoAxisHelicoid.Paper.SpinMarkedSurfacePatch.path
