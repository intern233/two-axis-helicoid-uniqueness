import TwoAxisHelicoid.PaperSpinPhysicalHolomorphicTransitions
import TwoAxisHelicoid.PaperSpinSmoothBeltramiSolution

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric DifferentialGeometry.Analysis
open scoped ContDiff

variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] {F : X→Z}
variable {A : SpinMarkedSurfacePatch F} {p : ℝ} (W : SpinPhysicalChartWindow A p)

theorem SpinPhysicalChartWindow.plane_smooth {t : W.time} (ht : t.1∈Icc 0 1) :
    ContDiffOn ℝ ∞ (W.plane t) (A.src.target ∩ W.data.disk) := by
  let U := A.src.target ∩ W.data.disk
  have op : IsOpen U := A.src.open_target.inter W.data.disk_open
  have df := (contDiffOn_infty_iff_fderiv_of_isOpen A.src.open_target).mp A.smooth |>.2
  have ds := spinMarkedDilatation_smooth df A.positive
  have m : ContDiffOn ℝ ∞ (fun z=>spinMarkedPathCoefficient A.read (t.1,z)) U :=
    ((contDiffOn_const (c:=(t.1:ℂ)) (s:=U)).mul (ds.mono (show U ⊆ A.src.target from fun _ h=>h.1)))
  apply spinSmoothBeltramiSolution op m (fun _ h=>A.path_norm ht h.1)
  · intro z hz
    exact (spinCenteredPlaneChart_hasFDerivAt W.data.chart
      (W.data.beltrami ⟨t.1,W.time_subset t.2⟩ z hz.2)).differentiableAt.differentiableWithinAt
  · intro z hz
    have d := spinCenteredPlaneChart_hasFDerivAt W.data.chart
      (W.data.beltrami ⟨t.1,W.time_subset t.2⟩ z hz.2)
    change complexAntilinearPart (fderiv ℝ (spinCenteredPlaneChart W.data.chart _) z) = _ * complexLinearPart (fderiv ℝ (spinCenteredPlaneChart W.data.chart _) z)
    rw [d.fderiv]
    have eq := spinWirtingerLinear_parts (W.data.dz ⟨t.1,W.time_subset t.2⟩ z)
      (spinMarkedPathCoefficient A.read (t.1,z)*W.data.dz ⟨t.1,W.time_subset t.2⟩ z)
    rw [eq.1,eq.2]

theorem SpinPhysicalChartWindow.plane_inverse_smooth {t : W.time} (ht : t.1∈Icc 0 1)
    {z : ℂ} (hz : z∈closedBall 0 (2*W.radius)) : ContDiffAt ℝ ∞ (W.plane t).symm z := by
  let u := (W.plane t).symm z
  have hu : u∈A.src.target ∩ W.data.disk := W.inverse_valid t z hz
  let d := W.data.dz ⟨t.1,W.time_subset t.2⟩ u
  let K := spinBeltramiDerivativeEquiv (W.data.dz_ne ⟨t.1,W.time_subset t.2⟩ u) (A.path_norm ht hu.1)
  have D : HasFDerivAt (W.plane t) K.toContinuousLinearMap u := by
    rw [spinBeltramiDerivativeEquiv_linear]
    exact spinCenteredPlaneChart_hasFDerivAt W.data.chart (W.data.beltrami _ u hu.2)
  exact (W.plane t).toOpenPartialHomeomorph.contDiffAt_symm (show z∈Set.univ from trivial) D
    ((W.plane_smooth ht).contDiffAt ((A.src.open_target.inter W.data.disk_open).mem_nhds hu))

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinPhysicalChartWindow.plane_smooth
#print axioms TwoAxisHelicoid.Paper.SpinPhysicalChartWindow.plane_inverse_smooth
