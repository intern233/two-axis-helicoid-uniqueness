import TwoAxisHelicoid.PaperSpinChartOrientation

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric DifferentialGeometry.Analysis
open scoped ContDiff ComplexConjugate

variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] {F : X→Z}
variable {A : SpinMarkedSurfacePatch F} {p : ℝ} (W : SpinPhysicalChartWindow A p)

theorem SpinPhysicalChartWindow.isothermal_read {t : W.time} (ht : t.1∈Icc 0 1) {z : ℂ}
    (hz : z∈closedBall 0 (2*W.radius)) {R : ℂ→ℂ}
    (hR : DifferentiableAt ℝ R ((W.plane t).symm z))
    (hSame : let u := (W.plane t).symm z
             let L := fderiv ℝ R u
             complexAntilinearPart L = spinMarkedPathCoefficient A.read (t.1,u)*complexLinearPart L) :
    DifferentiableAt ℂ (fun w=>R ((W.plane t).symm w)) z := by
  let u := (W.plane t).symm z
  have hu : u∈A.src.target ∩ W.data.disk := W.inverse_valid t z hz
  let d := W.data.dz ⟨t.1,W.time_subset t.2⟩ u
  let m := spinMarkedPathCoefficient A.read (t.1,u)
  have dn : d≠0 := W.data.dz_ne _ _
  have mn : ‖m‖<1 := A.path_norm ht hu.1
  let K := spinBeltramiDerivativeEquiv dn mn
  have D : HasFDerivAt (W.plane t) K.toContinuousLinearMap u := by
    rw [spinBeltramiDerivativeEquiv_linear]
    exact spinCenteredPlaneChart_hasFDerivAt W.data.chart (W.data.beltrami _ u hu.2)
  apply differentiableAt_comp_symm_of_same_beltrami (W.plane t).toOpenPartialHomeomorph (show z∈univ from trivial) D hR hSame
  rw [spinBeltramiDerivativeEquiv_linear]
  have eq := spinWirtingerLinear_parts d (m*d)
  rw [eq.1,eq.2]

theorem SpinPhysicalChartWindow.initial_inverse {t : W.time} (ht : t.1=0) {z : ℂ}
    (hz : z∈closedBall 0 (2*W.radius)) : DifferentiableAt ℂ (W.plane t).symm z := by
  apply W.isothermal_read (R:=id) (t:=t) (by rw [ht]; exact ⟨le_rfl,zero_le_one⟩) hz differentiableAt_id
  dsimp only
  rw [fderiv_id]
  simp [spinMarkedPathCoefficient,ht,complexAntilinearPart]

theorem SpinPhysicalChartWindow.final_read {t : W.time} (ht : t.1=1) {z : ℂ}
    (hz : z∈closedBall 0 (2*W.radius)) : DifferentiableAt ℂ (fun w=> A.read ((W.plane t).symm w)) z := by
  let u := (W.plane t).symm z
  have hu : u∈A.src.target := (W.inverse_valid t z hz).1
  apply W.isothermal_read (t:=t) (by rw [ht];exact ⟨zero_le_one,le_rfl⟩) hz
    ((A.smooth.contDiffAt (A.src.open_target.mem_nhds hu)).differentiableAt (by simp))
  change _ = ((t.1:ℂ)*spinMarkedDilatation (fderiv ℝ A.read u))*complexLinearPart (fderiv ℝ A.read u)
  rw [ht,Complex.ofReal_one,one_mul,spinMarkedDilatation]
  exact (div_mul_cancel₀ _ (show complexLinearPart (fderiv ℝ A.read u)≠0 from spinMarked_linear_ne (A.positive u hu))).symm

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinPhysicalChartWindow.initial_inverse
#print axioms TwoAxisHelicoid.Paper.SpinPhysicalChartWindow.final_read
