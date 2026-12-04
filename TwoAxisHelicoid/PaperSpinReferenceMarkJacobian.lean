import TwoAxisHelicoid.PaperSpinComplexReferenceCharts
import Mathlib.LinearAlgebra.Complex.Determinant

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Complex Manifold Topology
open scoped Manifold ContDiff SmoothPlanarSpin ComplexConjugate
local notation "Cp" => 𝓘(ℂ,ℂ)
local notation "Rp" => 𝓘(ℝ,ℂ)
variable {X Z : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold Cp ω X]
  [TopologicalSpace Z] [ChartedSpace ℂ Z] [IsManifold Cp ω Z] {F : X→Z}

omit [IsManifold Cp ω X] [IsManifold Cp ω Z] in
theorem spin_raw_mark_derivative (hf : MDifferentiableAt Rp Rp F x) :
    fderiv ℝ (fun z => chartAt ℂ (F x) (F ((chartAt ℂ x).symm z))) (chartAt ℂ x x) = mfderiv Rp Rp F x := by
  simp only [mfderiv,hf,ite_true]
  ext v
  simp only [modelWithCornersSelf_coe,range_id,fderivWithin_univ]
  rfl

theorem spin_plane_jacobian (L : ℂ →L[ℝ] ℂ) : LinearMap.det L.toLinearMap=(conj (L 1)*L I).im := by
  rw [←LinearMap.det_toMatrix Complex.basisOneI,Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply,Complex.coe_basisOneI,Complex.coe_basisOneI_repr,Complex.mul_im]
  ring

def spinCenteredMarkRead (F : X→Z) (x : X) (z : ℂ) : ℂ :=
  spinCenteredReference (F x) (F ((spinCenteredReference x).symm z))

omit [IsManifold Cp ω X] [IsManifold Cp ω Z] in
theorem spinCenteredMarkRead_fderiv (hf : MDifferentiableAt Rp Rp F x) :
    fderiv ℝ (spinCenteredMarkRead F x) 0 = mfderiv Rp Rp F x := by
  let R (z : ℂ) := chartAt ℂ (F x) (F ((chartAt ℂ x).symm z))
  let a := chartAt ℂ x x
  let b := chartAt ℂ (F x) (F x)
  change fderiv ℝ (fun w=> R (w+a)-b) 0 = _
  rw [fderiv_sub_const,fderiv_comp_add_right,zero_add]
  exact spin_raw_mark_derivative hf

theorem spinCenteredMarkRead_smooth {x : X} (hf : ContMDiff Rp Rp ∞ F) {z : ℂ}
    (ha : z∈(spinCenteredReference x).target)
    (hb : F ((spinCenteredReference x).symm z) ∈ (spinCenteredReference (F x)).source) :
    ContDiffAt ℝ ∞ (spinCenteredMarkRead F x) z := by
  have d1 := (contMDiffOn_chart_symm (I:=Rp) (n:=∞) (x:=x)).contMDiffAt ((chartAt ℂ x).open_target.mem_nhds ha.2)
  have d2 := (contMDiffOn_chart (I:=Rp) (n:=∞) (x:=F x)).contMDiffAt ((chartAt ℂ (F x)).open_source.mem_nhds hb.1)
  have add : ContDiff ℝ ∞ (fun w : ℂ=>w+chartAt ℂ x x) := contDiff_id.add contDiff_const
  have sub : ContDiff ℝ ∞ (fun w : ℂ=>w-chartAt ℂ (F x) (F x)) := contDiff_id.sub contDiff_const
  exact contMDiffAt_iff_contDiffAt.mp (sub.contMDiff.contMDiffAt.comp z
    (d2.comp z ((hf _).comp z (d1.comp z add.contMDiff.contMDiffAt))))

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinCenteredMarkRead_fderiv
#print axioms TwoAxisHelicoid.Paper.spinCenteredMarkRead_smooth
