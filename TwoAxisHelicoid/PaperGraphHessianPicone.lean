import TwoAxisHelicoid.PaperFCSGroundStateEnergy
import Mathlib.Analysis.Calculus.FDeriv.Mul

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Topology MeasureTheory
open scoped Topology ContDiff

/-- Value and real differential of a graph height in the same chart.
The slope is a true covector. -/
def graphHeightJet (u:ℂ→ℝ) (z:ℂ):ℝ×(ℂ→L[ℝ]ℝ):=(u z,fderiv ℝ u z)

/-- Completing the square for a symmetric height-and-slope Hessian:
only the pure slope block has to be positive. -/
theorem graph_hessian_picone_identity {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H:(ℝ×E)→L[ℝ](ℝ×E)→L[ℝ]ℝ) (sym:∀ x y,H x y=H y x) (x y:ℝ×E) (t:ℝ) :
    H x x-H y ((2*t) • x-(t^2) • y)=H (x-t • y) (x-t • y) := by
  simp only [map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul]
  rw [sym x y]
  ring

theorem graph_hessian_picone_inequality {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H:(ℝ×E)→L[ℝ](ℝ×E)→L[ℝ]ℝ) (sym:∀ x y,H x y=H y x)
    (slopes:∀ v:E,0≤H (0,v) (0,v)) (x y:ℝ×E) (hy:y.1≠0) :
    H y ((2*(x.1/y.1)) • x-((x.1/y.1)^2) • y)≤H x x := by
  apply sub_nonneg.mp
  rw [graph_hessian_picone_identity H sym]
  have h:x-(x.1/y.1) • y=(0,x.2-(x.1/y.1) • y.2) := by
    apply Prod.ext
    · change x.1-x.1/y.1*y.1=0
      rw [div_mul_cancel₀ _ hy,sub_self]
    · rfl
  rw [h]
  exact slopes _

/-- The actual first jet of the Barta test, including its zeroth
component. This formulation works for arbitrary normal-graph parameters. -/
theorem graph_height_quotient_test_jet {φ w:ℂ→ℝ} {z:ℂ}
    (sf:DifferentiableAt ℝ φ z) (sw:DifferentiableAt ℝ w z) (nw:w z≠0) :
    graphHeightJet (fun u=>φ u^2/w u) z=(2*(φ z/w z)) • graphHeightJet φ z-
      ((φ z/w z)^2) • graphHeightJet w z := by
  apply Prod.ext
  · change φ z^2/w z=2*(φ z/w z)*φ z-(φ z/w z)^2*w z
    field_simp
    ring
  · apply ContinuousLinearMap.ext
    intro v
    have inv:=(hasDerivAt_inv nw).comp_hasFDerivAt z sw.hasFDerivAt
    have different:=(sf.hasFDerivAt.mul sf.hasFDerivAt).mul inv
    have jet:fderiv ℝ (fun u=>φ u^2/w u) z= (φ z*φ z) • (-(w z ^2)⁻¹ • fderiv ℝ w z)+(w z)⁻¹ • (φ z • fderiv ℝ φ z+φ z • fderiv ℝ φ z) := by
      have eq:(fun u=>φ u^2/w u)=φ*φ*((fun y:ℝ=>y⁻¹) ∘ w):=by
        funext t
        simp [sq,div_eq_mul_inv]
      rw [eq]
      exact different.fderiv
    change fderiv ℝ (fun u=>φ u^2/w u) z v=
      2*(φ z/w z)*fderiv ℝ φ z v-(φ z/w z)^2*fderiv ℝ w z v
    rw [jet]
    simp only [smul_apply,add_apply,smul_eq_mul]
    field_simp
    ring

end TwoAxisHelicoid.Paper
