import TwoAxisHelicoid.PaperPhysicalQuadraticSupportHessian
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace
/-- Testing four tangent directions at a quadratic contact controls both
independent entries of the trace-free harmonic Hessian. -/
theorem harmonic_contact_modes_bounded (D:ℂ→L[ℝ]E3)(L:ℂ→L[ℝ]ℂ→L[ℝ]ℝ){u v g C:ℝ}
    (cap:∀ξ:ℂ,L ξ ξ≤2*C*‖D ξ‖^2)(aa:‖D 1‖^2=g)(bb:‖D I‖^2=g)(ab:inner ℝ (D 1) (D I)=0)
    (l₁:L 1 1=u)(l₂:L I I= -u)(l₃:L 1 I=v)(l₄:L I 1=v):
    |u|≤(2*C)*g ∧ |v|≤(2*C)*g:=by
  have a:=cap 1
  have b:=cap I
  rw [l₁,aa] at a
  rw [l₂,bb] at b
  have plus:=cap (1+I)
  have minus:=cap (1-I)
  simp only [map_add,add_apply,l₁,l₂,l₃,l₄,norm_add_sq_real,aa,bb,ab] at plus
  simp only [map_sub,sub_apply,l₁,l₂,l₃,l₄,norm_sub_sq_real,aa,bb,ab] at minus
  exact ⟨abs_le.mpr ⟨by linarith,a⟩,abs_le.mpr ⟨by nlinarith only [minus],by nlinarith only [plus]⟩⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.harmonic_contact_modes_bounded
