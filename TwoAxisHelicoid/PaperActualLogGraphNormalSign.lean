import TwoAxisHelicoid.PaperPhysicalTwistingLogCover
import TwoAxisHelicoid.PaperGeometricUnitNormalCore

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Complex InnerProductSpace
open scoped Topology InnerProductSpace ContDiff

/-- On a physical logarithmic graph, the unit normal assigned to the actual
surface cannot have zero vertical component. No global angle or tilt assumption
is used. -/
theorem actual_log_graph_normal_vertical_ne_zero {M : Set E3} {N : E3 → E3}
    (normal : IsGeometricUnitNormalField M N) {u : ℂ → ℝ} {z : ℂ}
    (smooth : ContDiffAt ℝ ∞ u z)
    (inside : ∀ᶠ w in 𝓝 z, coordinateToEuclidean (logarithmicGraph u w) ∈ M) :
    N (coordinateToEuclidean (logarithmicGraph u z)) 2 ≠ 0 := by
  let Y := logarithmicGraph u
  let X := coordinateToEuclidean ∘ Y
  let n := N (X z)
  intro hz
  change n 2 = 0 at hz
  have dy := (logarithmicGraph_contDiffAt smooth).differentiableAt (by simp)
  have dx := coordinateToEuclidean.hasFDerivAt.comp z dy.hasFDerivAt
  have per (v : ℂ) : (v*exp z).re*n 0+(v*exp z).im*n 1=0 := by
    have h := normal.perpendicular X z _ dx inside v
    change ⟪coordinateToEuclidean (fderiv ℝ (logarithmicGraph u) z v),n⟫_ℝ = 0 at h
    rw [logarithmicGraph_fderiv (smooth.differentiableAt (by simp))] at h
    simp only [PiLp.inner_apply,Fin.sum_univ_three,Real.inner_apply] at h
    change (v*exp z).re*n 0+(v*exp z).im*n 1+fderiv ℝ u z v*n 2=0 at h
    simpa only [hz,mul_zero,add_zero] using h
  have x := per (exp z)⁻¹
  have y := per (I*(exp z)⁻¹)
  have h0 : n 0=0 := by simpa [exp_ne_zero] using x
  have h1 : n 1=0 := by simpa [mul_assoc,exp_ne_zero] using y
  have zero : n=0 := by
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact hz
  have unit : ‖n‖ = 1 := normal.unit _ inside.self_of_nhds
  simp [zero] at unit

end TwoAxisHelicoid.Paper
