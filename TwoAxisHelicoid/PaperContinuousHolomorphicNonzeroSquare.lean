import TwoAxisHelicoid.PaperLocalQuadraticRoot
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Continuous nonzero complex square roots of holomorphic functions are holomorphic,
for arbitrary complex manifold domains. No square-root branch is assumed. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology
open scoped Topology ContDiff Manifold

variable {V H M : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [TopologicalSpace H] (I : ModelWithCorners ℂ V H)
  [TopologicalSpace M] [ChartedSpace H M]

theorem continuous_square_complex_contMDiffAt {n : ℕ∞ω} {f : M → ℂ} {x : M}
    (hc : ContinuousAt f x) (hne : f x≠0)
    (hs : ContMDiffAt I 𝓘(ℂ,ℂ) n (fun y => f y^2) x) :
    ContMDiffAt I 𝓘(ℂ,ℂ) n f x := by
  let g : M → ℂ := fun y => f x*Complex.sqrt (f y^2/(f x)^2)
  have hxx : f x^2/(f x)^2=1 := div_self (pow_ne_zero 2 hne)
  have hgx : g x=f x := by simp only [g,hxx,Complex.sqrt_one,mul_one]
  have hroot : ContDiffAt ℂ n Complex.sqrt (f x^2/(f x)^2) := by
    rw [hxx]
    have ha : AnalyticAt ℂ Complex.sqrt 1 :=
      Complex.differentiableOn_sqrt.analyticAt
        (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    exact ha.contDiffAt.of_le le_top
  have hmul : ContDiff ℂ n (fun z : ℂ => f x*z) := contDiff_const.mul contDiff_id
  have hdiv : ContDiff ℂ n (fun z : ℂ => z/(f x)^2) := contDiff_id.div_const _
  have hg : ContMDiffAt I 𝓘(ℂ,ℂ) n g x :=
    hmul.contMDiff.contMDiffAt.comp x (hroot.contMDiffAt.comp x (hdiv.contMDiff.contMDiffAt.comp x hs))
  have hsum : f x+g x≠0 := by rw [hgx,← two_mul];exact mul_ne_zero (by norm_num) hne
  have eq : f =ᶠ[𝓝 x] g := by
    filter_upwards [(hc.add hg.continuousAt).eventually_ne hsum] with y hy
    have hsq : g y^2=f y^2 := by
      change (f x*Complex.sqrt (f y^2/f x^2))^2=f y^2
      rw [mul_pow,complex_sqrt_square]
      exact mul_div_cancel₀ _ (pow_ne_zero 2 hne)
    have hfactor : (f y-g y)*(f y+g y)=0 := by linear_combination -hsq
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_right hy)
  exact hg.congr_of_eventuallyEq eq

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.continuous_square_complex_contMDiffAt
