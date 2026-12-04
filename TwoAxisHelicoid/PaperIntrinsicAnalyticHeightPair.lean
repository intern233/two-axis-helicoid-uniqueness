import TwoAxisHelicoid.AnalyticEquationLocalCharts
import TwoAxisHelicoid.PaperCriticalHeightIncreasingRay
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex
open scoped Topology

def intrinsicComplexHeightPair {M : Type*} (u v : M → ℝ) (s : ℝ) (q : M) : ℂ :=
  (u q : ℂ) + I * ((s * v q : ℝ) : ℂ)

theorem intrinsicComplexHeightPair_re {M : Type*} (u v : M → ℝ) (s : ℝ) (q : M) :
    (intrinsicComplexHeightPair u v s q).re = u q := by simp [intrinsicComplexHeightPair]
theorem intrinsicComplexHeightPair_im {M : Type*} (u v : M → ℝ) (s : ℝ) (q : M) :
    (intrinsicComplexHeightPair u v s q).im = s*v q := by simp [intrinsicComplexHeightPair]

/-- A collection of true holomorphic coordinate germs for the same two
global real heights; signs can vary with the chosen orientation of each chart. -/
def HasSignedHolomorphicHeightCharts {M : Type*} [TopologicalSpace M] (u v : M → ℝ) : Prop :=
  ∀ q : M, ∃ (e : OpenPartialHomeomorph M ℂ) (s : ℝ), q∈e.source ∧ (s=1 ∨ s = -1) ∧
    AnalyticAt ℂ ((intrinsicComplexHeightPair u v s) ∘ e.symm) (e q)

theorem HasSignedHolomorphicHeightCharts.continue_constant_height {M : Type*} [TopologicalSpace M] [PreconnectedSpace M]
    {u v : M → ℝ} (data : HasSignedHolomorphicHeightCharts u v)
    {p : M} (seed : u =ᶠ[𝓝 p] fun _ => u p) : ∀ q, u q = u p := by
  let G := fun q => u q - u p
  have zs : G =ᶠ[𝓝 p] 0 := seed.mono (fun _ eq => sub_eq_zero.mpr eq)
  have all := analytic_equation_continues_in_local_charts (f := G) (fun q => by
    obtain ⟨e,s,eq,_,an⟩ := data q
    refine ⟨e,eq,?_⟩
    have field : AnalyticAt ℝ (intrinsicComplexHeightPair u v s ∘ e.symm) (e q) := an.restrictScalars
    have proj : AnalyticAt ℝ Complex.re ((intrinsicComplexHeightPair u v s ∘ e.symm) (e q)) := Complex.reCLM.analyticAt _
    have re := (proj.comp field).sub (analyticAt_const (v := u p))
    simpa only [Function.comp_def,intrinsicComplexHeightPair_re,G,Pi.sub_apply] using! re) zs
  exact fun q => sub_eq_zero.mp (all q)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.HasSignedHolomorphicHeightCharts.continue_constant_height
