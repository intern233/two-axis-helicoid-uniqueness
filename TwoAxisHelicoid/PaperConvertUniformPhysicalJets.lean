import TwoAxisHelicoid.PaperUniformJetPostcomposition
import TwoAxisHelicoid.Vendor.Plateau.Analysis.Calculus.TimeJet.Evolution
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology
open DifferentialGeometry.Analysis
open scoped Topology ContDiff

/-- Uniform convergence of multilinear jets yields the same condition
for the first derivative, with no change of index filter. -/
theorem compact_uniform_jets_of_first_derivatives {ι E V:Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {l:Filter ι} {K:Set E} {u:ι→E→V} {v:E→V}
    (conv:∀ n:ℕ,TendstoUniformlyOn (fun j=>iteratedFDeriv ℝ n (u j)) (iteratedFDeriv ℝ n v) l K)
    (n:ℕ) :
    TendstoUniformlyOn (fun j=>iteratedFDeriv ℝ n (fderiv ℝ (u j))) (iteratedFDeriv ℝ n (fderiv ℝ v)) l K := by
  let e:=continuousMultilinearCurryRightEquiv' ℝ n E V
  have same (f:E→V):e ∘ iteratedFDeriv ℝ (n+1) f=iteratedFDeriv ℝ n (fderiv ℝ f):=by
    funext x
    change e (iteratedFDeriv ℝ (n+1) f x)=_
    rw [iteratedFDeriv_succ_eq_comp_right]
    exact e.apply_symm_apply _
  have row:=e.isometry.uniformContinuous.comp_tendstoUniformlyOn (conv (n+1))
  simpa only [same] using row

theorem compact_uniform_values_of_zero_jets {ι E V:Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {l:Filter ι} {K:Set E} {u:ι→E→V} {v:E→V}
    (conv:TendstoUniformlyOn (fun j=>iteratedFDeriv ℝ 0 (u j)) (iteratedFDeriv ℝ 0 v) l K) :
    TendstoUniformlyOn u v l K:=by
  let e:=continuousMultilinearCurryFin0 ℝ E V
  have same (f:E→V):e ∘ iteratedFDeriv ℝ 0 f=f:=by
    funext x
    rw [iteratedFDeriv_zero_eq_comp]
    exact e.apply_symm_apply _
  simpa only [same] using e.isometry.uniformContinuous.comp_tendstoUniformlyOn conv

/-- The bundled value, first derivative and curried second derivative
converge in the genuine jet space used by the curvature formulas. -/
theorem compact_uniform_two_jet_of_all_derivatives {ι E V:Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {l:Filter ι} {K:Set E} {u:ι→E→V} {v:E→V}
    (conv:∀ n:ℕ,TendstoUniformlyOn (fun j=>iteratedFDeriv ℝ n (u j)) (iteratedFDeriv ℝ n v) l K) :
    TendstoUniformlyOn (fun j=>jet2 (u j)) (jet2 v) l K := by
  have first:=compact_uniform_jets_of_first_derivatives conv
  have second:=compact_uniform_jets_of_first_derivatives first
  exact same_filter_uniform_product (compact_uniform_values_of_zero_jets (conv 0))
    (same_filter_uniform_product (compact_uniform_values_of_zero_jets (first 0)) (compact_uniform_values_of_zero_jets (second 0)))

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.compact_uniform_two_jet_of_all_derivatives
