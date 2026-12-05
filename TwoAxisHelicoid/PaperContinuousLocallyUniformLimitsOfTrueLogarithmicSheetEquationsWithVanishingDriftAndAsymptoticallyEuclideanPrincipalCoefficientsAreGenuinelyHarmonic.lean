import TwoAxisHelicoid.PaperAnInteriorContactWithASmoothTestOnUniformLimitsOfPhysicalLogarithmicSheetEquationsForcesTheCorrectEuclideanLaplacianSignWithoutDerivativeConvergence
import TwoAxisHelicoid.PaperAnyContinuousPhysicalHeightLimitSatisfyingTheGenuineInteriorLaplacianContactTestLiesBelowItsActualHarmonicDiskComparisonWithMatchingBoundary
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace Laplacian
open scoped Topology ContDiff
theorem the_uniform_limit_on_a_closed_disk_of_actual_solutions_of_linear_logarithmic_sheet_equations_with_coefficients_converging_to_the_laplacian_is_genuinely_harmonic_in_the_disk
    (l:Ultrafilter ℕ)(c:ℂ){r:ℝ}(rp:0<r)(f:ℕ→ℂ→ℝ)(u:ℂ→ℝ)
    (a:ℕ→ℂ→Fin 2→Fin 2→ℝ)(b:ℕ→ℂ→Fin 2→ℝ):
    let K:=closedBall c r
    ContinuousOn u K →
    (∀ᶠ i in (l:Filter ℕ),ContinuousOn (f i) K ∧ ∀z∈ball c r,ContDiffAt ℝ 2 (f i) z ∧ parabolicOp (a i) (b i) (f i) z=0) →
    (∀ε>0,∀ᶠ i in (l:Filter ℕ),∀z∈K,|f i z-u z|<ε) →
    (∀q:ℕ→ℂ,∀z∈ball c r,Tendsto q (l:Filter ℕ) (𝓝 z) →
      (∀i j,Tendsto (fun t=>a t (q t) i j) (l:Filter ℕ) (𝓝 (if i=j then 1 else 0))) ∧
      ∀i,Tendsto (fun t=>b t (q t) i) (l:Filter ℕ) (𝓝 0)) →
    HarmonicOnNhd u (ball c r):=by
  intro K cu fields uniform coeff
  obtain ⟨H,hh,hc,he⟩:=continuous_disk_dirichlet_solution rp (cu.mono sphere_subset_closedBall)
  have upper (v:ℂ→ℝ)(g:ℕ→ℂ→ℝ)(h:ℂ→ℝ)(vh:ContinuousOn v K)(hc':ContinuousOn h K)(hh':HarmonicOnNhd h (ball c r))
      (bd:∀z∈sphere c r,v z≤h z)
      (gs:∀ᶠ i in (l:Filter ℕ),ContinuousOn (g i) K ∧ ∀z∈ball c r,ContDiffAt ℝ 2 (g i) z ∧ parabolicOp (a i) (b i) (g i) z=0)
      (conv:∀ε>0,∀ᶠ i in (l:Filter ℕ),∀z∈K,|g i z-v z|<ε):
      ∀p∈K,v p≤h p:=by
    apply a_continuous_height_satisfying_the_genuine_smooth_upper_contact_test_is_bounded_by_its_harmonic_comparison_on_the_entire_closed_disk v h c rp hc' hh' bd
    intro φ ct st p pk excess
    obtain ⟨z,iz,_,lap⟩:=a_strict_interior_excess_over_the_whole_boundary_for_a_uniform_limit_of_nearly_euclidean_sheet_equations_forces_a_genuine_interior_contact_where_the_test_laplacian_is_nonnegative l c rp g v φ a b vh ct st gs conv coeff p pk excess
    exact ⟨z,iz,lap⟩
  have le:=upper u f H cu hc hh (fun _ hz=>(he hz).ge) fields uniform
  have opts:∀ᶠ i in (l:Filter ℕ),ContinuousOn (-(f i)) K ∧ ∀z∈ball c r,ContDiffAt ℝ 2 (-(f i)) z ∧ parabolicOp (a i) (b i) (-(f i)) z=0:=by
    filter_upwards [fields] with i h
    refine ⟨h.1.neg,fun z hz=>⟨(h.2 _ hz).1.neg,?_⟩⟩
    have eq:=parabolicOp_linear_sub (a i) (b i) 0 (contDiffAt_const (c:=(0:ℝ))) (h.2 _ hz).1
    change parabolicOp (a i) (b i) (fun x=> -f i x) z=0
    simpa only [zero_mul,zero_sub,(h.2 _ hz).2,neg_zero] using eq
  have uneg(ε:ℝ)(ep:0<ε):∀ᶠ i in (l:Filter ℕ),∀z∈K,|(-(f i)) z-(-u) z|<ε:=by
    filter_upwards [uniform ε ep] with i bound z hz
    simpa only [Pi.neg_apply,neg_sub_neg,abs_sub_comm] using bound z hz
  have ge:=upper (-u) (fun i=>-(f i)) (-H) cu.neg hc.neg hh.neg (fun _ hz=>(congrArg Neg.neg (he hz)).ge) opts uneg
  intro z hz
  apply (harmonicAt_congr_nhds (f₂:=H) ?_).mpr (hh z hz)
  filter_upwards [closedBall_mem_nhds_of_mem hz] with p pk
  exact le_antisymm (le p pk) (neg_le_neg_iff.mp (ge p pk))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_uniform_limit_on_a_closed_disk_of_actual_solutions_of_linear_logarithmic_sheet_equations_with_coefficients_converging_to_the_laplacian_is_genuinely_harmonic_in_the_disk
