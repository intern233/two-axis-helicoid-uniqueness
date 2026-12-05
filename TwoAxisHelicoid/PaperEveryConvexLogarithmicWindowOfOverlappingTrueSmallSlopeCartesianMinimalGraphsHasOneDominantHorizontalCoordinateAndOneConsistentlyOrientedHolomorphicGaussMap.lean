import TwoAxisHelicoid.PaperEveryActualSmallSlopeCartesianMinimalGraphHasALocalDominantHorizontalCoordinateAndItsGenuineGaussMapIsHolomorphicInThatSameCoordinate
import TwoAxisHelicoid.PaperSmoothLocallyExactComplexFormsOnAConvexOpenLogarithmicWindowHaveOneGlobalPrimitivePreservingEveryLocalHolomorphicGaussGerm
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology
open scoped Topology ContDiff ComplexConjugate

/-- In the fixed upward projection orientation the bounded Gauss coordinate
is the conjugate of the finite Gauss coordinate of the reversed development. -/
def upwardDominantGauss(p:ℂ):ℂ:=conj (utsMgGauss p)

theorem upwardDominantGauss_norm_le_half_slope (p:ℂ):‖upwardDominantGauss p‖≤‖p‖/2:=by
  have two:2≤1+Real.sqrt (1+normSq p):=by
    have h:1≤Real.sqrt (1+normSq p):=Real.le_sqrt_of_sq_le (by linarith [Complex.normSq_nonneg p])
    linarith
  rw [upwardDominantGauss,Complex.norm_conj,utsMgGauss,norm_div,Complex.norm_real,Real.norm_of_nonneg (by linarith : 0≤1+Real.sqrt (1+normSq p))]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) two

theorem upwardDominantGauss_changes_by_at_most_the_physical_slope_difference (p q:ℂ):
    ‖upwardDominantGauss p-upwardDominantGauss q‖≤‖p-q‖:=by
  simpa only [upwardDominantGauss,←map_sub,Complex.norm_conj] using uts_mg_gauss_lipschitz p q

theorem a_convex_window_of_actual_small_slope_cartesian_minimal_graphs_has_a_global_dominant_coordinate_with_the_true_finite_gauss_holomorphic_in_that_same_coordinate
    {Ω:Set ℂ}(op:IsOpen Ω)(conv:Convex ℝ Ω){π p:ℂ→ℂ}
    (smooth:∀z∈Ω,ContDiffAt ℝ ∞ π z)
    (charts:∀z∈Ω,∃u:ℂ→ℝ, (p =ᶠ[𝓝 z] utsMgGrad u ∘ π) ∧
      ∀ᶠ y in 𝓝 (π z),ContDiffAt ℝ ∞ u y ∧ MinimalGraphEquation u y ∧ ‖utsMgGrad u y‖≤1/3):
    ∃W:ℂ→ℂ,∀z∈Ω,ContDiffAt ℝ ∞ W z ∧
      HasFDerivAt W ((dominantHorizontalGraphForm (p z)).comp (fderiv ℝ π z)) z ∧
      ∃G:ℂ→ℂ,AnalyticAt ℂ G (W z) ∧ (upwardDominantGauss ∘ p)=ᶠ[𝓝 z] G ∘ W:=by
  apply locally_exact_smooth_forms_on_a_convex_open_complex_window_have_one_global_primitive_preserving_all_local_holomorphic_germs op conv
  intro z hz
  obtain ⟨u,agree,eq⟩:=charts z hz
  obtain ⟨r,rp,wide⟩:=Metric.mem_nhds_iff.mp eq
  obtain ⟨V,A,zero,analytic,info⟩:=every_actual_small_slope_minimal_graph_has_a_dominant_horizontal_coordinate_and_a_holomorphic_gauss_germ_in_that_same_coordinate
    rp (fun y hy=>(wide hy).1) (fun y hy=>(wide hy).2.1) (fun y hy=>(wide hy).2.2)
  refine ⟨V ∘ π,A,?_,?_⟩
  · change AnalyticAt ℂ A (V (π z));rwa [zero]
  filter_upwards [(smooth z hz).continuousAt.tendsto info,agree,op.mem_nhds hz] with x ix ax hx
  have ss:=smooth x hx
  refine ⟨ix.1.comp x ss,?_,?_⟩
  · rw [ax];exact ix.2.1.comp x ((ss.differentiableAt (by simp)).hasFDerivAt)
  · change upwardDominantGauss (p x)=A (V (π x))
    rw [ax];exact ix.2.2
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.upwardDominantGauss_norm_le_half_slope
#print axioms TwoAxisHelicoid.Paper.upwardDominantGauss_changes_by_at_most_the_physical_slope_difference
#print axioms TwoAxisHelicoid.Paper.a_convex_window_of_actual_small_slope_cartesian_minimal_graphs_has_a_global_dominant_coordinate_with_the_true_finite_gauss_holomorphic_in_that_same_coordinate
