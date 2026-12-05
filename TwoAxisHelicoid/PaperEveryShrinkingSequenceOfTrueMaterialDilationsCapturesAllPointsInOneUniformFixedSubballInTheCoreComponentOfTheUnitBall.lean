import TwoAxisHelicoid.PaperOnEveryUnmarkedOriginalEmbeddedMinimalPuncturedTorusTheGenuineFirstMergerAlternativeIsImpossibleAndEveryFixedCoreCapturesAFixedFractionOfEveryLargeMaterialBall
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology
theorem the_original_core_component_of_the_unit_ball_contains_every_sample_in_a_single_uniform_subball_at_all_sufficiently_small_scales
    (s:PaperSurface)(core:s.carrier){a:ℕ→ℝ}(ap:∀i,0<a i)(sh:Tendsto a atTop (𝓝 0)):
    let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    ∃ε>0,∀ᶠ i in atTop,core∈connectedComponentIn ((X i) ⁻¹' ball 0 1) core ∧
      ∀q:s.carrier,‖X i q‖<ε → q∈connectedComponentIn ((X i) ⁻¹' ball 0 1) core:=by
  intro X
  let Y:=coordinateToEuclidean ∘ s.position
  obtain ⟨ε,ep,B,_,all⟩:=(on_every_unmarked_original_embedded_minimal_punctured_torus_all_first_mergers_are_impossible_and_every_fixed_core_captures_a_uniform_fraction_of_every_large_material_ball s core).2.1
  have sb:Tendsto (fun i=>a i*B) atTop (𝓝 0):=by simpa using sh.mul_const B
  have sc:Tendsto (fun i=>a i*‖Y core‖) atTop (𝓝 0):=by simpa using sh.mul_const ‖Y core‖
  refine ⟨ε,ep,?_⟩
  filter_upwards [(tendsto_order.mp sb).2 1 zero_lt_one,(tendsto_order.mp sc).2 1 zero_lt_one] with i cap base
  have norms(q:s.carrier):‖X i q‖=a i*‖Y q‖:=by
    change ‖a i • Y q‖=_
    rw [norm_smul,Real.norm_of_nonneg (ap i).le]
  have sets:(X i) ⁻¹' ball 0 1=Y ⁻¹' ball 0 (1/a i):=by
    ext q
    change X i q∈ball 0 1 ↔ Y q∈ball 0 (1/a i)
    rw [mem_ball_zero_iff,mem_ball_zero_iff,norms,lt_div_iff₀ (ap i),mul_comm]
  refine ⟨mem_connectedComponentIn (show X i core∈ball 0 1 from mem_ball_zero_iff.mpr ((norms core).trans_lt base)),?_⟩
  intro q near
  rw [sets]
  apply all (1/a i) ((le_div_iff₀ (ap i)).mpr (by linarith only [cap])) q
  rw [mul_one_div,lt_div_iff₀ (ap i),mul_comm,←norms]
  exact near
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_original_core_component_of_the_unit_ball_contains_every_sample_in_a_single_uniform_subball_at_all_sufficiently_small_scales
