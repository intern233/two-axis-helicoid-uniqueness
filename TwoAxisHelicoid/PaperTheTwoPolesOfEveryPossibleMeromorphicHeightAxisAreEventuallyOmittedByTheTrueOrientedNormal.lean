import TwoAxisHelicoid.PaperEveryPossibleMeromorphicHeightAxisHasAPoleOfOrderAtLeastTwoInEveryUnmarkedEndChart
import TwoAxisHelicoid.PaperOmissionOfOneNorthPolarCapMakesTheHorizontalMinusNullCoefficientUniformlyDominatePhysicalSpeed
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Function Filter Metric Topology
open scoped Topology Manifold ContDiff RealInnerProductSpace

/-- A genuine normal in either polar direction is an actual zero of the
physical height coefficient in that direction. -/
theorem the_actual_directional_height_coefficient_vanishes_at_either_true_normal_pole
    {M:Set E3} (raw:IsEmbeddedMinimalPuncturedTorus M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S):
    letI:=S
    ∀ e∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M,∀ z∈e.target,∀ n:E3,
      N (e.symm z:E3)=n ∨ N (e.symm z:E3)= -n → paperChartDirectionalHeight N e n z=0 := by
  let _:=S
  let _:=hS.1
  intro e he z hz n pole
  let Y:ℂ→Fin 3→ℝ:=(fun q:M=>WithLp.ofLp (q:E3)) ∘ e.symm
  let X:ℂ→E3:=fun w=>(e.symm w:E3)
  have charts:∀ d∈atlas ℂ M,HarmonicImmersionChart (fun x:M=>WithLp.ofLp (x:E3)) d := by
    intro d hd w hw
    obtain ⟨reg,harm⟩:=paper_induced_atlas_harmonic raw hS normal.continuous normal.unit d hd
    exact ⟨fun j=>(harm w hw).1.comp_CLM (ContinuousLinearMap.proj j),(harm w hw).2,(reg w hw).2⟩
  obtain ⟨harm,_,_⟩:=harmonic_immersion_chart_maximal charts he z hz
  have sm:AnalyticAt ℝ Y z:=analyticAt_pi_iff.mpr fun j=>_root_.HarmonicAt.analyticAt (harm j)
  have hx:DifferentiableAt ℝ X z:=coordinateToEuclidean.differentiableAt.comp z sm.differentiableAt
  have ortho:=normal.perpendicular X z _ hx.hasFDerivAt (.of_forall fun w=>(e.symm w).property)
  have perp (v:ℂ):inner ℝ (fderiv ℝ X z v) n=0:=by
    have h:=ortho v
    change inner ℝ (fderiv ℝ X z v) (N (e.symm z:E3))=0 at h
    rcases pole with pos|neg
    · rwa [pos] at h
    · simpa only [neg,inner_neg_right,neg_eq_zero] using h
  have cross:cross3 (N (e.symm z:E3)) (fderiv ℝ X z 1)=fderiv ℝ X z I:=by
    simpa only [mul_one] using paper_maximal_chart_tangent hS normal.unit e he z hz 1
  change (inner ℝ (fderiv ℝ X z 1) n:ℂ)-I*(inner ℝ (cross3 (N (e.symm z:E3)) (fderiv ℝ X z 1)) n:ℂ)=0
  rw [cross,perp 1,perp I]
  simp

/-- A meromorphic physical height in any unit direction suffices to
eliminate eventual exact hits of both normal poles on the original end. -/
theorem both_oriented_normal_poles_of_any_meromorphic_physical_height_direction_are_eventually_omitted
    {M:Set E3} (raw:IsEmbeddedMinimalPuncturedTorus M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S):
    letI:=S
    ∀ E:PuncturedComplexEnd M,E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
    ∀ n:E3,‖n‖=1 → MeromorphicAt (paperChartDirectionalHeight N E.coord n) 0 →
      ∀ᶠ p:M in cocompact M,N (p:E3)≠n ∧ N (p:E3)≠ -n := by
  let _:=S
  let _:=hS.1
  intro E he n unit mer
  have nz:n≠0:=by intro eq;rw [eq,norm_zero] at unit;norm_num at unit
  obtain ⟨d,_,charts⟩:=every_possible_meromorphic_height_axis_has_a_true_pole_and_is_unique_across_all_actual_end_charts raw normal hS E he n nz mer
  have hn:∀ᶠ z in 𝓝[≠] (0:ℂ),paperChartDirectionalHeight N E.coord n z≠0:=
    (meromorphicOrderAt_ne_top_iff_eventually_ne_zero mer).mp (by rw [(charts E he).2.1];exact WithTop.coe_ne_top)
  have target:E.coord.target∈𝓝[≠] (0:ℂ):=by
    rw [E.target_eq]
    exact inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ E.radius_pos)) self_mem_nhdsWithin
  have tail:∀ᶠ z in 𝓝[≠] (0:ℂ),N (E.coord.symm z:E3)≠n ∧ N (E.coord.symm z:E3)≠ -n:=by
    filter_upwards [target,hn] with z hz h
    exact not_or.mp fun pole=>h (the_actual_directional_height_coefficient_vanishes_at_either_true_normal_pole raw normal hS E.coord he z hz n pole)
  have src:E.coord.source∈cocompact M:=by simpa only [compl_compl] using E.compact_core.compl_mem_cocompact
  filter_upwards [src,E.to_punctured_zero.eventually tail] with p hp h
  rwa [E.coord.left_inv hp] at h
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_actual_directional_height_coefficient_vanishes_at_either_true_normal_pole
#print axioms TwoAxisHelicoid.Paper.both_oriented_normal_poles_of_any_meromorphic_physical_height_direction_are_eventually_omitted
