import TwoAxisHelicoid.PaperArbitrarilyThinOriginalProportionalShellsEvenWithMovingAffinePlanesForceThePrescribedConformalFilling
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace Manifold ContDiff
/-- Failure of the prescribed filling forces a positive linear width on
every sufficiently distant ring simultaneously against all affine planes. -/
theorem failure_of_the_prescribed_filling_forces_uniform_three_dimensional_width_in_every_large_original_proportional_ring
    (s:PaperSurface){M:Set E3}(hs:s.image=M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {T:ChartedSpace ℂ M}(hT:IsComplexStructureOf M N T)
    (no:letI:=T
      ¬∃W:ChartedSpace ℂ (OnePoint M),letI:=W
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M)):
    let X:=coordinateToEuclidean ∘ s.position
    ∃δ>0,∃B>0,∀R≥B,∀v:E3,‖v‖=1→∀c:ℝ,∃p:s.carrier,
      R/3<‖X p‖ ∧ ‖X p‖<3*R ∧ δ*R< |inner ℝ (X p) v-c|:=by
  intro X
  have obs:¬∀ε>0,∀η>0,∃a:ℝ,0<a ∧ a<η ∧ ∃v:E3,‖v‖=1 ∧ ∃c:ℝ,∀p:s.carrier,
      1/3<‖a • X p‖→‖a • X p‖<3→|inner ℝ (a • X p) v-c|≤ε:=by
    intro thin
    exact no (paper_construction_2_9_part_2_from_arbitrarily_thin_proportional_original_shells_about_moving_affine_planes s hs normal hT thin)
  push Not at obs
  obtain ⟨δ,dp,η,ep,fail⟩:=obs
  refine ⟨δ,dp,η⁻¹+1,by positivity,?_⟩
  intro R big v unit c
  have rp:0<R:=(show 0<η⁻¹+1 by positivity).trans_le big
  have ap:=inv_pos.mpr rp
  have small:R⁻¹<η:=(inv_lt_comm₀ rp ep).mpr (by linarith)
  obtain ⟨p,low,high,off⟩:=fail R⁻¹ ap small v unit (R⁻¹*c)
  rw [norm_smul,Real.norm_of_nonneg ap.le,←div_eq_inv_mul] at low high
  rw [real_inner_smul_left,←mul_sub,abs_mul,abs_of_pos ap,←div_eq_inv_mul] at off
  exact ⟨p,by linarith only [(lt_div_iff₀ rp).mp low],(div_lt_iff₀ rp).mp high,(lt_div_iff₀ rp).mp off⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.failure_of_the_prescribed_filling_forces_uniform_three_dimensional_width_in_every_large_original_proportional_ring
