import TwoAxisHelicoid.PaperConjugateLimitPatchDerivative
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric
open scoped Topology
/-- A continuous observation with the same value for either limiting normal
has one genuine limit even if the orientations change from sheet to sheet. -/
theorem tendsto_of_two_possible_limits_with_a_common_continuous_observation
    {ι X Y E:Type*}[PseudoMetricSpace X][PseudoMetricSpace Y][PseudoMetricSpace E]{l:Filter ι}
    {n:ι→X}{d:ι→Y}{x₁ x₂:X}{y:Y}{f:X×Y→E}
    (first:ContinuousAt f (x₁,y))(second:ContinuousAt f (x₂,y))(same:f (x₂,y)=f (x₁,y))
    (sg:∀ε>0,∀ᶠ k in l,dist (n k) x₁<ε ∨ dist (n k) x₂<ε)
    (lim:Tendsto d l (𝓝 y)):
    Tendsto (fun k=>f (n k,d k)) l (𝓝 (f (x₁,y))):=by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  obtain ⟨r₁,rp₁,c₁⟩:=Metric.continuousAt_iff.mp first ε ep
  obtain ⟨r₂,rp₂,c₂⟩:=Metric.continuousAt_iff.mp second ε ep
  let r:=min r₁ r₂
  have rp:0<r:=lt_min rp₁ rp₂
  filter_upwards [sg r rp,Metric.tendsto_nhds.mp lim r rp] with k near dk
  rcases near with h|h
  · apply c₁;rw [Prod.dist_eq];exact (max_lt h dk).trans_le (min_le_left _ _)
  · rw [←same];apply c₂;rw [Prod.dist_eq];exact (max_lt h dk).trans_le (min_le_right _ _)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.tendsto_of_two_possible_limits_with_a_common_continuous_observation
