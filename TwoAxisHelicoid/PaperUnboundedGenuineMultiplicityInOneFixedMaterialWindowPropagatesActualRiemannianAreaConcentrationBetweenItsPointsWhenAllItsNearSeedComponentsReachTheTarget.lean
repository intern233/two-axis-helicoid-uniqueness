import TwoAxisHelicoid.PaperLargeAreaManyComponents
import TwoAxisHelicoid.PaperDisjointPhysicalComponentMass
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology MeasureTheory
open scoped ENNReal
/-- A single fixed material window suffices to propagate mass blowup whenever
its source components have a uniform upper mass bound, and the target's smaller
components have a positive lower bound. All components are actual indexwise ones. -/
theorem true_area_concentration_propagates_between_two_points_via_their_actual_connected_material_components_inside_a_single_fixed_window
    {M E ι:Type*}[TopologicalSpace M][LocallyConnectedSpace M][MeasurableSpace M][OpensMeasurableSpace M]
    [MetricSpace E](μ:Measure M)(k:ι→ℝ≥0∞)(Z:ι→M→E)(cz:∀i,Continuous (Z i))
    (l:Filter ι){x y:E}{R:ℝ}(rp:0<R)(inside:dist y x<R)
    (upper:∃d>0,∃B:ℝ≥0∞,B<⊤ ∧ ∀ᶠ i in l,∀p:M,dist (Z i p) x<d →
      k i*μ (connectedComponentIn (Z i ⁻¹' ball x R) p)≤B)
    (reach:∀ε>0,∃η>0,∀ᶠ i in l,∀p:M,dist (Z i p) x<η →
      ∃q∈connectedComponentIn (Z i ⁻¹' ball x R) p,dist (Z i q) y<ε)
    (lower:∀ε>0,∃r>0,2*r<ε ∧ ∃b:ℝ≥0∞,0<b ∧ ∀ᶠ i in l,∀q:M,dist (Z i q) y<r →
      b≤k i*μ (connectedComponentIn (Z i ⁻¹' ball y (2*r)) q)):
    x∈areaConcentrationSet (fun i U=>k i*μ (Z i ⁻¹' U)) l →
      y∈areaConcentrationSet (fun i U=>k i*μ (Z i ⁻¹' U)) l := by
  classical
  intro conc U near
  obtain ⟨e,ep,sub⟩:=Metric.mem_nhds_iff.mp near
  obtain ⟨d,dp,B,Bf,bound⟩:=upper
  obtain ⟨r,re,rs,b,bp,pos⟩:=lower (min e (R-dist y x)) (lt_min ep (sub_pos.mpr inside))
  obtain ⟨η,he,send⟩:=reach r re
  let h:=min η (min d R)
  have hp:0<h:=lt_min he (lt_min dp rp)
  have mass:=conc (ball x h) (ball_mem_nhds x hp)
  have grow:Tendsto (fun k:ℕ=>(k:ℝ≥0∞)*b) atTop (𝓝 ⊤):=by
    simpa only [ENNReal.top_mul bp.ne'] using (ENNReal.Tendsto.mul_const (b:=b) ENNReal.tendsto_nat_nhds_top (Or.inl (by simp)))
  apply ENNReal.tendsto_nhds_top
  intro m
  obtain ⟨n,big⟩:=(grow.eventually (Ioi_mem_nhds (by simp:(m:ℝ≥0∞)<⊤))).exists
  have Bsmall:(n:ℝ≥0∞)*B<⊤:=ENNReal.mul_lt_top (by simp) Bf
  filter_upwards [bound,send,pos,mass.eventually (Ioi_mem_nhds Bsmall)] with i bd go fee high
  let V:=Z i ⁻¹' ball x R
  let A:=Z i ⁻¹' ball y (2*r)
  have av:A⊆V:=by
    intro z hz
    exact mem_ball.mpr ((dist_triangle (Z i z) y x).trans_lt (by
      have e1:=mem_ball.mp hz
      have e2:=rs.trans_le (min_le_right _ _)
      linarith only [e1,e2]))
  have up:Z i ⁻¹' ball x h⊆V:=preimage_mono (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨D,count,real⟩:=many_real_components_of_large_weighted_area μ up
    (fun p near=>bd p ((mem_ball.mp near).trans_le ((min_le_right _ _).trans (min_le_left _ _)))) n high
  choose p start val using fun j:D=>real j j.property
  choose t hit close using fun j:D=>go (p j) ((mem_ball.mp (start j)).trans_le (min_le_left _ _))
  have along(j:D):connectedComponentIn V (t j)=j.val:=(connectedComponentIn_eq (hit j)).symm.trans (val j).symm
  have sep(j k:D)(same:t k∈connectedComponentIn A (t j)):j=k:=by
    apply Subtype.ext
    exact (along j).symm.trans ((connectedComponentIn_eq (connectedComponentIn_mono _ av same)).trans (along k))
  have full:=finite_separate_components_force_area μ (k i) b A (isOpen_ball.preimage (cz i)) t
    (fun j=>show dist (Z i (t j)) y<2*r from (close j).trans (by linarith)) sep (fun j=>fee (t j) (close j))
  rw [Fintype.card_coe,count] at full
  exact big.trans_le (full.trans (mul_le_mul_of_nonneg_left (measure_mono (preimage_mono ((ball_subset_ball (rs.trans_le (min_le_left _ _)).le).trans sub))) bot_le))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.true_area_concentration_propagates_between_two_points_via_their_actual_connected_material_components_inside_a_single_fixed_window
