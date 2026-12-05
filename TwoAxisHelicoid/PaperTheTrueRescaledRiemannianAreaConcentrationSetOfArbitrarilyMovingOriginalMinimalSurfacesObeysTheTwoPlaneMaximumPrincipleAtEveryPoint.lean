import TwoAxisHelicoid.PaperThePositiveTwoPlaneHessianTraceOnAnyBallInAMovingCenteredOriginalSurfaceIsPaidForByTheTrueAreaOfTheCompactSetWhereTheTestCanHaveNegativeTrace
import TwoAxisHelicoid.PaperALocalizedCompactTwoPlaneBarrierForAClosedSpatialSetCanBeConstructedWithoutAnyPreferredOrigin
import TwoAxisHelicoid.PaperNormalizedAreaConcentration
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter MeasureTheory Metric Topology InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace ENNReal
/-- The physical area concentration set of the entire surfaces has the
upper two-plane maximum principle at every point under arbitrary moving
translations, arbitrary positive scales, and on the chosen ultrafilter. -/
theorem PaperSurface.the_actual_area_concentration_set_of_arbitrary_moving_centered_rescalings_has_no_strict_two_plane_maximum_anywhere
    {ι:Type*}(s:PaperSurface)(l:Ultrafilter ι)(a:ι→ℝ)(ap:∀i,0<a i)(v:ι→E3):
    let Z:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)-v i
    let m:=fun i (U:Set E3)=>(ENNReal.ofReal (a i))^2*s.physicalRiemannianArea ((Z i) ⁻¹' U)
    let C:=areaConcentrationSet m (l:Filter ι)
    ∀x∈C,¬HasStrictTwoPlaneMaximum C x := by
  intro Z m C x hit contact
  obtain ⟨ψ,smooth,compact,K,ck,dis,U,op,inside,c,cp,high,outside⟩:=a_strict_two_plane_contact_has_a_compact_ambient_test_at_every_point_independently_of_any_chosen_origin (areaConcentrationSet_closed m (l:Filter ι)) contact
  obtain ⟨r,rp,bU⟩:=Metric.mem_nhds_iff.mp (op.mem_nhds inside)
  obtain ⟨B,Bf,control⟩:=s.stationarity_in_every_recentered_original_window_pays_for_the_true_area_of_a_positive_trace_ball_with_the_area_of_the_negative_trace_compact_set ψ smooth compact K ck x cp (fun y hy=>high y (bU hy)) outside
  have bd(i:ι):m i (ball x r)≤B*m i K:=by
    have eq:=control (a i) (ap i) (v i)
    change (ENNReal.ofReal (a i))^2*_≤B*((ENNReal.ofReal (a i))^2*_)
    rw [mul_left_comm B]
    exact mul_le_mul_of_nonneg_left eq bot_le
  have large:Tendsto (fun i=>m i K) (l:Filter ι) (𝓝 ⊤):=by
    by_contra bad
    simp only [ENNReal.tendsto_nhds_top_iff_nat,not_forall] at bad
    obtain ⟨N,small⟩:=bad
    have even:∀ᶠ i in (l:Filter ι),m i K≤N:=by
      apply (Ultrafilter.frequently_iff_eventually (f:=l)).mp
      simpa only [Filter.Frequently,not_le] using small
    have inf:=hit (ball x r) (ball_mem_nhds x rp)
    have fin:B*(N:ℝ≥0∞)<⊤:=ENNReal.mul_lt_top Bf.lt_top (by simp)
    obtain ⟨i,upper,lower⟩:=(even.and (inf.eventually (Ioi_mem_nhds fin))).exists
    exact lower.not_ge ((bd i).trans (mul_le_mul_of_nonneg_left upper bot_le))
  obtain ⟨z,inK,inC⟩:=compact_unbounded_mass_meets_concentration_set m (fun i=>by simp [m]) (fun i A B inc=>mul_le_mul_of_nonneg_left (measure_mono (preimage_mono inc)) bot_le) (fun i A B=>by
    dsimp only [m]
    rw [preimage_union,←mul_add]
    exact mul_le_mul_of_nonneg_left (measure_union_le _ _) bot_le) l ck large
  exact Set.disjoint_left.mp dis inK inC
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.PaperSurface.the_actual_area_concentration_set_of_arbitrary_moving_centered_rescalings_has_no_strict_two_plane_maximum_anywhere
