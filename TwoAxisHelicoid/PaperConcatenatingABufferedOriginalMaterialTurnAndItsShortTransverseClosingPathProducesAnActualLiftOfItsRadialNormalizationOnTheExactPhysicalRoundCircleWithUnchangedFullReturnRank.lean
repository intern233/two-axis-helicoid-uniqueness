import TwoAxisHelicoid.PaperAnyPositiveFullMaterialReturnInAThinAnnularTubeWithTransverseBuffersHasAnActualLiftOnTheExactTrueRoundCircleWithPreciselyTheSameFiniteOpenRank
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace
open scoped Topology RealInnerProductSpace unitInterval
theorem a_buffered_original_material_turn_and_its_short_closing_arc_have_an_actual_radially_normalized_lift_on_the_exact_physical_round_circle_preserving_the_positive_full_open_fiber_rank
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){a:ℝ}(ap:0<a)
    {m:E3}(unit:‖m‖=1)(c:ℂ){r b:ℝ}(bp:0<b)(room:b<r){p q e:s.carrier}(raw:Path p q)(closing:Path q e):
    let X:=fun w:s.carrier=>a • coordinateToEuclidean (s.position w)
    let P:=concentrationPlaneProjection unit
    let H:=fun w:s.carrier=>inner ℝ (X w) m
    let E:=fun u v:s.carrier=>{h:ℝ|h∈Ioo (H u) (H v) ∧ concentrationPlaneInclusion unit (P (X u))+h • m∈range X}
    P (X e)=P (X p) → H p<H e → dist (X q) (X p)≤b/4 →
    (∀t:unitInterval,|dist (P (X (raw t))) c-r|≤b/4) →
    (∀t:unitInterval,dist (X (closing t)) (X q)≤b/16) →
    (∀t:unitInterval,∀v:s.carrier,dist (X v) (X (raw t))≤8*b → 1/2≤|inner ℝ m (N (coordinateToEuclidean (s.position v)))|) →
    let ω:=raw.trans closing
    ∃κ:C(unitInterval,s.carrier),P (X (κ 1))=P (X (κ 0)) ∧
      (∀t:unitInterval,let z:=P (X (ω t))-c
        P (X (κ t))=c+(r/‖z‖) • z ∧ dist (P (X (κ t))) c=r ∧ dist (X (κ t)) (X (ω t))<5*(b/2)) ∧
      H (κ 0)<H (κ 1) ∧ (E p e).Finite ∧ (E (κ 0) (κ 1)).Finite ∧ Nat.card (E p e)=Nat.card (E (κ 0) (κ 1)):=by
  intro X P H E loop up small thin short angle ω
  have oq:dist (X e) (X q)≤b/16:=by simpa only [closing.target] using short 1
  have ep:dist (X e) (X p)≤b/2:=by linarith only [dist_triangle (X e) (X q) (X p),oq,small,bp]
  have atQ:|dist (P (X q)) c-r|≤b/4:=by simpa only [raw.target] using thin 1
  have projected(t:unitInterval):dist (P (X (closing t))) (P (X q))≤b/16:=by
    rw [dist_eq_norm,←P.map_sub]
    have z:=short t
    rw [dist_eq_norm] at z
    exact ((concentrationPlaneProjection_properties unit).2.2.1 _).trans z
  have pieces(t:unitInterval):ω t∈Set.range raw ∪ Set.range closing:=Path.trans_range raw closing ▸ (show ω t∈Set.range ω from ⟨t,rfl⟩)
  have ring(t:unitInterval):|dist (P (X (ω t))) c-r|<b/2:=by
    obtain ⟨s,eq⟩|⟨s,eq⟩:=pieces t
    · rw [←eq];exact (thin s).trans_lt (by linarith)
    · rw [←eq]
      have hi:=dist_triangle (P (X (closing s))) (P (X q)) c
      have low:=dist_triangle (P (X q)) (P (X (closing s))) c
      rw [dist_comm (P (X q)) (P (X (closing s)))] at low
      exact abs_lt.mpr ⟨by linarith only [low,projected s,(abs_le.mp atQ).1,bp],by linarith only [hi,projected s,(abs_le.mp atQ).2,bp]⟩
  have normalCap(t:unitInterval)(v:s.carrier)(near:dist (X v) (X (ω t))≤8*(b/2)):
      1/2≤|inner ℝ m (N (coordinateToEuclidean (s.position v)))|:=by
    obtain ⟨s,eq⟩|⟨s,eq⟩:=pieces t
    · exact angle s v (by rw [eq];linarith only [near,bp])
    · apply angle 1 v
      rw [raw.target]
      rw [←eq] at near
      linarith only [dist_triangle (X v) (X (closing s)) (X q),near,short s,bp]
  have closeEnd:P (X (ω 1))=P (X (ω 0)):=by rwa [ω.target,ω.source]
  have above:H (ω 0)<H (ω 1):=by rwa [ω.target,ω.source]
  have gap:dist (X (ω 1)) (X (ω 0))≤b/2:=by rwa [ω.target,ω.source]
  have result:=radially_normalizing_a_buffered_original_material_loop_in_a_thin_true_annulus_produces_an_actual_lift_on_the_exact_round_circle_with_the_same_positive_full_fiber_rank s normal ap unit c (half_pos bp) ((half_lt_self bp).trans room) ω.toContinuousMap closeEnd above gap ring normalCap
  obtain ⟨κ,cl,data,hi,old,new,count⟩:=result
  change (E (ω 0) (ω 1)).Finite at old
  change Nat.card (E (ω 0) (ω 1))=Nat.card (E (κ 0) (κ 1)) at count
  rw [ω.source,ω.target] at old count
  exact ⟨κ,cl,data,hi,old,new,count⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_buffered_original_material_turn_and_its_short_closing_arc_have_an_actual_radially_normalized_lift_on_the_exact_physical_round_circle_preserving_the_positive_full_open_fiber_rank
