import TwoAxisHelicoid.PaperEveryStraightTruePlaneSegmentOverAMaterialSeedInATransverseBufferLiftsWithQuantitativeOriginalHeightControl
import TwoAxisHelicoid.PaperTheTrueNormalFiberUnderTheUpperSheetOfANearlyNormalOriginalChordInjectsIntoTheInteriorMaterialHitsOnTheActualSlantedChord
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace unitInterval
theorem every_nearly_normal_original_chord_with_a_transverse_physical_buffer_at_both_ends_bounds_the_entire_true_normal_rank_under_its_actual_return
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){a:ℝ}(ap:0<a)
    {n:E3}(unit:‖n‖=1){Ω:Set E3}(op:IsOpen Ω)(conv:Convex ℝ Ω){p q:s.carrier}{r:ℝ}(rp:0<r)
    {x y:E3}{b e:ℝ}(level:inner ℝ x n=inner ℝ y n)(short:dist x y<r)(tilt:8*dist x y<e-b):
    let X:=fun w:s.carrier=>a • coordinateToEuclidean (s.position w)
    let A:=fun t:unitInterval=>x+t.val • (y-x)
    X p=x+b • n → X q=y+e • n → closedBall (X p) (4*r)⊆Ω → closedBall (X q) (4*r)⊆Ω →
    (∀w:s.carrier,X w∈Ω → 1/2≤|inner ℝ n (N (coordinateToEuclidean (s.position w)))|) →
    ∃v:C(unitInterval,ℝ),v 1=e ∧ b<v 0 ∧ (∀t,A t+v t • n∈Ω∩range X) ∧
      Nonempty ({h:ℝ|b<h ∧ h<v 0 ∧ x+h • n∈range X} ↪
        {t:unitInterval|0<t ∧ t<1 ∧ X p+t.val • (X q-X p)∈range X}):=by
  intro X A start finish low high angle
  have rshort:dist y x<r:=by rwa [dist_comm]
  obtain ⟨u,u₀,hu,_⟩:=every_short_straight_segment_above_a_buffered_transverse_material_seed_lifts_to_an_actual_track_with_a_controlled_true_normal_height s normal ap unit op rp level short start low angle
  obtain ⟨w,w₀,hw,_⟩:=every_short_straight_segment_above_a_buffered_transverse_material_seed_lifts_to_an_actual_track_with_a_controlled_true_normal_height s normal ap unit op rp level.symm rshort finish high angle
  let v:C(unitInterval,ℝ):=⟨fun t=>w (unitInterval.symm t),w.continuous.comp unitInterval.continuous_symm⟩
  have v₁:v 1=e:=by change w (unitInterval.symm 1)=e;rw [unitInterval.symm_one,w₀]
  have hv(t:unitInterval):A t+v t • n∈Ω∩range X:=by
    have rev:y+(unitInterval.symm t).val • (x-y)=A t:=by change y+(1-t.val) • (x-y)=x+t.val • (y-x);module
    simpa only [v,ContinuousMap.coe_mk,rev] using hw (unitInterval.symm t)
  have interior(t:unitInterval)(h:ℝ)(inGap:h∈uIcc (u t) (v t)):A t+h • n∈Ω:=by
    rw [←segment_eq_uIcc] at inGap
    obtain ⟨α,β,pa,pb,total,weight⟩:=inGap
    change α*u t+β*v t=h at weight
    have combo:=conv (hu t).1 (hv t).1 pa pb total
    change α • (A t+u t • n)+β • (A t+v t • n)∈Ω at combo
    have mix:α • (A t+u t • n)+β • (A t+v t • n)=(α+β) • A t+(α*u t+β*v t) • n:=by module
    rwa [mix,total,one_smul,weight] at combo
  have sep:8*dist x y<v 1-u 0:=by rwa [v₁,u₀]
  obtain ⟨ord,inj⟩:=between_two_transverse_original_sheets_a_nearly_normal_physical_chord_bounds_the_complete_true_normal_fiber_rank_below_its_upper_sheet s normal ap unit level u v
    (fun t=>(hu t).2) (fun t=>(hv t).2) (fun t h hg w eq=>angle w (by change X w=A t+h • n at eq;rw [eq];exact interior t h hg)) sep
  refine ⟨v,v₁,u₀ ▸ ord 0,hv,?_⟩
  rwa [u₀,v₁,←start,←finish] at inj
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_nearly_normal_original_chord_with_a_transverse_physical_buffer_at_both_ends_bounds_the_entire_true_normal_rank_under_its_actual_return
