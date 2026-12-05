import TwoAxisHelicoid.PaperEveryActualLowMaterialSeedOnAnyPrescribedRayOfEverySmallCircleAboutASpecifiedNonzeroSingularityHasTheSamePositiveOneTurnRankAndALengthControlledReturnInAnyPrescribedThinSlab
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace
open scoped Topology RealInnerProductSpace unitInterval
def HasBasedMaterialMonodromyAtRealRay (s:PaperSurface)(N:E3→E3)(a:ℕ→ℝ)(l:Ultrafilter ℕ)(z:E3){m:E3}(unit:‖m‖=1)(r e:ℝ)(j:ℕ):Prop:=
  let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
  let P:=concentrationPlaneProjection unit
  let J:=concentrationPlaneInclusion unit
  let H:=fun i (p:s.carrier)=>inner ℝ (X i p) m
  let π:=fun x:E3=>x-inner ℝ x m • m
  let E:=fun i (p q:s.carrier)=>{h:ℝ|h∈Ioo (H i p) (H i q) ∧ π (X i p)+h • m∈range (X i)}
  ∃h>0,∀ᶠ i in (l:Filter ℕ),∀p:s.carrier,∀v:ℝ,|v|<h → X i p=z+J (r • orientationRay ((0:ℝ):OrientationCircle))+v • m →
    ∃b:C(unitInterval,s.carrier),b 0=p ∧
      (∀t:unitInterval,P (X i (b t))=P z+r • orientationRay ((e*t.val:ℝ):OrientationCircle) ∧ inner ℝ m (N (coordinateToEuclidean (s.position (b t))))≠0) ∧
      H i p<H i (b 1) ∧ Nat.card (E i p (b 1))=j
theorem the_uniform_positive_low_seed_turns_on_every_ray_of_one_true_radius_supply_the_single_based_material_monodromy_datum_on_its_real_ray
    (s:PaperSurface)(N:E3→E3)(a:ℕ→ℝ)(l:Ultrafilter ℕ)(z:E3){m:E3}(unit:‖m‖=1)(c r e:ℝ)(j:ℕ):
    let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    let P:=concentrationPlaneProjection unit
    let J:=concentrationPlaneInclusion unit
    let π:=fun x:E3=>x-inner ℝ x m • m
    let E:=fun i (p q:s.carrier)=>{h:ℝ|h∈Ioo (inner ℝ (X i p) m) (inner ℝ (X i q) m) ∧ π (X i p)+h • m∈range (X i)}
    (∀β:ℝ,∀ε>0,∃h>0,∀ᶠ i in (l:Filter ℕ),∀p:s.carrier,∀v:ℝ,|v|<h →
        X i p=z+J (r • orientationRay (β:OrientationCircle))+v • m →
        ∃b:C(unitInterval,s.carrier),b 0=p ∧ (∀t:unitInterval,
          P (X i (b t))=P z+r • orientationRay ((β+e*t.val:ℝ):OrientationCircle) ∧
          |inner ℝ (X i (b t)) m-c|<ε ∧ 1/2≤|inner ℝ m (N (coordinateToEuclidean (s.position (b t))))|) ∧
          inner ℝ (X i p) m < inner ℝ (X i (b 1)) m ∧ (E i p (b 1)).Finite ∧ Nat.card (E i p (b 1))=j ∧
          (∀u t:unitInterval,dist (X i (b u)) (X i (b t))≤(8*Real.pi*r)*dist u t) ∧
          eVariationOn (fun t=>X i (b t)) univ≤ENNReal.ofReal (8*Real.pi*r)) → HasBasedMaterialMonodromyAtRealRay s N a l z unit r e j:=by
  intro X P J π E all
  obtain ⟨h,hp,F⟩:=all 0 1 (by norm_num)
  refine ⟨h,hp,?_⟩
  filter_upwards [F] with i law
  intro p v hv hit
  obtain ⟨b,seed,track,rise,_,card,_,_⟩:=law p v hv hit
  exact ⟨b,seed,fun t=>⟨by simpa only [zero_add] using (track t).1,abs_pos.mp ((by norm_num : 0<(1/2:ℝ)).trans_le (track t).2.2)⟩,rise,card⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_uniform_positive_low_seed_turns_on_every_ray_of_one_true_radius_supply_the_single_based_material_monodromy_datum_on_its_real_ray
