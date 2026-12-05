import TwoAxisHelicoid.PaperAnyTwoOriginalMaterialLiftsOfTheSameTrueProjectionPathStartingAtTheSameActualPointAgreeProvidedTheirOwnNormalsRemainTransverse
import TwoAxisHelicoid.PaperEveryActualLowMaterialSeedOnAnyPrescribedRayOfEverySmallCircleAboutASpecifiedNonzeroSingularityHasTheSamePositiveOneTurnRankAndALengthControlledReturnInAnyPrescribedThinSlab
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace
open scoped Topology RealInnerProductSpace unitInterval
theorem one_transverse_counterclockwise_material_turn_identifies_both_the_signed_orientation_and_the_entire_return_rank_of_the_true_low_seed_monodromy_at_its_radius
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){a:ℝ}(ap:0<a)
    {m:E3}(unit:‖m‖=1)(w:ℂ)(r e:ℝ)(sign:e=1 ∨ e= -1)(j:ℕ)(g:C(unitInterval,s.carrier)):
    let X:=fun p:s.carrier=>a • coordinateToEuclidean (s.position p)
    let P:=concentrationPlaneProjection unit
    let ν:=fun p:s.carrier=>inner ℝ m (N (coordinateToEuclidean (s.position p)))
    let H:=fun p:s.carrier=>inner ℝ (X p) m
    let π:=fun x:E3=>x-inner ℝ x m • m
    let E:=fun p q:s.carrier=>{h:ℝ|h∈Ioo (H p) (H q) ∧ π (X p)+h • m∈range X}
    (∀t:unitInterval,P (X (g t))=w+r • orientationRay (t.val:OrientationCircle) ∧ ν (g t)≠0) →
    (∀p∈({g 0,g 1}:Set s.carrier),∃b:C(unitInterval,s.carrier),b 0=p ∧
      (∀t:unitInterval,P (X (b t))=w+r • orientationRay ((e*t.val:ℝ):OrientationCircle) ∧ ν (b t)≠0) ∧
      H p<H (b 1) ∧ Nat.card (E p (b 1))=j) →
    ((e=1 ∧ H (g 0)<H (g 1) ∧ Nat.card (E (g 0) (g 1))=j) ∨
      (e= -1 ∧ H (g 1)<H (g 0) ∧ Nat.card (E (g 1) (g 0))=j)):=by
  intro X P ν H π E data lifts
  rcases sign with rfl|rfl
  · obtain ⟨b,seed,eq,rise,number⟩:=lifts (g 0) (mem_insert _ _)
    have same:∀t:unitInterval,b t=g t:=two_true_transverse_original_material_lifts_of_the_same_projected_path_with_the_same_material_seed_coincide_at_every_parameter s normal ap unit b g seed
      (fun t=>by rw [(data t).1,(eq t).1,one_mul]) (fun t=>⟨(eq t).2,(data t).2⟩)
    rw [same] at rise number
    exact Or.inl ⟨rfl,rise,number⟩
  · obtain ⟨b,seed,eq,rise,number⟩:=lifts (g 1) (Or.inr rfl)
    let rev:C(unitInterval,s.carrier):=⟨fun t=>g (unitInterval.symm t),g.continuous.comp unitInterval.continuous_symm⟩
    have init:rev 0=g 1:=by simp [rev]
    have last:rev 1=g 0:=by simp [rev]
    have proj(t:unitInterval):P (X (rev t))=P (X (b t)):=by
      rw [(eq t).1]
      change P (X (g (unitInterval.symm t)))=_
      rw [(data _).1,neg_one_mul]
      congr 3
      change ((1-t.val:ℝ):OrientationCircle)=((-t.val:ℝ):OrientationCircle)
      rw [AddCircle.coe_sub,AddCircle.coe_neg,AddCircle.coe_period,zero_sub]
    have same:∀t:unitInterval,b t=rev t:=two_true_transverse_original_material_lifts_of_the_same_projected_path_with_the_same_material_seed_coincide_at_every_parameter s normal ap unit b rev (seed.trans init.symm) proj
      (fun t=>⟨(eq t).2,(data (unitInterval.symm t)).2⟩)
    rw [same,last] at rise number
    exact Or.inr ⟨rfl,rise,number⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_transverse_counterclockwise_material_turn_identifies_both_the_signed_orientation_and_the_entire_return_rank_of_the_true_low_seed_monodromy_at_its_radius
