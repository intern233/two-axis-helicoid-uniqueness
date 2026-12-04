import TwoAxisHelicoid.PaperSpinCylinderDeckDescent
import TwoAxisHelicoid.PaperSpinAnnulusLiftDiffeomorphism
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology
open scoped Topology ContDiff Manifold
local notation "R2" => ℝ × ℝ
local notation "I2" => 𝓘(ℝ,R2)

namespace SpinPositiveCircleCoordinate
variable (F:SpinPositiveCircleCoordinate)
theorem lift_commutes_deck (k:ℤ) (p:R2):
    F.liftedAnnulus (spinCylinderTranslate k p)=spinCylinderTranslate k (F.liftedAnnulus p):=
  Prod.ext ((F.blend p.2).lift_int_shift p.1 k) rfl

def annulusHomeomorph : SpinPhysicalCylinder ≃ₜ SpinPhysicalCylinder :=
  spinCylinderDescendHomeomorph F.liftedAnnulus.toHomeomorph F.lift_commutes_deck

theorem annulus_commutes_projection (p:R2):
    F.annulusHomeomorph (spinCylinderProjection p)=spinCylinderProjection (F.liftedAnnulus p):=
  spinCylinder_descend_projection _ F.lift_commutes_deck p

theorem annulus_preserves_height (p:SpinPhysicalCylinder):(F.annulusHomeomorph p).2=p.2:=by
  obtain ⟨q,rfl⟩:=spinCylinder_quotientMap.surjective p
  rw [F.annulus_commutes_projection]
  rfl

theorem annulus_fixed_lower (q:OrientationCircle) {r:ℝ} (hr:r≤0): F.annulusHomeomorph (q,r)=(q,r):=by
  obtain ⟨x,rfl⟩:=QuotientAddGroup.mk_surjective q
  change F.annulusHomeomorph (spinCylinderProjection (x,r))=spinCylinderProjection (x,r)
  rw [F.annulus_commutes_projection]
  exact congrArg spinCylinderProjection (Prod.ext (F.blend_zero hr x) rfl)

theorem annulus_extends_upper {h:OrientationCircle→OrientationCircle}
    (lifts:∀x,(F.angle x:OrientationCircle)=h (x:OrientationCircle)) (q:OrientationCircle) {r:ℝ} (hr:1≤r):
    F.annulusHomeomorph (q,r)=(h q,r):=by
  obtain ⟨x,rfl⟩:=QuotientAddGroup.mk_surjective q
  change F.annulusHomeomorph (spinCylinderProjection (x,r))=_
  rw [F.annulus_commutes_projection]
  refine Prod.ext ?_ rfl
  change (F.blendAngle r x:OrientationCircle)=_
  rw [F.blend_one hr,lifts]

end SpinPositiveCircleCoordinate

/-- Annular extension of any regular positively oriented smooth boundary
reparametrization. Smoothness of both directions is exhibited by a single
real diffeomorphic lift which commutes with the quotient. The map is exactly
the identity below the transition and the given reparametrization above. -/
theorem spin_positive_circle_extends_over_annulus (h:OrientationCircle≃ₜOrientationCircle)
    (degree:HasOrientationCircleDegree h 1) (smoothRegular:SpinCircleRegularRead h):
    ∃ (K:SpinPhysicalCylinder≃ₜSpinPhysicalCylinder) (L:R2 ≃ₘ^∞⟮I2,I2⟯ R2),
      (∀w,K (spinCylinderProjection w)=spinCylinderProjection (L w)) ∧
      (∀w,K.symm (spinCylinderProjection w)=spinCylinderProjection (L.symm w)) ∧
      (∀p,(K p).2=p.2) ∧
      (∀q r,r≤0→K (q,r)=(q,r)) ∧ (∀q r,1≤r→K (q,r)=(h q,r)) := by
  obtain ⟨f,sf,pos,lifts,step⟩:=spin_circle_regular_positive_lift h degree smoothRegular
  let F:SpinPositiveCircleCoordinate:=⟨f,sf,pos,step⟩
  refine ⟨F.annulusHomeomorph,F.liftedAnnulus,F.annulus_commutes_projection,?_,F.annulus_preserves_height,
    fun q _ hr=>F.annulus_fixed_lower q hr,fun q _ hr=>F.annulus_extends_upper lifts q hr⟩
  intro w
  apply F.annulusHomeomorph.injective
  rw [F.annulusHomeomorph.apply_symm_apply,F.annulus_commutes_projection,F.liftedAnnulus.apply_symm_apply]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_positive_circle_extends_over_annulus
