import TwoAxisHelicoid.PaperOneRegularPhysicalLiftForcesUniquenessOnTheEntireConnectedParameterSet
import TwoAxisHelicoid.PaperAContinuousTrueHalfTurnHeightWithNoZeroHasOneStrictSignOnItsEntireUnboundedRay
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- On a true transverse spatial ray, a different material lift has either
strictly positive or strictly negative height throughout its whole radial
interval. A lift meeting the zero-height line is that actual line everywhere. -/
theorem every_transverse_radial_material_lift_over_a_true_straight_ray_has_one_height_sign
    (s:PaperSurface)(N:s.carrier→E3)(nc:Continuous N)(unit:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    {m u:E3}(mu:‖m‖=1)(um:inner ℝ m u=0)(line:∀r:ℝ,r • u∈s.image)
    {B:ℝ}(g:C(Ici B,s.carrier))(reg:∀r,inner ℝ m (N (g r))≠0)
    (proj:∀r:Ici B,fixedNormalProjection m (coordinateToEuclidean (s.position (g r)))=(r:ℝ) • u):
    let X:=coordinateToEuclidean ∘ s.position
    (∀r:Ici B,X (g r)=(r:ℝ) • u) ∨ (∀r:Ici B,0< inner ℝ m (X (g r))) ∨ (∀r:Ici B,inner ℝ m (X (g r))<0):=by
  intro X
  choose p loc using line
  have xp(r:ℝ):X (p r)=r • u:=loc r
  have emb:IsEmbedding X:=surfaceCartesianEquiv.symm.toHomeomorph.isEmbedding.comp s.closedEmbedding.isEmbedding
  have cc:Continuous p:=emb.continuous_iff.mpr (by change Continuous (fun r:ℝ=>X (p r));simp only [xp];fun_prop)
  let b:C(Ici B,s.carrier):=⟨fun r=>p (r:ℝ),cc.comp continuous_subtype_val⟩
  have xb(r:Ici B):X (b r)=(r:ℝ) • u:=xp r
  by_cases meet:∃r:Ici B,inner ℝ m (X (g r))=0
  · obtain ⟨r,zero⟩:=meet
    have eq:g r=b r:=by
      apply emb.injective
      have pr:=proj r
      change fixedNormalProjection m (X (g r))=(r:ℝ) • u at pr
      rw [fixedNormalProjection_apply,projectedTangentVelocity,show inner ℝ (X (g r)) m=0 by rw [real_inner_comm];exact zero,zero_smul,sub_zero] at pr
      exact pr.trans (xb r).symm
    let _:PreconnectedSpace (Ici B):=isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ici
    have same:=a_transverse_material_lift_of_the_physical_projection_is_unique s N nc unit orth mu g b reg
      (fun t=>by
        change fixedNormalProjection m (X (g t))=fixedNormalProjection m (X (b t))
        rw [show fixedNormalProjection m (X (g t))=(t:ℝ) • u from proj t,xb,map_smul,fixedNormalProjection_apply,projectedTangentVelocity,
          show inner ℝ u m=0 by rw [real_inner_comm];exact um,zero_smul,sub_zero]) r eq
    exact Or.inl (fun t=>(congrArg X (same t)).trans (xb t))
  · refine Or.inr ?_
    let G:C(unitInterval×Ici B,s.carrier):=g.comp ⟨Prod.snd,continuous_snd⟩
    exact a_nonzero_true_material_half_turn_height_has_one_strict_sign_on_the_entire_ray s m G 0 (fun r hz=>meet ⟨r,hz⟩)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_transverse_radial_material_lift_over_a_true_straight_ray_has_one_height_sign
