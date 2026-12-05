import TwoAxisHelicoid.PaperTheActualTransverseRayGeneratesInjectiveAngularStripsAvoidingZeroAtEveryNonzeroHalfTurn
import TwoAxisHelicoid.PaperAContinuousTrueHalfTurnHeightWithNoZeroHasOneStrictSignOnItsEntireUnboundedRay
import TwoAxisHelicoid.PaperOneRegularPhysicalLiftForcesUniquenessOnTheEntireConnectedParameterSet
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace unitInterval

/-- The genuine angular graph is the same material graph for every
small-slope estimate. Its height divided by the radius tends uniformly
to zero, including both angular boundary rays. -/
theorem one_and_the_same_genuine_original_angular_strip_has_uniformly_sublinear_height_and_strict_half_turn_boundary_signs
    (s:PaperSurface)(N:s.carrier→E3)(nc:Continuous N)(unit:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)(vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    {m:E3}(axis:m=e1 ∨ m=e3)(mu:‖m‖=1)
    (tilt:∀κ>0,∀ε>0,∃R>0,∀p:s.carrier,let y:=coordinateToEuclidean (s.position p)
      R≤‖y‖→κ≤‖‖y‖⁻¹ • y-inner ℝ (‖y‖⁻¹ • y) m • m‖→‖N p-m‖<ε ∨ ‖N p+m‖<ε):
    let X:=coordinateToEuclidean ∘ s.position
    ∃(u:E3)(P:E3→L[ℝ]ℂ),(∀r:ℝ,r • u∈s.image) ∧ P u=1 ∧ (∀v,‖fixedNormalProjection m v‖=‖P v‖) ∧ (∀v:E3,P v=0 ↔ v∈range (fun t:ℝ=>t • m)) ∧
      ∀θ:ℝ,θ≠0→∃B:ℝ,0<B ∧ ∃G:C(unitInterval×Ici B,s.carrier),Injective G ∧
        (∀r:Ici B,X (G (0,r))=(r:ℝ) • u) ∧
        (∀t:unitInterval,∀r:Ici B,P (X (G (t,r)))=(r:ℂ)*Complex.exp (((θ*(t:ℝ):ℝ):ℂ)*Complex.I) ∧
          inner ℝ m (N (G (t,r)))≠0) ∧
        (∀ε>0,∃R:ℝ,∀r:Ici B,R≤(r:ℝ)→∀t:unitInterval,|inner ℝ m (X (G (t,r)))|≤ε*(r:ℝ)) ∧
        (∀t:unitInterval,(t:ℝ)≠0→(Complex.exp (((θ*(t:ℝ):ℝ):ℂ)*Complex.I)).im=0→
          (∀r:Ici B,0 < inner ℝ m (X (G (t,r)))) ∨ (∀r:Ici B,inner ℝ m (X (G (t,r)))<0)) ∧
        ∀d:ℝ,0<d→d≤1→ Complex.exp (((θ*d:ℝ):ℂ)*Complex.I)=1→
          let H:=fun (t:unitInterval)(r:Ici B)=>inner ℝ m (X (G (t,r)))
          (∀t v:unitInterval,(v:ℝ)=(t:ℝ)+d→∀r:Ici B,H t r<H v r) ∨
          (∀t v:unitInterval,(v:ℝ)=(t:ℝ)+d→∀r:Ici B,H v r<H t r):=by
  intro X
  obtain ⟨u,P,ul,pu,iso,ker,strips⟩:=the_actual_transverse_ray_has_jointly_embedded_angular_strips_with_no_zero_height_at_any_nonzero_half_turn s N nc unit orth horizontal vertical axis mu tilt
  refine ⟨u,P,ul,pu,iso,ker,?_⟩
  intro θ θn
  obtain ⟨B,bp,G,ig,g0,gr,gn,order⟩:=strips θ θn 1 zero_lt_one
  refine ⟨B,bp,G,ig,g0,fun t r=>⟨(gr t r).1,(gr t r).2.2⟩,?_,?_,order⟩
  · intro ε ep
    obtain ⟨D,_,F,_,f0,fr,_,_⟩:=strips θ θn ε ep
    refine ⟨D,?_⟩
    intro r dr
    let r':Ici D:=⟨r,dr⟩
    let a:C(unitInterval,s.carrier):=⟨fun t=>G (t,r),G.continuous.comp (continuous_id.prodMk continuous_const)⟩
    let b:C(unitInterval,s.carrier):=⟨fun t=>F (t,r'),F.continuous.comp (continuous_id.prodMk continuous_const)⟩
    have pEq(t:unitInterval):fixedNormalProjection m (X (a t))=fixedNormalProjection m (X (b t)):=by
      apply sub_eq_zero.mp
      rw [←map_sub,←norm_eq_zero,iso,map_sub]
      change ‖P (X (G (t,r)))-P (X (F (t,r')))‖=0
      rw [(gr t r).1,(fr t r').1]
      simp [r']
    have emb:IsEmbedding X:=surfaceCartesianEquiv.symm.toHomeomorph.isEmbedding.comp s.closedEmbedding.isEmbedding
    have at0:a 0=b 0:=emb.injective ((g0 r).trans (f0 r').symm)
    have eq:=a_transverse_material_lift_of_the_physical_projection_is_unique s N nc unit orth mu a b (fun t=>(gr t r).2.2) pEq 0 at0
    intro t
    change |inner ℝ m (X (a t))|≤ε*(r:ℝ)
    rw [eq t]
    exact (fr t r').2.1
  · intro t tn im
    exact a_nonzero_true_material_half_turn_height_has_one_strict_sign_on_the_entire_ray s m G t (gn t tn im)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_and_the_same_genuine_original_angular_strip_has_uniformly_sublinear_height_and_strict_half_turn_boundary_signs

