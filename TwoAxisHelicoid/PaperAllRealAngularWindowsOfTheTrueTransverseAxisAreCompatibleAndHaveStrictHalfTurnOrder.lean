import TwoAxisHelicoid.PaperEveryGenuineHalfTurnHasOneStrictHeightOrderThroughoutTheWholeMaterialAngularWindow
import TwoAxisHelicoid.PaperTheActualTransverseRayHasCompatibleGenuineMaterialLiftsOnAllFiniteAngularWindows
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace unitInterval

/-- The actual material sheet over one signed angular window beginning
on the true transverse ray. -/
structure TrueTransverseRayAngularWindow (s:PaperSurface)(N:s.carrier→E3)(m u:E3)(P:E3→L[ℝ]ℂ)(θ:ℝ) where
  radius:ℝ
  positive:0<radius
  graph:C(unitInterval×Ici radius,s.carrier)
  injective:Injective graph
  seed:∀r:Ici radius,coordinateToEuclidean (s.position (graph (0,r)))=(r:ℝ) • u
  projection:∀t r,P (coordinateToEuclidean (s.position (graph (t,r))))=(r:ℂ)*Complex.exp (((θ*(t:ℝ):ℝ):ℂ)*Complex.I)
  transverse:∀t r,inner ℝ m (N (graph (t,r)))≠0
  small:∀ε>0,∃R:ℝ,∀r:Ici radius,R≤(r:ℝ)→∀t:unitInterval,|inner ℝ m (coordinateToEuclidean (s.position (graph (t,r))))|≤ε*(r:ℝ)
  nonzero:∀t:unitInterval,(t:ℝ)≠0→(Complex.exp (((θ*(t:ℝ):ℝ):ℂ)*Complex.I)).im=0→∀r:Ici radius,inner ℝ m (coordinateToEuclidean (s.position (graph (t,r))))≠0

/-- All signed angular windows, on both sides of the true transverse
ray, describe one material sheet wherever their radial and angular
domains overlap. Every antipodal angular shift has one strict height
order throughout its window. -/
theorem all_real_angular_windows_of_the_true_transverse_ray_form_one_compatible_sheet_with_strict_half_turn_order
    (s:PaperSurface)(N:s.carrier→E3)(nc:Continuous N)(unit:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)(vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    {m:E3}(axis:m=e1 ∨ m=e3)(mu:‖m‖=1)
    (tilt:∀κ>0,∀ε>0,∃R>0,∀p:s.carrier,let y:=coordinateToEuclidean (s.position p)
      R≤‖y‖→κ≤‖‖y‖⁻¹ • y-inner ℝ (‖y‖⁻¹ • y) m • m‖→‖N p-m‖<ε ∨ ‖N p+m‖<ε):
    let X:=coordinateToEuclidean ∘ s.position
    ∃(u:E3)(P:E3→L[ℝ]ℂ),(∀r:ℝ,r • u∈s.image) ∧ P u=1 ∧ inner ℝ m u=0 ∧ (∀v,‖fixedNormalProjection m v‖=‖P v‖) ∧
      (∀v:E3,P v=0 ↔ v∈range (fun t:ℝ=>t • m)) ∧
      ∃W:(θ:{a:ℝ//a≠0})→TrueTransverseRayAngularWindow s N m u P θ,
        (∀θ φ,∀r:Ici (W θ).radius,∀r':Ici (W φ).radius,(r:ℝ)=(r':ℝ)→∀t v:unitInterval,(θ:ℝ)*(t:ℝ)=(φ:ℝ)*(v:ℝ)→
          (W θ).graph (t,r)=(W φ).graph (v,r')) ∧
        ∀θ:{a:ℝ//a≠0},∀d:ℝ,0<d→d≤1 → Complex.exp ((((θ:ℝ)*d:ℝ):ℂ)*Complex.I)= -1→
          let H:=fun (t:unitInterval)(r:Ici (W θ).radius)=>inner ℝ m (X ((W θ).graph (t,r)))
          (∀t v:unitInterval,(v:ℝ)=(t:ℝ)+d→∀r:Ici (W θ).radius,H t r<H v r) ∨
          (∀t v:unitInterval,(v:ℝ)=(t:ℝ)+d→∀r:Ici (W θ).radius,H v r<H t r):=by
  intro X
  obtain ⟨u,P,ul,pu,iso,ker,strips⟩:=one_and_the_same_genuine_original_angular_strip_has_uniformly_sublinear_height_and_strict_half_turn_boundary_signs s N nc unit orth horizontal vertical axis mu tilt
  have chooseW(θ:{a:ℝ//a≠0}):Nonempty (TrueTransverseRayAngularWindow s N m u P θ):=by
    obtain ⟨B,bp,G,ig,g0,ph,small,nonzero,_⟩:=strips θ θ.2
    refine ⟨⟨B,bp,G,ig,g0,fun t r=>(ph t r).1,fun t r=>(ph t r).2,small,?_⟩⟩
    intro t tn im r
    rcases nonzero t tn im with pos|neg
    · exact (pos r).ne'
    · exact (neg r).ne
  let W:=fun θ=>Classical.choice (chooseW θ)
  have hmu:inner ℝ m u=0:=by
    by_contra hn
    let w:=W ⟨1,one_ne_zero⟩
    have pos:=abs_pos.mpr hn
    obtain ⟨R,bound⟩:=w.small (|inner ℝ m u|/2) (half_pos pos)
    let r:Ici w.radius:=⟨max R w.radius,le_max_right R w.radius⟩
    have rp:0<(r:ℝ):=w.positive.trans_le r.2
    have absb:=bound r (le_max_left _ _) 0
    rw [w.seed,real_inner_smul_right,abs_mul,abs_of_pos rp] at absb
    nlinarith only [absb,mul_pos rp pos]
  obtain ⟨f,ax⟩:=the_actual_axial_half_turn_preserves_height_and_negates_transverse_coordinates s horizontal vertical axis P
    ((ker m).mpr ⟨1,one_smul ℝ m⟩)
  refine ⟨u,P,ul,pu,hmu,iso,ker,W,?_,?_⟩
  · intro θ φ r r' rr t v tv
    have emb:IsEmbedding X:=surfaceCartesianEquiv.symm.toHomeomorph.isEmbedding.comp s.closedEmbedding.isEmbedding
    have base:(W θ).graph (0,r)=(W φ).graph (0,r'):=by
      apply emb.injective
      change coordinateToEuclidean (s.position _) = coordinateToEuclidean (s.position _)
      rw [(W θ).seed,(W φ).seed,rr]
    exact two_genuine_transverse_ray_lifts_agree_at_every_common_radius_and_angle s N nc unit orth mu P iso _ _ rr base (fun j=>(W θ).projection j r) (fun j=>(W φ).projection j r') (fun j=>(W θ).transverse j r) tv
  · intro θ d dp du anti
    apply the_actual_axial_half_turn_propagates_the_strict_height_order_throughout_every_angular_strip s N nc unit orth mu P iso ker f ax _ (W θ).projection (W θ).transverse d dp du anti
    intro r
    rw [(W θ).seed,real_inner_smul_right,hmu,mul_zero]
    exact (W θ).nonzero ⟨d,dp.le,du⟩ dp.ne' (by change (Complex.exp ((((θ:ℝ)*d:ℝ):ℂ)*Complex.I)).im=0;rw [anti];simp) r
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.all_real_angular_windows_of_the_true_transverse_ray_form_one_compatible_sheet_with_strict_half_turn_order

