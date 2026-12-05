import TwoAxisHelicoid.PaperEverySufficientlySmallPlanarDeformationOfAnActualOriginalOneTurnWithTransversePhysicalBuffersHasAnActualMaterialLiftWithExactlyTheSamePositiveOpenReturnRank
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace
open scoped Topology RealInnerProductSpace unitInterval
theorem radially_normalizing_a_buffered_original_material_loop_in_a_thin_true_annulus_produces_an_actual_lift_on_the_exact_round_circle_with_the_same_positive_full_fiber_rank
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){a:ℝ}(ap:0<a)
    {m:E3}(unit:‖m‖=1)(c:ℂ){r d:ℝ}(dp:0<d)(room:d<r)(γ:C(unitInterval,s.carrier)):
    let X:=fun p:s.carrier=>a • coordinateToEuclidean (s.position p)
    let P:=concentrationPlaneProjection unit
    let H:=fun p:s.carrier=>inner ℝ (X p) m
    let E:=fun p q:s.carrier=>{h:ℝ|h∈Ioo (H p) (H q) ∧ concentrationPlaneInclusion unit (P (X p))+h • m∈range X}
    P (X (γ 1))=P (X (γ 0)) → H (γ 0)<H (γ 1) → dist (X (γ 1)) (X (γ 0))≤d →
    (∀t:unitInterval,|dist (P (X (γ t))) c-r|<d) →
    (∀t:unitInterval,∀v:s.carrier,dist (X v) (X (γ t))≤8*d → 1/2≤|inner ℝ m (N (coordinateToEuclidean (s.position v)))|) →
    ∃κ:C(unitInterval,s.carrier),P (X (κ 1))=P (X (κ 0)) ∧
      (∀t:unitInterval,let z:=P (X (γ t))-c
        P (X (κ t))=c+(r/‖z‖) • z ∧ dist (P (X (κ t))) c=r ∧ dist (X (κ t)) (X (γ t))<5*d) ∧
      H (κ 0)<H (κ 1) ∧ (E (γ 0) (γ 1)).Finite ∧ (E (κ 0) (κ 1)).Finite ∧ Nat.card (E (γ 0) (γ 1))=Nat.card (E (κ 0) (κ 1)):=by
  intro X P H E loop up short thin bounds
  let z:=fun t:unitInterval=>P (X (γ t))-c
  have norm(t:unitInterval):‖z t‖=dist (P (X (γ t))) c:=(dist_eq_norm _ _).symm
  have rp:=dp.trans room
  have pos(t:unitInterval):0<‖z t‖:=by rw [norm];linarith only [(abs_lt.mp (thin t)).1,room]
  have emb:IsClosedEmbedding X:=(Homeomorph.smulOfNeZero a ap.ne').isClosedEmbedding.comp (surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding)
  have cz:Continuous z:=(P.continuous.comp (emb.continuous.comp γ.continuous)).sub continuous_const
  let circle:C(unitInterval,ℂ):=⟨fun t=>c+(r/‖z t‖) • z t,continuous_const.add ((continuous_const.div cz.norm (fun t=>(pos t).ne')).smul cz)⟩
  have base:circle 1=circle 0:=by
    have h:z 1=z 0:=by dsimp [z];rw [loop]
    change c+(r/‖z 1‖) • z 1=c+(r/‖z 0‖) • z 0
    rw [h]
  have near(t:unitInterval):dist (circle t) (P (X (γ t)))<d:=by
    have delta:circle t-P (X (γ t))=(r/‖z t‖-1) • z t:=by
      change c+(r/‖z t‖) • z t-P (X (γ t))=_
      rw [sub_smul,one_smul,show P (X (γ t))=z t+c by dsimp [z];abel];abel
    rw [dist_eq_norm,delta,norm_smul,Real.norm_eq_abs]
    have factor:|(r/‖z t‖-1)*‖z t‖|=|r/‖z t‖-1| *‖z t‖:=by rw [abs_mul,abs_of_nonneg (norm_nonneg _)]
    rw [←factor]
    have e:(r/‖z t‖-1)*‖z t‖=r-‖z t‖:=by field_simp [(pos t).ne']
    rw [e,norm,abs_sub_comm];exact thin t
  obtain ⟨κ,values,order,old,new,count⟩:=a_small_straight_deformation_of_the_true_projection_of_an_actual_material_path_with_a_positive_return_preserves_its_full_finite_monodromy_rank_on_the_deformed_based_loop s normal ap unit dp γ circle base loop up short near bounds
  refine ⟨κ,(values 1).1.trans (base.trans (values 0).1.symm),?_,order,old,new,count⟩
  intro t
  refine ⟨(values t).1,?_,(values t).2⟩
  rw [(values t).1]
  change dist (c+(r/‖z t‖) • z t) c=r
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos rp (pos t)),div_mul_cancel₀ _ (pos t).ne']
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.radially_normalizing_a_buffered_original_material_loop_in_a_thin_true_annulus_produces_an_actual_lift_on_the_exact_round_circle_with_the_same_positive_full_fiber_rank
