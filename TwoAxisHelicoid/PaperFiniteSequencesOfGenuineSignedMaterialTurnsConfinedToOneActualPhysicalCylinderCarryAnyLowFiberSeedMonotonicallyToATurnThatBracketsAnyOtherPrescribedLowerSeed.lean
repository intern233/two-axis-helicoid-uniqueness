import TwoAxisHelicoid.PaperEverySufficientlyLowActualPointOfEveryFarCentralOriginalCircleHasTwoTrueFullMaterialTurnsWithOneStrictlyHigherAndOneStrictlyLowerEndpointInItsExactSameFiber
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology RealInnerProductSpace

theorem finite_strict_material_descent_with_a_uniform_positive_height_step_through_a_bounded_window_reaches_an_actual_edge_bracketing_its_lower_boundary
    {T:Type*}(P:T→Prop)(H:T→ℝ)(E:T→T→Prop){d l u:ℝ}(dp:0<d)
    (step:∀x,P x→H x∈Icc l u→∃y,P y ∧ E x y ∧ H y+d≤H x)
    {p:T}(mark:P p)(start:H p∈Icc l u):
    let F:=fun x y=>P x ∧ P y ∧ H x∈Icc l u ∧ H y∈Icc l u ∧ H y+d≤H x ∧ E x y
    ∃x y,P x ∧ P y ∧ Relation.ReflTransGen F p x ∧ H x∈Icc l u ∧ E x y ∧ H y+d≤H x ∧ H y≤l:=by
  intro F
  have walk(k:ℕ):∀x,P x→H x∈Icc l u→H x≤l+(k:ℝ)*d→∃v y,P v ∧ P y ∧ Relation.ReflTransGen F x v ∧ H v∈Icc l u ∧ E v y ∧ H y+d≤H v ∧ H y≤l:=by
    induction k with
    | zero =>
      intro x px hx small
      obtain ⟨y,py,edge,drop⟩:=step x px hx
      simp only [Nat.cast_zero,zero_mul,add_zero] at small
      exact ⟨x,y,px,py,.refl,hx,edge,drop,by linarith only [small,dp,drop]⟩
    | succ k ih =>
      intro x px hx small
      obtain ⟨z,pz,edge,drop⟩:=step x px hx
      by_cases last:H z≤l
      · exact ⟨x,z,px,pz,.refl,hx,edge,drop,last⟩
      · have hz:H z∈Icc l u:=⟨(lt_of_not_ge last).le,by linarith only [drop,dp,hx.2]⟩
        have tiny:H z≤l+(k:ℝ)*d:=by rw [Nat.cast_succ,add_mul,one_mul] at small;linarith only [small,drop]
        obtain ⟨v,y,pv,py,rest,hv,lastEdge,drops,exit⟩:=ih z pz hz tiny
        have first:F x z:=⟨px,pz,hx,hz,drop,edge⟩
        exact ⟨v,y,pv,py,rest.head first,hv,lastEdge,drops,exit⟩
  let k:=⌈(H p-l)/d⌉₊
  have bound:H p≤l+(k:ℝ)*d:=by have q:=(div_le_iff₀ dp).mp (Nat.le_ceil ((H p-l)/d));linarith only [q]
  exact walk k p mark start bound

theorem on_every_far_true_original_central_cylinder_a_finite_chain_of_genuine_monotone_full_material_turns_from_any_low_seed_reaches_a_true_turn_bracketing_any_lower_fiber_height
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){m:E3}(mu:‖m‖=1)
    (fixed:originalPlaneNormalLimitAtAllScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) m)
    {ε:ℝ}(ep:0<ε):
    let X:=coordinateToEuclidean ∘ s.position
    let P:=concentrationPlaneProjection mu
    ∃b>0,∃δ>0,∀a∈Ioo (0:ℝ) δ,∃d>0,∀θ:OrientationCircle,∀p:s.carrier,∀l:ℝ,
    let H:=fun q:s.carrier=>inner ℝ (a • X q) m
    let At:=fun q:s.carrier=>P (a • X q)=orientationRay θ
    let Turn:=IsOriginalCentralMaterialUnitTurn s mu a ε θ
    let Edge:=fun x y=>At x ∧ At y ∧ H x∈Icc l (H p) ∧ H y∈Icc l (H p) ∧ H y+d≤H x ∧ Turn x y
    |l|<b→|H p|<b→At p→l≤H p→
    ∃x y,At x ∧ At y ∧ Relation.ReflTransGen Edge p x ∧ H x∈Icc l (H p) ∧ Turn x y ∧ H y+d≤H x ∧ H y≤l:=by
  intro X P
  obtain ⟨η,ηp,δ₁,p₁,space⟩:=at_each_fixed_sufficiently_far_equatorial_annulus_of_the_original_surface_all_actual_distinct_points_of_each_horizontal_fiber_in_its_true_height_cone_have_a_common_positive_physical_height_separation s normal mu fixed
  let σ:=min ε η
  have σp:0<σ:=lt_min ep ηp
  obtain ⟨b,bp,δ₂,p₂,traverse⟩:=at_every_sufficiently_far_original_unit_circle_each_low_true_fiber_seed_has_one_strictly_upward_and_one_strictly_downward_full_physical_material_turn_inside_a_prescribed_height_band s normal mu fixed σp
  refine ⟨min b σ,lt_min bp σp,min δ₁ δ₂,lt_min p₁ p₂,?_⟩
  intro a ab
  obtain ⟨d,dp,gap⟩:=space a ⟨ab.1,ab.2.trans_le (min_le_left _ _)⟩ 1
  refine ⟨d,dp,?_⟩
  intro θ p l H At Turn Edge bound low atP below
  apply finite_strict_material_descent_with_a_uniform_positive_height_step_through_a_bounded_window_reaches_an_actual_edge_bracketing_its_lower_boundary At H Turn dp _ atP ⟨below,le_rfl⟩
  intro x atX band
  have tiny:|H x| < min b σ:=abs_lt.mpr ⟨(abs_lt.mp bound).1.trans_le band.1,band.2.trans_lt (abs_lt.mp low).2⟩
  obtain ⟨y,_,down,_,move,_⟩:=traverse a ⟨ab.1,ab.2.trans_le (min_le_right _ _)⟩ θ x (tiny.trans_le (min_le_left _ _)) atX
  obtain ⟨sign,sg,γ,first,last,data⟩:=move
  have finish:=data 1
  rw [last] at finish
  have s0:((sign*(1:unitInterval).val:ℝ):OrientationCircle)=0:=by
    change ((sign*1:ℝ):OrientationCircle)=0
    rcases sg with eq|eq
    · rw [eq,mul_one,AddCircle.coe_period]
    · rw [eq,mul_one,AddCircle.coe_neg,AddCircle.coe_period,neg_zero]
  have atY:At y:=by simpa only [s0,add_zero] using finish.1
  have inWindow(q:s.carrier)(foot:At q)(small:|H q|<σ):
      ‖P (a • X q)‖∈Icc (1:ℝ) 1 ∧ |H q|≤8*η*‖P (a • X q)‖:=by
    change P (a • X q)=orientationRay θ at foot
    rw [foot,orientationRay_norm,mul_one]
    exact ⟨⟨le_rfl,le_rfl⟩,by linarith only [small,min_le_right ε η,ηp]⟩
  have diff:x≠y:=by intro same;rw [same] at down;exact down.false
  have paid:=gap x (inWindow x atX (tiny.trans_le (min_le_right _ _))) y (inWindow y atY finish.2) diff (atX.trans atY.symm)
  change d≤|H x-H y| at paid
  rw [abs_of_nonneg (sub_nonneg.mpr down.le)] at paid
  exact ⟨y,atY,⟨sign,sg,γ,first,last,fun t=>⟨(data t).1,(data t).2.trans_le (min_le_left _ _)⟩⟩,by linarith only [paid]⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.on_every_far_true_original_central_cylinder_a_finite_chain_of_genuine_monotone_full_material_turns_from_any_low_seed_reaches_a_true_turn_bracketing_any_lower_fiber_height
