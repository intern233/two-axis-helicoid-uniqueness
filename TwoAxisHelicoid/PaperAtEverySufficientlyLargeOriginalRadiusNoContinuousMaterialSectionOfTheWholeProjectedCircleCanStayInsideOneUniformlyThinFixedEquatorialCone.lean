import TwoAxisHelicoid.PaperAllLowMaterialTurnsOfEverySufficientlyFarCylinderOnAnOriginalUnmarkedSurfaceShareTheSamePhysicalHandednessAndTheSameFiniteOddOpenFiberRankLabelledAtOneInnerReferenceCircle
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology RealInnerProductSpace

theorem at_every_sufficiently_large_physical_radius_the_whole_projected_circle_admits_no_continuous_section_in_the_actual_original_surface_staying_inside_a_fixed_thin_equatorial_cone
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){m:E3}(mu:‖m‖=1)
    (fixed:originalPlaneNormalLimitAtAllScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) m):
    let X:=coordinateToEuclidean ∘ s.position
    let P:=concentrationPlaneProjection mu
    let H:=fun p:s.carrier=>inner ℝ (X p) m
    ∃ε>0,∃R>0,∀r≥R,∀u:C(OrientationCircle,s.carrier),
    (∀θ:OrientationCircle,P (X (u θ))=r • orientationRay θ ∧ |H (u θ)|≤ε*r) → False:=by
  intro X P H
  obtain ⟨η,ηp,δ,δp,get⟩:=one_actual_inner_reference_fiber_on_each_original_unmarked_surface_determines_a_single_angular_handedness_and_a_single_positive_odd_open_rank_for_every_low_material_lift_on_every_farther_circle_at_every_phase s normal mu fixed
  let a:=δ/2
  have ap:0<a:=half_pos δp
  obtain ⟨hand,_,_,rank⟩:=get a ⟨ap,half_lt_self δp⟩
  refine ⟨η,ηp,1/a,one_div_pos.mpr ap,?_⟩
  intro r hr u data
  let r':Ici (1:ℝ):=⟨a*r,by change 1≤a*r;have q:=(div_le_iff₀ ap).mp hr;simpa only [mul_comm r a] using q⟩
  let θ:=fun t:unitInterval=>((materialOrientedFullTurnPhase hand 0 t).val:OrientationCircle)
  have ct:Continuous θ:=by
    cases hand <;> dsimp [θ,materialOrientedFullTurnPhase] <;> fun_prop
  let v:C(unitInterval,s.carrier):=⟨fun t=>u (θ t),u.continuous.comp ct⟩
  have same:θ 0=θ 1:=by
    cases hand <;> change ((_ : ℝ):OrientationCircle)=((_ : ℝ):OrientationCircle) <;> simp [materialOrientedFullTurnPhase,AddCircle.coe_period]
  have pos:inner ℝ (a • X (v 0)) m < inner ℝ (a • X (v 1)) m:=((rank r' 0).2 v (by
    intro t
    have step:=data (θ t)
    constructor
    · change P (a • X (u (θ t)))=(a*r) • orientationRay (θ t)
      rw [map_smul,step.1,smul_smul]
    · change |inner ℝ (a • X (u (θ t))) m|≤8*η*(a*r)
      rw [real_inner_smul_left,abs_mul,abs_of_pos ap]
      have paid:=mul_le_mul_of_nonneg_left step.2 ap.le
      have rp:0≤r:=(one_div_pos.mpr ap).le.trans hr
      change a*|H (u (θ t))|≤_
      nlinarith only [paid,show 0≤a*(η*r) from mul_nonneg ap.le (mul_nonneg ηp.le rp)])).1
  have eq:v 0=v 1:=congrArg u same
  rw [eq] at pos
  exact pos.false
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.at_every_sufficiently_large_physical_radius_the_whole_projected_circle_admits_no_continuous_section_in_the_actual_original_surface_staying_inside_a_fixed_thin_equatorial_cone
