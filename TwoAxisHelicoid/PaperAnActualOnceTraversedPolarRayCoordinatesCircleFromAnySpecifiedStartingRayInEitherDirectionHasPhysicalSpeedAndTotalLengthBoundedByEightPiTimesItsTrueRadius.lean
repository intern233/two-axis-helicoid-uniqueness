import TwoAxisHelicoid.PaperAnyTransverseMaterialOneTurnOnAGenuinelyUniformTrueEuclideanCircleHasOriginalPhysicalSpeedAndTotalVariationAtMostEightPiTimesItsRadius
import TwoAxisHelicoid.PaperEveryOrthonormallyParametrizedUniformComplexCircleIsAnActualOrientedPolarGraphRayTraversalWithAStartInOneFixedCompactInterval
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace
open scoped Topology unitInterval RealInnerProductSpace
theorem an_actual_polar_ray_lift_over_an_exact_once_traversed_circle_from_any_prescribed_start_has_physical_speed_and_total_variation_at_most_eight_pi_r
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){a:ℝ}(ap:0<a)
    {m:E3}(unit:‖m‖=1)(c:ℂ){r:ℝ}(rp:0<r)(β e:ℝ)(sign:e=1 ∨ e= -1)(κ:C(unitInterval,s.carrier)):
    let X:=fun v:s.carrier=>a • coordinateToEuclidean (s.position v)
    let P:=concentrationPlaneProjection unit
    (∀t:unitInterval,P (X (κ t))=c+r • orientationRay ((β+e*t.val:ℝ):OrientationCircle) ∧
      1/2≤|inner ℝ m (N (coordinateToEuclidean (s.position (κ t))))|) →
    (∀u t:unitInterval,dist (X (κ u)) (X (κ t))≤(8*Real.pi*r)*dist u t) ∧ eVariationOn (fun t=>X (κ t)) univ≤ENNReal.ofReal (8*Real.pi*r):=by
  intro X P data
  have ray(x:ℝ):r • orientationRay (x:OrientationCircle)=circleMap 0 r (2*Real.pi*x):=by
    simp [orientationRay,orientationCircleHomeomorph,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk,circleMap,Circle.coe_exp,Complex.real_smul]
  obtain ⟨dir,φ,law⟩:∃(dir:Bool)(φ:ℝ),∀t:unitInterval,2*Real.pi*(β+e*t.val)=φ+2*Real.pi*(if dir then t else unitInterval.symm t).val:=by
    rcases sign with rfl|rfl
    · exact ⟨true,2*Real.pi*β,fun t=>by change 2*Real.pi*(β+1*t.val)=2*Real.pi*β+2*Real.pi*t.val;ring⟩
    · exact ⟨false,2*Real.pi*(β-1),fun t=>by change 2*Real.pi*(β+ -1*t.val)=2*Real.pi*(β-1)+2*Real.pi*(1-t.val);ring⟩
  exact a_transverse_actual_once_uniformly_traversed_true_euclidean_circle_has_physical_speed_and_variation_bounded_by_eight_pi_times_its_radius s normal ap unit c rp (LinearIsometry.id) dir φ κ
    (fun t=>by change P (X (κ t))=c+circleMap 0 r _;rw [(data t).1,ray,law]) (fun t=>(data t).2)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_actual_polar_ray_lift_over_an_exact_once_traversed_circle_from_any_prescribed_start_has_physical_speed_and_total_variation_at_most_eight_pi_r
