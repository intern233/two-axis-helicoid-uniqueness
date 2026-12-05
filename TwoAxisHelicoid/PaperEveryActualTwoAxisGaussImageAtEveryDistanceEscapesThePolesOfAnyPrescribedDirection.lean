import TwoAxisHelicoid.PaperEachOfTheTwoTrueCoordinateAxesHasAUnitPhysicalNormalPerpendicularToTheLineItself
import TwoAxisHelicoid.PaperAnyUnitDirectionEitherHasADetectableAxialComponentOrIsCloseToTheNormalToBothAxes
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function InnerProductSpace Complex
open scoped Topology RealInnerProductSpace
/-- The actual Gauss image in every exterior region stays separated from
each prescribed antipodal pair by one universal angle, independently of
the direction. -/
theorem arbitrarily_far_actual_two_axis_material_points_escape_each_prescribed_pair_of_spherical_poles
    {M:Set E3}(hm:IsEmbeddedMinimalPuncturedTorus M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    (ax:x1Axis⊆M)(az:x3Axis⊆M)(n:E3)(un:‖n‖=1)(K:ℝ):
    ∃q:M,K≤‖(q:E3)‖ ∧ 1/32≤‖N q-n‖ ∧ 1/32≤‖N q+n‖:=by
  let t:=max K 0+1
  have far:K≤t:=by dsimp only [t];linarith only [le_max_left K 0]
  have comps:=on_each_true_axial_line_the_actual_oriented_normal_annihilates_its_coordinate normal ax az t
  have normI(v:E3)(j:Fin 3):|v j|≤‖v‖:=by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v j
  have axis(q:M)(j:Fin 3)(co:(q:E3) j=t)(van:N q j=0)(big:1/32≤|n j|):
      ∃q:M,K≤‖(q:E3)‖ ∧ 1/32≤‖N q-n‖ ∧ 1/32≤‖N q+n‖:=by
    have large:=normI (q:E3) j
    rw [co] at large
    refine ⟨q,far.trans ((le_abs_self t).trans large),?_,?_⟩
    · have d:=normI (N q-n) j
      change |N q j-n j|≤_ at d
      simpa only [van,zero_sub,abs_neg] using big.trans (by simpa only [van,zero_sub,abs_neg] using d)
    · have d:=normI (N q+n) j
      change |N q j+n j|≤_ at d
      exact big.trans (by simpa only [van,zero_add] using d)
  by_cases h0:1/32≤|n 0|
  · exact axis ⟨coordinateToEuclidean ![t,0,0],ax ⟨t,rfl⟩⟩ 0 rfl comps.1 h0
  by_cases h2:1/32≤|n 2|
  · exact axis ⟨coordinateToEuclidean ![0,0,t],az ⟨t,rfl⟩⟩ 2 rfl comps.2 h2
  obtain ⟨s,hs⟩:=hm
  have coords(v:Fin 3→ℝ)(mem:coordinateToEuclidean v∈M):v∈range s.position:=by
    rw [←hs] at mem
    obtain ⟨q,hq⟩:=mem
    exact ⟨q,congrArg WithLp.ofLp hq⟩
  obtain ⟨p,farP,pole,anti⟩:=the_original_gauss_field_escapes_both_poles_of_the_plane_of_the_two_actual_axes_at_every_distance
    s (fun a=>coords _ (ax ⟨a,rfl⟩)) (fun a=>coords _ (az ⟨a,rfl⟩)) (N:=N) (hs.symm ▸ normal) K
  let q:M:=⟨coordinateToEuclidean (s.position p),hs ▸ mem_range_self p⟩
  have posQ:1/4≤‖N (q:E3)-e2‖:=pole
  have negQ:1/4≤‖N (q:E3)+e2‖:=anti
  have transfer(m:E3)(close:‖n-m‖≤1/8)(d₁:1/4≤‖N q-m‖)(d₂:1/4≤‖N q+m‖):
      1/32≤‖N q-n‖ ∧ 1/32≤‖N q+n‖:=by
    have a:=dist_triangle (N q) n m
    have b:=dist_triangle (N q) (-n) (-m)
    rw [dist_neg_neg] at b
    simp only [dist_eq_norm,sub_neg_eq_add] at a b
    constructor <;> linarith
  refine ⟨q,farP,?_⟩
  rcases every_unit_direction_with_small_axial_components_is_close_to_one_normal_of_the_axes_plane n un (le_of_not_ge h0) (le_of_not_ge h2) with l|r
  · exact transfer e2 l posQ negQ
  · exact transfer (-e2) (by simpa only [sub_neg_eq_add] using r) (by simpa only [sub_neg_eq_add] using negQ) (by simpa only [←sub_eq_add_neg] using posQ)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.arbitrarily_far_actual_two_axis_material_points_escape_each_prescribed_pair_of_spherical_poles
