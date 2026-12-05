import TwoAxisHelicoid.PaperRecenteredEndLimit
import TwoAxisHelicoid.PaperFarAboveEveryAffineFlatFaceOfAnUnmarkedBlowdownEveryLowTrueLeafSeedStartsAGenuineProportionalRadiusProjectionGraphWithHeightExcessControlledByItsInitialExcess
import TwoAxisHelicoid.PaperAboveAnyAffineFlatFaceOfAnUnmarkedBlowdownAllLowExteriorTangentPlanesHaveTiltBoundedLinearlyByTheirTrueRelativeHeightExcess
noncomputable section
namespace TwoAxisHelicoid.Paper.RecenteredEndLimit
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold
private theorem exterior_translation_bound (z p:E3){B:ℝ}(bp:0<B)(far:2*(B+‖p‖+1)<‖z‖):
    B<‖z+p‖ ∧ ‖z‖/2≤‖z+p‖:=by
  have diff:‖z‖≤‖z+p‖+‖p‖:=by simpa only [add_sub_cancel_right] using norm_sub_le (z+p) p
  constructor <;> linarith only [diff,far,bp,norm_nonneg p]
theorem on_every_actual_positive_blowdown_leaf_a_low_exterior_seed_has_a_proportional_horizontal_projection_section_with_height_at_most_eight_times_its_starting_height
    {s:PaperSurface}{a:ℕ→ℝ}(D:RecenteredEndLimit s a){n:E3}(flat:D.flatPlane n 0):
    ∃B>0,∃ρ>0,∃δ>0,∀y∈D.L\D.P,B<‖y‖ → ∀(P:E3→L[ℝ]ℂ)(T:E3→L[ℝ]ℝ),
      (∀v:E3,T v=inner ℝ v n) → (∀v:E3,‖v‖≤‖P v‖+|T v|) →
      (∀q∈D.leaf y,0<T q) → T y<δ*‖y‖ →
      ∃f:ball (P y) (ρ*‖y‖)→E3,Continuous f ∧ (∀b:ball (P y) (ρ*‖y‖),(b:ℂ)=P y → f b=y) ∧
        ∀b:ball (P y) (ρ*‖y‖),f b∈D.leaf y ∧ P (f b)=b ∧ T (f b)≤8*T y := by
  have af:IsFlatBlowdownPlane D.raw.atlas n (inner ℝ D.center n):=by simpa only [flatPlane,zero_add] using flat
  obtain ⟨B,bp,ρ,rp,d,dp,disks⟩:=D.raw.at_any_actual_affine_flat_height_low_exterior_points_of_one_sided_leaves_admit_true_projection_disks_of_proportional_radius_with_uniform_relative_height_excess af
  refine ⟨2*(B+‖D.center‖+1),by positivity,ρ/2,half_pos rp,d/2,half_pos dp,?_⟩
  intro y reg far P T act split pos small
  obtain ⟨deep,half⟩:=exterior_translation_bound y D.center bp far
  have ht(v:E3):T (v+D.center)-inner ℝ D.center n=T v:=by rw [map_add,←act,add_sub_cancel_right]
  have low:T (y+D.center)-inner ℝ D.center n<d*‖y+D.center‖:=by rw [ht]; exact small.trans_le ((by ring : d/2*‖y‖=d*(‖y‖/2)) ▸ (mul_le_mul_of_nonneg_left half dp.le))
  have above(q:E3)(hq:q∈D.raw.atlas.leaf (y+D.center)):inner ℝ D.center n<T q:=by
    have mem:q-D.center∈D.leaf y:=by change q-D.center+D.center∈D.raw.atlas.leaf (y+D.center); rwa [sub_add_cancel]
    have v:=pos _ mem
    rw [map_sub,act D.center] at v
    exact sub_pos.mp v
  obtain ⟨f,cf,at0,prop⟩:=disks (y+D.center) reg deep P T act split above low
  let shift (b:ball (P y) (ρ/2*‖y‖)):ball (P (y+D.center)) (ρ*‖y+D.center‖):=
    ⟨(b:ℂ)+P D.center,by
      rw [mem_ball,map_add,dist_add_right]
      exact b.property.trans_le ((by ring : ρ/2*‖y‖=ρ*(‖y‖/2)) ▸ (mul_le_mul_of_nonneg_left half rp.le))⟩
  have cs:Continuous shift:=((continuous_subtype_val.add continuous_const).subtype_mk _)
  refine ⟨fun b=>f (shift b)-D.center,(cf.comp cs).sub continuous_const,?_,?_⟩
  · intro b hb
    change f (shift b)-D.center=y
    rw [at0 (shift b) (by change (b:ℂ)+P D.center=P (y+D.center);rw [hb,map_add]),add_sub_cancel_right]
  · intro b
    obtain ⟨member,proj,height⟩:=prop (shift b)
    refine ⟨?_,?_,?_⟩
    · change f (shift b)-D.center+D.center∈D.raw.atlas.leaf (y+D.center)
      rwa [sub_add_cancel]
    · rw [map_sub,proj]
      exact add_sub_cancel_right .. 
    · rw [map_sub,act D.center,←ht y]
      exact height

theorem in_relative_coordinates_the_true_tangent_tilt_over_a_flat_face_is_bounded_by_its_relative_height_and_one_quarter {s:PaperSurface}{a:ℕ→ℝ}(D:RecenteredEndLimit s a){n:E3}(flat:D.flatPlane n 0):
    ∃B>0,∃d>0,∃K>0,∀x∈D.L\D.P,B<‖x‖ → |inner ℝ x n|<d*‖x‖ → ∀v∈D.tangentPlane x,
      let u:=coordinateToEuclidean v
      ‖x‖*|inner ℝ u n|≤K*|inner ℝ x n| *‖u‖ ∧ |inner ℝ u n|≤‖u‖/4:=by
  have af:IsFlatBlowdownPlane D.raw.atlas n (inner ℝ D.center n):=by simpa only [flatPlane,zero_add] using flat
  obtain ⟨B,bp,d,dp,K,kp,tilt⟩:=D.raw.over_any_affine_flat_face_nearby_exterior_physical_tangents_have_tilt_bounded_by_their_relative_height_excess_and_at_most_one_quarter af
  refine ⟨2*(B+‖D.center‖+1),by positivity,d/2,half_pos dp,2*K,by positivity,?_⟩
  intro x xr far low v vt
  obtain ⟨deep,half⟩:=exterior_translation_bound x D.center bp far
  have lim:|inner ℝ (x+D.center) n-inner ℝ D.center n|<d*‖x+D.center‖:=by
    rw [D.original_height]
    calc _ < d/2*‖x‖:=low
         _ = d*(‖x‖/2):=by ring
         _ ≤ _:=mul_le_mul_of_nonneg_left half dp.le
  obtain ⟨h,q⟩:=tilt (x+D.center) xr deep lim v vt
  rw [D.original_height] at h
  exact ⟨calc
    ‖x‖*|inner ℝ (coordinateToEuclidean v) n| ≤ (2*‖x+D.center‖)*|inner ℝ (coordinateToEuclidean v) n|:=mul_le_mul_of_nonneg_right (by linarith only [half]) (abs_nonneg _)
    _ = 2*(‖x+D.center‖*|inner ℝ (coordinateToEuclidean v) n|):=by ring
    _ ≤ 2*(K*|inner ℝ x n| *‖coordinateToEuclidean v‖):=by linarith only [h]
    _ = _:=by ring,q⟩

theorem in_one_fixed_exterior_cone_the_true_tangent_planes_of_every_regular_primary_point_make_at_most_quarter_tilt_with_the_actual_flat_level {s:PaperSurface}{a:ℕ→ℝ}(D:RecenteredEndLimit s a){n:E3}(flat:D.flatPlane n 0):
    ∃R>0,∃δ>0,∀x∈D.L\D.P,R<‖x‖ → |inner ℝ x n|<δ*‖x‖ →
      ∀v∈D.tangentPlane x,|inner ℝ (coordinateToEuclidean v) n|≤‖coordinateToEuclidean v‖/4:=by
  obtain ⟨B,bp,d,dp,_,_,t⟩:=D.in_relative_coordinates_the_true_tangent_tilt_over_a_flat_face_is_bounded_by_its_relative_height_and_one_quarter flat
  exact ⟨B,bp,d,dp,fun x hx far low v hv=>(t x hx far low v hv).2⟩
end TwoAxisHelicoid.Paper.RecenteredEndLimit
#print axioms TwoAxisHelicoid.Paper.RecenteredEndLimit.on_every_actual_positive_blowdown_leaf_a_low_exterior_seed_has_a_proportional_horizontal_projection_section_with_height_at_most_eight_times_its_starting_height
#print axioms TwoAxisHelicoid.Paper.RecenteredEndLimit.in_relative_coordinates_the_true_tangent_tilt_over_a_flat_face_is_bounded_by_its_relative_height_and_one_quarter
