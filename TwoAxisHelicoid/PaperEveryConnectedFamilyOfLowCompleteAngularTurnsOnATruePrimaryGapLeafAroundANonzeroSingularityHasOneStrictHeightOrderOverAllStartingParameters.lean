import TwoAxisHelicoid.PaperEveryClosedLiftOfTheStandardPositiveAngularTurnOnALargePrimaryCylinderSurroundingATrueNonzeroCentralPunctureMustRiseADefiniteAmount
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- The comparison of the first and last points of a true turn has the
same strict sign throughout any connected parameter family. -/
theorem all_once_traversed_turns_in_a_connected_family_on_an_actual_low_primary_leaf_have_the_same_strict_height_order_around_a_nonzero_central_singularity
    {T:Type*}[TopologicalSpace T][PreconnectedSpace T]:
    ∃ε>0,∀{s:PaperSurface}{o:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s o a){w n:E3},
    w∈D.P → w≠0 → inner ℝ w n=0 → IsFlatBlowdownPlane D.atlas n 0 →
    ∀(P:E3→L[ℝ]ℂ),(∀v,‖P v‖≤‖v‖) → (∀v,‖v‖≤‖P v‖+|inner ℝ v n|) →
    ∀r>0,r≤‖w‖/2 → ∀{x:E3},x∈D.L\D.P → ∀F:C(unitInterval×T,E3),
      (∀z,r+‖P w‖<‖P (F (0,z))‖) → (∀z,0< inner ℝ (F (0,z)) n) →
      (∀z,¬IsFlatBlowdownPlane D.atlas n (inner ℝ (F (0,z)) n)) →
      (∀t z,F (t,z)∈D.atlas.leaf x ∧ P (F (t,z))=orientationRay (t.val:OrientationCircle)*P (F (0,z)) ∧ inner ℝ (F (t,z)) n<ε*r) →
      (∀z,inner ℝ (F (0,z)) n< inner ℝ (F (1,z)) n) ∨
      (∀z,inner ℝ (F (1,z)) n< inner ℝ (F (0,z)) n) := by
  classical
  obtain ⟨ε,ep,prev⟩:=a_closed_lift_of_the_actual_once_traversed_angular_path_on_a_far_primary_cylinder_reaches_a_uniform_positive_height_around_a_nonzero_central_singularity
  refine ⟨ε,ep,?_⟩
  intro s o a D w n ws nz wh plane P pn split r rp far x xr F outside pos gap along
  let h:=fun z:E3=>inner ℝ z n
  have nonzero(z:T):h (F (1,z))≠h (F (0,z)):=by
    intro same
    let y:=F (0,z)
    have yl:y∈D.atlas.leaf x:=(along 0 z).1
    have eq:D.atlas.leaf y=D.atlas.leaf x:=(D.atlas.leaf_eq_or_disjoint _ _).resolve_right fun dis=>Set.disjoint_left.mp dis (D.atlas.mem_leaf_self _) yl
    have unity:orientationRay ((1:ℝ):OrientationCircle)=1:=by rw [show ((1:ℝ):OrientationCircle)=0 by simp];simp [orientationRay,orientationCircleHomeomorph,AddCircle.homeomorphCircle_apply]
    have proj:P (F (1,z))=P y:=by
      have e:= (along 1 z).2.1
      change P (F (1,z))=orientationRay ((1:ℝ):OrientationCircle)*P y at e
      simpa only [unity,one_mul] using e
    have b:=split (F (1,z)-y)
    rw [map_sub,proj,sub_self,norm_zero,inner_sub_left,show inner ℝ (F (1,z)) n=inner ℝ y n from same,sub_self,abs_zero,add_zero] at b
    have closed:F (1,z)=y:=sub_eq_zero.mp (norm_le_zero_iff.mp b)
    let γ:C(unitInterval,E3):=⟨fun t=>F (t,z),F.continuous.comp (continuous_id.prodMk continuous_const)⟩
    obtain ⟨t,high⟩:=prev D ws nz wh plane P pn split r rp far y (D.atlas.leaf_subset_regular xr yl) (outside z) (pos z) (gap z) γ rfl closed (fun t=>⟨eq ▸ (along t z).1,(along t z).2.1⟩)
    exact high.not_gt (along t z).2.2
  let f:=fun z:T=>h (F (1,z))-h (F (0,z))
  have cf:Continuous f:=((F.continuous.comp (continuous_const.prodMk continuous_id)).inner continuous_const).sub ((F.continuous.comp (continuous_const.prodMk continuous_id)).inner continuous_const)
  by_cases somePos:∃p,0<f p
  · left
    obtain ⟨p,hp⟩:=somePos
    intro z
    by_contra! hbad
    obtain ⟨u,zu⟩:=intermediate_value_univ (f:=f) z p cf ⟨sub_nonpos.mpr hbad,hp.le⟩
    exact nonzero u (sub_eq_zero.mp zu)
  · right
    intro z
    exact lt_of_le_of_ne (sub_nonpos.mp (not_lt.mp (fun hz=>somePos ⟨z,hz⟩))) (nonzero z)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.all_once_traversed_turns_in_a_connected_family_on_an_actual_low_primary_leaf_have_the_same_strict_height_order_around_a_nonzero_central_singularity
