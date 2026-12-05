import TwoAxisHelicoid.PaperEveryExteriorOfTheActualProperTwoAxisProjectionIsConnectedEvenAtCriticalCylinders
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Function Complex Metric InnerProductSpace Matrix
open scoped Topology Matrix
/-- A global physical two-cone exclusion bounds the complete scaled material
over every bounded projection disk, uniformly over all scales at most one. -/
theorem true_third_axis_cone_exclusion_controls_every_physical_height_above_each_bounded_scaled_projection
    (s:PaperSurface){δ R:ℝ}(dp:0<δ)(rp:0<R)
    (cones:∀t:ℝ,R≤|t|→∀p:s.carrier,δ*|t|≤dist (coordinateToEuclidean (s.position p)) (coordinateToEuclidean ![0,t,0]))
    (B:ℝ):∃C>0,∀a:ℝ,0<a→a≤1→∀p:s.carrier,
      ‖physicalTwoAxisAmbientProjection (a • coordinateToEuclidean (s.position p))‖≤B →
      ‖a • coordinateToEuclidean (s.position p)‖≤C:=by
  obtain ⟨bound,_⟩:=empty_third_axis_cones_give_properness_of_the_full_two_axis_projection s dp rp cones
  let P:=physicalTwoAxisPlaneProjection s
  let X:=coordinateToEuclidean ∘ s.position
  let B':=max B 0
  refine ⟨B'+max R (B'/δ),add_pos_of_nonneg_of_pos (le_max_right _ _) (rp.trans_le (le_max_left _ _)),?_⟩
  intro a pos small p cap
  have proj:physicalTwoAxisAmbientProjection (X p)=P p:=rfl
  have pc:a*‖P p‖≤B':=by
    rw [map_smul,show physicalTwoAxisAmbientProjection (coordinateToEuclidean (s.position p))=P p from proj,norm_smul,Real.norm_eq_abs,abs_of_pos pos] at cap
    exact cap.trans (le_max_left _ _)
  let t:=s.position p 1
  let z:=coordinateToEuclidean ![0,t,0]
  have zn:‖z‖=|t|:=by simp [z,Real.sqrt_sq_eq_abs,EuclideanSpace.norm_eq,Fin.sum_univ_three]
  have total:‖X p‖≤‖P p‖+|t|:=by
    have tri:=dist_triangle (X p) z 0
    rw [dist_zero_right,dist_zero_right,zn] at tri
    exact (the_norm_of_the_true_two_axis_projection_is_the_distance_to_the_common_perpendicular s p) ▸ tri
  have ht:a*|t| ≤ max R (B'/δ):=by
    apply le_trans (mul_le_mul_of_nonneg_left (bound p) pos.le)
    rw [mul_max_of_nonneg _ _ pos.le]
    apply max_le
    · exact (mul_le_of_le_one_left rp.le small).trans (le_max_left _ _)
    · apply le_trans _ (le_max_right _ _)
      simpa only [←mul_div_assoc] using div_le_div_of_nonneg_right pc dp.le
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos pos]
  exact (mul_le_mul_of_nonneg_left total pos.le).trans (by rw [mul_add];exact add_le_add pc ht)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.true_third_axis_cone_exclusion_controls_every_physical_height_above_each_bounded_scaled_projection
