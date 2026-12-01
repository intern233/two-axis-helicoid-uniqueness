import TwoAxisHelicoid.HorizontalLineCoordinates
import TwoAxisHelicoid.TwoSphereBridgeRay

namespace TwoAxisHelicoid
open Complex Set Matrix
open scoped ComplexConjugate

/-- Equal-height distinct centers determine a genuine unit horizontal
direction; both its norm and its actual Cartesian reconstruction are
derived from their physical separation. -/
theorem horizontal_pair_unit_direction {c d : Fin 3 → ℝ} {s : ℝ}
    (positive : 0<s) (height : d 2=c 2)
    (distance : ‖coordinateToEuclidean (d-c)‖=s) :
    ∃ u : ℂ, ‖u‖=1 ∧ d=c+s • ![u.re,u.im,0] := by
  let z : ℂ := ⟨d 0-c 0,d 1-c 1⟩
  have squared : ‖z‖^2=s^2 := by
    have physical := bridge_cartesian_norm_sq (d-c)
    rw [distance] at physical
    rw [←Complex.normSq_eq_norm_sq]
    change (d 0-c 0)*(d 0-c 0)+(d 1-c 1)*(d 1-c 1)=s^2
    change s^2=(d 0-c 0)^2+(d 1-c 1)^2+(d 2-c 2)^2 at physical
    rw [height,sub_self,zero_pow (by decide : (2:ℕ)≠0),add_zero] at physical
    nlinarith
  have normZ : ‖z‖=s := (sq_eq_sq₀ (norm_nonneg z) positive.le).mp squared
  let u := s⁻¹ • z
  have unit : ‖u‖=1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr positive),normZ,
      inv_mul_cancel₀ positive.ne']
  refine ⟨u,unit,?_⟩
  ext j
  fin_cases j
  · change d 0=c 0+s*u.re
    rw [show u.re=s⁻¹*(d 0-c 0) by simp [u,z,Complex.real_smul]]
    rw [←mul_assoc,mul_inv_cancel₀ positive.ne',one_mul]
    ring
  · change d 1=c 1+s*u.im
    rw [show u.im=s⁻¹*(d 1-c 1) by simp [u,z,Complex.real_smul]]
    rw [←mul_assoc,mul_inv_cancel₀ positive.ne',one_mul]
    ring
  · simpa using height

theorem unit_vertical_rotation_physical_norm {u : ℂ} (unit : ‖u‖=1)
    (Q : Fin 3 → ℝ) :
    ‖coordinateToEuclidean (verticalRotation u Q)‖=‖coordinateToEuclidean Q‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [EuclideanSpace.real_norm_sq_eq,coordinateToEuclidean_apply]
  exact verticalRotation_preserves_squared_length unit Q

/-- The chosen bridge coordinates preserve every physical distance,
including the distances defining the balls and connecting tubes. -/
theorem lineAxisCoordinates_physical_distance (u : ℂ) (unit : ‖u‖=1)
    (c P Q : Fin 3 → ℝ) :
    ‖coordinateToEuclidean (lineAxisCoordinates u unit c P-lineAxisCoordinates u unit c Q)‖=
      ‖coordinateToEuclidean (P-Q)‖ := by
  change ‖coordinateToEuclidean (verticalRotation (conj u) (P-c)-
    verticalRotation (conj u) (Q-c))‖=_
  rw [←map_sub,show (P-c)-(Q-c)=P-Q by abel]
  exact unit_vertical_rotation_physical_norm (by simpa using unit) _

/-- The actual two-center configuration can be moved to the standard
horizontal bridge configuration by a vertical rotation and translation.
No coordinate placement is imposed on the candidate surface. -/
theorem horizontal_bridge_standard_coordinates {c d : Fin 3 → ℝ} {B : ℝ}
    (positive : 0<B) (height : d 2=c 2)
    (distance : ‖coordinateToEuclidean (d-c)‖=5*B/2) :
    ∃ (u : ℂ) (unit : ‖u‖=1),
      lineAxisCoordinates u unit c c=0 ∧
      lineAxisCoordinates u unit c d=horizontalBridgeCenter B ∧
      (∀ P : Fin 3 → ℝ, lineAxisCoordinates u unit c P 2=P 2-c 2) ∧
      ∀ P Q : Fin 3 → ℝ,
        ‖coordinateToEuclidean (lineAxisCoordinates u unit c P-lineAxisCoordinates u unit c Q)‖=
          ‖coordinateToEuclidean (P-Q)‖ := by
  obtain ⟨u,unit,second⟩ := horizontal_pair_unit_direction (by positivity) height distance
  refine ⟨u,unit,?_,?_,fun _ => rfl,lineAxisCoordinates_physical_distance u unit c⟩
  · change verticalRotation (conj u) (c-c)=0
    rw [sub_self,map_zero]
  · rw [second,lineAxisCoordinates_line]
    rfl

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.horizontal_bridge_standard_coordinates
