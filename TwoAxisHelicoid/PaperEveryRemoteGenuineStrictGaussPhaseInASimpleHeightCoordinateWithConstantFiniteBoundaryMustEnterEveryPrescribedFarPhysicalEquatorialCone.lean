import TwoAxisHelicoid.PaperAOneSidedBoundedHarmonicFunctionOnAnyOpenExteriorPlanePhaseCannotExceedItsFiniteFrontierUpperBound
import TwoAxisHelicoid.PaperCentralGaussBadLocus
namespace TwoAxisHelicoid.Paper
open Complex Set Metric Filter Topology Bornology InnerProductSpace
noncomputable section

/-- A strict component of either sign of the actual logarithmic Gauss modulus
whose whole closure lies in the exterior height chart has points arbitrarily
far inside every prescribed horizontal cone. The sign level is arbitrary. -/
theorem every_remote_nonempty_strict_gauss_phase_with_its_true_constant_boundary_meets_every_far_physical_equatorial_cone
    {X : ℂ→Fin 3→ℝ} {U : Set ℂ} (direct : Bool) (op : IsOpen U)
    (away : ∀ z∈closure U, 1≤‖z‖) (no : U.Nonempty) {c b : ℝ}
    (H : ∀ z∈closure U, ∀ i,HarmonicAt (fun w=>X w i) z)
    (C : ∀ z∈closure U,ConformalCoordinateDerivatives X z)
    (height : ∀ z∈closure U,(fun w=>X w 2)=ᶠ[𝓝 z] fun w=>w.re+b)
    (side : ∀ z∈U,c<Real.log ‖centralGaussSide direct X z‖)
    (edge : ∀ z∈frontier U,Real.log ‖centralGaussSide direct X z‖≤c)
    {P : ℂ→ℂ} (square : ∀z∈U, centralHorizontalSquare X z=‖P z‖^2)
    (R : ℝ) {η : ℝ} (ep : 0<η) :
    ∃ z∈U, R<‖P z‖ ∧ |X z 2|<η*‖P z‖ := by
  by_contra! miss
  let A := max 0 R+η⁻¹*|b|
  let B := η⁻¹
  have bp : 0≤B := (inv_pos.mpr ep).le
  have ap : 0≤A := add_nonneg (le_max_left _ _) (mul_nonneg bp (abs_nonneg _))
  let m := max 0 c
  have mc : c≤m := le_max_right _ _
  have upper (w : ℂ) (hw : w∈U) : Real.log ‖centralGaussSide direct X w‖≤m+8*B^2 := by
    apply actual_gauss_bound_of_bad_locus_in_cone direct op ap bp (le_max_left _ _) H C height _ (fun z hz=>(edge z hz).trans mc) hw
    intro z hz _
    rw [square z hz]
    apply pow_le_pow_left₀ (norm_nonneg _)
    by_cases far : R<‖P z‖
    · have h := miss z hz far
      have xv := (height z (subset_closure hz)).self_of_nhds
      change X z 2=z.re+b at xv
      rw [xv] at h
      have realle := Complex.abs_re_le_norm z
      have rad : ‖P z‖≤(|z.re|+|b|)/η := (le_div_iff₀ ep).mpr (by
        rw [mul_comm];exact h.trans (abs_add_le _ _))
      dsimp only [A,B]
      rw [div_eq_inv_mul] at rad
      nlinarith [mul_le_mul_of_nonneg_left realle bp,(le_max_left 0 R)]
    · exact (le_of_not_gt far).trans ((le_max_right _ _).trans
        (le_add_of_nonneg_right (mul_nonneg bp (abs_nonneg _)) |>.trans
          (le_add_of_nonneg_right (mul_nonneg bp (norm_nonneg _)))))
  have bounded := an_upper_bounded_harmonic_function_on_an_arbitrary_exterior_plane_region_does_not_exceed_its_frontier_bound
    op away (fun z hz=>by
      obtain ⟨an,nz⟩:=normalized_height_gauss_side_analytic_ne_zero direct (H z hz) (C z hz) (height z hz)
      exact an.harmonicAt_log_norm nz) upper edge
  obtain ⟨z,hz⟩ := no
  exact (side z hz).not_ge (bounded z hz)
end
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_remote_nonempty_strict_gauss_phase_with_its_true_constant_boundary_meets_every_far_physical_equatorial_cone
