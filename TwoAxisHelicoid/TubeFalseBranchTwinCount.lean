import TwoAxisHelicoid.FinitePlaneWinding
import TwoAxisHelicoid.PlaneDerivativeOrientation
import TwoAxisHelicoid.ConformalPlaneDistortion
import TwoAxisHelicoid.DirectionalSpinFrame
import TwoAxisHelicoid.Vendor.Plateau.Topology.ClosedBall.Retraction
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# False branch points, part 2: the signed count over a generic value

branch-point-study §4.4, "the count". For a map `P` of the closed unit disk to the plane
(in the application `P = Π ∘ X`), a value `w` that is missed on the unit circle and is a
regular value inside has a finite fibre `Z`, and

`∑_{z ∈ Z} sgn det DP(z) = deg (θ ↦ P(e^{iθ}) - w)`.

* `tube_twin_signed_count`: the formula, from `winding_sum_of_finite_plane_singularities`
  applied to the radial retraction of the disk (the pattern of `loop_linking_spanning_disk_degree`)
  and the local orientations `hasFDerivAt_positive_local_orientation` /
  `hasFDerivAt_negative_local_orientation`.
* `tube_twin_trace_degree`: if the boundary trace is `γ ∘ σ` with `deg σ = d`, and `P ∘ γ` winds
  once around `w`, the boundary loop of `P` has degree `d` (`HasOrientationCircleDegree.comp`).
* `tube_twin_generic_value`: Sard. In any ball there is a value off a given countable set at
  which every preimage in a given set of differentiability is regular
  (`MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero`).
* Plane Jacobians: multiplicativity, injectivity iff nonzero Jacobian, positivity for maps
  within `1/2` of the identity.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Metric Filter Topology MeasureTheory
open DifferentialGeometry.Topology
open scoped Topology

/-! ### Plane Jacobians -/

theorem tube_twin_jacobian_comp (L₁ L₂ : ℂ →L[ℝ] ℂ) :
    planeRealJacobian (L₁.comp L₂) = planeRealJacobian L₁ * planeRealJacobian L₂ := by
  simp only [planeRealJacobian, ContinuousLinearMap.comp_apply]
  rw [real_linear_complex_expansion L₁ (L₂ 1), real_linear_complex_expansion L₁ (L₂ I)]
  simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

theorem tube_twin_injective_of_jacobian {L : ℂ →L[ℝ] ℂ} (h : planeRealJacobian L ≠ 0) :
    Function.Injective L := by
  refine (injective_iff_map_eq_zero L).mpr fun v hv => ?_
  rw [real_linear_complex_expansion L v] at hv
  have h1 := congrArg Complex.re hv
  have h2 := congrArg Complex.im hv
  simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul,
    Complex.zero_re, Complex.zero_im] at h1 h2
  have e1 : v.re * planeRealJacobian L = 0 := by
    unfold planeRealJacobian
    linear_combination (L I).im * h1 - (L I).re * h2
  have e2 : v.im * planeRealJacobian L = 0 := by
    unfold planeRealJacobian
    linear_combination (L 1).re * h2 - (L 1).im * h1
  apply Complex.ext
  · simpa using (mul_eq_zero.mp e1).resolve_right h
  · simpa using (mul_eq_zero.mp e2).resolve_right h

theorem tube_twin_jacobian_ne_zero {L : ℂ →L[ℝ] ℂ} (h : Function.Injective L) :
    planeRealJacobian L ≠ 0 := by
  intro hJ
  unfold planeRealJacobian at hJ
  have key : ∀ v : ℂ, L v = v.re • L 1 + v.im • L I := real_linear_complex_expansion L
  have L1 : L 1 ≠ 0 := by
    intro h0
    exact one_ne_zero (h (h0.trans (map_zero L).symm))
  by_cases hz : (L I).im = 0 ∧ (L 1).im = 0
  · have hv : L ⟨(L I).re, -(L 1).re⟩ = 0 := by
      rw [key]
      apply Complex.ext
      · simp only [Complex.add_re, Complex.smul_re, smul_eq_mul, Complex.zero_re]
        ring
      · simp only [Complex.add_im, Complex.smul_im, smul_eq_mul, Complex.zero_im, hz.1, hz.2]
        ring
    have h0 := h (hv.trans (map_zero L).symm)
    have hre : (L 1).re = 0 := by
      have := congrArg Complex.im h0
      simp only [Complex.zero_im] at this
      linarith
    exact L1 (Complex.ext (by simp [hre]) (by simp [hz.2]))
  · have hv : L ⟨(L I).im, -(L 1).im⟩ = 0 := by
      rw [key]
      apply Complex.ext
      · simp only [Complex.add_re, Complex.smul_re, smul_eq_mul, Complex.zero_re]
        linarith
      · simp only [Complex.add_im, Complex.smul_im, smul_eq_mul, Complex.zero_im]
        ring
    have h0 := h (hv.trans (map_zero L).symm)
    apply hz
    constructor
    · simpa using congrArg Complex.re h0
    · have := congrArg Complex.im h0
      simp only [Complex.zero_im] at this
      linarith

/-- A real-linear map within `1/2` of the identity preserves orientation. -/
theorem tube_twin_jacobian_pos_of_near_id {L : ℂ →L[ℝ] ℂ} (near : ∀ w, ‖L w - w‖ ≤ ‖w‖ / 2) :
    0 < planeRealJacobian L := by
  have ha := near 1
  have hb := near I
  rw [norm_one] at ha
  rw [Complex.norm_I] at hb
  have ha' : (L 1 - 1).re ^ 2 + (L 1 - 1).im ^ 2 ≤ 1 / 4 := by
    have := pow_le_pow_left₀ (norm_nonneg _) ha 2
    rw [Complex.sq_norm, Complex.normSq_apply] at this
    nlinarith
  have hb' : (L I - I).re ^ 2 + (L I - I).im ^ 2 ≤ 1 / 4 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hb 2
    rw [Complex.sq_norm, Complex.normSq_apply] at this
    nlinarith
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.I_re,
    Complex.I_im] at ha' hb'
  unfold planeRealJacobian
  nlinarith [sq_nonneg ((L 1).im + (L I).re), sq_nonneg ((L 1).re - 1 + ((L I).im - 1) + 1)]

/-! ### The signed count -/

/-- The orientation sign of a real-linear map of the plane. -/
def tube_twin_sign (L : ℂ →L[ℝ] ℂ) : ℤ := if 0 < planeRealJacobian L then 1 else -1

theorem tube_twin_sign_eq_of_jacobian_pos_mul {L L' : ℂ →L[ℝ] ℂ} {c : ℝ} (hc : 0 < c)
    (h : planeRealJacobian L = planeRealJacobian L' * c) : tube_twin_sign L = tube_twin_sign L' := by
  unfold tube_twin_sign
  rw [h]
  have iff : 0 < planeRealJacobian L' * c ↔ 0 < planeRealJacobian L' :=
    ⟨fun hp => pos_of_mul_pos_left hp hc.le, fun h' => mul_pos h' hc⟩
  simp only [iff]

/-- Points of the unit circle are values of `orientationRay`. -/
theorem tube_twin_sphere_ray {y : ℂ} (hy : y ∈ sphere (0:ℂ) 1) :
    orientationRay (planeOrientationDirection y) = y := by
  have hn : ‖y‖ = 1 := by simpa using hy
  have hy0 : y ≠ 0 := by
    intro h; rw [h, norm_zero] at hn; exact zero_ne_one hn
  have := planeOrientationDirection_reconstruct hy0
  rw [hn, one_smul] at this
  exact this

/-- **Signed count of a regular fibre.** If `w` is missed on the unit circle and its fibre in
the closed disk is a finite set `Z` of regular interior points, the boundary loop of `P`
winds around `w` exactly `∑_{z ∈ Z} sgn det DP(z)` times. -/
theorem tube_twin_signed_count {P : ℂ → ℂ} (cont : ContinuousOn P (closedBall 0 1)) {w : ℂ}
    (boundary : ∀ y ∈ sphere (0:ℂ) 1, P y ≠ w) (Z : Finset ℂ)
    (fibre : ∀ z ∈ closedBall (0:ℂ) 1, P z = w ↔ z ∈ Z) (inner : ∀ z ∈ Z, ‖z‖ < 1)
    (L : ℂ → ℂ →L[ℝ] ℂ) (deriv : ∀ z ∈ Z, HasFDerivAt P (L z) z)
    (regular : ∀ z ∈ Z, planeRealJacobian (L z) ≠ 0) :
    HasOrientationCircleDegree (fun a => planeOrientationDirection (P (orientationRay a) - w))
      (∑ z ∈ Z, tube_twin_sign (L z)) := by
  let ρ := ClosedBall.retraction (0:ℂ) zero_le_one
  let F := fun z : ℂ => planeOrientationDirection (P (ρ z) - w)
  have ne : ∀ z, z ∉ Z → P (ρ z) - w ≠ 0 := by
    intro z hz h0
    have hPw : P (ρ z) = w := sub_eq_zero.mp h0
    by_cases hb : z ∈ closedBall (0:ℂ) 1
    · rw [ClosedBall.retraction_apply_of_mem _ _ hb] at hPw
      exact hz ((fibre z hb).mp hPw)
    · exact boundary _ (ClosedBall.retraction_mem_sphere_of_not_mem (0:ℂ) zero_le_one hb) hPw
  have hPρ : Continuous fun z => P (ρ z) :=
    cont.comp_continuous (continuous_subtype_val.comp ρ.continuous) (fun z => (ρ z).2)
  have Fcont : ContinuousOn F (Z : Set ℂ)ᶜ := fun z hz =>
    ((planeOrientationDirection_continuousAt (ne z hz)).comp
      (f := fun y => P (ρ y) - w) (hPρ.sub continuous_const).continuousAt).continuousWithinAt
  have loc : ∀ z ∈ Z, HasLocalWinding F z (tube_twin_sign (L z)) := by
    intro z hz
    have hball : z ∈ ball (0:ℂ) 1 := mem_ball_zero_iff.mpr (inner z hz)
    have hcont : ∀ᶠ y in 𝓝 z, ContinuousAt P y := by
      filter_upwards [isOpen_ball.mem_nhds hball] with y hy
      exact cont.continuousAt (mem_of_superset (isOpen_ball.mem_nhds hy) ball_subset_closedBall)
    have orient : HasPlaneOrientationAt P z (tube_twin_sign (L z)) := by
      unfold tube_twin_sign
      split_ifs with h
      · exact hasFDerivAt_positive_local_orientation (deriv z hz) hcont h
      · exact hasFDerivAt_negative_local_orientation (deriv z hz) hcont
          (lt_of_le_of_ne (not_lt.mp h) (regular z hz))
    have hPz : P z = w := (fibre z (ball_subset_closedBall hball)).mpr hz
    obtain ⟨R, Rpos, hR⟩ := orient
    have base : HasLocalWinding (fun y => planeOrientationDirection (P y - w)) z
        (tube_twin_sign (L z)) := by
      refine ⟨R, Rpos, fun r hr => ?_⟩
      have h := hR r hr
      change HasOrientationCircleDegree
        (fun a => planeOrientationDirection (P (z + r • orientationRay a) - P z)) _ at h
      rwa [hPz] at h
    apply base.congr
    filter_upwards [ClosedBall.retraction_eventuallyEq_id (0:ℂ) zero_le_one hball] with y hy
    change planeOrientationDirection (P (ρ y) - w) = planeOrientationDirection (P y - w)
    rw [show (ρ y : ℂ) = y from hy]
  have sum := winding_sum_of_finite_plane_singularities Z F (fun z => tube_twin_sign (L z)) Fcont
    loc one_pos inner
  have e : (fun a => F ((1:ℝ) • orientationRay a)) =
      fun a => planeOrientationDirection (P (orientationRay a) - w) := by
    funext a
    have ha : orientationRay a ∈ closedBall (0:ℂ) 1 := by
      simp [mem_closedBall, dist_zero_right]
    change planeOrientationDirection (P (ρ ((1:ℝ) • orientationRay a)) - w) = _
    rw [one_smul, ClosedBall.retraction_apply_of_mem _ _ ha]
  rw [e] at sum
  exact sum

/-- **The boundary degree through the trace.** -/
theorem tube_twin_trace_degree {X : ℂ → Fin 3 → ℝ} {γ : OrientationCircle → Fin 3 → ℝ}
    {σ : OrientationCircle → OrientationCircle} (trace : ∀ a, X (orientationRay a) = γ (σ a))
    (P : (Fin 3 → ℝ) →L[ℝ] ℂ) {w : ℂ} {d : ℤ} (hσ : HasOrientationCircleDegree σ d)
    (wind : HasOrientationCircleDegree (fun a => planeOrientationDirection (P (γ a) - w)) 1) :
    HasOrientationCircleDegree
      (fun a => planeOrientationDirection (P (X (orientationRay a)) - w)) d := by
  have h := wind.comp hσ
  rw [one_mul] at h
  simpa only [Function.comp_def, trace] using h

/-! ### Generic values (Sard) -/

/-- **Generic regular value.** In every ball there is a point off a given countable set over
which every preimage in `U` (a set where `P` is differentiable) is regular. -/
theorem tube_twin_generic_value {P : ℂ → ℂ} {U : Set ℂ}
    (diff : ∀ z ∈ U, DifferentiableAt ℝ P z) {C : Set ℂ} (countable : C.Countable) (q : ℂ)
    {ρ : ℝ} (ρpos : 0 < ρ) :
    ∃ w ∈ ball q ρ, w ∉ C ∧ ∀ z ∈ U, P z = w → planeRealJacobian (fderiv ℝ P z) ≠ 0 := by
  set S := {z | z ∈ U ∧ planeRealJacobian (fderiv ℝ P z) = 0} with hS
  have null : volume (P '' S) = 0 := by
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (f' := fun z => fderiv ℝ P z)
    · intro z hz
      exact (diff z hz.1).hasFDerivAt.hasFDerivWithinAt
    · intro z hz
      rw [complex_real_det_eq]
      exact hz.2
  have nullC : volume C = 0 := countable.measure_zero volume
  have pos : 0 < volume (ball q ρ) := measure_ball_pos volume q ρpos
  by_contra hno
  have sub : ball q ρ ⊆ P '' S ∪ C := by
    intro w hw
    by_cases hC : w ∈ C
    · exact Or.inr hC
    · left
      by_contra hnot
      apply hno
      refine ⟨w, hw, hC, fun z hz hPz hJ => hnot ⟨z, ⟨hz, hJ⟩, hPz⟩⟩
  exact pos.ne' (measure_mono_null sub (measure_union_null null nullC))

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.tube_twin_jacobian_comp
#print axioms TwoAxisHelicoid.tube_twin_injective_of_jacobian
#print axioms TwoAxisHelicoid.tube_twin_jacobian_ne_zero
#print axioms TwoAxisHelicoid.tube_twin_jacobian_pos_of_near_id
#print axioms TwoAxisHelicoid.tube_twin_signed_count
#print axioms TwoAxisHelicoid.tube_twin_trace_degree
#print axioms TwoAxisHelicoid.tube_twin_generic_value
