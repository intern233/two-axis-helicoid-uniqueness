import TwoAxisHelicoid.GaussPolarRadialGeodesic
import TwoAxisHelicoid.NormalPlaneProjectionIsomorphism

/-!
# CM II (1.16)–(1.17): radial curves of a Gauss polar immersion

Along the radial curve `t ↦ F(t u)` (`‖u‖ = 1`) with curvature scale `κ ≤ K`:

* the unit tangent turns at rate at most `K` (`radial_tangent_variation`), because the
  acceleration `d²F(u, u)` is normal with `‖d²F(u, u)‖ ≤ κ` (`radial_acceleration_bound`);
* the curve stays within `K (t - a)²` of its tangent line (`radial_position_deviation`);
* the curve is `1`-Lipschitz from the origin (`radial_position_lipschitz`);
* with a nearly constant normal `e` (`‖N(a u) - e‖ ≤ δ`), the projection to `e⊥` satisfies
  `(t - a)(1 - δ) - K (t - a)² - a ≤ ‖Π_e (F(t u) - F(0))‖` (`radial_projection_lower`).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Complex Filter Metric Topology
open scoped ContDiff Topology RealInnerProductSpace

namespace GaussPolarImmersion
variable {F : ℂ → Fin 3 → ℝ} {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ} {κ : ℂ → ℝ} {R : ℝ}

/-- The acceleration of a unit radial curve is bounded by the curvature scale. -/
theorem radial_unit_acceleration_bound (h : GaussPolarImmersion F b κ R) {u : ℂ}
    (unit : ‖u‖ = 1) {τ : ℝ} (hτ : 0 < τ) (hz : τ • u ∈ ball (0:ℂ) R) :
    ‖coordinateToEuclidean (fderiv ℝ (fderiv ℝ F) (τ • u) u u)‖ ≤ κ (τ • u) := by
  have hb := h.radial_acceleration_bound hz
  have scale : fderiv ℝ (fderiv ℝ F) (τ • u) (τ • u) (τ • u) =
      (τ * τ) • fderiv ℝ (fderiv ℝ F) (τ • u) u u := by
    rw [ContinuousLinearMap.map_smul₂, map_smul, smul_smul]
  have hτ2 : 0 < τ * τ := mul_pos hτ hτ
  have n1 : ‖coordinateToEuclidean ((τ * τ) • fderiv ℝ (fderiv ℝ F) (τ • u) u u)‖ =
      τ * τ * ‖coordinateToEuclidean (fderiv ℝ (fderiv ℝ F) (τ • u) u u)‖ := by
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hτ2]
  have n2 : ‖τ • u‖ = τ := by
    rw [norm_smul, unit, mul_one, Real.norm_eq_abs, abs_of_pos hτ]
  rw [scale, n1, n2] at hb
  have : τ * τ * ‖coordinateToEuclidean (fderiv ℝ (fderiv ℝ F) (τ • u) u u)‖ ≤
      τ * τ * κ (τ • u) := by nlinarith [hb]
  exact le_of_mul_le_mul_left this hτ2

theorem ray_hasDerivAt (u : ℂ) (τ : ℝ) : HasDerivAt (fun t : ℝ => t • u) u τ := by
  simpa using (hasDerivAt_id τ).smul_const u

/-- Derivative of the unit tangent of a radial curve. -/
theorem radial_tangent_hasDerivAt (h : GaussPolarImmersion F b κ R) {u : ℂ} {τ : ℝ}
    (hz : τ • u ∈ ball (0:ℂ) R) :
    HasDerivAt (fun t : ℝ => coordinateToEuclidean (fderiv ℝ F (t • u) u))
      (coordinateToEuclidean (fderiv ℝ (fderiv ℝ F) (τ • u) u u)) τ := by
  have hD := (h.fderiv_hasFDerivAt hz).comp_hasDerivAt τ (ray_hasDerivAt u τ)
  have happ := hD.clm_apply (hasDerivAt_const τ u)
  simp only [map_zero, add_zero] at happ
  exact coordinateToEuclidean.hasFDerivAt.comp_hasDerivAt τ happ

/-- Derivative of the position along a radial curve. -/
theorem radial_position_hasDerivAt (h : GaussPolarImmersion F b κ R) {u : ℂ} {τ : ℝ}
    (hz : τ • u ∈ ball (0:ℂ) R) :
    HasDerivAt (fun t : ℝ => coordinateToEuclidean (F (t • u)))
      (coordinateToEuclidean (fderiv ℝ F (τ • u) u)) τ := by
  have hF := ((h.smooth _ hz).differentiableAt (by simp)).hasFDerivAt
  exact coordinateToEuclidean.hasFDerivAt.comp_hasDerivAt τ
    (hF.comp_hasDerivAt τ (ray_hasDerivAt u τ))

/-- The unit tangent of a radial curve turns at rate at most `K`. -/
theorem radial_tangent_variation (h : GaussPolarImmersion F b κ R) {u : ℂ} (unit : ‖u‖ = 1)
    {a t K : ℝ} (ha : 0 < a) (hat : a ≤ t) (htR : t < R)
    (bound : ∀ τ ∈ Icc a t, κ (τ • u) ≤ K) :
    ‖coordinateToEuclidean (fderiv ℝ F (t • u) u) -
      coordinateToEuclidean (fderiv ℝ F (a • u) u)‖ ≤ K * (t - a) := by
  have mem : ∀ τ ∈ Icc a t, τ • u ∈ ball (0:ℂ) R := fun τ hτ =>
    smul_mem_ball unit (ha.le.trans hτ.1) (hτ.2.trans_lt htR)
  have bnd : ∀ τ ∈ Ico a t,
      ‖coordinateToEuclidean (fderiv ℝ (fderiv ℝ F) (τ • u) u u)‖ ≤ K := by
    intro τ hτ
    have hτ' : τ ∈ Icc a t := Ico_subset_Icc_self hτ
    exact (h.radial_unit_acceleration_bound unit (ha.trans_le hτ'.1) (mem τ hτ')).trans
      (bound τ hτ')
  exact norm_image_sub_le_of_norm_deriv_le_segment'
    (fun τ hτ => (h.radial_tangent_hasDerivAt (mem τ hτ)).hasDerivWithinAt) bnd t
    (right_mem_Icc.mpr hat)

/-- A radial curve stays within `K (t - a)²` of its tangent line. -/
theorem radial_position_deviation (h : GaussPolarImmersion F b κ R) {u : ℂ} (unit : ‖u‖ = 1)
    {a t K : ℝ} (ha : 0 < a) (hat : a ≤ t) (htR : t < R)
    (bound : ∀ τ ∈ Icc a t, κ (τ • u) ≤ K) :
    ‖coordinateToEuclidean (F (t • u)) - coordinateToEuclidean (F (a • u)) -
      (t - a) • coordinateToEuclidean (fderiv ℝ F (a • u) u)‖ ≤ K * (t - a) * (t - a) := by
  have mem : ∀ τ ∈ Icc a t, τ • u ∈ ball (0:ℂ) R := fun τ hτ =>
    smul_mem_ball unit (ha.le.trans hτ.1) (hτ.2.trans_lt htR)
  let c := coordinateToEuclidean (fderiv ℝ F (a • u) u)
  have deriv : ∀ τ ∈ Icc a t, HasDerivAt
      (fun s : ℝ => coordinateToEuclidean (F (s • u)) - (s - a) • c)
      (coordinateToEuclidean (fderiv ℝ F (τ • u) u) - c) τ := by
    intro τ hτ
    have hlin : HasDerivAt (fun s : ℝ => (s - a) • c) c τ := by
      simpa using ((hasDerivAt_id τ).sub_const a).smul_const c
    exact (h.radial_position_hasDerivAt (mem τ hτ)).sub hlin
  have bnd : ∀ τ ∈ Ico a t,
      ‖coordinateToEuclidean (fderiv ℝ F (τ • u) u) - c‖ ≤ K * (t - a) := by
    intro τ hτ
    have hτ' : τ ∈ Icc a t := Ico_subset_Icc_self hτ
    have hv := h.radial_tangent_variation unit ha hτ'.1 (hτ'.2.trans_lt htR)
      (fun σ hσ => bound σ ⟨hσ.1, hσ.2.trans hτ'.2⟩)
    have K0 : 0 ≤ K := (h.nonnegative _).trans (bound a (left_mem_Icc.mpr hat))
    exact hv.trans (mul_le_mul_of_nonneg_left (by linarith [hτ'.2]) K0)
  have mv := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun τ hτ => (deriv τ hτ).hasDerivWithinAt) bnd t (right_mem_Icc.mpr hat)
  simp only [sub_self, zero_smul, sub_zero] at mv
  have e : coordinateToEuclidean (F (t • u)) - (t - a) • c - coordinateToEuclidean (F (a • u)) =
      coordinateToEuclidean (F (t • u)) - coordinateToEuclidean (F (a • u)) - (t - a) • c := by
    abel
  rw [e] at mv
  exact mv

/-- A radial curve is `1`-Lipschitz from the origin. -/
theorem radial_position_lipschitz (h : GaussPolarImmersion F b κ R) {u : ℂ} (unit : ‖u‖ = 1)
    {t : ℝ} (ht : 0 ≤ t) (htR : t < R) :
    ‖coordinateToEuclidean (F (t • u)) - coordinateToEuclidean (F 0)‖ ≤ t := by
  have R0 : 0 < R := ht.trans_lt htR
  have mem : ∀ τ ∈ Icc 0 t, τ • u ∈ ball (0:ℂ) R := fun τ hτ =>
    smul_mem_ball unit hτ.1 (hτ.2.trans_lt htR)
  have speed : ∀ τ ∈ Icc 0 t, ‖coordinateToEuclidean (fderiv ℝ F (τ • u) u)‖ ≤ 1 := by
    intro τ hτ
    rcases eq_or_lt_of_le hτ.1 with h0 | hpos
    · subst h0
      have hc : ContinuousAt (fun s : ℝ => ‖coordinateToEuclidean (fderiv ℝ F (s • u) u)‖) 0 := by
        have hray : ContinuousAt (fun s : ℝ => s • u) 0 := (ray_hasDerivAt u 0).continuousAt
        have hDc := (h.fderiv_hasFDerivAt (mem 0 hτ)).continuousAt
        have hD : ContinuousAt (fun s : ℝ => fderiv ℝ F (s • u)) 0 :=
          ContinuousAt.comp (g := fderiv ℝ F) (f := fun s : ℝ => s • u) (x := (0:ℝ)) hDc hray
        exact (coordinateToEuclidean.continuous.continuousAt.comp
          (hD.clm_apply continuousAt_const)).norm
      have ev : ∀ᶠ s in 𝓝[>] (0:ℝ),
          ‖coordinateToEuclidean (fderiv ℝ F (s • u) u)‖ ≤ 1 := by
        have small : ∀ᶠ s in 𝓝[>] (0:ℝ), s < R := nhdsWithin_le_nhds (Iio_mem_nhds R0)
        filter_upwards [small, self_mem_nhdsWithin] with s hs hs0
        exact (h.radial_speed unit (ne_of_gt hs0) (smul_mem_ball unit (le_of_lt hs0) hs)).le
      exact le_of_tendsto (hc.tendsto.mono_left nhdsWithin_le_nhds) ev
    · exact (h.radial_speed unit (ne_of_gt hpos) (mem τ hτ)).le
  have mv := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun τ hτ => (h.radial_position_hasDerivAt (mem τ hτ)).hasDerivWithinAt)
    (fun τ hτ => speed τ (Ico_subset_Icc_self hτ)) t (right_mem_Icc.mpr ht)
  simpa using mv

/-- **CM II (1.17).** Projection of a radial curve to a nearly normal plane. -/
theorem radial_projection_lower (h : GaussPolarImmersion F b κ R) {u : ℂ} (unit : ‖u‖ = 1)
    {a t K δ : ℝ} (ha : 0 < a) (hat : a ≤ t) (htR : t < R)
    (bound : ∀ τ ∈ Icc a t, κ (τ • u) ≤ K) {e : SurfaceEuclideanSpace} (unitE : ‖e‖ = 1)
    (tilt : ‖euclideanUnitChartNormal F (a • u) - e‖ ≤ δ) :
    (t - a) * (1 - δ) - K * (t - a) * (t - a) - a ≤
      ‖fixedNormalProjection e (coordinateToEuclidean (F (t • u)) - coordinateToEuclidean (F 0))‖ := by
  have memA : a • u ∈ ball (0:ℂ) R := smul_mem_ball unit ha.le (hat.trans_lt htR)
  let c := coordinateToEuclidean (fderiv ℝ F (a • u) u)
  have cUnit : ‖c‖ = 1 := h.radial_speed unit (ne_of_gt ha) memA
  have cNormal : ⟪euclideanUnitChartNormal F (a • u), c⟫ = 0 := h.normal_tangent memA u
  have projLe (x : SurfaceEuclideanSpace) : ‖fixedNormalProjection e x‖ ≤ ‖x‖ := by
    rw [← normalReferencePlane_projection unitE]
    exact (normalReferencePlane e).norm_orthogonalProjectionOnto_apply_le x
  have projValue (x : SurfaceEuclideanSpace) : fixedNormalProjection e x = x - ⟪e, x⟫ • e := by
    simp [fixedNormalProjection]
  have tiltC : 1 - δ ≤ ‖fixedNormalProjection e c‖ := by
    have hec : |⟪e, c⟫| ≤ δ := by
      have split : ⟪e, c⟫ = ⟪e - euclideanUnitChartNormal F (a • u), c⟫ := by
        rw [inner_sub_left, cNormal, sub_zero]
      rw [split]
      calc |⟪e - euclideanUnitChartNormal F (a • u), c⟫|
          ≤ ‖e - euclideanUnitChartNormal F (a • u)‖ * ‖c‖ := abs_real_inner_le_norm _ _
        _ ≤ δ := by rw [cUnit, mul_one, norm_sub_rev]; exact tilt
    rw [projValue]
    have tri := norm_sub_norm_le c (⟪e, c⟫ • e)
    rw [norm_smul, unitE, mul_one, Real.norm_eq_abs, cUnit] at tri
    linarith
  have dev := h.radial_position_deviation unit ha hat htR bound
  have lip := h.radial_position_lipschitz unit ha.le (hat.trans_lt htR)
  set P := fixedNormalProjection e with hP
  have decomposition : coordinateToEuclidean (F (t • u)) - coordinateToEuclidean (F 0) =
      (coordinateToEuclidean (F (t • u)) - coordinateToEuclidean (F (a • u)) - (t - a) • c) +
        (t - a) • c + (coordinateToEuclidean (F (a • u)) - coordinateToEuclidean (F 0)) := by
    abel
  rw [decomposition, map_add, map_add, map_smul]
  have n1 := projLe (coordinateToEuclidean (F (t • u)) - coordinateToEuclidean (F (a • u)) -
    (t - a) • c)
  have n3 := projLe (coordinateToEuclidean (F (a • u)) - coordinateToEuclidean (F 0))
  have nmid : ‖(t - a) • P c‖ = (t - a) * ‖P c‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have tri1 := norm_add_le (P (coordinateToEuclidean (F (t • u)) -
    coordinateToEuclidean (F (a • u)) - (t - a) • c) + (t - a) • P c)
    (P (coordinateToEuclidean (F (a • u)) - coordinateToEuclidean (F 0)))
  have rev1 := norm_sub_norm_le ((t - a) • P c) (-(P (coordinateToEuclidean (F (t • u)) -
    coordinateToEuclidean (F (a • u)) - (t - a) • c)))
  have rev2 := norm_sub_norm_le (P (coordinateToEuclidean (F (t • u)) -
    coordinateToEuclidean (F (a • u)) - (t - a) • c) + (t - a) • P c)
    (-(P (coordinateToEuclidean (F (a • u)) - coordinateToEuclidean (F 0))))
  rw [sub_neg_eq_add, norm_neg] at rev1 rev2
  rw [add_comm ((t - a) • P c)] at rev1
  have hta : 0 ≤ t - a := by linarith
  have mid : (t - a) * (1 - δ) ≤ (t - a) * ‖P c‖ := mul_le_mul_of_nonneg_left tiltC hta
  linarith

end GaussPolarImmersion

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.GaussPolarImmersion.radial_tangent_variation
#print axioms TwoAxisHelicoid.GaussPolarImmersion.radial_position_deviation
#print axioms TwoAxisHelicoid.GaussPolarImmersion.radial_position_lipschitz
#print axioms TwoAxisHelicoid.GaussPolarImmersion.radial_projection_lower
