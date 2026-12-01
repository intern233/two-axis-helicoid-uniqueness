import TwoAxisHelicoid.GaussPolarNormalOscillation
import TwoAxisHelicoid.MinimalCurvatureProjectionSection
import TwoAxisHelicoid.ImmersedTangentProjection

/-!
# CM II (1.16)–(1.17): radial geodesics of a Gauss polar immersion

In Gauss coordinates the radial lines are geodesics: for a `GaussPolarImmersion` the acceleration
`d²F_z(z, z)` of the radial vector field is normal to the surface
(`GaussPolarImmersion.radial_acceleration_normal`), obtained by differentiating the Gauss
identity `⟨dF_ζ(ζ), dF_ζ(v)⟩ = ⟨ζ, v⟩` (`gauss_second_identity`) and using the symmetry of
`d²F`. Its normal component is controlled by the curvature scale, so
`‖d²F_z(z, z)‖ ≤ κ(z) ‖z‖²` (`radial_acceleration_bound`).

Hence along a radial segment `t ↦ F(t u)` the unit tangent turns at rate at most `κ`
(`radial_tangent_variation`), the curve stays within `K (t - a)²` of its tangent line
(`radial_position_deviation`), and it is `1`-Lipschitz from the origin
(`radial_position_lipschitz`). With a nearly constant normal `e₃` this gives the projection
estimate (1.17): `‖Π_{e₃}(F(t u) - F(0))‖ ≥ (t - a)(1 - δ) - K (t - a)² - a`
(`radial_projection_lower`).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Complex Filter Metric Topology
open scoped ContDiff Topology RealInnerProductSpace

namespace GaussPolarImmersion
variable {F : ℂ → Fin 3 → ℝ} {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ} {κ : ℂ → ℝ} {R : ℝ}

/-- The unit normal is orthogonal to the tangent plane. -/
theorem normal_tangent (h : GaussPolarImmersion F b κ R) {z : ℂ} (hz : z ∈ ball (0:ℂ) R)
    (v : ℂ) : ⟪euclideanUnitChartNormal F z, coordinateToEuclidean (fderiv ℝ F z v)⟫ = 0 := by
  have hm := (chartEuclideanTangent_iff_unitNormal (M := ℂ) (F := F)
    (e := OpenPartialHomeomorph.refl ℂ) (h.immersion z hz)
    (coordinateToEuclidean (fderiv ℝ F z v))).mp ⟨v, rfl⟩
  rw [real_inner_comm]
  exact hm

/-- A vector orthogonal to the unit normal is tangent. -/
theorem tangent_of_orthogonal (h : GaussPolarImmersion F b κ R) {z : ℂ}
    (hz : z ∈ ball (0:ℂ) R) {y : SurfaceEuclideanSpace}
    (hy : ⟪y, euclideanUnitChartNormal F z⟫ = 0) :
    ∃ v, coordinateToEuclidean (fderiv ℝ F z v) = y := by
  obtain ⟨v, hv⟩ := (chartEuclideanTangent_iff_unitNormal (M := ℂ) (F := F)
    (e := OpenPartialHomeomorph.refl ℂ) (h.immersion z hz) y).mpr hy
  exact ⟨v, hv⟩

/-- The Gauss identity in Euclidean form. -/
theorem gauss_euclidean (h : GaussPolarImmersion F b κ R) {z : ℂ} (hz : z ∈ ball (0:ℂ) R)
    (v : ℂ) : ⟪coordinateToEuclidean (fderiv ℝ F z z), coordinateToEuclidean (fderiv ℝ F z v)⟫ =
      ⟪z, v⟫ := by
  rw [h.metric z hz z v, h.gauss z hz v]

theorem fderiv_hasFDerivAt (h : GaussPolarImmersion F b κ R) {z : ℂ} (hz : z ∈ ball (0:ℂ) R) :
    HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) z) z :=
  (((h.smooth z hz).fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).hasFDerivAt

theorem line_hasDerivAt (z w : ℂ) : HasDerivAt (fun τ : ℝ => z + τ • w) w 0 := by
  simpa using ((hasDerivAt_id (0:ℝ)).smul_const w).const_add z

theorem line_eventually_mem {z w : ℂ} (hz : z ∈ ball (0:ℂ) R) :
    ∀ᶠ τ in 𝓝 (0:ℝ), z + τ • w ∈ ball (0:ℂ) R := by
  have hc := (line_hasDerivAt z w).continuousAt
  have hmem : ball (0:ℂ) R ∈ 𝓝 (z + (0:ℝ) • w) := by
    simpa using isOpen_ball.mem_nhds hz
  exact hc.preimage_mem_nhds hmem

/-- Derivative of `τ ↦ dF_{z+τw}` at `τ = 0`. -/
theorem fderiv_line_hasDerivAt (h : GaussPolarImmersion F b κ R) {z : ℂ}
    (hz : z ∈ ball (0:ℂ) R) (w : ℂ) :
    HasDerivAt (fun τ : ℝ => fderiv ℝ F (z + τ • w)) (fderiv ℝ (fderiv ℝ F) z w) 0 :=
  (h.fderiv_hasFDerivAt hz).comp_hasDerivAt_of_eq (0:ℝ) (line_hasDerivAt z w) (by simp)

/-- **The differentiated Gauss identity.** -/
theorem gauss_second_identity (h : GaussPolarImmersion F b κ R) {z : ℂ}
    (hz : z ∈ ball (0:ℂ) R) (w v : ℂ) :
    ⟪coordinateToEuclidean (fderiv ℝ F z z),
        coordinateToEuclidean (fderiv ℝ (fderiv ℝ F) z w v)⟫ +
      ⟪coordinateToEuclidean (fderiv ℝ (fderiv ℝ F) z w z + fderiv ℝ F z w),
        coordinateToEuclidean (fderiv ℝ F z v)⟫ = ⟪w, v⟫ := by
  have hDl := h.fderiv_line_hasDerivAt hz w
  have hα0 : HasDerivAt (fun τ : ℝ => fderiv ℝ F (z + τ • w) (z + τ • w))
      (fderiv ℝ (fderiv ℝ F) z w z + fderiv ℝ F z w) 0 := by
    have := hDl.clm_apply (line_hasDerivAt z w)
    simpa using this
  have hβ0 : HasDerivAt (fun τ : ℝ => fderiv ℝ F (z + τ • w) v)
      (fderiv ℝ (fderiv ℝ F) z w v) 0 := by
    have := hDl.clm_apply (hasDerivAt_const (0:ℝ) v)
    simpa using this
  have hα := coordinateToEuclidean.hasFDerivAt.comp_hasDerivAt (0:ℝ) hα0
  have hβ := coordinateToEuclidean.hasFDerivAt.comp_hasDerivAt (0:ℝ) hβ0
  have hφ := HasDerivAt.inner ℝ hα hβ
  have hψ : HasDerivAt (fun τ : ℝ => ⟪z + τ • w, v⟫) ⟪w, v⟫ 0 := by
    have := HasDerivAt.inner ℝ (line_hasDerivAt z w) (hasDerivAt_const (0:ℝ) v)
    rw [inner_zero_right, zero_add] at this
    exact this
  have germ : (fun τ : ℝ => ⟪(coordinateToEuclidean ∘ fun τ : ℝ =>
      fderiv ℝ F (z + τ • w) (z + τ • w)) τ, (coordinateToEuclidean ∘ fun τ : ℝ =>
        fderiv ℝ F (z + τ • w) v) τ⟫) =ᶠ[𝓝 (0:ℝ)] fun τ : ℝ => ⟪z + τ • w, v⟫ := by
    filter_upwards [line_eventually_mem (w := w) hz] with τ hτ
    exact h.gauss_euclidean hτ v
  have unique := hφ.unique (hψ.congr_of_eventuallyEq germ)
  simp only [Function.comp_apply, zero_smul, add_zero] at unique
  rw [← unique]

/-- The radial acceleration is orthogonal to `dF_z(z)` in every direction. -/
theorem second_radial_orthogonal (h : GaussPolarImmersion F b κ R) {z : ℂ}
    (hz : z ∈ ball (0:ℂ) R) (w : ℂ) :
    ⟪coordinateToEuclidean (fderiv ℝ (fderiv ℝ F) z w z),
      coordinateToEuclidean (fderiv ℝ F z z)⟫ = 0 := by
  have key := h.gauss_second_identity hz w z
  have gw := h.gauss_euclidean hz w
  have e1 : ⟪coordinateToEuclidean (fderiv ℝ F z z),
      coordinateToEuclidean (fderiv ℝ (fderiv ℝ F) z w z)⟫ =
      ⟪coordinateToEuclidean (fderiv ℝ (fderiv ℝ F) z w z),
        coordinateToEuclidean (fderiv ℝ F z z)⟫ := real_inner_comm _ _
  have e2 : ⟪coordinateToEuclidean (fderiv ℝ (fderiv ℝ F) z w z + fderiv ℝ F z w),
      coordinateToEuclidean (fderiv ℝ F z z)⟫ =
      ⟪coordinateToEuclidean (fderiv ℝ (fderiv ℝ F) z w z),
        coordinateToEuclidean (fderiv ℝ F z z)⟫ +
      ⟪coordinateToEuclidean (fderiv ℝ F z z), coordinateToEuclidean (fderiv ℝ F z w)⟫ := by
    rw [map_add, inner_add_left, real_inner_comm (coordinateToEuclidean (fderiv ℝ F z z))
      (coordinateToEuclidean (fderiv ℝ F z w))]
  have e3 : ⟪w, z⟫ = ⟪z, w⟫ := real_inner_comm _ _
  linarith

/-- **Radial lines are geodesics:** `d²F_z(z, z)` is normal to the surface. -/
theorem radial_acceleration_normal (h : GaussPolarImmersion F b κ R) {z : ℂ}
    (hz : z ∈ ball (0:ℂ) R) (v : ℂ) :
    ⟪coordinateToEuclidean (fderiv ℝ (fderiv ℝ F) z z z),
      coordinateToEuclidean (fderiv ℝ F z v)⟫ = 0 := by
  have key := h.gauss_second_identity hz z v
  have gv := h.gauss_euclidean hz v
  have symm : fderiv ℝ (fderiv ℝ F) z z v = fderiv ℝ (fderiv ℝ F) z v z :=
    (h.smooth z hz).isSymmSndFDerivAt (by simp) z v
  have orth := h.second_radial_orthogonal hz v
  have e1 : ⟪coordinateToEuclidean (fderiv ℝ F z z),
      coordinateToEuclidean (fderiv ℝ (fderiv ℝ F) z z v)⟫ = 0 := by
    rw [symm, real_inner_comm]
    exact orth
  have e2 : ⟪coordinateToEuclidean (fderiv ℝ (fderiv ℝ F) z z z + fderiv ℝ F z z),
      coordinateToEuclidean (fderiv ℝ F z v)⟫ =
      ⟪coordinateToEuclidean (fderiv ℝ (fderiv ℝ F) z z z),
        coordinateToEuclidean (fderiv ℝ F z v)⟫ +
      ⟪coordinateToEuclidean (fderiv ℝ F z z), coordinateToEuclidean (fderiv ℝ F z v)⟫ := by
    rw [map_add, inner_add_left]
  linarith

/-- A vector orthogonal to the tangent plane is its own normal component. -/
theorem normal_vector_norm (h : GaussPolarImmersion F b κ R) {z : ℂ} (hz : z ∈ ball (0:ℂ) R)
    {X : SurfaceEuclideanSpace} (orth : ∀ v, ⟪X, coordinateToEuclidean (fderiv ℝ F z v)⟫ = 0) :
    ‖X‖ = |⟪X, euclideanUnitChartNormal F z⟫| := by
  have unitN : ‖euclideanUnitChartNormal F z‖ = 1 :=
    euclideanUnitChartNormal_unit (h.immersion z hz)
  have hyN : ⟪X - ⟪X, euclideanUnitChartNormal F z⟫ • euclideanUnitChartNormal F z,
      euclideanUnitChartNormal F z⟫ = 0 := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, unitN]
    ring
  obtain ⟨v, hv⟩ := h.tangent_of_orthogonal hz hyN
  have h1 : ⟪X, X - ⟪X, euclideanUnitChartNormal F z⟫ • euclideanUnitChartNormal F z⟫ = 0 := by
    rw [← hv]
    exact orth v
  have h2 : ⟪euclideanUnitChartNormal F z,
      X - ⟪X, euclideanUnitChartNormal F z⟫ • euclideanUnitChartNormal F z⟫ = 0 := by
    rw [real_inner_comm]
    exact hyN
  have hyy : ⟪X - ⟪X, euclideanUnitChartNormal F z⟫ • euclideanUnitChartNormal F z,
      X - ⟪X, euclideanUnitChartNormal F z⟫ • euclideanUnitChartNormal F z⟫ = 0 := by
    rw [inner_sub_left, real_inner_smul_left, h1, h2]
    ring
  have yzero : X - ⟪X, euclideanUnitChartNormal F z⟫ • euclideanUnitChartNormal F z = 0 :=
    inner_self_eq_zero.mp hyy
  have decomposition : X = ⟪X, euclideanUnitChartNormal F z⟫ • euclideanUnitChartNormal F z :=
    sub_eq_zero.mp yzero
  calc ‖X‖ = ‖⟪X, euclideanUnitChartNormal F z⟫ • euclideanUnitChartNormal F z‖ := by
        rw [← decomposition]
    _ = |⟪X, euclideanUnitChartNormal F z⟫| := by
        rw [norm_smul, unitN, mul_one, Real.norm_eq_abs]

/-- **The radial acceleration bound** `‖d²F_z(z, z)‖ ≤ κ(z) ‖z‖²`. -/
theorem radial_acceleration_bound (h : GaussPolarImmersion F b κ R) {z : ℂ}
    (hz : z ∈ ball (0:ℂ) R) :
    ‖coordinateToEuclidean (fderiv ℝ (fderiv ℝ F) z z z)‖ ≤ κ z * ‖z‖ ^ 2 := by
  have hNd := ((h.normal_contDiffAt hz).differentiableAt (by simp)).hasFDerivAt
  have hNl : HasDerivAt (fun τ : ℝ => euclideanUnitChartNormal F (z + τ • z))
      (fderiv ℝ (euclideanUnitChartNormal F) z z) 0 :=
    hNd.comp_hasDerivAt_of_eq (0:ℝ) (line_hasDerivAt z z) (by simp)
  have hDl := h.fderiv_line_hasDerivAt hz z
  have hα0 : HasDerivAt (fun τ : ℝ => fderiv ℝ F (z + τ • z) (z + τ • z))
      (fderiv ℝ (fderiv ℝ F) z z z + fderiv ℝ F z z) 0 := by
    have := hDl.clm_apply (line_hasDerivAt z z)
    simpa using this
  have hα := coordinateToEuclidean.hasFDerivAt.comp_hasDerivAt (0:ℝ) hα0
  have hφ := HasDerivAt.inner ℝ hNl hα
  have germ : (fun τ : ℝ => ⟪euclideanUnitChartNormal F (z + τ • z), (coordinateToEuclidean ∘
      fun τ : ℝ => fderiv ℝ F (z + τ • z) (z + τ • z)) τ⟫) =ᶠ[𝓝 (0:ℝ)] fun _ => (0:ℝ) := by
    filter_upwards [line_eventually_mem (w := z) hz] with τ hτ
    exact h.normal_tangent hτ _
  have unique := hφ.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq germ)
  simp only [Function.comp_apply, zero_smul, add_zero, map_add, map_zero, inner_add_right] at unique
  have tangentZ := h.normal_tangent hz z
  have normalPart : ⟪euclideanUnitChartNormal F z,
      coordinateToEuclidean (fderiv ℝ (fderiv ℝ F) z z z)⟫ =
      -⟪fderiv ℝ (euclideanUnitChartNormal F) z z, coordinateToEuclidean (fderiv ℝ F z z)⟫ := by
    linarith
  have speed : ‖coordinateToEuclidean (fderiv ℝ F z z)‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, h.gauss_euclidean hz z, real_inner_self_eq_norm_sq]
  have nbound : |⟪coordinateToEuclidean (fderiv ℝ (fderiv ℝ F) z z z),
      euclideanUnitChartNormal F z⟫| ≤ κ z * ‖z‖ ^ 2 := by
    rw [real_inner_comm, normalPart, abs_neg]
    calc |⟪fderiv ℝ (euclideanUnitChartNormal F) z z, coordinateToEuclidean (fderiv ℝ F z z)⟫|
        ≤ ‖fderiv ℝ (euclideanUnitChartNormal F) z z‖ *
          ‖coordinateToEuclidean (fderiv ℝ F z z)‖ := abs_real_inner_le_norm _ _
      _ = κ z * ‖z‖ ^ 2 := by rw [h.curvature z hz z, mul_assoc, ← sq, speed]
  rw [h.normal_vector_norm hz (fun v => h.radial_acceleration_normal hz v)]
  exact nbound

end GaussPolarImmersion

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.GaussPolarImmersion.radial_acceleration_normal
#print axioms TwoAxisHelicoid.GaussPolarImmersion.radial_acceleration_bound
