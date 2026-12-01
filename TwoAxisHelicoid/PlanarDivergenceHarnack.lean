import TwoAxisHelicoid.PlanarHarnackLift
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Planar Harnack inequality on disks

`planar_divergence_harnack`: a positive `C¹` weak solution of `div (A ∇v) = 0`
on a disk `D_r(c)`, with measurable coefficients satisfying
`λ |ξ|² ≤ ⟨A ξ, ξ⟩` and `|Aᵢⱼ| ≤ Λ`, satisfies
`v z ≤ C(λ, Λ) v w` for `z, w ∈ D_{r/2}(c)`.

A cutoff makes the solution globally `C¹` without changing it on the closed
disk; the affine map `z ↦ c + r z` and the factor `λ⁻¹` reduce to
`planar_unit_divergence_harnack` (the three-dimensional lifting of the vendored
De Giorgi–Nash–Moser inequality).

`planar_weak_of_classical_divergence` is the classical-to-weak step: a `C¹`
vector field with vanishing divergence is weakly divergence free;
`planar_classical_divergence_harnack` combines the two for `C¹` coefficients
and `C²` solutions.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Filter MeasureTheory Metric Topology
open scoped ContDiff Topology Matrix

/-- A function continuous on an open set and vanishing off a compact subset of
it is integrable. -/
theorem planarDivergence_integrable_of_continuousOn {f : ℂ → ℝ} {U K : Set ℂ}
    (openU : IsOpen U) (compactK : IsCompact K) (sub : K ⊆ U) (cont : ContinuousOn f U)
    (zero : ∀ z ∉ K, f z = 0) : Integrable f := by
  have hcont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z ∈ U
    · exact cont.continuousAt (openU.mem_nhds hz)
    · have germ : f =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
        filter_upwards [compactK.isClosed.isOpen_compl.mem_nhds (fun h => hz (sub h))] with y hy
        exact zero y hy
      exact continuousAt_const.congr germ.symm
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.intro compactK zero)

/-- **Classical-to-weak.** A `C¹` vector field `(G₀, G₁)` with vanishing
divergence on an open set is weakly divergence free there. -/
theorem planar_weak_of_classical_divergence {G₀ G₁ : ℂ → ℝ} {U : Set ℂ} (openU : IsOpen U)
    (smooth₀ : ContDiffOn ℝ 1 G₀ U) (smooth₁ : ContDiffOn ℝ 1 G₁ U)
    (divergence : ∀ z ∈ U, fderiv ℝ G₀ z 1 + fderiv ℝ G₁ z Complex.I = 0)
    {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (compact : HasCompactSupport φ)
    (support : tsupport φ ⊆ U) :
    ∫ z, (G₀ z * fderiv ℝ φ z 1 + G₁ z * fderiv ℝ φ z Complex.I) = 0 := by
  have dφ (d : ℂ) : Continuous fun z => fderiv ℝ φ z d :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have zeroφ : ∀ z ∉ tsupport φ, φ z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport hz
  have zerodφ : ∀ z ∉ tsupport φ, ∀ d : ℂ, fderiv ℝ φ z d = 0 := by
    intro z hz d
    have h : fderiv ℝ φ z = 0 := by
      by_contra hne
      exact hz (support_fderiv_subset ℝ hne)
    rw [h]
    rfl
  have intLeft (G : ℂ → ℝ) (hG : ContDiffOn ℝ 1 G U) (d : ℂ) :
      Integrable fun z => G z * fderiv ℝ φ z d :=
    planarDivergence_integrable_of_continuousOn openU compact support
      (hG.continuousOn.mul (dφ d).continuousOn) fun z hz => by rw [zerodφ z hz d, mul_zero]
  have intRight (G : ℂ → ℝ) (hG : ContDiffOn ℝ 1 G U) (d : ℂ) :
      Integrable fun z => fderiv ℝ G z d * φ z :=
    planarDivergence_integrable_of_continuousOn openU compact support
      (((hG.continuousOn_fderiv_of_isOpen openU le_rfl).clm_apply continuousOn_const).mul
        hφ.continuous.continuousOn) fun z hz => by rw [zeroφ z hz, mul_zero]
  have parts (G : ℂ → ℝ) (hG : ContDiffOn ℝ 1 G U) (d : ℂ) :
      ∫ z, G z * fderiv ℝ φ z d = -∫ z, fderiv ℝ G z d * φ z := by
    apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (intRight G hG d) (intLeft G hG d)
    · exact planarDivergence_integrable_of_continuousOn openU compact support
        (hG.continuousOn.mul hφ.continuous.continuousOn) fun z hz => by rw [zeroφ z hz, mul_zero]
    · exact fun z hz =>
        (hG.differentiableOn one_ne_zero).differentiableAt (openU.mem_nhds (support hz))
    · exact fun z _ => hφ.differentiable (by simp) z
  rw [integral_add (intLeft G₀ smooth₀ 1) (intLeft G₁ smooth₁ Complex.I), parts G₀ smooth₀ 1,
    parts G₁ smooth₁ Complex.I, ← neg_add,
    ← integral_add (intRight G₀ smooth₀ 1) (intRight G₁ smooth₁ Complex.I)]
  have hzero : (fun z => fderiv ℝ G₀ z 1 * φ z + fderiv ℝ G₁ z Complex.I * φ z) =
      fun _ => (0 : ℝ) := by
    funext z
    by_cases hz : z ∈ U
    · rw [← add_mul, divergence z hz, zero_mul]
    · rw [zeroφ z (fun h => hz (support h)), mul_zero, mul_zero, add_zero]
  rw [hzero, integral_zero, neg_zero]

/-! ## Scaling the disk and the coefficients -/

theorem planarDisk_affine_hasFDerivAt (c : ℂ) (r : ℝ) (z : ℂ) :
    HasFDerivAt (fun z : ℂ => c + r • z) (r • ContinuousLinearMap.id ℝ ℂ) z :=
  ((hasFDerivAt_id z).const_smul r).const_add c

theorem planarDisk_inverse_hasFDerivAt (c : ℂ) (r : ℝ) (x : ℂ) :
    HasFDerivAt (fun x : ℂ => r⁻¹ • (x - c)) (r⁻¹ • ContinuousLinearMap.id ℝ ℂ) x :=
  ((hasFDerivAt_id x).sub_const c).const_smul r⁻¹

theorem planarLiftGradient_affine {v : ℂ → ℝ} {c : ℂ} {r : ℝ} {z : ℂ}
    (hv : DifferentiableAt ℝ v (c + r • z)) :
    planarLiftGradient (fun z => v (c + r • z)) z = r • planarLiftGradient v (c + r • z) := by
  have hd : fderiv ℝ (fun z => v (c + r • z)) z =
      (fderiv ℝ v (c + r • z)).comp (r • ContinuousLinearMap.id ℝ ℂ) :=
    (hv.hasFDerivAt.comp z (planarDisk_affine_hasFDerivAt c r z)).fderiv
  ext i
  fin_cases i
  · show fderiv ℝ (fun z => v (c + r • z)) z 1 = r * fderiv ℝ v (c + r • z) 1
    rw [hd]
    simp
  · show fderiv ℝ (fun z => v (c + r • z)) z Complex.I = r * fderiv ℝ v (c + r • z) Complex.I
    rw [hd]
    simp

theorem planarLiftGradient_inverse_affine {φ : ℂ → ℝ} {c : ℂ} {r : ℝ} {x : ℂ}
    (hφ : DifferentiableAt ℝ φ (r⁻¹ • (x - c))) :
    planarLiftGradient (fun x => φ (r⁻¹ • (x - c))) x =
      r⁻¹ • planarLiftGradient φ (r⁻¹ • (x - c)) := by
  have hd : fderiv ℝ (fun x => φ (r⁻¹ • (x - c))) x =
      (fderiv ℝ φ (r⁻¹ • (x - c))).comp (r⁻¹ • ContinuousLinearMap.id ℝ ℂ) :=
    (hφ.hasFDerivAt.comp x (planarDisk_inverse_hasFDerivAt c r x)).fderiv
  ext i
  fin_cases i
  · show fderiv ℝ (fun x => φ (r⁻¹ • (x - c))) x 1 = r⁻¹ * fderiv ℝ φ (r⁻¹ • (x - c)) 1
    rw [hd]
    simp
  · show fderiv ℝ (fun x => φ (r⁻¹ • (x - c))) x Complex.I =
      r⁻¹ * fderiv ℝ φ (r⁻¹ • (x - c)) Complex.I
    rw [hd]
    simp

theorem planarDisk_affine_mem {c z : ℂ} {r : ℝ} (radius : 0 < r) (hz : z ∈ ball (0 : ℂ) 1) :
    c + r • z ∈ ball c r := by
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg radius.le]
  have h := mem_ball_zero_iff.mp hz
  nlinarith [norm_nonneg z]

theorem planarDisk_inverse_norm {c x : ℂ} {r : ℝ} (radius : 0 < r) :
    ‖r⁻¹ • (x - c)‖ = ‖x - c‖ / r := by
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos radius, inv_mul_eq_div]

theorem planarDisk_test_transfer {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (support : tsupport φ ⊆ ball (0 : ℂ) 1) {c : ℂ} {r : ℝ} (radius : 0 < r) :
    ContDiff ℝ ∞ (fun x => φ (r⁻¹ • (x - c))) ∧
      HasCompactSupport (fun x => φ (r⁻¹ • (x - c))) ∧
      tsupport (fun x => φ (r⁻¹ • (x - c))) ⊆ ball c r := by
  have hmap : ContDiff ℝ ∞ (fun x : ℂ => r⁻¹ • (x - c)) :=
    (contDiff_id.sub contDiff_const).const_smul r⁻¹
  have outside : ∀ x, r ≤ ‖x - c‖ → φ (r⁻¹ • (x - c)) = 0 := by
    intro x hx
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have h := support hmem
    rw [mem_ball_zero_iff, planarDisk_inverse_norm radius, div_lt_one radius] at h
    linarith
  refine ⟨hφ.comp hmap, ?_, ?_⟩
  · refine HasCompactSupport.intro (isCompact_closedBall c r) fun x hx => outside x ?_
    rw [mem_closedBall, dist_eq_norm, not_le] at hx
    exact hx.le
  · intro x hx
    have h : r⁻¹ • (x - c) ∈ ball (0 : ℂ) 1 :=
      support ((tsupport_comp_subset_preimage φ hmap.continuous) hx)
    rw [mem_ball_zero_iff, planarDisk_inverse_norm radius, div_lt_one radius] at h
    rw [mem_ball, dist_eq_norm]
    exact h

/-- The weak equation is invariant under rescaling `D_r(c)` to the unit disk. -/
theorem planarDisk_weak_rescale {A : ℂ → Matrix (Fin 2) (Fin 2) ℝ} {v : ℂ → ℝ} {c : ℂ}
    {r : ℝ} (radius : 0 < r) (hv : ContDiff ℝ 1 v)
    (weak : IsPlanarDivergenceWeakSolution A v (ball c r)) :
    IsPlanarDivergenceWeakSolution (fun z => A (c + r • z)) (fun z => v (c + r • z))
      (ball (0 : ℂ) 1) := by
  intro φ hφ compact support
  obtain ⟨smoothψ, compactψ, supportψ⟩ := planarDisk_test_transfer hφ support (c := c) radius
  have hψ := weak _ smoothψ compactψ supportψ
  have back (z : ℂ) : r⁻¹ • ((c + r • z) - c) = z := by
    rw [add_sub_cancel_left, inv_smul_smul₀ radius.ne']
  have gradφ (z : ℂ) : planarLiftGradient φ z =
      r • planarLiftGradient (fun x => φ (r⁻¹ • (x - c))) (c + r • z) := by
    rw [planarLiftGradient_inverse_affine (by rw [back z]; exact hφ.differentiable (by simp) z),
      back z, smul_inv_smul₀ radius.ne']
  have pointwise (z : ℂ) :
      (A (c + r • z) *ᵥ planarLiftGradient (fun z => v (c + r • z)) z) ⬝ᵥ
          planarLiftGradient φ z =
        r * r * ((A (c + r • z) *ᵥ planarLiftGradient v (c + r • z)) ⬝ᵥ
          planarLiftGradient (fun x => φ (r⁻¹ • (x - c))) (c + r • z)) := by
    rw [planarLiftGradient_affine (hv.differentiable one_ne_zero _), gradφ z, Matrix.mulVec_smul,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  show ∫ z, (A (c + r • z) *ᵥ planarLiftGradient (fun z => v (c + r • z)) z) ⬝ᵥ
      planarLiftGradient φ z = 0
  simp_rw [pointwise]
  rw [integral_const_mul]
  have hscale : ∫ z, (A (c + r • z) *ᵥ planarLiftGradient v (c + r • z)) ⬝ᵥ
        planarLiftGradient (fun x => φ (r⁻¹ • (x - c))) (c + r • z) =
      |(r ^ Module.finrank ℝ ℂ)⁻¹| • ∫ y, (A (c + y) *ᵥ planarLiftGradient v (c + y)) ⬝ᵥ
        planarLiftGradient (fun x => φ (r⁻¹ • (x - c))) (c + y) :=
    Measure.integral_comp_smul volume
      (fun y => (A (c + y) *ᵥ planarLiftGradient v (c + y)) ⬝ᵥ
        planarLiftGradient (fun x => φ (r⁻¹ • (x - c))) (c + y)) r
  have htranslate : ∫ y, (A (c + y) *ᵥ planarLiftGradient v (c + y)) ⬝ᵥ
        planarLiftGradient (fun x => φ (r⁻¹ • (x - c))) (c + y) =
      ∫ x, (A x *ᵥ planarLiftGradient v x) ⬝ᵥ
        planarLiftGradient (fun x => φ (r⁻¹ • (x - c))) x :=
    integral_add_left_eq_self
      (fun x => (A x *ᵥ planarLiftGradient v x) ⬝ᵥ
        planarLiftGradient (fun x => φ (r⁻¹ • (x - c))) x) c
  rw [hscale, htranslate, hψ, smul_zero, mul_zero]

/-- The weak equation is invariant under a constant factor on the coefficient. -/
theorem planarDisk_weak_smul {A : ℂ → Matrix (Fin 2) (Fin 2) ℝ} {v : ℂ → ℝ} {U : Set ℂ}
    (a : ℝ) (weak : IsPlanarDivergenceWeakSolution A v U) :
    IsPlanarDivergenceWeakSolution (fun z => a • A z) v U := by
  intro φ hφ compact support
  have h := weak φ hφ compact support
  simp only [Matrix.smul_mulVec, smul_dotProduct, smul_eq_mul]
  rw [integral_const_mul, h, mul_zero]

/-- The weak equation only sees the solution on the disk. -/
theorem planarDisk_weak_congr {A : ℂ → Matrix (Fin 2) (Fin 2) ℝ} {v v' : ℂ → ℝ} {c : ℂ}
    {r : ℝ} (agree : ∀ z ∈ closedBall c r, v' z = v z)
    (weak : IsPlanarDivergenceWeakSolution A v (ball c r)) :
    IsPlanarDivergenceWeakSolution A v' (ball c r) := by
  intro φ hφ compact support
  refine (integral_congr_ae (Eventually.of_forall fun z => ?_)).trans
    (weak φ hφ compact support)
  by_cases hz : z ∈ ball c r
  · have germ : v' =ᶠ[𝓝 z] v := by
      filter_upwards [isOpen_ball.mem_nhds hz] with y hy
      exact agree y (ball_subset_closedBall hy)
    simp only [planarLiftGradient, germ.fderiv_eq (𝕜 := ℝ)]
  · have h0 : fderiv ℝ φ z = 0 := by
      by_contra hne
      exact hz (support (support_fderiv_subset ℝ hne))
    simp [planarLiftGradient, h0]

/-- A cutoff makes a solution `C¹` on all of `ℂ` without changing it on the
closed disk. -/
theorem planarDisk_cutoff_extension {v : ℂ → ℝ} {U : Set ℂ} {c : ℂ} {r : ℝ}
    (openU : IsOpen U) (radius : 0 < r) (inside : closedBall c r ⊆ U)
    (smooth : ContDiffOn ℝ 1 v U) :
    ∃ v' : ℂ → ℝ, ContDiff ℝ 1 v' ∧ ∀ z ∈ closedBall c r, v' z = v z := by
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall c r).exists_cthickening_subset_open openU inside
  rw [cthickening_closedBall hδ.le radius.le] at hsub
  let bump : ContDiffBump c := ⟨r, δ + r, radius, by linarith⟩
  refine ⟨fun z => bump z * v z, ?_, fun z hz => ?_⟩
  · have hon : ContDiffOn ℝ 1 (fun z => bump z * v z) U := bump.contDiff.contDiffOn.mul smooth
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ U
    · exact hon.contDiffAt (openU.mem_nhds hz)
    · have hz' : z ∉ closedBall c (δ + r) := fun h => hz (hsub h)
      have germ : (fun z => bump z * v z) =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz'] with y hy
        have hzero : bump y = 0 := by
          apply image_eq_zero_of_notMem_tsupport
          rw [bump.tsupport_eq]
          exact hy
        rw [hzero, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq germ
  · show bump z * v z = v z
    rw [bump.one_of_mem_closedBall hz, one_mul]

/-- The rescaled, normalized coefficient satisfies the unit-disk bounds. -/
theorem planarDisk_unit_bounds {A : ℂ → Matrix (Fin 2) (Fin 2) ℝ} {c : ℂ} {r lam Λ : ℝ}
    (radius : 0 < r) (measurable : ∀ i j, Measurable fun z => A z i j) (positiveLam : 0 < lam)
    (lamΛ : lam ≤ Λ)
    (coercive : ∀ z ∈ ball c r, ∀ ξ : Fin 2 → ℝ, lam * (ξ 0 ^ 2 + ξ 1 ^ 2) ≤ (A z *ᵥ ξ) ⬝ᵥ ξ)
    (bounded : ∀ z ∈ ball c r, ∀ i j, |A z i j| ≤ Λ) :
    PlanarUnitCoefficientBounds (fun z => lam⁻¹ • A (c + r • z)) (Λ / lam) where
  measurable i j := by
    have haff : Measurable fun z : ℂ => c + r • z := by fun_prop
    exact ((measurable i j).comp haff).const_mul lam⁻¹
  one_le := (one_le_div positiveLam).mpr lamΛ
  coercive z hz ξ := by
    have h := coercive _ (planarDisk_affine_mem radius hz) ξ
    simp only [Matrix.smul_mulVec, smul_dotProduct, smul_eq_mul]
    rw [le_inv_mul_iff₀ positiveLam]
    exact h
  bounded z hz i j := by
    have h := bounded _ (planarDisk_affine_mem radius hz) i j
    rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos positiveLam,
      div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left h (inv_nonneg.mpr positiveLam.le)

/-! ## The Harnack inequality on disks -/

/-- The planar Harnack constant for ellipticity `λ` and coefficient bound `Λ`. -/
def planarHarnackConstant (lam Λ : ℝ) : ℝ := planarUnitHarnackConstant (Λ / lam)

theorem planarHarnackConstant_pos (lam Λ : ℝ) : 0 < planarHarnackConstant lam Λ :=
  planarUnitHarnackConstant_pos _

/-- **Planar Harnack inequality on disks.** -/
theorem planar_divergence_harnack {A : ℂ → Matrix (Fin 2) (Fin 2) ℝ} {v : ℂ → ℝ}
    {U : Set ℂ} {c : ℂ} {r lam Λ : ℝ} (openU : IsOpen U) (radius : 0 < r)
    (inside : closedBall c r ⊆ U) (measurable : ∀ i j, Measurable fun z => A z i j)
    (positiveLam : 0 < lam) (lamΛ : lam ≤ Λ)
    (coercive : ∀ z ∈ ball c r, ∀ ξ : Fin 2 → ℝ, lam * (ξ 0 ^ 2 + ξ 1 ^ 2) ≤ (A z *ᵥ ξ) ⬝ᵥ ξ)
    (bounded : ∀ z ∈ ball c r, ∀ i j, |A z i j| ≤ Λ)
    (smooth : ContDiffOn ℝ 1 v U) (positive : ∀ z ∈ ball c r, 0 < v z)
    (weak : IsPlanarDivergenceWeakSolution A v (ball c r))
    {z w : ℂ} (hz : z ∈ ball c (r / 2)) (hw : w ∈ ball c (r / 2)) :
    v z ≤ planarHarnackConstant lam Λ * v w := by
  obtain ⟨v', hv', agree⟩ := planarDisk_cutoff_extension openU radius inside smooth
  have weakScaled := planarDisk_weak_smul lam⁻¹
    (planarDisk_weak_rescale radius hv' (planarDisk_weak_congr agree weak))
  have bounds := planarDisk_unit_bounds radius measurable positiveLam lamΛ coercive bounded
  have smoothScaled : ContDiff ℝ 1 (fun z => v' (c + r • z)) :=
    hv'.comp (by fun_prop : ContDiff ℝ 1 fun z : ℂ => c + r • z)
  have positiveScaled : ∀ z ∈ ball (0 : ℂ) 1, 0 < v' (c + r • z) := fun z hz => by
    rw [agree _ (ball_subset_closedBall (planarDisk_affine_mem radius hz))]
    exact positive _ (planarDisk_affine_mem radius hz)
  have inner (y : ℂ) (hy : y ∈ ball c (r / 2)) : r⁻¹ • (y - c) ∈ ball (0 : ℂ) (1 / 2) := by
    rw [mem_ball_zero_iff, planarDisk_inverse_norm radius, div_lt_iff₀ radius]
    rw [mem_ball, dist_eq_norm] at hy
    linarith
  have key := planar_unit_divergence_harnack bounds smoothScaled positiveScaled weakScaled
    (inner z hz) (inner w hw)
  have back (y : ℂ) : c + r • (r⁻¹ • (y - c)) = y := by
    rw [smul_inv_smul₀ radius.ne', add_sub_cancel]
  rw [back, back] at key
  have half : ball c (r / 2) ⊆ closedBall c r :=
    (ball_subset_ball (by linarith)).trans ball_subset_closedBall
  rw [← agree z (half hz), ← agree w (half hw)]
  exact key

/-- **Planar Harnack inequality, classical form.** `C¹` coefficients, a `C²`
solution of `div (A ∇v) = 0` in the classical sense. -/
theorem planar_classical_divergence_harnack {A : ℂ → Matrix (Fin 2) (Fin 2) ℝ} {v : ℂ → ℝ}
    {U : Set ℂ} {c : ℂ} {r lam Λ : ℝ} (openU : IsOpen U) (radius : 0 < r)
    (inside : closedBall c r ⊆ U) (measurable : ∀ i j, Measurable fun z => A z i j)
    (positiveLam : 0 < lam) (lamΛ : lam ≤ Λ)
    (coercive : ∀ z ∈ ball c r, ∀ ξ : Fin 2 → ℝ, lam * (ξ 0 ^ 2 + ξ 1 ^ 2) ≤ (A z *ᵥ ξ) ⬝ᵥ ξ)
    (bounded : ∀ z ∈ ball c r, ∀ i j, |A z i j| ≤ Λ)
    (smoothA : ∀ i j, ContDiffOn ℝ 1 (fun z => A z i j) U) (smooth : ContDiffOn ℝ 2 v U)
    (divergence : ∀ z ∈ U,
      fderiv ℝ (fun y => (A y *ᵥ planarLiftGradient v y) 0) z 1 +
        fderiv ℝ (fun y => (A y *ᵥ planarLiftGradient v y) 1) z Complex.I = 0)
    (positive : ∀ z ∈ ball c r, 0 < v z) {z w : ℂ} (hz : z ∈ ball c (r / 2))
    (hw : w ∈ ball c (r / 2)) :
    v z ≤ planarHarnackConstant lam Λ * v w := by
  refine planar_divergence_harnack openU radius inside measurable positiveLam lamΛ coercive
    bounded (smooth.of_le (by norm_num)) positive ?_ hz hw
  intro φ hφ compact support
  have hgrad (d : ℂ) : ContDiffOn ℝ 1 (fun y => fderiv ℝ v y d) U :=
    (smooth.fderiv_of_isOpen openU (by norm_num)).clm_apply contDiffOn_const
  have hG (k : Fin 2) : ContDiffOn ℝ 1 (fun y => (A y *ᵥ planarLiftGradient v y) k) U := by
    fin_cases k <;> simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, planarLiftGradient] <;>
      exact ((smoothA _ _).mul (hgrad 1)).add ((smoothA _ _).mul (hgrad Complex.I))
  refine (integral_congr_ae (Eventually.of_forall fun y => ?_)).trans
    (planar_weak_of_classical_divergence openU (hG 0) (hG 1) divergence hφ compact
      (support.trans (ball_subset_closedBall.trans inside)))
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, planarLiftGradient,
    Matrix.cons_val_zero, Matrix.cons_val_one]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.planar_divergence_harnack
#print axioms TwoAxisHelicoid.planar_classical_divergence_harnack
