import TwoAxisHelicoid.Vendor.Plateau.External.DeGiorgi.Harnack
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Two-dimensional Harnack inequality by lifting to three dimensions

The vendored De Giorgi–Nash–Moser Harnack inequality
(`DeGiorgi.harnack_of_homogeneousWeakSolution`) needs dimension `d > 2`.
A planar weak solution `v` of `div (A ∇v) = 0` is lifted to
`V (t, x, y) := v (x + y i)`, which solves the three-dimensional equation for
the block coefficient `diag (1, A)`. Fubini over the vertical variable reduces
the three-dimensional weak identity to the planar one on every horizontal
slice. The essential supremum and infimum on the half ball are compared with
point values by continuity.

Index `0` of `PlanarLiftSpace` is the lifted vertical coordinate; indices `1`
and `2` carry the plane.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Filter MeasureTheory Metric Topology
open scoped ContDiff Topology InnerProductSpace Matrix

/-- The three-dimensional ambient space of the vendored De Giorgi theory. -/
abbrev PlanarLiftSpace := DeGiorgi.AmbientSpace 3

/-- The horizontal projection `(t, x, y) ↦ x + y i`. -/
def planarLiftProjection : PlanarLiftSpace →L[ℝ] ℂ :=
  (EuclideanSpace.proj (1 : Fin 3)).smulRight (1 : ℂ) +
    (EuclideanSpace.proj (2 : Fin 3)).smulRight Complex.I

theorem planarLiftProjection_apply (x : PlanarLiftSpace) :
    planarLiftProjection x = (x 1 : ℂ) + (x 2 : ℂ) * Complex.I := by
  simp [planarLiftProjection, Complex.real_smul]

theorem norm_sq_planarLift (x : PlanarLiftSpace) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

theorem norm_planarLiftProjection_sq (x : PlanarLiftSpace) :
    ‖planarLiftProjection x‖ ^ 2 = x 1 ^ 2 + x 2 ^ 2 := by
  rw [planarLiftProjection_apply, Complex.sq_norm, Complex.normSq_add_mul_I]

theorem norm_planarLiftProjection_le (x : PlanarLiftSpace) :
    ‖planarLiftProjection x‖ ≤ ‖x‖ := by
  have hsq : ‖planarLiftProjection x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_planarLiftProjection_sq, norm_sq_planarLift]
    nlinarith [sq_nonneg (x 0)]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

theorem planarLiftProjection_mem_ball {x : PlanarLiftSpace} {r : ℝ}
    (hx : x ∈ ball (0 : PlanarLiftSpace) r) : planarLiftProjection x ∈ ball (0 : ℂ) r := by
  rw [mem_ball_zero_iff] at hx ⊢
  exact (norm_planarLiftProjection_le x).trans_lt hx

theorem planarLiftProjection_single_zero :
    planarLiftProjection (EuclideanSpace.single 0 1) = 0 := by
  simp [planarLiftProjection_apply]

theorem planarLiftProjection_single_one :
    planarLiftProjection (EuclideanSpace.single 1 1) = 1 := by
  simp [planarLiftProjection_apply]

theorem planarLiftProjection_single_two :
    planarLiftProjection (EuclideanSpace.single 2 1) = Complex.I := by
  simp [planarLiftProjection_apply]

/-! ## Planar data -/

/-- The planar gradient `(∂ₓ v, ∂ᵧ v)`. -/
def planarLiftGradient (v : ℂ → ℝ) (z : ℂ) : Fin 2 → ℝ :=
  ![fderiv ℝ v z 1, fderiv ℝ v z Complex.I]

/-- `v` is a weak solution of `div (A ∇v) = 0` on `U`, tested against smooth
compactly supported functions supported in `U`. -/
def IsPlanarDivergenceWeakSolution (A : ℂ → Matrix (Fin 2) (Fin 2) ℝ) (v : ℂ → ℝ)
    (U : Set ℂ) : Prop :=
  ∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
    ∫ z, (A z *ᵥ planarLiftGradient v z) ⬝ᵥ planarLiftGradient φ z = 0

/-- Coefficient bounds on the unit disk, with ellipticity constant one. -/
structure PlanarUnitCoefficientBounds (A : ℂ → Matrix (Fin 2) (Fin 2) ℝ) (Λ : ℝ) : Prop where
  measurable : ∀ i j, Measurable fun z => A z i j
  one_le : 1 ≤ Λ
  coercive : ∀ z ∈ ball (0 : ℂ) 1, ∀ ξ : Fin 2 → ℝ, ξ 0 ^ 2 + ξ 1 ^ 2 ≤ (A z *ᵥ ξ) ⬝ᵥ ξ
  bounded : ∀ z ∈ ball (0 : ℂ) 1, ∀ i j, |A z i j| ≤ Λ

/-! ## The lifted coefficient -/

/-- The block coefficient `diag (1, A)` evaluated at the horizontal projection. -/
def planarLiftedCoefficient (A : ℂ → Matrix (Fin 2) (Fin 2) ℝ) (x : PlanarLiftSpace) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0;
    0, A (planarLiftProjection x) 0 0, A (planarLiftProjection x) 0 1;
    0, A (planarLiftProjection x) 1 0, A (planarLiftProjection x) 1 1]

theorem planarLiftedCoefficient_inner (A : ℂ → Matrix (Fin 2) (Fin 2) ℝ)
    (x ξ ζ : PlanarLiftSpace) :
    ⟪ζ, DeGiorgi.matMulE (planarLiftedCoefficient A x) ξ⟫_ℝ =
      ζ 0 * ξ 0 +
        ζ 1 * (A (planarLiftProjection x) 0 0 * ξ 1 + A (planarLiftProjection x) 0 1 * ξ 2) +
        ζ 2 * (A (planarLiftProjection x) 1 0 * ξ 1 + A (planarLiftProjection x) 1 1 * ξ 2) := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, planarLiftedCoefficient, Matrix.mulVec,
    dotProduct, Fin.sum_univ_three]
  ring

theorem planarLiftedCoefficient_norm_sq (A : ℂ → Matrix (Fin 2) (Fin 2) ℝ)
    (x ξ : PlanarLiftSpace) :
    ‖DeGiorgi.matMulE (planarLiftedCoefficient A x) ξ‖ ^ 2 =
      ξ 0 ^ 2 +
        (A (planarLiftProjection x) 0 0 * ξ 1 + A (planarLiftProjection x) 0 1 * ξ 2) ^ 2 +
        (A (planarLiftProjection x) 1 0 * ξ 1 + A (planarLiftProjection x) 1 1 * ξ 2) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp [DeGiorgi.matMulE_apply, planarLiftedCoefficient, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three]

theorem planarLiftedCoefficient_measurable {A : ℂ → Matrix (Fin 2) (Fin 2) ℝ}
    (measurable : ∀ i j, Measurable fun z => A z i j) (i j : Fin 3) :
    Measurable fun x => planarLiftedCoefficient A x i j := by
  have hP : Measurable planarLiftProjection := planarLiftProjection.continuous.measurable
  fin_cases i <;> fin_cases j <;> simp [planarLiftedCoefficient] <;>
    exact (measurable _ _).comp hP

theorem planarLiftedCoefficient_coercive {A : ℂ → Matrix (Fin 2) (Fin 2) ℝ} {Λ : ℝ}
    (bounds : PlanarUnitCoefficientBounds A Λ) {x : PlanarLiftSpace}
    (hx : x ∈ ball (0 : PlanarLiftSpace) 1) (ξ : PlanarLiftSpace) :
    ‖ξ‖ ^ 2 ≤ ⟪ξ, DeGiorgi.matMulE (planarLiftedCoefficient A x) ξ⟫_ℝ := by
  have h := bounds.coercive _ (planarLiftProjection_mem_ball hx) ![ξ 1, ξ 2]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h
  rw [planarLiftedCoefficient_inner, norm_sq_planarLift]
  nlinarith [h]

theorem planarLiftedCoefficient_bound {A : ℂ → Matrix (Fin 2) (Fin 2) ℝ} {Λ : ℝ}
    (bounds : PlanarUnitCoefficientBounds A Λ) {x : PlanarLiftSpace}
    (hx : x ∈ ball (0 : PlanarLiftSpace) 1) (ξ : PlanarLiftSpace) :
    ‖DeGiorgi.matMulE (planarLiftedCoefficient A x) ξ‖ ^ 2 ≤ (2 * Λ) ^ 2 * ‖ξ‖ ^ 2 := by
  have hz := planarLiftProjection_mem_ball hx
  have hΛ := bounds.one_le
  have entry (i j : Fin 2) : A (planarLiftProjection x) i j ^ 2 ≤ Λ ^ 2 := by
    have h := bounds.bounded _ hz i j
    nlinarith [abs_nonneg (A (planarLiftProjection x) i j), sq_abs (A (planarLiftProjection x) i j)]
  have row (a b : ℝ) (ha : a ^ 2 ≤ Λ ^ 2) (hb : b ^ 2 ≤ Λ ^ 2) :
      (a * ξ 1 + b * ξ 2) ^ 2 ≤ 2 * Λ ^ 2 * (ξ 1 ^ 2 + ξ 2 ^ 2) := by
    have h1 : a ^ 2 * ξ 1 ^ 2 ≤ Λ ^ 2 * ξ 1 ^ 2 := mul_le_mul_of_nonneg_right ha (sq_nonneg _)
    have h2 : b ^ 2 * ξ 2 ^ 2 ≤ Λ ^ 2 * ξ 2 ^ 2 := mul_le_mul_of_nonneg_right hb (sq_nonneg _)
    nlinarith [sq_nonneg (a * ξ 1 - b * ξ 2)]
  have r0 := row _ _ (entry 0 0) (entry 0 1)
  have r1 := row _ _ (entry 1 0) (entry 1 1)
  have h4 : (1 : ℝ) ≤ 4 * Λ ^ 2 := by nlinarith
  have hv : ξ 0 ^ 2 ≤ 4 * Λ ^ 2 * ξ 0 ^ 2 := by
    have h := mul_le_mul_of_nonneg_right h4 (sq_nonneg (ξ 0))
    linarith
  rw [planarLiftedCoefficient_norm_sq, norm_sq_planarLift]
  nlinarith [r0, r1, hv]

/-- Inverse coercivity from coercivity and an operator bound. -/
theorem planarLift_inverse_coercive {M : Matrix (Fin 3) (Fin 3) ℝ} {K : ℝ} (hK : 0 < K)
    (coercive : ∀ ξ : PlanarLiftSpace, ‖ξ‖ ^ 2 ≤ ⟪ξ, DeGiorgi.matMulE M ξ⟫_ℝ)
    (bounded : ∀ ξ : PlanarLiftSpace, ‖DeGiorgi.matMulE M ξ‖ ^ 2 ≤ K ^ 2 * ‖ξ‖ ^ 2)
    (η : PlanarLiftSpace) :
    (K ^ 2)⁻¹ * ‖η‖ ^ 2 ≤ ⟪η, DeGiorgi.matMulE M⁻¹ η⟫_ℝ := by
  have hdet : M.det ≠ 0 := by
    intro hzero
    obtain ⟨w, hw, hMw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hzero
    have h := coercive (WithLp.toLp 2 w)
    have hzeroE : DeGiorgi.matMulE M (WithLp.toLp 2 w) = 0 := by
      simp [DeGiorgi.matMulE, hMw]
    rw [hzeroE, inner_zero_right] at h
    have hne : (WithLp.toLp 2 w : PlanarLiftSpace) ≠ 0 := by
      intro h0
      apply hw
      simpa using congrArg WithLp.ofLp h0
    have hpos : 0 < ‖(WithLp.toLp 2 w : PlanarLiftSpace)‖ := norm_pos_iff.mpr hne
    nlinarith [pow_pos hpos 2]
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ = DeGiorgi.matMulE M⁻¹ η := ⟨_, rfl⟩
  have hback : DeGiorgi.matMulE M ξ = η := by
    rw [hξ]
    simp [DeGiorgi.matMulE, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit]
  have hc := coercive ξ
  have hb := bounded ξ
  rw [hback] at hb
  rw [← hξ]
  calc (K ^ 2)⁻¹ * ‖η‖ ^ 2 ≤ (K ^ 2)⁻¹ * (K ^ 2 * ‖ξ‖ ^ 2) := by gcongr
    _ = ‖ξ‖ ^ 2 := inv_mul_cancel_left₀ (pow_ne_zero 2 hK.ne') _
    _ ≤ ⟪ξ, DeGiorgi.matMulE M ξ⟫_ℝ := hc
    _ = ⟪η, ξ⟫_ℝ := by rw [hback]; exact real_inner_comm η ξ

/-- The lifted coefficient as a vendored elliptic coefficient on the unit ball. -/
def planarLiftedEllipticCoeff {A : ℂ → Matrix (Fin 2) (Fin 2) ℝ} {Λ : ℝ}
    (bounds : PlanarUnitCoefficientBounds A Λ) :
    DeGiorgi.EllipticCoeff 3 (ball (0 : PlanarLiftSpace) 1) where
  a := planarLiftedCoefficient A
  lam := 1
  Λ := 4 * Λ ^ 2
  measurable_comp := planarLiftedCoefficient_measurable bounds.measurable
  hlam := one_pos
  hΛ := by nlinarith [bounds.one_le]
  coercive := ae_restrict_of_forall_mem measurableSet_ball fun x hx ξ => by
    rw [one_mul]
    exact planarLiftedCoefficient_coercive bounds hx ξ
  coercive_inv := ae_restrict_of_forall_mem measurableSet_ball fun x hx η => by
    have hpos : 0 < 2 * Λ := by linarith [bounds.one_le]
    have h := planarLift_inverse_coercive hpos (planarLiftedCoefficient_coercive bounds hx)
      (planarLiftedCoefficient_bound bounds hx) η
    rwa [show (2 * Λ) ^ 2 = 4 * Λ ^ 2 by ring] at h

/-! ## The lifted function and its Sobolev witness -/

/-- The lift `V (t, x, y) = v (x + y i)`. -/
def planarLiftFunction (v : ℂ → ℝ) (x : PlanarLiftSpace) : ℝ := v (planarLiftProjection x)

/-- The gradient `(0, ∂ₓ v, ∂ᵧ v)` of the lift. -/
def planarLiftGradientField (v : ℂ → ℝ) (x : PlanarLiftSpace) : PlanarLiftSpace :=
  WithLp.toLp 2 ![0, fderiv ℝ v (planarLiftProjection x) 1,
    fderiv ℝ v (planarLiftProjection x) Complex.I]

theorem planarLiftFunction_contDiff {v : ℂ → ℝ} (hv : ContDiff ℝ 1 v) :
    ContDiff ℝ 1 (planarLiftFunction v) :=
  hv.comp planarLiftProjection.contDiff

theorem fderiv_planarLiftFunction {v : ℂ → ℝ} (hv : ContDiff ℝ 1 v) (x e : PlanarLiftSpace) :
    fderiv ℝ (planarLiftFunction v) x e =
      fderiv ℝ v (planarLiftProjection x) (planarLiftProjection e) := by
  have hd : DifferentiableAt ℝ v (planarLiftProjection x) := hv.differentiable one_ne_zero _
  have h := hd.hasFDerivAt.comp x planarLiftProjection.hasFDerivAt
  rw [show planarLiftFunction v = v ∘ planarLiftProjection from rfl, h.fderiv]
  rfl

theorem planarLiftGradientField_apply {v : ℂ → ℝ} (hv : ContDiff ℝ 1 v)
    (x : PlanarLiftSpace) (i : Fin 3) :
    planarLiftGradientField v x i =
      fderiv ℝ (planarLiftFunction v) x (EuclideanSpace.single i 1) := by
  rw [fderiv_planarLiftFunction hv]
  fin_cases i <;>
    simp [planarLiftGradientField, planarLiftProjection_single_zero,
      planarLiftProjection_single_one, planarLiftProjection_single_two]

theorem planarLiftGradientField_continuous {v : ℂ → ℝ} (hv : ContDiff ℝ 1 v) (i : Fin 3) :
    Continuous fun x => planarLiftGradientField v x i := by
  have h : Continuous fun x => fderiv ℝ (planarLiftFunction v) x (EuclideanSpace.single i 1) :=
    ((planarLiftFunction_contDiff hv).continuous_fderiv one_ne_zero).clm_apply continuous_const
  simpa only [planarLiftGradientField_apply hv] using h

theorem memLp_planarLift_ball_of_continuous {f : PlanarLiftSpace → ℝ} (hf : Continuous f) :
    MemLp f 2 (volume.restrict (ball (0 : PlanarLiftSpace) 1)) := by
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : PlanarLiftSpace) 1).exists_bound_of_continuousOn hf.continuousOn
  have : IsFiniteMeasure (volume.restrict (ball (0 : PlanarLiftSpace) 1)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  exact MemLp.of_bound hf.aestronglyMeasurable C
    (ae_restrict_of_forall_mem measurableSet_ball fun x hx => hC x (ball_subset_closedBall hx))

/-- The Sobolev witness of the lift on the unit ball, with the classical gradient. -/
def planarLiftWitness {v : ℂ → ℝ} (hv : ContDiff ℝ 1 v) :
    DeGiorgi.MemW1pWitness 2 (planarLiftFunction v) (ball (0 : PlanarLiftSpace) 1) where
  memLp := memLp_planarLift_ball_of_continuous (planarLiftFunction_contDiff hv).continuous
  weakGrad := planarLiftGradientField v
  weakGrad_component_memLp := fun i =>
    memLp_planarLift_ball_of_continuous (planarLiftGradientField_continuous hv i)
  isWeakGrad := fun i => by
    have h := DeGiorgi.HasWeakPartialDeriv.of_contDiff (Ω := ball (0 : PlanarLiftSpace) 1)
      (i := i) isOpen_ball (planarLiftFunction_contDiff hv)
    have heq : (fun x => planarLiftGradientField v x i) =
        fun x => fderiv ℝ (planarLiftFunction v) x (EuclideanSpace.single i 1) :=
      funext fun x => planarLiftGradientField_apply hv x i
    rw [heq]
    exact h

/-! ## Horizontal slices -/

/-- The point `(t, Re z, Im z)`. -/
def planarLiftSlice (t : ℝ) (z : ℂ) : PlanarLiftSpace := WithLp.toLp 2 ![t, z.re, z.im]

/-- `(t, z) ↦ (t, Re z, Im z)` as a measurable equivalence. -/
def planarLiftSliceEquiv : ℝ × ℂ ≃ᵐ PlanarLiftSpace :=
  (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) Complex.measurableEquivPi).trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm.trans
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)))

theorem planarLiftSliceEquiv_apply (t : ℝ) (z : ℂ) :
    planarLiftSliceEquiv (t, z) = planarLiftSlice t z := by
  ext i
  fin_cases i <;> rfl

theorem planarLiftSliceEquiv_measurePreserving :
    MeasurePreserving planarLiftSliceEquiv ((volume : Measure ℝ).prod (volume : Measure ℂ))
      (volume : Measure PlanarLiftSpace) := by
  have first : MeasurePreserving
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) Complex.measurableEquivPi)
      ((volume : Measure ℝ).prod (volume : Measure ℂ))
      ((volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ))) :=
    (MeasurePreserving.id (volume : Measure ℝ)).prod Complex.volume_preserving_equiv_pi
  have second : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
      ((volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ)))
      (volume : Measure (Fin 3 → ℝ)) :=
    MeasurePreserving.symm _ (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)
  have third : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))
      (volume : Measure (Fin 3 → ℝ)) (volume : Measure PlanarLiftSpace) :=
    PiLp.volume_preserving_toLp (Fin 3)
  exact third.comp (second.comp first)

/-- The horizontal part `z ↦ (0, Re z, Im z)` of a slice. -/
def planarLiftSliceLinear : ℂ →L[ℝ] PlanarLiftSpace :=
  Complex.reCLM.smulRight (EuclideanSpace.single 1 (1 : ℝ)) +
    Complex.imCLM.smulRight (EuclideanSpace.single 2 (1 : ℝ))

theorem planarLiftSlice_eq (t : ℝ) :
    planarLiftSlice t = fun z => planarLiftSlice t 0 + planarLiftSliceLinear z := by
  funext z
  ext i
  fin_cases i <;> simp [planarLiftSlice, planarLiftSliceLinear]

theorem planarLiftSlice_hasFDerivAt (t : ℝ) (z : ℂ) :
    HasFDerivAt (planarLiftSlice t) planarLiftSliceLinear z := by
  rw [planarLiftSlice_eq t]
  exact planarLiftSliceLinear.hasFDerivAt.const_add _

theorem planarLiftSlice_contDiff (t : ℝ) : ContDiff ℝ ∞ (planarLiftSlice t) := by
  rw [planarLiftSlice_eq t]
  exact contDiff_const.add planarLiftSliceLinear.contDiff

theorem planarLiftSliceLinear_one : planarLiftSliceLinear 1 = EuclideanSpace.single 1 1 := by
  simp [planarLiftSliceLinear]

theorem planarLiftSliceLinear_I :
    planarLiftSliceLinear Complex.I = EuclideanSpace.single 2 1 := by
  simp [planarLiftSliceLinear]

theorem planarLiftProjection_slice (t : ℝ) (z : ℂ) :
    planarLiftProjection (planarLiftSlice t z) = z := by
  simp [planarLiftProjection_apply, planarLiftSlice, Complex.re_add_im]

theorem planarLiftSlice_norm_sq (t : ℝ) (z : ℂ) :
    ‖planarLiftSlice t z‖ ^ 2 = t ^ 2 + ‖z‖ ^ 2 := by
  rw [norm_sq_planarLift, Complex.sq_norm, Complex.normSq_apply]
  simp [planarLiftSlice]
  ring

theorem norm_le_planarLiftSlice (t : ℝ) (z : ℂ) : ‖z‖ ≤ ‖planarLiftSlice t z‖ := by
  have h := planarLiftSlice_norm_sq t z
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by nlinarith [sq_nonneg t])

theorem planarLiftSlice_zero_norm (z : ℂ) : ‖planarLiftSlice 0 z‖ = ‖z‖ := by
  have h := planarLiftSlice_norm_sq 0 z
  rw [zero_pow two_ne_zero, zero_add] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

theorem planarLiftSlice_test {Φ : PlanarLiftSpace → ℝ}
    (hΦ : DeGiorgi.IsSmoothTestOn (ball (0 : PlanarLiftSpace) 1) Φ) (t : ℝ) :
    ContDiff ℝ ∞ (fun z => Φ (planarLiftSlice t z)) ∧
      HasCompactSupport (fun z => Φ (planarLiftSlice t z)) ∧
      tsupport (fun z => Φ (planarLiftSlice t z)) ⊆ ball (0 : ℂ) 1 := by
  have hcont := (planarLiftSlice_contDiff t).continuous
  have outside : ∀ z, 1 ≤ ‖z‖ → Φ (planarLiftSlice t z) = 0 := by
    intro z hz
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have h := hΦ.2.2 hmem
    rw [mem_ball_zero_iff] at h
    linarith [norm_le_planarLiftSlice t z]
  refine ⟨hΦ.1.comp (planarLiftSlice_contDiff t), ?_, ?_⟩
  · refine HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 1) fun z hz => outside z ?_
    rw [mem_closedBall_zero_iff, not_le] at hz
    exact hz.le
  · intro z hz
    have hpre := (tsupport_comp_subset_preimage Φ hcont) hz
    have h := hΦ.2.2 hpre
    rw [mem_ball_zero_iff] at h ⊢
    exact (norm_le_planarLiftSlice t z).trans_lt h

/-! ## The three-dimensional weak identity -/

/-- The bilinear-form integrand of the lift against a test function. -/
def planarLiftIntegrand (A : ℂ → Matrix (Fin 2) (Fin 2) ℝ) (v : ℂ → ℝ)
    (Φ : PlanarLiftSpace → ℝ) (x : PlanarLiftSpace) : ℝ :=
  ⟪DeGiorgi.matMulE (planarLiftedCoefficient A x) (planarLiftGradientField v x),
    DeGiorgi.smoothGradField Φ x⟫_ℝ

theorem planarLiftIntegrand_eq (A : ℂ → Matrix (Fin 2) (Fin 2) ℝ) (v : ℂ → ℝ)
    (Φ : PlanarLiftSpace → ℝ) (x : PlanarLiftSpace) :
    planarLiftIntegrand A v Φ x =
      A (planarLiftProjection x) 0 0 *
          (fderiv ℝ Φ x (EuclideanSpace.single 1 1) * fderiv ℝ v (planarLiftProjection x) 1) +
        A (planarLiftProjection x) 0 1 *
          (fderiv ℝ Φ x (EuclideanSpace.single 1 1) *
            fderiv ℝ v (planarLiftProjection x) Complex.I) +
        A (planarLiftProjection x) 1 0 *
          (fderiv ℝ Φ x (EuclideanSpace.single 2 1) * fderiv ℝ v (planarLiftProjection x) 1) +
        A (planarLiftProjection x) 1 1 *
          (fderiv ℝ Φ x (EuclideanSpace.single 2 1) *
            fderiv ℝ v (planarLiftProjection x) Complex.I) := by
  rw [planarLiftIntegrand, real_inner_comm, planarLiftedCoefficient_inner]
  simp [planarLiftGradientField, DeGiorgi.smoothGradField]
  ring

theorem planarLiftIntegrand_eq_zero {A : ℂ → Matrix (Fin 2) (Fin 2) ℝ} {v : ℂ → ℝ}
    {Φ : PlanarLiftSpace → ℝ} {x : PlanarLiftSpace} (hx : x ∉ tsupport Φ) :
    planarLiftIntegrand A v Φ x = 0 := by
  have h : fderiv ℝ Φ x = 0 := by
    by_contra hne
    exact hx (support_fderiv_subset ℝ hne)
  rw [planarLiftIntegrand_eq, h]
  simp

theorem planarLift_abs_four_terms_le {a b c d p q r s Λ : ℝ} (ha : |a| ≤ Λ) (hb : |b| ≤ Λ)
    (hc : |c| ≤ Λ) (hd : |d| ≤ Λ) :
    |a * p + b * q + c * r + d * s| ≤ Λ * (|p| + |q| + |r| + |s|) := by
  have h1 : |a * p| ≤ Λ * |p| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right ha (abs_nonneg p)
  have h2 : |b * q| ≤ Λ * |q| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hb (abs_nonneg q)
  have h3 : |c * r| ≤ Λ * |r| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hc (abs_nonneg r)
  have h4 : |d * s| ≤ Λ * |s| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hd (abs_nonneg s)
  have t1 := abs_add_le (a * p + b * q + c * r) (d * s)
  have t2 := abs_add_le (a * p + b * q) (c * r)
  have t3 := abs_add_le (a * p) (b * q)
  linarith

theorem planarLift_integrable_of_bound {f : PlanarLiftSpace → ℝ} {K : Set PlanarLiftSpace}
    (hK : IsCompact K) (hf : Measurable f) {C : ℝ} (hC : ∀ x ∈ K, |f x| ≤ C)
    (zero : ∀ x ∉ K, f x = 0) : Integrable f := by
  have hind : Integrable (K.indicator fun _ => C) :=
    (integrableOn_const hK.measure_lt_top.ne).integrable_indicator hK.measurableSet
  refine hind.mono' hf.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ K
  · rw [Set.indicator_of_mem hx, Real.norm_eq_abs]
    exact hC x hx
  · rw [Set.indicator_of_notMem hx, zero x hx, norm_zero]

theorem planarLiftIntegrand_integrable {A : ℂ → Matrix (Fin 2) (Fin 2) ℝ} {Λ : ℝ}
    (bounds : PlanarUnitCoefficientBounds A Λ) {v : ℂ → ℝ} (hv : ContDiff ℝ 1 v)
    {Φ : PlanarLiftSpace → ℝ}
    (hΦ : DeGiorgi.IsSmoothTestOn (ball (0 : PlanarLiftSpace) 1) Φ) :
    Integrable (planarLiftIntegrand A v Φ) := by
  have hP := planarLiftProjection.continuous
  have dΦ (e : PlanarLiftSpace) : Continuous fun x => fderiv ℝ Φ x e :=
    (hΦ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have dv (e : ℂ) : Continuous fun x => fderiv ℝ v (planarLiftProjection x) e :=
    ((hv.continuous_fderiv one_ne_zero).comp hP).clm_apply continuous_const
  have mA (i j : Fin 2) : Measurable fun x => A (planarLiftProjection x) i j :=
    (bounds.measurable i j).comp hP.measurable
  have c00 := (dΦ (EuclideanSpace.single 1 1)).mul (dv 1)
  have c01 := (dΦ (EuclideanSpace.single 1 1)).mul (dv Complex.I)
  have c10 := (dΦ (EuclideanSpace.single 2 1)).mul (dv 1)
  have c11 := (dΦ (EuclideanSpace.single 2 1)).mul (dv Complex.I)
  obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn hΦ.2.1
    (((c00.abs.add c01.abs).add c10.abs).add c11.abs).continuousOn
  rw [show planarLiftIntegrand A v Φ = _ from funext (planarLiftIntegrand_eq A v Φ)]
  refine planarLift_integrable_of_bound hΦ.2.1
    ((((mA 0 0).mul c00.measurable).add ((mA 0 1).mul c01.measurable)).add
      ((mA 1 0).mul c10.measurable) |>.add ((mA 1 1).mul c11.measurable))
    (C := Λ * C) (fun x hx => ?_) (fun x hx => ?_)
  · have hz := planarLiftProjection_mem_ball (hΦ.2.2 hx)
    refine (planarLift_abs_four_terms_le (bounds.bounded _ hz 0 0) (bounds.bounded _ hz 0 1)
      (bounds.bounded _ hz 1 0) (bounds.bounded _ hz 1 1)).trans ?_
    have hbound := hC x hx
    rw [Real.norm_eq_abs] at hbound
    have hnonneg : 0 ≤ Λ := le_trans zero_le_one bounds.one_le
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans hbound) hnonneg
  · have h := planarLiftIntegrand_eq_zero (A := A) (v := v) hx
    rw [planarLiftIntegrand_eq] at h
    exact h

theorem planarLiftIntegrand_slice (A : ℂ → Matrix (Fin 2) (Fin 2) ℝ) (v : ℂ → ℝ)
    {Φ : PlanarLiftSpace → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (t : ℝ) (z : ℂ) :
    planarLiftIntegrand A v Φ (planarLiftSlice t z) =
      (A z *ᵥ planarLiftGradient v z) ⬝ᵥ
        planarLiftGradient (fun w => Φ (planarLiftSlice t w)) z := by
  have hd : DifferentiableAt ℝ Φ (planarLiftSlice t z) := hΦ.differentiable (by simp) _
  have hcomp := hd.hasFDerivAt.comp z (planarLiftSlice_hasFDerivAt t z)
  have hderiv : fderiv ℝ (fun w => Φ (planarLiftSlice t w)) z =
      (fderiv ℝ Φ (planarLiftSlice t z)).comp planarLiftSliceLinear := hcomp.fderiv
  rw [planarLiftIntegrand_eq, planarLiftProjection_slice]
  simp only [planarLiftGradient, hderiv, ContinuousLinearMap.comp_apply,
    planarLiftSliceLinear_one, planarLiftSliceLinear_I]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- The lift satisfies the three-dimensional weak identity on smooth tests. -/
theorem planarLift_smooth_test_zero {A : ℂ → Matrix (Fin 2) (Fin 2) ℝ} {Λ : ℝ}
    (bounds : PlanarUnitCoefficientBounds A Λ) {v : ℂ → ℝ} (hv : ContDiff ℝ 1 v)
    (weak : IsPlanarDivergenceWeakSolution A v (ball (0 : ℂ) 1))
    {Φ : PlanarLiftSpace → ℝ}
    (hΦ : DeGiorgi.IsSmoothTestOn (ball (0 : PlanarLiftSpace) 1) Φ) :
    DeGiorgi.bilinFormOfCoeff (planarLiftedEllipticCoeff bounds) (planarLiftWitness hv)
      (DeGiorgi.smoothTestWitness isOpen_ball hΦ) = 0 := by
  have hset : DeGiorgi.bilinFormOfCoeff (planarLiftedEllipticCoeff bounds) (planarLiftWitness hv)
      (DeGiorgi.smoothTestWitness isOpen_ball hΦ) =
        ∫ x in ball (0 : PlanarLiftSpace) 1, planarLiftIntegrand A v Φ x := rfl
  rw [hset, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
    planarLiftIntegrand_eq_zero fun hmem => hx (hΦ.2.2 hmem)]
  have hint := planarLiftIntegrand_integrable bounds hv hΦ
  have hprod : Integrable (fun p : ℝ × ℂ => planarLiftIntegrand A v Φ (planarLiftSliceEquiv p))
      ((volume : Measure ℝ).prod (volume : Measure ℂ)) :=
    (planarLiftSliceEquiv_measurePreserving.integrable_comp_emb
      planarLiftSliceEquiv.measurableEmbedding).mpr hint
  rw [← planarLiftSliceEquiv_measurePreserving.integral_comp' (planarLiftIntegrand A v Φ),
    integral_prod _ hprod]
  have slice (t : ℝ) :
      ∫ z, planarLiftIntegrand A v Φ (planarLiftSliceEquiv (t, z)) = 0 := by
    obtain ⟨smooth, compact, support⟩ := planarLiftSlice_test hΦ t
    refine (integral_congr_ae (Eventually.of_forall fun z => ?_)).trans
      (weak _ smooth compact support)
    rw [planarLiftSliceEquiv_apply]
    exact planarLiftIntegrand_slice A v hΦ.1 t z
  simp only [slice, integral_zero]

/-! ## Essential bounds versus point values -/

theorem planarLift_le_essSup {V : PlanarLiftSpace → ℝ} (hV : Continuous V) {M : ℝ}
    (hM : ∀ x ∈ ball (0 : PlanarLiftSpace) (1 / 2), V x ≤ M) {x : PlanarLiftSpace}
    (hx : x ∈ ball (0 : PlanarLiftSpace) (1 / 2)) :
    V x ≤ essSup V (volume.restrict (ball (0 : PlanarLiftSpace) (1 / 2))) := by
  by_contra hlt
  rw [not_le] at hlt
  have hbdd : IsBoundedUnder (· ≤ ·)
      (ae (volume.restrict (ball (0 : PlanarLiftSpace) (1 / 2)))) V :=
    isBoundedUnder_of_eventually_le (ae_restrict_of_forall_mem measurableSet_ball hM)
  have hae := ae_le_essSup hbdd
  rw [ae_iff, Measure.restrict_apply' measurableSet_ball] at hae
  have hopen : IsOpen ({y | ¬V y ≤ essSup V (volume.restrict (ball (0 : PlanarLiftSpace) (1 / 2)))} ∩
      ball (0 : PlanarLiftSpace) (1 / 2)) := by
    simp only [not_le]
    exact (isOpen_lt continuous_const hV).inter isOpen_ball
  exact hopen.measure_ne_zero volume ⟨x, by simpa using hlt, hx⟩ hae

theorem planarLift_essInf_le {V : PlanarLiftSpace → ℝ} (hV : Continuous V) {m : ℝ}
    (hm : ∀ x ∈ ball (0 : PlanarLiftSpace) (1 / 2), m ≤ V x) {x : PlanarLiftSpace}
    (hx : x ∈ ball (0 : PlanarLiftSpace) (1 / 2)) :
    essInf V (volume.restrict (ball (0 : PlanarLiftSpace) (1 / 2))) ≤ V x := by
  by_contra hlt
  rw [not_le] at hlt
  have hbdd : IsBoundedUnder (· ≥ ·)
      (ae (volume.restrict (ball (0 : PlanarLiftSpace) (1 / 2)))) V :=
    isBoundedUnder_of_eventually_ge (ae_restrict_of_forall_mem measurableSet_ball hm)
  have hae := ae_essInf_le hbdd
  rw [ae_iff, Measure.restrict_apply' measurableSet_ball] at hae
  have hopen : IsOpen ({y | ¬essInf V (volume.restrict (ball (0 : PlanarLiftSpace) (1 / 2))) ≤ V y} ∩
      ball (0 : PlanarLiftSpace) (1 / 2)) := by
    simp only [not_le]
    exact (isOpen_lt hV continuous_const).inter isOpen_ball
  exact hopen.measure_ne_zero volume ⟨x, by simpa using hlt, hx⟩ hae

/-! ## The planar Harnack inequality on the unit disk -/

/-- The Harnack constant of the lifted problem. -/
def planarUnitHarnackConstant (Λ : ℝ) : ℝ :=
  Real.exp (DeGiorgi.CHarnack 3 * (4 * Λ ^ 2) ^ ((1 : ℝ) / 2))

theorem planarUnitHarnackConstant_pos (Λ : ℝ) : 0 < planarUnitHarnackConstant Λ :=
  Real.exp_pos _

/-- **Planar Harnack inequality.** A positive `C¹` weak solution of
`div (A ∇v) = 0` on the unit disk, with measurable coefficients satisfying
`|ξ|² ≤ ⟨A ξ, ξ⟩` and `|Aᵢⱼ| ≤ Λ`, satisfies
`v z ≤ C(Λ) v w` on the disk of radius `1/2`. -/
theorem planar_unit_divergence_harnack {A : ℂ → Matrix (Fin 2) (Fin 2) ℝ} {Λ : ℝ}
    {v : ℂ → ℝ} (bounds : PlanarUnitCoefficientBounds A Λ) (smooth : ContDiff ℝ 1 v)
    (positive : ∀ z ∈ ball (0 : ℂ) 1, 0 < v z)
    (weak : IsPlanarDivergenceWeakSolution A v (ball (0 : ℂ) 1))
    {z w : ℂ} (hz : z ∈ ball (0 : ℂ) (1 / 2)) (hw : w ∈ ball (0 : ℂ) (1 / 2)) :
    v z ≤ planarUnitHarnackConstant Λ * v w := by
  have hweak : DeGiorgi.IsHomogeneousWeakSolution (planarLiftedEllipticCoeff bounds)
      (planarLiftFunction v) := by
    refine ⟨(planarLiftWitness smooth).memW1p, ?_⟩
    intro hu φ hφ0 hφ
    exact DeGiorgi.bilinFormOfCoeff_eq_of_isSmoothTestOn isOpen_ball
      (planarLiftedEllipticCoeff bounds) (fun _ => 0) (fun _ _ _ _ => by simp)
      (fun _ _ _ => by simp) 0 (fun _ _ _ => by simp) (planarLiftWitness smooth)
      (fun hψ => planarLift_smooth_test_zero bounds smooth weak hψ) hu φ hφ0 hφ
  have pos3 : ∀ x ∈ ball (0 : PlanarLiftSpace) 1, 0 < planarLiftFunction v x :=
    fun x hx => positive _ (planarLiftProjection_mem_ball hx)
  have harnack := DeGiorgi.harnack_of_homogeneousWeakSolution (d := 3) (by norm_num)
    ⟨planarLiftedEllipticCoeff bounds, rfl⟩ pos3 hweak
  have hV : Continuous (planarLiftFunction v) := (planarLiftFunction_contDiff smooth).continuous
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall (0 : PlanarLiftSpace) 1).exists_bound_of_continuousOn hV.continuousOn
  have half : ball (0 : PlanarLiftSpace) (1 / 2) ⊆ ball (0 : PlanarLiftSpace) 1 :=
    ball_subset_ball (by norm_num)
  have upper : ∀ x ∈ ball (0 : PlanarLiftSpace) (1 / 2), planarLiftFunction v x ≤ M :=
    fun x hx => (le_abs_self _).trans
      ((Real.norm_eq_abs _).symm.le.trans (hM x (ball_subset_closedBall (half hx))))
  have lower : ∀ x ∈ ball (0 : PlanarLiftSpace) (1 / 2), 0 ≤ planarLiftFunction v x :=
    fun x hx => (pos3 x (half hx)).le
  have hzlift : planarLiftSlice 0 z ∈ ball (0 : PlanarLiftSpace) (1 / 2) := by
    rw [mem_ball_zero_iff, planarLiftSlice_zero_norm]
    exact mem_ball_zero_iff.mp hz
  have hwlift : planarLiftSlice 0 w ∈ ball (0 : PlanarLiftSpace) (1 / 2) := by
    rw [mem_ball_zero_iff, planarLiftSlice_zero_norm]
    exact mem_ball_zero_iff.mp hw
  have hvz : planarLiftFunction v (planarLiftSlice 0 z) = v z := by
    simp only [planarLiftFunction, planarLiftProjection_slice]
  have hvw : planarLiftFunction v (planarLiftSlice 0 w) = v w := by
    simp only [planarLiftFunction, planarLiftProjection_slice]
  calc v z = planarLiftFunction v (planarLiftSlice 0 z) := hvz.symm
    _ ≤ essSup (planarLiftFunction v) (volume.restrict (ball (0 : PlanarLiftSpace) (1 / 2))) :=
        planarLift_le_essSup hV upper hzlift
    _ ≤ planarUnitHarnackConstant Λ *
          essInf (planarLiftFunction v) (volume.restrict (ball (0 : PlanarLiftSpace) (1 / 2))) :=
        harnack
    _ ≤ planarUnitHarnackConstant Λ * planarLiftFunction v (planarLiftSlice 0 w) :=
        mul_le_mul_of_nonneg_left (planarLift_essInf_le hV lower hwlift)
          (planarUnitHarnackConstant_pos Λ).le
    _ = planarUnitHarnackConstant Λ * v w := by rw [hvw]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.planar_unit_divergence_harnack
