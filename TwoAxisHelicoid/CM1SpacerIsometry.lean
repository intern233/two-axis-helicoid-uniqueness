import TwoAxisHelicoid.CM1SpacerCorII37
import TwoAxisHelicoid.ConformalDomainMorrey

/-!
# Linear-Isometry Transport of `CM1SpacerDiskContext` and `IsMorreyDisk`

Establishes:
1. `cm1_isMorreyDisk_map_isometry`: any linear isometry equivalence `L : 𝔼 ≃ₗᵢ[ℝ] 𝔼` pushes
   forward `IsMorreyDisk (canonicalPositiveDomainMetric euclideanMetric hδ U hU) γU q`,
   `IsSmoothEmbeddedLoop`, `SmoothDiskExtension`, `HarmonicAt`, and `barrierRegularLocus`.
2. `cm1ReflZ` / `cm1ReflZCart`: vertical reflection `(x₀, x₁, x₂) ↦ (x₀, x₁, -x₂)`, preserving
   `(x₀, x₁)` (`spatialGraphProjection 0 1`), `Near` (`|x₀| ≤ a_slab`), `Far` (`‖Q‖ ≥ Rf`),
   `surfaceCurvatureScale`, and reversing sheet order `u w < u (w + 2πi)` ↔ `u (w + 2πi) < u w`.
3. `CM1SpacerDiskContext.reflZ`, `cm1_almostFlatMultigraph_reflZ`,
   `cm1_spacerVerticalPresence_reflZ_of_dec`, `cm1_spacerEscape_reflZ`, and
   `cm1_spacer_corII37_decreasing`: unlocks both downward sheet recovery in `CM1SpacerLemmaII38`
   and the decreasing-orientation adapter for `CM1PropI016Core` / `CM1PushoffDisk` callers
   (`CM1ThmI08`, `CM1Thm03`, `CM1ThmIII24`) with zero duplication.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid

open Complex Set Function Manifold Bundle MeasureTheory Topology InnerProductSpace Metric Filter
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Topology
open scoped Topology ContDiff Manifold TwoAxisHelicoid.PlateauOperators RealInnerProductSpace NNReal ENNReal

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ## 1. Vertical reflection `cm1ReflZCart` and `cm1ReflZ` -/

/-- Cartesian vertical reflection `(x₀, x₁, x₂) ↦ (x₀, x₁, -x₂)`. -/
def cm1ReflZCart : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
  ({ toFun := fun v => ![v 0, v 1, -v 2]
     invFun := fun v => ![v 0, v 1, -v 2]
     map_add' := fun x y => by ext j; fin_cases j <;> simp; ring
     map_smul' := fun c x => by ext j; fin_cases j <;> simp
     left_inv := fun x => by ext j; fin_cases j <;> simp
     right_inv := fun x => by ext j; fin_cases j <;> simp } :
    (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)).toContinuousLinearEquiv

@[simp] theorem cm1ReflZCart_apply (v : Fin 3 → ℝ) :
    cm1ReflZCart v = ![v 0, v 1, -v 2] := rfl

@[simp] theorem cm1ReflZCart_symm_eq : cm1ReflZCart.symm = cm1ReflZCart := by
  ext v j; rfl

@[simp] theorem cm1ReflZCart_invol (v : Fin 3 → ℝ) :
    cm1ReflZCart (cm1ReflZCart v) = v := by
  ext j; fin_cases j <;> simp

theorem cm1ReflZCart_orth (x y : Fin 3 → ℝ) :
    cm1ReflZCart x ⬝ᵥ cm1ReflZCart y = x ⬝ᵥ y := by
  simp only [cm1ReflZCart_apply, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem cm1ReflZCart_proj (v : Fin 3 → ℝ) :
    spatialGraphProjection 0 1 (cm1ReflZCart v) = spatialGraphProjection 0 1 v := by
  apply Complex.ext <;> simp [spatialGraphProjection, cm1ReflZCart_apply]

/-- Euclidean vertical reflection `𝔼 ≃ₗᵢ[ℝ] 𝔼`. -/
def cm1ReflZ : 𝔼 ≃ₗᵢ[ℝ] 𝔼 where
  toLinearEquiv :=
    { toFun := fun x => coordinateToEuclidean (cm1ReflZCart (surfaceCartesianEquiv x))
      invFun := fun x => coordinateToEuclidean (cm1ReflZCart (surfaceCartesianEquiv x))
      map_add' := fun x y => by
        rw [map_add, map_add, map_add]
      map_smul' := fun c x => by
        rw [map_smul, map_smul, map_smul]; rfl
      left_inv := fun x => by
        simp only [surfaceCartesian_toEuclidean, cm1ReflZCart_invol, surfaceEuclidean_toCartesian]
      right_inv := fun x => by
        simp only [surfaceCartesian_toEuclidean, cm1ReflZCart_invol, surfaceEuclidean_toCartesian] }
  norm_map' := fun x => by
    have hsq : ‖coordinateToEuclidean (cm1ReflZCart (surfaceCartesianEquiv x))‖ ^ 2 = ‖x‖ ^ 2 := by
      have h1 : ∀ a : Fin 3 → ℝ, ‖coordinateToEuclidean a‖ ^ 2 = a ⬝ᵥ a := fun a => by
        rw [← real_inner_self_eq_norm_sq, coordinateToEuclidean_apply,
          EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
      rw [h1, cm1ReflZCart_orth, ← h1, surfaceEuclidean_toCartesian]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

@[simp] theorem cm1ReflZ_symm_eq : cm1ReflZ.symm = cm1ReflZ := by
  ext x; rfl

@[simp] theorem cm1ReflZ_invol (x : 𝔼) : cm1ReflZ (cm1ReflZ x) = x :=
  cm1ReflZ.left_inv x

@[simp] theorem surfaceCartesianEquiv_cm1ReflZ (x : 𝔼) :
    surfaceCartesianEquiv (cm1ReflZ x) = cm1ReflZCart (surfaceCartesianEquiv x) := by
  change surfaceCartesianEquiv (coordinateToEuclidean (cm1ReflZCart (surfaceCartesianEquiv x))) = _
  exact surfaceCartesian_toEuclidean _

@[simp] theorem cm1ReflZ_coordinateToEuclidean (v : Fin 3 → ℝ) :
    cm1ReflZ (coordinateToEuclidean v) = coordinateToEuclidean (cm1ReflZCart v) := by
  change coordinateToEuclidean (cm1ReflZCart (surfaceCartesianEquiv (coordinateToEuclidean v))) = _
  rw [surfaceCartesian_toEuclidean]

/-! ## 2. Curvature, regularity, and minimality invariance under `cm1ReflZCart` -/

private theorem cm1ReflZCart_cross (a b : Fin 3 → ℝ) :
    crossProduct (cm1ReflZCart a) (cm1ReflZCart b) = -cm1ReflZCart (crossProduct a b) := by
  ext j; fin_cases j <;> simp [crossProduct, cm1ReflZCart_apply] <;> ring

private theorem cm1ReflZCart_unitCrossNormal (a b : Fin 3 → ℝ) :
    unitCrossNormal (cm1ReflZCart a) (cm1ReflZCart b) = -cm1ReflZCart (unitCrossNormal a b) := by
  unfold unitCrossNormal
  change (Real.sqrt (crossProduct (cm1ReflZCart a) (cm1ReflZCart b) ⬝ᵥ
      crossProduct (cm1ReflZCart a) (cm1ReflZCart b)))⁻¹ •
      crossProduct (cm1ReflZCart a) (cm1ReflZCart b) =
    -cm1ReflZCart ((Real.sqrt (crossProduct a b ⬝ᵥ crossProduct a b))⁻¹ • crossProduct a b)
  rw [cm1ReflZCart_cross]
  have hdot : (-cm1ReflZCart (crossProduct a b)) ⬝ᵥ (-cm1ReflZCart (crossProduct a b)) =
      crossProduct a b ⬝ᵥ crossProduct a b := by
    rw [neg_dotProduct, dotProduct_neg, neg_neg, cm1ReflZCart_orth]
  rw [hdot, smul_neg, map_smul]

theorem cm1ReflZCart_chartGaussianCurvature {Y : ℂ → Fin 3 → ℝ} {z : ℂ}
    (hY : ContDiffAt ℝ 2 Y z) :
    chartGaussianCurvature (cm1ReflZCart ∘ Y) z = chartGaussianCurvature Y z := by
  have hfd : fderiv ℝ (cm1ReflZCart ∘ Y) z =
      cm1ReflZCart.toContinuousLinearMap.comp (fderiv ℝ Y z) :=
    cm1ReflZCart.toContinuousLinearMap.hasFDerivAt.comp z
      (hY.differentiableAt (by norm_num)).hasFDerivAt |>.fderiv
  have h2 : iteratedFDeriv ℝ 2 (cm1ReflZCart ∘ Y) z =
      cm1ReflZCart.toContinuousLinearMap.compContinuousMultilinearMap (iteratedFDeriv ℝ 2 Y z) :=
    cm1ReflZCart.toContinuousLinearMap.iteratedFDeriv_comp_left hY (by norm_num)
  have hform : ∀ v w : ℂ,
      chartScalarSecondFundamentalForm (cm1ReflZCart ∘ Y) z v w =
        -chartScalarSecondFundamentalForm Y z v w := by
    intro v w
    unfold chartScalarSecondFundamentalForm
    rw [h2, hfd]
    change cm1ReflZCart (iteratedFDeriv ℝ 2 Y z ![v, w]) ⬝ᵥ
        unitCrossNormal (cm1ReflZCart (fderiv ℝ Y z 1)) (cm1ReflZCart (fderiv ℝ Y z I)) =
      -(iteratedFDeriv ℝ 2 Y z ![v, w] ⬝ᵥ unitCrossNormal (fderiv ℝ Y z 1) (fderiv ℝ Y z I))
    rw [cm1ReflZCart_unitCrossNormal, dotProduct_neg, cm1ReflZCart_orth]
  unfold chartGaussianCurvature
  dsimp only
  rw [hform 1 1, hform I I, hform 1 I, hfd]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, cm1ReflZCart_orth,
    neg_mul_neg, neg_sq]

theorem cm1ReflZCart_chartCurvatureScale {Y : ℂ → Fin 3 → ℝ} {z : ℂ}
    (hY : ContDiffAt ℝ 2 Y z) :
    chartCurvatureScale (cm1ReflZCart ∘ Y) z = chartCurvatureScale Y z := by
  unfold chartCurvatureScale
  rw [cm1ReflZCart_chartGaussianCurvature hY]

theorem cm1ReflZCart_regularImmersionChart {M : Type*} [TopologicalSpace M]
    {Y : M → Fin 3 → ℝ} {e : OpenPartialHomeomorph M ℂ}
    (hreg : RegularImmersionChart Y e) :
    RegularImmersionChart (cm1ReflZCart ∘ Y) e := by
  intro z hz
  obtain ⟨hsm, hinj⟩ := hreg z hz
  have hcomp : (cm1ReflZCart ∘ Y) ∘ e.symm = cm1ReflZCart ∘ (Y ∘ e.symm) := rfl
  rw [hcomp]
  refine ⟨(cm1ReflZCart.contDiff (n := ∞)).contDiffAt.comp z hsm, ?_⟩
  have hfd : fderiv ℝ (cm1ReflZCart ∘ (Y ∘ e.symm)) z =
      cm1ReflZCart.toContinuousLinearMap.comp (fderiv ℝ (Y ∘ e.symm) z) :=
    cm1ReflZCart.toContinuousLinearMap.hasFDerivAt.comp z
      (hsm.differentiableAt (by simp)).hasFDerivAt |>.fderiv
  rw [hfd]
  exact cm1ReflZCart.injective.comp hinj

theorem cm1ReflZCart_minimal {Y : ℂ → Fin 3 → ℝ} {z : ℂ}
    (hmin : coordinateMeanCurvature Y z = 0) :
    coordinateMeanCurvature (cm1ReflZCart ∘ Y) z = 0 := by
  have h := coordinate_minimal_orthogonal_affine cm1ReflZCart cm1ReflZCart_orth 0 hmin
  simpa only [zero_add, Function.comp_def] using h

/-! ## 3. General Linear-Isometry Transport of `IsMorreyDisk` on `U : Opens 𝔼` -/

/-- Open-set pushforward `U' = L '' U = L.symm ⁻¹' U` for a linear isometry `L : 𝔼 ≃ₗᵢ[ℝ] 𝔼`. -/
def cm1OpensMap (L : 𝔼 ≃ₗᵢ[ℝ] 𝔼) (U : TopologicalSpace.Opens 𝔼) : TopologicalSpace.Opens 𝔼 :=
  ⟨L.symm ⁻¹' (U : Set 𝔼), U.isOpen.preimage L.symm.continuous⟩

/-- Homeomorphism `U ≃ₜ cm1OpensMap L U` induced by `L`. -/
def cm1OpensHomeo (L : 𝔼 ≃ₗᵢ[ℝ] 𝔼) (U : TopologicalSpace.Opens 𝔼) :
    U ≃ₜ cm1OpensMap L U where
  toFun x := ⟨L x.1, by change L.symm (L x.1) ∈ (U : Set 𝔼); rw [L.symm_apply_apply]; exact x.2⟩
  invFun y := ⟨L.symm y.1, y.2⟩
  left_inv x := Subtype.ext (L.symm_apply_apply x.1)
  right_inv y := Subtype.ext (L.apply_symm_apply y.1)
  continuous_toFun := (L.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (L.symm.continuous.comp continuous_subtype_val).subtype_mk _

private theorem cm1OpensHomeo_written_eq (L : 𝔼 ≃ₗᵢ[ℝ] 𝔼) (U : TopologicalSpace.Opens 𝔼) (x : U) :
    (extChartAt 𝓘(ℝ, 𝔼) (cm1OpensHomeo L U x) ∘ cm1OpensHomeo L U ∘
      (extChartAt 𝓘(ℝ, 𝔼) x).symm) =ᶠ[𝓝 (extChartAt 𝓘(ℝ, 𝔼) x x)] fun v => L v := by
  have hopen : IsOpen (extChartAt 𝓘(ℝ, 𝔼) x).target := isOpen_extChartAt_target x
  have hxmem : extChartAt 𝓘(ℝ, 𝔼) x x ∈ (extChartAt 𝓘(ℝ, 𝔼) x).target :=
    mem_extChartAt_target x
  filter_upwards [hopen.mem_nhds hxmem] with v hv
  have h1 : extChartAt 𝓘(ℝ, 𝔼) x ((extChartAt 𝓘(ℝ, 𝔼) x).symm v) = v :=
    (extChartAt 𝓘(ℝ, 𝔼) x).right_inv hv
  rw [opens_model_extChartAt_apply U x] at h1
  change extChartAt 𝓘(ℝ, 𝔼) (cm1OpensHomeo L U x)
      (cm1OpensHomeo L U ((extChartAt 𝓘(ℝ, 𝔼) x).symm v)) = L v
  rw [opens_model_extChartAt_apply (cm1OpensMap L U)]
  change L (((extChartAt 𝓘(ℝ, 𝔼) x).symm v : U) : 𝔼) = L v
  rw [h1]

private theorem cm1OpensHomeo_symm_written_eq (L : 𝔼 ≃ₗᵢ[ℝ] 𝔼) (U : TopologicalSpace.Opens 𝔼)
    (y : cm1OpensMap L U) :
    (extChartAt 𝓘(ℝ, 𝔼) ((cm1OpensHomeo L U).symm y) ∘ (cm1OpensHomeo L U).symm ∘
      (extChartAt 𝓘(ℝ, 𝔼) y).symm) =ᶠ[𝓝 (extChartAt 𝓘(ℝ, 𝔼) y y)] fun v => L.symm v := by
  have hopen : IsOpen (extChartAt 𝓘(ℝ, 𝔼) y).target := isOpen_extChartAt_target y
  have hymem : extChartAt 𝓘(ℝ, 𝔼) y y ∈ (extChartAt 𝓘(ℝ, 𝔼) y).target :=
    mem_extChartAt_target y
  filter_upwards [hopen.mem_nhds hymem] with v hv
  have h1 : extChartAt 𝓘(ℝ, 𝔼) y ((extChartAt 𝓘(ℝ, 𝔼) y).symm v) = v :=
    (extChartAt 𝓘(ℝ, 𝔼) y).right_inv hv
  rw [opens_model_extChartAt_apply (cm1OpensMap L U) y] at h1
  change extChartAt 𝓘(ℝ, 𝔼) ((cm1OpensHomeo L U).symm y)
      ((cm1OpensHomeo L U).symm ((extChartAt 𝓘(ℝ, 𝔼) y).symm v)) = L.symm v
  rw [opens_model_extChartAt_apply U]
  change L.symm (((extChartAt 𝓘(ℝ, 𝔼) y).symm v : cm1OpensMap L U) : 𝔼) = L.symm v
  rw [h1]

private theorem cm1OpensHomeo_contMDiff (L : 𝔼 ≃ₗᵢ[ℝ] 𝔼) (U : TopologicalSpace.Opens 𝔼) :
    ContMDiff 𝓘(ℝ, 𝔼) 𝓘(ℝ, 𝔼) ∞ (cm1OpensHomeo L U) := by
  intro x
  rw [contMDiffAt_iff]
  refine ⟨(cm1OpensHomeo L U).continuous.continuousAt, ?_⟩
  have hchart : ContDiffAt ℝ ∞ (fun v : 𝔼 => L v) (extChartAt 𝓘(ℝ, 𝔼) x x) :=
    L.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt
  exact (hchart.congr_of_eventuallyEq (cm1OpensHomeo_written_eq L U x)).contDiffWithinAt

private theorem cm1OpensHomeo_symm_contMDiff (L : 𝔼 ≃ₗᵢ[ℝ] 𝔼) (U : TopologicalSpace.Opens 𝔼) :
    ContMDiff 𝓘(ℝ, 𝔼) 𝓘(ℝ, 𝔼) ∞ (cm1OpensHomeo L U).symm := by
  intro y
  rw [contMDiffAt_iff]
  refine ⟨(cm1OpensHomeo L U).symm.continuous.continuousAt, ?_⟩
  have hchart : ContDiffAt ℝ ∞ (fun v : 𝔼 => L.symm v) (extChartAt 𝓘(ℝ, 𝔼) y y) :=
    L.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt
  exact (hchart.congr_of_eventuallyEq (cm1OpensHomeo_symm_written_eq L U y)).contDiffWithinAt

private theorem cm1OpensHomeo_mfderiv (L : 𝔼 ≃ₗᵢ[ℝ] 𝔼) (U : TopologicalSpace.Opens 𝔼) (x : U)
    (v : TangentSpace 𝓘(ℝ, 𝔼) x) :
    mfderiv 𝓘(ℝ, 𝔼) 𝓘(ℝ, 𝔼) (cm1OpensHomeo L U) x v = L v := by
  have hmd : MDifferentiableAt 𝓘(ℝ, 𝔼) 𝓘(ℝ, 𝔼) (cm1OpensHomeo L U) x :=
    (cm1OpensHomeo_contMDiff L U x).mdifferentiableAt (by simp)
  simp only [mfderiv, hmd, ↓reduceIte]
  have hfd : fderivWithin ℝ (writtenInExtChartAt 𝓘(ℝ, 𝔼) 𝓘(ℝ, 𝔼) x (cm1OpensHomeo L U))
      (range (𝓘(ℝ, 𝔼))) (extChartAt 𝓘(ℝ, 𝔼) x x) =
      L.toContinuousLinearEquiv.toContinuousLinearMap := by
    rw [modelWithCornersSelf_coe, range_id, fderivWithin_univ]
    have heq := cm1OpensHomeo_written_eq L U x
    rw [show writtenInExtChartAt 𝓘(ℝ, 𝔼) 𝓘(ℝ, 𝔼) x (cm1OpensHomeo L U) =
      (extChartAt 𝓘(ℝ, 𝔼) (cm1OpensHomeo L U x) ∘ cm1OpensHomeo L U ∘
        (extChartAt 𝓘(ℝ, 𝔼) x).symm) from rfl]
    rw [heq.fderiv_eq]
    exact L.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.fderiv
  change fderivWithin ℝ (writtenInExtChartAt 𝓘(ℝ, 𝔼) 𝓘(ℝ, 𝔼) x (cm1OpensHomeo L U))
      (range (𝓘(ℝ, 𝔼))) (extChartAt 𝓘(ℝ, 𝔼) x x) v = L v
  rw [hfd]
  rfl

private theorem cm1OpensHomeo_mfderiv_comp {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
    {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀]
    (L : 𝔼 ≃ₗᵢ[ℝ] 𝔼) (U : TopologicalSpace.Opens 𝔼) {f : M₀ → U} {z : M₀}
    (hf : MDifferentiableAt I₀ 𝓘(ℝ, 𝔼) f z) (v : TangentSpace I₀ z) :
    mfderiv I₀ 𝓘(ℝ, 𝔼) ((cm1OpensHomeo L U) ∘ f) z v =
      L (mfderiv I₀ 𝓘(ℝ, 𝔼) f z v) := by
  have hL : MDifferentiableAt 𝓘(ℝ, 𝔼) 𝓘(ℝ, 𝔼) (cm1OpensHomeo L U) (f z) :=
    (cm1OpensHomeo_contMDiff L U (f z)).mdifferentiableAt (by simp)
  rw [mfderiv_comp z hL hf]
  exact cm1OpensHomeo_mfderiv L U (f z) (mfderiv I₀ 𝓘(ℝ, 𝔼) f z v)

private theorem cm1_dual_symm_comp_isometry {L : 𝔼 ≃ₗᵢ[ℝ] 𝔼} {δ : 𝔼 → ℝ} {x : 𝔼}
    (hδ : DifferentiableAt ℝ δ x) :
    (InnerProductSpace.toDual ℝ 𝔼).symm (fderiv ℝ (δ ∘ L.symm) (L x)) =
      L ((InnerProductSpace.toDual ℝ 𝔼).symm (fderiv ℝ δ x)) := by
  apply ext_inner_right ℝ
  intro v
  rw [InnerProductSpace.toDual_symm_apply]
  have hfd : fderiv ℝ (δ ∘ L.symm) (L x) =
      (fderiv ℝ δ x).comp L.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
    have h1 : HasFDerivAt δ (fderiv ℝ δ x) (L.symm (L x)) := by
      rw [L.symm_apply_apply]; exact hδ.hasFDerivAt
    exact (h1.comp (L x) L.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).fderiv
  rw [hfd, ContinuousLinearMap.comp_apply]
  change fderiv ℝ δ x (L.symm v) = ⟪L ((InnerProductSpace.toDual ℝ 𝔼).symm (fderiv ℝ δ x)), v⟫
  rw [L.inner_map_eq_flip, InnerProductSpace.toDual_symm_apply]

private theorem cm1_isMorreyDisk_map_inner
    (L : 𝔼 ≃ₗᵢ[ℝ] 𝔼)
    {δ : 𝔼 → ℝ} (hδ : ContMDiff 𝓘(ℝ, 𝔼) 𝓘(ℝ, ℝ) ∞ δ)
    (U : TopologicalSpace.Opens 𝔼) (hU : ∀ x, x ∈ U ↔ 0 < δ x)
    (x : U) (v w : 𝔼) :
    let hδ' : ContMDiff 𝓘(ℝ, 𝔼) 𝓘(ℝ, ℝ) ∞ (δ ∘ L.symm) :=
      hδ.comp (contMDiff_iff_contDiff.mpr L.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff)
    (canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼)) hδ' (cm1OpensMap L U)
      (fun y => hU (L.symm y))).inner (cm1OpensHomeo L U x) (L v) (L w) =
    (canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼)) hδ U hU).inner x v w := by
  intro hδ'
  rw [canonicalPositiveDomainMetric_inner (euclideanMetric (E := 𝔼)) hδ' (cm1OpensMap L U)
      (fun y => hU (L.symm y)) (cm1OpensHomeo L U x) (L v) (L w),
    canonicalPositiveDomainMetric_inner (euclideanMetric (E := 𝔼)) hδ U hU x v w]
  have hδeq : (δ ∘ L.symm) ((cm1OpensHomeo L U x : cm1OpensMap L U) : 𝔼) = δ (x : 𝔼) := by
    change δ (L.symm (L (x : 𝔼))) = δ (x : 𝔼)
    rw [L.symm_apply_apply]
  rw [hδeq]
  change (δ (x : 𝔼))⁻¹ ^ 2 * ⟪L v, L w⟫ = (δ (x : 𝔼))⁻¹ ^ 2 * ⟪v, w⟫
  rw [L.inner_map_map]

set_option backward.isDefEq.respectTransparency false in
private theorem cm1_isMorreyDisk_map_area_disk
    (L : 𝔼 ≃ₗᵢ[ℝ] 𝔼)
    {δ : 𝔼 → ℝ} (hδ : ContMDiff 𝓘(ℝ, 𝔼) 𝓘(ℝ, ℝ) ∞ δ)
    (U : TopologicalSpace.Opens 𝔼) (hU : ∀ x, x ∈ U ↔ 0 < δ x)
    (u : closedDisk → U) :
    let hδ' : ContMDiff 𝓘(ℝ, 𝔼) 𝓘(ℝ, ℝ) ∞ (δ ∘ L.symm) :=
      hδ.comp (contMDiff_iff_contDiff.mpr L.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff)
    riemannianDiskArea (canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼)) hδ'
      (cm1OpensMap L U) (fun y => hU (L.symm y))) (cm1OpensHomeo L U ∘ u) =
    riemannianDiskArea (canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼)) hδ U hU) u := by
  intro hδ'
  set g := canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼)) hδ U hU
  set g' := canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼)) hδ' (cm1OpensMap L U)
    (fun y => hU (L.symm y))
  have he_symm_sm : ContMDiff 𝓘(ℝ, 𝔼) 𝓘(ℝ, 𝔼) ∞ (cm1OpensHomeo L U).symm :=
    cm1OpensHomeo_symm_contMDiff L U
  unfold riemannianDiskArea riemannianArea
  have hext : diskExtension (cm1OpensHomeo L U ∘ u) = cm1OpensHomeo L U ∘ diskExtension u := rfl
  rw [hext]
  refine setIntegral_congr_fun measurableSet_closedBall fun z _ => ?_
  by_cases hmd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, 𝔼) (diskExtension u) z
  · unfold riemannianAreaDensity tangentTwoJacobian
    rw [cm1OpensHomeo_mfderiv_comp L U hmd (1 : ℂ), cm1OpensHomeo_mfderiv_comp L U hmd Complex.I]
    dsimp only [Function.comp_apply]
    rw [cm1_isMorreyDisk_map_inner L hδ U hU, cm1_isMorreyDisk_map_inner L hδ U hU,
      cm1_isMorreyDisk_map_inner L hδ U hU]
  · have hmd' : ¬ MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, 𝔼) (cm1OpensHomeo L U ∘ diskExtension u) z := by
      intro h1
      have h2 := (he_symm_sm (cm1OpensHomeo L U (diskExtension u z))).mdifferentiableAt (by simp)
      have hcomp := h2.comp z h1
      have heq : (cm1OpensHomeo L U).symm ∘ (cm1OpensHomeo L U ∘ diskExtension u) = diskExtension u := by
        funext w; exact (cm1OpensHomeo L U).left_inv (diskExtension u w)
      rw [heq] at hcomp; exact hmd hcomp
    rw [riemannianAreaDensity_eq_zero_of_not_mdifferentiableAt g' hmd',
      riemannianAreaDensity_eq_zero_of_not_mdifferentiableAt g hmd]

set_option backward.isDefEq.respectTransparency false in
private theorem cm1_isMorreyDisk_map_edist
    (L : 𝔼 ≃ₗᵢ[ℝ] 𝔼)
    {δ : 𝔼 → ℝ} (hδ : ContMDiff 𝓘(ℝ, 𝔼) 𝓘(ℝ, ℝ) ∞ δ)
    (U : TopologicalSpace.Opens 𝔼) (hU : ∀ x, x ∈ U ↔ 0 < δ x)
    (x y : U) :
    let hδ' : ContMDiff 𝓘(ℝ, 𝔼) 𝓘(ℝ, ℝ) ∞ (δ ∘ L.symm) :=
      hδ.comp (contMDiff_iff_contDiff.mpr L.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff)
    riemannianEDistOf (canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼)) hδ'
      (cm1OpensMap L U) (fun w => hU (L.symm w))) (cm1OpensHomeo L U x) (cm1OpensHomeo L U y) =
    riemannianEDistOf (canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼)) hδ U hU) x y := by
  intro hδ'
  set e := cm1OpensHomeo L U
  set g := canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼)) hδ U hU
  set g' := canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼)) hδ' (cm1OpensMap L U)
    (fun w => hU (L.symm w))
  have he_sm : ContMDiff 𝓘(ℝ, 𝔼) 𝓘(ℝ, 𝔼) ∞ e := cm1OpensHomeo_contMDiff L U
  have he_symm_sm : ContMDiff 𝓘(ℝ, 𝔼) 𝓘(ℝ, 𝔼) ∞ e.symm := cm1OpensHomeo_symm_contMDiff L U
  rw [edistOf_iInf, edistOf_iInf]
  apply le_antisymm
  · refine le_iInf₂ fun γ hγ1 => ?_
    let γ' : Path (e x) (e y) := γ.map e.continuous
    have hγ'1 : CMDiff 1 γ' := (he_sm.of_le (by simp)).comp hγ1
    refine iInf₂_le_of_le γ' hγ'1 ?_
    apply lintegral_mono
    intro t
    have hmd := hγ1.mdifferentiable one_ne_zero t
    have hmf : mfderiv% γ' t 1 = L (mfderiv% γ t 1) :=
      cm1OpensHomeo_mfderiv_comp L U hmd 1
    have h1 := cm1_isMorreyDisk_map_inner L hδ U hU (γ t) (mfderiv% γ t 1) (mfderiv% γ t 1)
    exact le_of_eq (by
      change ENNReal.ofReal (Real.sqrt (g'.inner (e (γ t)) (mfderiv% γ' t 1) (mfderiv% γ' t 1))) =
        ENNReal.ofReal (Real.sqrt (g.inner (γ t) (mfderiv% γ t 1) (mfderiv% γ t 1)))
      rw [hmf, h1])
  · refine le_iInf₂ fun γ' hγ'1 => ?_
    let γ : Path x y :=
      (γ'.map e.symm.continuous).cast (e.symm_apply_apply x).symm (e.symm_apply_apply y).symm
    have hγ1 : CMDiff 1 γ := (he_symm_sm.of_le (by simp)).comp hγ'1
    have hγ'eq : γ' = γ.map e.continuous :=
      Path.ext (funext fun s => (e.apply_symm_apply (γ' s)).symm)
    refine iInf₂_le_of_le γ hγ1 ?_
    apply lintegral_mono
    intro t
    rw [hγ'eq]
    have hmd := hγ1.mdifferentiable one_ne_zero t
    have hmf : mfderiv% (γ.map e.continuous) t 1 = L (mfderiv% γ t 1) :=
      cm1OpensHomeo_mfderiv_comp L U hmd 1
    have h1 := cm1_isMorreyDisk_map_inner L hδ U hU (γ t) (mfderiv% γ t 1) (mfderiv% γ t 1)
    exact le_of_eq (by
      change ENNReal.ofReal (Real.sqrt (g.inner (γ t) (mfderiv% γ t 1) (mfderiv% γ t 1))) =
        ENNReal.ofReal (Real.sqrt (g'.inner (e (γ t)) (mfderiv% (γ.map e.continuous) t 1)
          (mfderiv% (γ.map e.continuous) t 1)))
      rw [hmf, h1])

private theorem cm1_isMorreyDisk_map_tension
    (L : 𝔼 ≃ₗᵢ[ℝ] 𝔼)
    {δ : 𝔼 → ℝ} (hδ : ContMDiff 𝓘(ℝ, 𝔼) 𝓘(ℝ, ℝ) ∞ δ)
    (U : TopologicalSpace.Opens 𝔼) (hU : ∀ x, x ∈ U ↔ 0 < δ x)
    {q : C(closedDisk, U)}
    (hsm : DiskSmoothInterior (E := 𝔼) q)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hten : diskMapTension (canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼)) hδ U hU)
      (diskExtension (⇑q)) z = 0) :
    let hδ' : ContMDiff 𝓘(ℝ, 𝔼) 𝓘(ℝ, ℝ) ∞ (δ ∘ L.symm) :=
      hδ.comp (contMDiff_iff_contDiff.mpr L.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff)
    diskMapTension (canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼)) hδ'
      (cm1OpensMap L U) (fun y => hU (L.symm y)))
      (diskExtension (⇑((⟨cm1OpensHomeo L U, (cm1OpensHomeo L U).continuous⟩ :
        C(U, cm1OpensMap L U)).comp q))) z = 0 := by
  intro hδ'
  set δ' := δ ∘ L.symm
  set U' := cm1OpensMap L U
  set hU' : ∀ x, x ∈ U' ↔ 0 < δ' x := fun x => hU (L.symm x)
  set e := cm1OpensHomeo L U
  set eC : C(U, U') := ⟨e, e.continuous⟩
  set q' := eC.comp q
  set g := canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼)) hδ U hU
  set g' := canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼)) hδ' U' hU'
  have he_sm : ContMDiff 𝓘(ℝ, 𝔼) 𝓘(ℝ, 𝔼) ∞ e := cm1OpensHomeo_contMDiff L U
  have hsmInt' : DiskSmoothInterior (E := 𝔼) q' := by
    unfold DiskSmoothInterior
    have hext : diskExtension (⇑q') = e ∘ diskExtension (⇑q) := rfl
    rw [hext]; exact he_sm.comp_contMDiffOn hsm
  have hsm_z : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, 𝔼) 2 (diskExtension (⇑q)) z :=
    (hsm.contMDiffAt (isOpen_ball.mem_nhds hz)).of_le (by norm_num)
  have hsm_z' : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, 𝔼) 2 (diskExtension (⇑q')) z :=
    (hsmInt'.contMDiffAt (isOpen_ball.mem_nhds hz)).of_le (by norm_num)
  have hX_sm : ContDiffAt ℝ 2 (fun w => (diskExtension (⇑q) w).1) z :=
    contMDiffAt_iff_contDiffAt.mp (contMDiff_subtype_val.contMDiffAt.comp z hsm_z)
  have hX'_sm : ContDiffAt ℝ 2 (fun w => L (diskExtension (⇑q) w).1) z :=
    ((L.toContinuousLinearEquiv.toContinuousLinearMap.contDiff (n := (2 : WithTop ℕ∞))).contDiffAt).comp
      z hX_sm
  have hf1 := chart_planarTension g hsm_z (a := diskExtension (⇑q) z) (mem_chart_source 𝔼 _)
  have hf2 := chart_planarTension g' hsm_z' (a := diskExtension (⇑q') z) (mem_chart_source 𝔼 _)
  have hX1 : (extChartAt 𝓘(ℝ, 𝔼) (diskExtension (⇑q) z)) ∘ diskExtension (⇑q) =
      fun w => (diskExtension (⇑q) w).1 :=
    funext fun w => opens_model_extChartAt_apply U _ _
  have hX2 : (extChartAt 𝓘(ℝ, 𝔼) (diskExtension (⇑q') z)) ∘ diskExtension (⇑q') =
      fun w => L (diskExtension (⇑q) w).1 :=
    funext fun w => opens_model_extChartAt_apply U' _ _
  dsimp only at hf1 hf2
  have hten0 : planarTension g (diskExtension (⇑q)) z = 0 := hten
  rw [hten0, map_zero, hX1] at hf1
  rw [hX2] at hf2
  rw [canonical_domain_christoffel_contraction hδ U hU (diskExtension (⇑q) z) (diskExtension (⇑q) z),
    canonical_domain_christoffel_contraction hδ U hU (diskExtension (⇑q) z) (diskExtension (⇑q) z),
    laplacian_eq_planeSecondPartial hX_sm] at hf1
  have hpt2 : L (diskExtension (⇑q) z).1 = (diskExtension (⇑q') z).1 := rfl
  dsimp only at hf2
  rw [hpt2,
    canonical_domain_christoffel_contraction hδ' U' hU' (diskExtension (⇑q') z) (diskExtension (⇑q') z),
    canonical_domain_christoffel_contraction hδ' U' hU' (diskExtension (⇑q') z) (diskExtension (⇑q') z),
    ← hpt2, laplacian_eq_planeSecondPartial hX'_sm] at hf2
  have hfdX : fderiv ℝ (fun w => L (diskExtension (⇑q) w).1) z =
      L.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (fderiv ℝ (fun w => (diskExtension (⇑q) w).1) z) :=
    L.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp z
      (hX_sm.differentiableAt (by norm_num)).hasFDerivAt |>.fderiv
  have h2p : ∀ v : ℂ, planeSecondPartial (fun w => L (diskExtension (⇑q) w).1) z v =
      L (planeSecondPartial (fun w => (diskExtension (⇑q) w).1) z v) := by
    intro v
    unfold planeSecondPartial
    have heq_fd : (fun w => fderiv ℝ (fun w' => L (diskExtension (⇑q) w').1) w v) =ᶠ[𝓝 z]
        fun w => L (fderiv ℝ (fun w' => (diskExtension (⇑q) w').1) w v) := by
      filter_upwards [hX_sm.eventually (by norm_num)] with w hw
      have hfdw := L.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp w
        (hw.differentiableAt (by norm_num)).hasFDerivAt |>.fderiv
      change fderiv ℝ (L.toContinuousLinearEquiv.toContinuousLinearMap ∘
        fun w' => (diskExtension (⇑q) w').1) w v = _
      rw [hfdw]; rfl
    rw [heq_fd.fderiv_eq]
    have hdiff_v : DifferentiableAt ℝ (fun w => fderiv ℝ (fun w' => (diskExtension (⇑q) w').1) w v) z := by
      have h1 : ContDiffAt ℝ 1 (fderiv ℝ (fun w' => (diskExtension (⇑q) w').1)) z :=
        hX_sm.fderiv_right (m := 1) (by norm_num)
      exact ((ContinuousLinearMap.apply ℝ 𝔼 v).contDiff.contDiffAt.comp z h1).differentiableAt one_ne_zero
    have hfd2 := L.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp z
      hdiff_v.hasFDerivAt |>.fderiv
    change fderiv ℝ (L.toContinuousLinearEquiv.toContinuousLinearMap ∘
      fun w => fderiv ℝ (fun w' => (diskExtension (⇑q) w').1) w v) z v = _
    rw [hfd2]; rfl
  have hδ_diff : DifferentiableAt ℝ δ (diskExtension (⇑q) z).1 :=
    (contMDiff_iff_contDiff.mp hδ).differentiable (by simp) _
  have hδ'_val : δ' (diskExtension (⇑q') z).1 = δ (diskExtension (⇑q) z).1 := by
    change δ (L.symm (L (diskExtension (⇑q) z).1)) = _
    rw [L.symm_apply_apply]
  have hfdδ' : ∀ v : 𝔼, fderiv ℝ δ' (diskExtension (⇑q') z).1 (L v) =
      fderiv ℝ δ (diskExtension (⇑q) z).1 v := by
    intro v
    have h1 : HasFDerivAt δ (fderiv ℝ δ (diskExtension (⇑q) z).1)
        (L.symm (L (diskExtension (⇑q) z).1)) := by
      simpa [L.symm_apply_apply] using hδ_diff.hasFDerivAt
    have hfd := (h1.comp (L (diskExtension (⇑q) z).1)
      L.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).fderiv
    change fderiv ℝ (δ ∘ L.symm) (L (diskExtension (⇑q) z).1) (L v) = _
    rw [hfd, ContinuousLinearMap.comp_apply]
    simp [L.symm_apply_apply]
  have hdual' : (InnerProductSpace.toDual ℝ 𝔼).symm (fderiv ℝ δ' (diskExtension (⇑q') z).1) =
      L ((InnerProductSpace.toDual ℝ 𝔼).symm (fderiv ℝ δ (diskExtension (⇑q) z).1)) :=
    cm1_dual_symm_comp_isometry hδ_diff
  have hrhs_eq :
      (trivializationAt 𝔼 (TangentSpace 𝓘(ℝ, 𝔼)) (diskExtension (⇑q') z)).continuousLinearMapAt ℝ
        (diskExtension (⇑q') z) (planarTension g' (diskExtension (⇑q')) z) = 0 := by
    have hL0 := congrArg L hf1
    rw [map_zero] at hL0
    simp only [map_add, map_sub, map_smul] at hL0
    rw [hf2, h2p 1, h2p Complex.I, hfdX, hpt2, hδ'_val, hdual']
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, hfdδ', L.inner_map_map]
    exact hL0.symm
  change planarTension g' (diskExtension (⇑q')) z = 0
  let tr := trivializationAt 𝔼 (TangentSpace 𝓘(ℝ, 𝔼)) (diskExtension (⇑q') z)
  have hmem : diskExtension (⇑q') z ∈ tr.baseSet := mem_baseSet_trivializationAt _ _ _
  have hsymm := congrArg (tr.symmL ℝ (diskExtension (⇑q') z)) hrhs_eq
  rw [Trivialization.symmL_continuousLinearMapAt (R := ℝ) tr hmem, map_zero] at hsymm
  exact hsymm

private theorem cm1_isMorreyDisk_map_regLocus
    (L : 𝔼 ≃ₗᵢ[ℝ] 𝔼)
    (U : TopologicalSpace.Opens 𝔼)
    {q : C(closedDisk, U)} {Q : ℂ → U} (hQ : SmoothDiskExtension (E := 𝔼) q Q) :
    (barrierRegularLocus (cm1OpensHomeo L U ∘ Q) : Set ℂ) = (barrierRegularLocus Q : Set ℂ) := by
  let T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
    (surfaceCartesianEquiv.toContinuousLinearEquiv.symm.trans L.toContinuousLinearEquiv).trans
      surfaceCartesianEquiv.toContinuousLinearEquiv
  have hfun : (surfaceCartesianEquiv ∘ fun w => ((cm1OpensHomeo L U ∘ Q) w : 𝔼)) =
      T ∘ (surfaceCartesianEquiv ∘ fun w => (Q w : 𝔼)) := by
    funext w; simp [T, cm1OpensHomeo]
  unfold barrierRegularLocus
  dsimp only [TopologicalSpace.Opens.coe_mk]
  congr 1
  ext z
  simp only [mem_ofPred_eq]
  constructor <;> rintro ⟨hz, hinj⟩ <;> refine ⟨hz, ?_⟩
  · have hsm : DifferentiableAt ℝ (surfaceCartesianEquiv ∘ fun w => (Q w : 𝔼)) z := by
      obtain ⟨_, N, openN, subN, smQ⟩ := hQ
      have h1 := (contMDiff_subtype_val.contMDiffAt.comp z
        (smQ.contMDiffAt (openN.mem_nhds (subN (ball_subset_closedBall hz)))))
      exact surfaceCartesianEquiv.differentiableAt.comp z
        ((contMDiffAt_iff_contDiffAt.mp h1).differentiableAt (by simp))
    have hfd : fderiv ℝ (surfaceCartesianEquiv ∘ fun w => ((cm1OpensHomeo L U ∘ Q) w : 𝔼)) z =
        T.toContinuousLinearMap.comp (fderiv ℝ (surfaceCartesianEquiv ∘ fun w => (Q w : 𝔼)) z) := by
      rw [hfun]
      exact (T.toContinuousLinearMap.hasFDerivAt.comp z hsm.hasFDerivAt).fderiv
    rw [hfd] at hinj
    exact Function.Injective.of_comp (f := T) hinj
  · have hsm : DifferentiableAt ℝ (surfaceCartesianEquiv ∘ fun w => (Q w : 𝔼)) z := by
      obtain ⟨_, N, openN, subN, smQ⟩ := hQ
      have h1 := (contMDiff_subtype_val.contMDiffAt.comp z
        (smQ.contMDiffAt (openN.mem_nhds (subN (ball_subset_closedBall hz)))))
      exact surfaceCartesianEquiv.differentiableAt.comp z
        ((contMDiffAt_iff_contDiffAt.mp h1).differentiableAt (by simp))
    have hfd : fderiv ℝ (surfaceCartesianEquiv ∘ fun w => ((cm1OpensHomeo L U ∘ Q) w : 𝔼)) z =
        T.toContinuousLinearMap.comp (fderiv ℝ (surfaceCartesianEquiv ∘ fun w => (Q w : 𝔼)) z) := by
      rw [hfun]
      exact (T.toContinuousLinearMap.hasFDerivAt.comp z hsm.hasFDerivAt).fderiv
    rw [hfd]
    exact T.injective.comp hinj

set_option backward.isDefEq.respectTransparency false in
/-- **General Linear-Isometry Transport of `IsMorreyDisk` on `(canonicalPositiveDomainMetric, U)`**:
any `L : 𝔼 ≃ₗᵢ[ℝ] 𝔼` pushes forward `IsSmoothEmbeddedLoop`, `SmoothDiskExtension`,
`IsMorreyDisk`, `HarmonicAt`, and preserves `barrierRegularLocus`. -/
theorem cm1_isMorreyDisk_map_isometry
    (L : 𝔼 ≃ₗᵢ[ℝ] 𝔼)
    {δ : 𝔼 → ℝ} (hδ : ContMDiff 𝓘(ℝ, 𝔼) 𝓘(ℝ, ℝ) ∞ δ)
    (U : TopologicalSpace.Opens 𝔼) (hU : ∀ x, x ∈ U ↔ 0 < δ x)
    {γU : freeLoop U} (hγ : IsSmoothEmbeddedLoop (E := 𝔼) γU)
    {q : C(closedDisk, U)}
    (hq : IsMorreyDisk (canonicalPositiveDomainMetric
      (euclideanMetric (E := 𝔼)) hδ U hU) γU q)
    {Q : ℂ → U} (hQ : SmoothDiskExtension (E := 𝔼) q Q)
    (harmonic : ∀ z ∈ ball (0 : ℂ) 1, HarmonicAt (fun w => (Q w : 𝔼)) z) :
    let δ' : 𝔼 → ℝ := δ ∘ L.symm
    let U' : TopologicalSpace.Opens 𝔼 := cm1OpensMap L U
    let hδ' : ContMDiff 𝓘(ℝ, 𝔼) 𝓘(ℝ, ℝ) ∞ δ' :=
      hδ.comp (contMDiff_iff_contDiff.mpr L.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff)
    let hU' : ∀ x, x ∈ U' ↔ 0 < δ' x := fun x => hU (L.symm x)
    let e : U ≃ₜ U' := cm1OpensHomeo L U
    let eC : C(U, U') := ⟨e, e.continuous⟩
    let γU' : freeLoop U' := eC.comp γU
    let q' : C(closedDisk, U') := eC.comp q
    let Q' : ℂ → U' := e ∘ Q
    IsSmoothEmbeddedLoop (E := 𝔼) γU' ∧
    SmoothDiskExtension (E := 𝔼) q' Q' ∧
    IsMorreyDisk (canonicalPositiveDomainMetric
      (euclideanMetric (E := 𝔼)) hδ' U' hU') γU' q' ∧
    (∀ z ∈ ball (0 : ℂ) 1, HarmonicAt (fun w => (Q' w : 𝔼)) z) ∧
    (barrierRegularLocus Q' : Set ℂ) = (barrierRegularLocus Q : Set ℂ) := by
  intro δ' U' hδ' hU' e eC γU' q' Q'
  set g := canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼)) hδ U hU
  set g' := canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼)) hδ' U' hU'
  have he_sm : ContMDiff 𝓘(ℝ, 𝔼) 𝓘(ℝ, 𝔼) ∞ e := cm1OpensHomeo_contMDiff L U
  have he_symm_sm : ContMDiff 𝓘(ℝ, 𝔼) 𝓘(ℝ, 𝔼) ∞ e.symm := cm1OpensHomeo_symm_contMDiff L U
  let eSymmC : C(U', U) := ⟨e.symm, e.symm.continuous⟩
  have hγ' : IsSmoothEmbeddedLoop (E := 𝔼) γU' := by
    refine ⟨he_sm.comp hγ.smooth, e.isEmbedding.comp hγ.embedding, ?_⟩
    intro t
    have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, 𝔼) (fun s : ℝ => γU (s : loopCircle)) t :=
      (hγ.smooth t).mdifferentiableAt (by simp)
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, 𝔼) (e ∘ fun s : ℝ => γU (s : loopCircle)) t 1 ≠ 0
    rw [cm1OpensHomeo_mfderiv_comp L U hmd]
    intro h0
    exact hγ.immersed t (L.injective (h0.trans (map_zero L).symm))
  have hQ' : SmoothDiskExtension (E := 𝔼) q' Q' := by
    obtain ⟨heq, N, openN, subN, smQ⟩ := hQ
    exact ⟨fun z => congrArg e (heq z), N, openN, subN, he_sm.comp_contMDiffOn smQ⟩
  have hq' : IsMorreyDisk g' γU' q' := by
    have hsmInt' : DiskSmoothInterior (E := 𝔼) q' := by
      unfold DiskSmoothInterior
      have hext : diskExtension (⇑q') = e ∘ diskExtension (⇑q) := rfl
      rw [hext]; exact he_sm.comp_contMDiffOn hq.smoothInterior
    have hconf' : ∀ z ∈ ball (0 : ℂ) 1, DiskMapConformalAt g' (diskExtension (⇑q')) z := by
      intro z hz
      have hmd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, 𝔼) (diskExtension (⇑q)) z :=
        (hq.smoothInterior.contMDiffAt (isOpen_ball.mem_nhds hz)).mdifferentiableAt (by simp)
      have hext : diskExtension (⇑q') = e ∘ diskExtension (⇑q) := rfl
      obtain ⟨horth, heq⟩ := hq.conformal z hz
      unfold DiskMapConformalAt
      unfold diskMapPartial at horth heq ⊢
      rw [hext, cm1OpensHomeo_mfderiv_comp L U hmd (1 : ℂ), cm1OpensHomeo_mfderiv_comp L U hmd Complex.I]
      change g'.inner (e (diskExtension (⇑q) z)) _ _ = 0 ∧
        g'.inner (e (diskExtension (⇑q) z)) _ _ = g'.inner (e (diskExtension (⇑q) z)) _ _
      rw [cm1_isMorreyDisk_map_inner L hδ U hU, cm1_isMorreyDisk_map_inner L hδ U hU,
        cm1_isMorreyDisk_map_inner L hδ U hU]
      exact ⟨horth, heq⟩
    have hharm' : ∀ z ∈ ball (0 : ℂ) 1, diskMapTension g' (diskExtension (⇑q')) z = 0 :=
      fun z hz => cm1_isMorreyDisk_map_tension L hδ U hU hq.smoothInterior hz (hq.harmonic z hz)
    have hfinE' : IntegrableOn (diskMapEnergyDensity g' (diskExtension (⇑q'))) (closedBall 0 1) := by
      refine hq.finiteEnergy.congr_fun ?_ measurableSet_closedBall
      intro z _
      by_cases hmd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, 𝔼) (diskExtension (⇑q)) z
      · unfold diskMapEnergyDensity diskMapPartial
        have hext : diskExtension (⇑q') = e ∘ diskExtension (⇑q) := rfl
        rw [hext, cm1OpensHomeo_mfderiv_comp L U hmd (1 : ℂ), cm1OpensHomeo_mfderiv_comp L U hmd Complex.I]
        change (g.inner (diskExtension (⇑q) z) _ _ + g.inner (diskExtension (⇑q) z) _ _) / 2 =
          (g'.inner (e (diskExtension (⇑q) z)) _ _ + g'.inner (e (diskExtension (⇑q) z)) _ _) / 2
        rw [cm1_isMorreyDisk_map_inner L hδ U hU, cm1_isMorreyDisk_map_inner L hδ U hU]
      · have hmd' : ¬ MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, 𝔼) (diskExtension (⇑q')) z := by
          intro h1
          have h2 := (he_symm_sm (diskExtension (⇑q') z)).mdifferentiableAt (by simp)
          have hcomp := h2.comp z h1
          have heq : e.symm ∘ diskExtension (⇑q') = diskExtension (⇑q) := by
            funext w; exact e.left_inv (diskExtension (⇑q) w)
          rw [heq] at hcomp; exact hmd hcomp
        unfold diskMapEnergyDensity diskMapPartial
        rw [mfderiv_zero_of_not_mdifferentiableAt hmd, mfderiv_zero_of_not_mdifferentiableAt hmd']
        simp only [zero_apply, map_zero]
    have htrace' : DiskWeakJordanTrace γU' q' := by
      obtain ⟨σ, hσ, htr⟩ := hq.trace
      refine ⟨σ, hσ, ContinuousMap.ext fun t => congrArg e (congrArg (fun f => f t) htr)⟩
    have hminLip' : ∀ v' : C(closedDisk, U'), DiskWeakJordanTrace γU' v' →
        (∃ Lc : ℝ≥0, ∀ z w : closedDisk,
          riemannianEDistOf g' (v' z) (v' w) ≤ (Lc : ℝ≥0∞) * edist z w) →
        riemannianDiskArea g' q' ≤ riemannianDiskArea g' v' := by
      intro v' htv' ⟨Lc, hLip'⟩
      let v : C(closedDisk, U) := eSymmC.comp v'
      have htv : DiskWeakJordanTrace γU v := by
        obtain ⟨σ, hσ, htr⟩ := htv'
        refine ⟨σ, hσ, ContinuousMap.ext fun t => ?_⟩
        have h1 := congrArg e.symm (congrArg (fun f => f t) htr)
        change e.symm (diskTrace v' t) = γU (σ t)
        simpa [γU', eC, e] using h1
      have hLip : ∃ Lc : ℝ≥0, ∀ z w : closedDisk,
          riemannianEDistOf g (v z) (v w) ≤ (Lc : ℝ≥0∞) * edist z w := by
        refine ⟨Lc, fun z w => ?_⟩
        have h1 := hLip' z w
        rw [← cm1_isMorreyDisk_map_edist L hδ U hU (v z) (v w)]
        have hz' : cm1OpensHomeo L U (v z) = v' z := e.apply_symm_apply (v' z)
        have hw' : cm1OpensHomeo L U (v w) = v' w := e.apply_symm_apply (v' w)
        rw [hz', hw']
        exact h1
      have hv'_eq : (v' : closedDisk → U') = e ∘ (v : closedDisk → U) := by
        funext z; exact (e.right_inv (v' z)).symm
      rw [show (q' : closedDisk → U') = e ∘ (q : closedDisk → U) from rfl, hv'_eq,
        cm1_isMorreyDisk_map_area_disk L hδ U hU q,
        cm1_isMorreyDisk_map_area_disk L hδ U hU v]
      exact hq.minimizesLipschitz v htv hLip
    have hminSm' : ∀ v' : C(closedDisk, U'), DiskSmoothUpToBoundary (E := 𝔼) v' →
        diskTrace v' = γU' → riemannianDiskArea g' q' ≤ riemannianDiskArea g' v' := by
      intro v' hsm' htr'
      let v : C(closedDisk, U) := eSymmC.comp v'
      have hsmv : DiskSmoothUpToBoundary (E := 𝔼) v := by
        unfold DiskSmoothUpToBoundary
        have hext : diskExtension (⇑v) = e.symm ∘ diskExtension (⇑v') := rfl
        rw [hext]
        exact he_symm_sm.comp_contMDiffOn hsm'
      have htrv : diskTrace v = γU := ContinuousMap.ext fun t => by
        have h1 := congrArg e.symm (congrArg (fun f => f t) htr')
        change e.symm (diskTrace v' t) = γU t
        simpa [γU', eC, e] using h1
      have hv'_eq : (v' : closedDisk → U') = e ∘ (v : closedDisk → U) := by
        funext z; exact (e.right_inv (v' z)).symm
      rw [show (q' : closedDisk → U') = e ∘ (q : closedDisk → U) from rfl, hv'_eq,
        cm1_isMorreyDisk_map_area_disk L hδ U hU q,
        cm1_isMorreyDisk_map_area_disk L hδ U hU v]
      exact hq.minimizesSmooth v hsmv htrv
    exact ⟨hsmInt', hconf', hharm', hfinE', htrace', hminLip', hminSm'⟩
  have hharm_euclid' : ∀ z ∈ ball (0 : ℂ) 1, HarmonicAt (fun w => (Q' w : 𝔼)) z := fun z hz =>
    (harmonic z hz).comp_CLM L.toContinuousLinearEquiv.toContinuousLinearMap
  exact ⟨hγ', hQ', hq', hharm_euclid', cm1_isMorreyDisk_map_regLocus L U hQ⟩

/-! ## 4. Reflected `CM1SpacerDiskContext.reflZ` and Decreasing-Orientation Adapter -/

/-- Vertical reflection of a `CM1SpacerDiskContext` under `(x₀, x₁, x₂) ↦ (x₀, x₁, -x₂)`.
Preserves `(x₀, x₁)`, `Near`, `a_slab`, `Rf`, `barrierRegularLocus = ball 0 1`, and flips `x₂`. -/
def CM1SpacerDiskContext.reflZ {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    (ctx : CM1SpacerDiskContext M) : CM1SpacerDiskContext M :=
  have htr := cm1_isMorreyDisk_map_isometry cm1ReflZ ctx.hδ ctx.U ctx.hU ctx.hγ ctx.hq ctx.hQ ctx.harmonic
  let e : ctx.U ≃ₜ cm1OpensMap cm1ReflZ ctx.U := cm1OpensHomeo cm1ReflZ ctx.U
  let eC : C(ctx.U, cm1OpensMap cm1ReflZ ctx.U) := ⟨e, e.continuous⟩
  { δ := ctx.δ ∘ cm1ReflZ.symm
    hδ := ctx.hδ.comp (contMDiff_iff_contDiff.mpr
      cm1ReflZ.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff)
    U := cm1OpensMap cm1ReflZ ctx.U
    hU := fun x => ctx.hU (cm1ReflZ.symm x)
    flat := by
      obtain ⟨C, ρ, hρ, hfl⟩ := ctx.flat
      refine ⟨C, ρ, hρ, fun x hx w hw => ?_⟩
      change 1 - C * ‖w‖ ^ 4 ≤ ctx.δ (cm1ReflZ.symm (x + w))
      rw [map_add]
      have hnw : ‖cm1ReflZ.symm w‖ ≤ ρ := by simpa using hw
      simpa using hfl (cm1ReflZ.symm x) hx (cm1ReflZ.symm w) hnw
    γU := eC.comp ctx.γU
    hγ := htr.1
    q := eC.comp ctx.q
    hq := htr.2.2.1
    Q := e ∘ ctx.Q
    hQ := htr.2.1
    hReg := htr.2.2.2.2.trans ctx.hReg
    core := fun z hz => by
      change ctx.δ (cm1ReflZ.symm (cm1ReflZ (ctx.Q z : 𝔼))) = 1
      rw [cm1ReflZ.symm_apply_apply]
      exact ctx.core z hz
    harmonic := htr.2.2.2.1
    Y := cm1ReflZCart ∘ ctx.Y
    continuousY := cm1ReflZCart.continuous.comp ctx.continuousY
    regularY := fun y => cm1ReflZCart_regularImmersionChart (ctx.regularY y)
    minimalY := fun y => cm1ReflZCart_minimal (ctx.minimalY y)
    Near := ctx.Near
    nearSub := ctx.nearSub
    connNear := ctx.connNear
    a_slab := ctx.a_slab
    Rf := ctx.Rf
    hRf_pos := ctx.hRf_pos
    nearSlab := fun z hz => by
      change |surfaceCartesianEquiv (cm1ReflZ (ctx.Q z : 𝔼)) 0| ≤ ctx.a_slab
      rw [surfaceCartesianEquiv_cm1ReflZ]
      exact ctx.nearSlab z hz
    farBig := fun z hz hnot => by
      change ctx.Rf ≤ ‖cm1ReflZ (ctx.Q z : 𝔼)‖
      rw [cm1ReflZ.norm_map]
      exact ctx.farBig z hz hnot
    O := cm1ReflZCart ⁻¹' ctx.O
    properY := fun K hK hKO => by
      have hsub : cm1ReflZCart '' K ⊆ ctx.O := by
        rintro _ ⟨x, hx, rfl⟩; exact hKO hx
      have hpre : (cm1ReflZCart ∘ ctx.Y) ⁻¹' K = ctx.Y ⁻¹' (cm1ReflZCart '' K) := by
        ext y; simp only [mem_preimage, Function.comp_apply, mem_image]
        constructor
        · intro hy; exact ⟨cm1ReflZCart (ctx.Y y), hy, cm1ReflZCart_invol _⟩
        · rintro ⟨x, hx, heq⟩
          have h1 := congrArg cm1ReflZCart heq
          rw [cm1ReflZCart_invol] at h1
          rwa [← h1]
      rw [hpre]
      exact ctx.properY (cm1ReflZCart '' K) (hK.image cm1ReflZCart.continuous) hsub
    roomO := fun P hP => by
      change cm1ReflZCart P ∈ ctx.O
      apply ctx.roomO
      have heq : ‖coordinateToEuclidean (cm1ReflZCart P)‖ = ‖coordinateToEuclidean P‖ := by
        rw [← cm1ReflZ_coordinateToEuclidean, cm1ReflZ.norm_map]
      rwa [heq]
    avoid := fun y a ha h => by
      have h1 : surfaceCartesianEquiv (cm1ReflZ (ctx.Q a : 𝔼)) = cm1ReflZCart (ctx.Y y) := h
      rw [surfaceCartesianEquiv_cm1ReflZ] at h1
      exact ctx.avoid y a ha (cm1ReflZCart.injective h1) }

/-- Canonical identification `barrierRegularLocus ctx.Q → barrierRegularLocus ctx.reflZ.Q`. -/
def CM1SpacerDiskContext.reflZLift {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    (ctx : CM1SpacerDiskContext M) (x : barrierRegularLocus ctx.Q) :
    barrierRegularLocus ctx.reflZ.Q :=
  ⟨(x : ℂ), by
    have h1 : (x : ℂ) ∈ (barrierRegularLocus ctx.Q : Set ℂ) := x.2
    rw [ctx.hReg] at h1
    change (x : ℂ) ∈ (barrierRegularLocus ctx.reflZ.Q : Set ℂ)
    rw [ctx.reflZ.hReg]
    exact h1⟩

/-- Inverse identification `barrierRegularLocus ctx.reflZ.Q → barrierRegularLocus ctx.Q`. -/
def CM1SpacerDiskContext.reflZUnlift {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    (ctx : CM1SpacerDiskContext M) (x : barrierRegularLocus ctx.reflZ.Q) :
    barrierRegularLocus ctx.Q :=
  ⟨(x : ℂ), by
    have h1 : (x : ℂ) ∈ (barrierRegularLocus ctx.reflZ.Q : Set ℂ) := x.2
    rw [ctx.reflZ.hReg] at h1
    change (x : ℂ) ∈ (barrierRegularLocus ctx.Q : Set ℂ)
    rw [ctx.hReg]
    exact h1⟩

theorem CM1SpacerDiskContext.reflZ_F {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    (ctx : CM1SpacerDiskContext M) (z : ℂ) :
    ctx.reflZ.F z = cm1ReflZCart (ctx.F z) := by
  change surfaceCartesianEquiv (cm1ReflZ (ctx.Q z : 𝔼)) = _
  rw [surfaceCartesianEquiv_cm1ReflZ]; rfl

theorem CM1SpacerDiskContext.reflZ_regularLocusCartesian
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    (ctx : CM1SpacerDiskContext M) (x : barrierRegularLocus ctx.Q) :
    regularLocusCartesian ctx.reflZ.Q (ctx.reflZLift x) =
      cm1ReflZCart (regularLocusCartesian ctx.Q x) :=
  ctx.reflZ_F (x : ℂ)

theorem CM1SpacerDiskContext.reflZ_surfaceCurvatureScale
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    (ctx : CM1SpacerDiskContext M) (x : barrierRegularLocus ctx.Q) :
    surfaceCurvatureScale (regularLocusCartesian ctx.reflZ.Q) (ctx.reflZLift x) =
      surfaceCurvatureScale (regularLocusCartesian ctx.Q) x := by
  have hregQ := canonical_domain_regular_stable_immersion ctx.hδ ctx.U ctx.hU ctx.flat ctx.hq
    ctx.hQ ctx.core ctx.harmonic (barrierRegularLocus ctx.Q)
    (barrierRegularLocus_inside ctx.Q) (barrierRegularLocus_regular ctx.Q)
  have hsmQ : ContDiffAt ℝ 2 (regularLocusCartesian ctx.Q ∘ (chartAt ℂ x).symm) ((chartAt ℂ x) x) :=
    ((hregQ.2.2.1 x ((chartAt ℂ x) x) (mem_chart_target ℂ x)).1).of_le (by norm_num)
  have heq_f : (regularLocusCartesian ctx.reflZ.Q ∘ (chartAt ℂ (ctx.reflZLift x)).symm) =ᶠ[𝓝 (x : ℂ)]
      cm1ReflZCart ∘ (regularLocusCartesian ctx.Q ∘ (chartAt ℂ x).symm) := by
    have ht1 : (x : ℂ) ∈ (chartAt ℂ (ctx.reflZLift x)).target := mem_chart_target ℂ (ctx.reflZLift x)
    have ht2 : (x : ℂ) ∈ (chartAt ℂ x).target := mem_chart_target ℂ x
    filter_upwards [(chartAt ℂ (ctx.reflZLift x)).open_target.mem_nhds ht1,
      (chartAt ℂ x).open_target.mem_nhds ht2] with z hz1 hz2
    have h1 : ((chartAt ℂ (ctx.reflZLift x)).symm z : ℂ) = z :=
      (chartAt ℂ (ctx.reflZLift x)).right_inv hz1
    have h2 : ((chartAt ℂ x).symm z : ℂ) = z :=
      (chartAt ℂ x).right_inv hz2
    change ctx.reflZ.F ((chartAt ℂ (ctx.reflZLift x)).symm z : ℂ) =
      cm1ReflZCart (ctx.F ((chartAt ℂ x).symm z : ℂ))
    rw [h1, h2, ctx.reflZ_F]
  unfold surfaceCurvatureScale
  have hcx : (chartAt ℂ x) x = (x : ℂ) := rfl
  have hcx' : (chartAt ℂ (ctx.reflZLift x)) (ctx.reflZLift x) = (x : ℂ) := rfl
  rw [hcx, hcx']
  have hcongr : chartCurvatureScale (regularLocusCartesian ctx.reflZ.Q ∘
      (chartAt ℂ (ctx.reflZLift x)).symm) (x : ℂ) =
      chartCurvatureScale (cm1ReflZCart ∘ (regularLocusCartesian ctx.Q ∘ (chartAt ℂ x).symm)) (x : ℂ) := by
    unfold chartCurvatureScale chartGaussianCurvature chartScalarSecondFundamentalForm
    rw [Filter.EventuallyEq.fderiv_eq heq_f, (heq_f.iteratedFDeriv ℝ 2).self_of_nhds]
  rw [hcongr]
  rw [hcx] at hsmQ
  exact cm1ReflZCart_chartCurvatureScale hsmQ

theorem cm1_almostFlatMultigraph_reflZ {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    (ctx : CM1SpacerDiskContext M)
    {Ψ : ℂ → barrierRegularLocus ctx.Q} {u : ℂ → ℝ} {r₁ r₂ α τ : ℝ} {N : ℕ}
    (hmg : AlmostFlatMultigraph (regularLocusCartesian ctx.Q)
      (surfaceCurvatureScale (regularLocusCartesian ctx.Q))
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ u r₁ r₂ α N τ) :
    AlmostFlatMultigraph (regularLocusCartesian ctx.reflZ.Q)
      (surfaceCurvatureScale (regularLocusCartesian ctx.reflZ.Q))
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) (ctx.reflZLift ∘ Ψ) (fun w => -u w) r₁ r₂ α N τ := by
  have hlift_cont : Continuous ctx.reflZLift :=
    continuous_subtype_val.subtype_mk _
  refine
    { orthogonal := hmg.orthogonal
      continuous := hlift_cont.comp_continuousOn hmg.continuous
      graph := fun w hw => by
        have hg := hmg.graph w hw
        simp only [ContinuousLinearEquiv.refl_apply] at hg ⊢
        rw [Function.comp_apply, ctx.reflZ_regularLocusCartesian, hg]
        ext j; fin_cases j <;> simp [logarithmicGraph, cm1ReflZCart_apply]
      smooth := fun w hw => (hmg.smooth w hw).neg
      minimal := fun w hw => by
        have hlg : logarithmicGraph (fun z => -u z) = cm1ReflZCart ∘ logarithmicGraph u := by
          funext z; ext j; fin_cases j <;> simp [logarithmicGraph, cm1ReflZCart_apply]
        rw [hlg]
        exact cm1ReflZCart_minimal (hmg.minimal w hw)
      gradient := fun w hw => by
        have hfd : fderiv ℝ (fun z => -u z) w = -(fderiv ℝ u w) :=
          ((hmg.smooth w hw).differentiableAt (by simp)).hasFDerivAt.neg.fderiv
        rw [hfd]
        simp only [neg_apply, neg_sq]
        exact hmg.gradient w hw
      curvature := fun w hw => by
        rw [Function.comp_apply, ctx.reflZ_surfaceCurvatureScale]
        exact hmg.curvature w hw }

theorem cm1_almostFlatMultigraph_unreflZ {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    (ctx : CM1SpacerDiskContext M)
    {Ψ' : ℂ → barrierRegularLocus ctx.reflZ.Q} {u' : ℂ → ℝ} {r₁ r₂ α τ : ℝ} {N : ℕ}
    (hmg' : AlmostFlatMultigraph (regularLocusCartesian ctx.reflZ.Q)
      (surfaceCurvatureScale (regularLocusCartesian ctx.reflZ.Q))
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ' u' r₁ r₂ α N τ) :
    AlmostFlatMultigraph (regularLocusCartesian ctx.Q)
      (surfaceCurvatureScale (regularLocusCartesian ctx.Q))
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) (ctx.reflZUnlift ∘ Ψ') (fun w => -u' w) r₁ r₂ α N τ := by
  have hunlift_cont : Continuous ctx.reflZUnlift :=
    continuous_subtype_val.subtype_mk _
  have hinv_lift : ∀ x : barrierRegularLocus ctx.reflZ.Q,
      ctx.reflZLift (ctx.reflZUnlift x) = x := fun x => Subtype.ext rfl
  refine
    { orthogonal := hmg'.orthogonal
      continuous := hunlift_cont.comp_continuousOn hmg'.continuous
      graph := fun w hw => by
        have hg := hmg'.graph w hw
        simp only [ContinuousLinearEquiv.refl_apply] at hg ⊢
        have h1 := ctx.reflZ_regularLocusCartesian (ctx.reflZUnlift (Ψ' w))
        rw [hinv_lift, hg] at h1
        have h2 := congrArg cm1ReflZCart h1.symm
        rw [cm1ReflZCart_invol] at h2
        rw [Function.comp_apply, h2]
        ext j; fin_cases j <;> simp [logarithmicGraph, cm1ReflZCart_apply]
      smooth := fun w hw => (hmg'.smooth w hw).neg
      minimal := fun w hw => by
        have hlg : logarithmicGraph (fun z => -u' z) = cm1ReflZCart ∘ logarithmicGraph u' := by
          funext z; ext j; fin_cases j <;> simp [logarithmicGraph, cm1ReflZCart_apply]
        rw [hlg]
        exact cm1ReflZCart_minimal (hmg'.minimal w hw)
      gradient := fun w hw => by
        have hfd : fderiv ℝ (fun z => -u' z) w = -(fderiv ℝ u' w) :=
          ((hmg'.smooth w hw).differentiableAt (by simp)).hasFDerivAt.neg.fderiv
        rw [hfd]
        simp only [neg_apply, neg_sq]
        exact hmg'.gradient w hw
      curvature := fun w hw => by
        have h1 := ctx.reflZ_surfaceCurvatureScale (ctx.reflZUnlift (Ψ' w))
        rw [hinv_lift] at h1
        rw [Function.comp_apply, ← h1]
        exact hmg'.curvature w hw }

theorem cm1_spacerEscape_reflZ {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {ctx : CM1SpacerDiskContext M} {r : ℝ} {y : ℂ}
    (h : CM1SpacerEscape ctx r y) : CM1SpacerEscape ctx.reflZ r y := by
  obtain ⟨K, connK, yK, meet, subBall, nearSub, low⟩ := h
  refine ⟨K, connK, yK, meet, subBall, nearSub, fun z hz => ?_⟩
  rw [ctx.reflZ_F, cm1ReflZCart_proj]
  exact low z hz

/-- Decreasing-sheet vertical presence: `u (w + 2πi) < Y q 2 < u w`. -/
def CM1SpacerVerticalPresenceDec {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    (ctx : CM1SpacerDiskContext M) (u : ℂ → ℝ) (r_a r_b α : ℝ) (N : ℕ) : Prop :=
  ∀ w ∈ almostFlatLogRegion r_a r_b α N,
    w + logarithmicGraphStep ∈ almostFlatLogRegion r_a r_b α N →
    ∃ q : M, spatialGraphProjection 0 1 (ctx.Y q) = Complex.exp w ∧
      u (w + logarithmicGraphStep) < ctx.Y q 2 ∧ ctx.Y q 2 < u w

theorem cm1_spacerVerticalPresence_reflZ_of_dec
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {ctx : CM1SpacerDiskContext M} {u : ℂ → ℝ} {r_a r_b α : ℝ} {N : ℕ}
    (h : CM1SpacerVerticalPresenceDec ctx u r_a r_b α N) :
    CM1SpacerVerticalPresence ctx.reflZ (fun w => -u w) r_a r_b α N := by
  intro w hw hw'
  obtain ⟨q, hproj, hlo, hhi⟩ := h w hw hw'
  refine ⟨q, ?_, ?_, ?_⟩
  · change spatialGraphProjection 0 1 (cm1ReflZCart (ctx.Y q)) = _
    rw [cm1ReflZCart_proj]; exact hproj
  · change -u w < (cm1ReflZCart (ctx.Y q)) 2
    simp only [cm1ReflZCart_apply, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    linarith only [hhi]
  · change (cm1ReflZCart (ctx.Y q)) 2 < -u (w + logarithmicGraphStep)
    simp only [cm1ReflZCart_apply, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    linarith only [hlo]

/-- **Decreasing-orientation Corollary II.3.7-R1**: 10-line wrapper of `cm1_spacer_corII37`
for strictly decreasing multigraphs (`u_g (w + 2πi) < u_g w`) via `ctx.reflZ`. -/
theorem cm1_spacer_corII37_decreasing
    (hII31 : CM1CorII31Step) {ε δ_p : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 10 ^ 6) (hδp : 0 < δ_p) :
    ∃ (N_g Ω₁ Ω₀ δ₀ : ℝ) (m₀ k_M m : ℕ),
      10 < N_g ∧ 12 < Ω₁ ∧ Ω₀ = spacerCorII37Omega0 Ω₁ (N_g + 1) ∧
      0 < δ₀ ∧
      m = ⌈N_g⌉₊ + 10 ∧ k_M + m ≤ m₀ ∧ 1 ≤ k_M ∧ m + 2 ≤ m₀ ∧
      ∀ {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
        (ctx : CM1SpacerDiskContext M)
        {Ψ_g : ℂ → barrierRegularLocus ctx.Q} {u_g : ℂ → ℝ}
        {r₂ r_E R₂ α τ₁ : ℝ},
        0 < r₂ → 2 * r₂ ≤ r_E → r_E ≤ R₂ →
        Ω₀ * r_E < R₂ → 4 * Ω₁ * (2 * Real.exp (N_g + 1)) * R₂ < ctx.Rf →
        ctx.a_slab < r_E / 2 →
        0 ≤ τ₁ → τ₁ ≤ 1 / 10 ^ 6 →
        AlmostFlatMultigraph (regularLocusCartesian ctx.Q)
          (surfaceCurvatureScale (regularLocusCartesian ctx.Q))
          (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_g u_g r₂ R₂ α m₀ τ₁ →
        (∀ w ∈ almostFlatLogRegion r₂ R₂ α m₀,
          w + logarithmicGraphStep ∈ almostFlatLogRegion r₂ R₂ α m₀ →
          u_g (w + logarithmicGraphStep) < u_g w) →
        (∀ w ∈ almostFlatLogRegion r₂ R₂ α m₀,
          |u_g w| ≤ r₂ / 2 + τ₁ * Real.exp w.re) →
        (∀ (t θ : ℝ), r₂ < t → t < R₂ → α < θ → θ < α + 2 * Real.pi →
          u_g ((Real.log t : ℂ) + (θ : ℂ) * I) -
            u_g ((Real.log t : ℂ) + ((θ + 2 * Real.pi * ((m₀ - 1 : ℕ) : ℝ) : ℝ) : ℂ) * I) ≤
              (1 / 6400 : ℝ) * t) →
        (∀ θ : ℝ, α < θ → θ < α + 2 * Real.pi →
          ∀ t ∈ Ioo ((3 / 4 : ℝ) * R₂) R₂,
            u_g ((Real.log t : ℂ) + (θ : ℂ) * I) -
              u_g ((Real.log t : ℂ) + ((θ + 2 * Real.pi * ((m₀ - 1 : ℕ) : ℝ) : ℝ) : ℂ) * I) ≤
                δ₀ * R₂) →
        CM1SpacerVerticalPresenceDec ctx u_g r₂ r_E α m₀ →
        (∃ w_η ∈ almostFlatLogRegion r₂ r_E α m₀,
          CM1SpacerEscape ctx r_E (Ψ_g w_η : ℂ)) →
        let w_ext := 2 * Real.exp (N_g + 1)
        let α_M := α + 2 * Real.pi * (k_M : ℝ)
        let k_mid := k_M + m / 2
        ∃ (Ψ_M : ℂ → barrierRegularLocus ctx.Q) (u_M : ℂ → ℝ),
          AlmostFlatMultigraph (regularLocusCartesian ctx.Q)
            (surfaceCurvatureScale (regularLocusCartesian ctx.Q))
            (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_M u_M r₂ (w_ext * R₂) α_M m spacerKappaPrime ∧
          (∀ w ∈ almostFlatLogRegion r₂ R₂ α_M m, Ψ_M w = Ψ_g w ∧ u_M w = u_g w) ∧
          (∀ w ∈ almostFlatLogRegion ((9 / 10 : ℝ) * R₂) (w_ext * R₂) α_M m,
            Real.sqrt 2 * surfaceCurvatureScale (regularLocusCartesian ctx.Q) (Ψ_M w) *
              Real.exp w.re ≤ ε) ∧
          (∀ w ∈ almostFlatLogRegion ((8 / 7 : ℝ) * r₂) ((8 / 9 : ℝ) * w_ext * R₂)
              (α_M + 2 * Real.pi) (m - 2),
            w + logarithmicGraphStep ∈ almostFlatLogRegion ((8 / 7 : ℝ) * r₂) ((8 / 9 : ℝ) * w_ext * R₂)
              (α_M + 2 * Real.pi) (m - 2) →
            u_M (w + logarithmicGraphStep) < u_M w) ∧
          InjOn Ψ_M (almostFlatLogRegion ((8 / 7 : ℝ) * r₂) ((8 / 9 : ℝ) * w_ext * R₂)
              (α_M + 2 * Real.pi) (m - 2)) ∧
          (∀ w ∈ almostFlatLogRegion (Real.exp (-(N_g + 1)) * R₂) (Real.exp (N_g + 1) * R₂)
              (α_M + 2 * Real.pi) (m - 2),
            w + logarithmicGraphStep ∈ almostFlatLogRegion (Real.exp (-(N_g + 1)) * R₂)
              (Real.exp (N_g + 1) * R₂) (α_M + 2 * Real.pi) (m - 2) →
            0 < u_M w - u_M (w + logarithmicGraphStep) ∧
            u_M w - u_M (w + logarithmicGraphStep) ≤ δ_p * R₂ / (10001 / 10000 : ℝ)) ∧
          (∀ θ : ℝ, α + 2 * Real.pi * (k_mid : ℝ) ≤ θ → θ ≤ α + 2 * Real.pi * ((k_mid + 1 : ℕ) : ℝ) →
            ∀ s : ℝ, R₂ ≤ s → s ≤ 2 * R₂ →
              u_M ((Real.log s : ℂ) + (θ : ℂ) * I) -
                u_M ((Real.log s : ℂ) + (θ : ℂ) * I + logarithmicGraphStep) ≤
                Real.sqrt (s / R₂) *
                  (u_M ((Real.log R₂ : ℂ) + (θ : ℂ) * I) -
                    u_M ((Real.log R₂ : ℂ) + (θ : ℂ) * I + logarithmicGraphStep))) := by
  obtain ⟨N_g, Ω₁, Ω₀, δ₀, m₀, k_M, m, hNg, hΩ₁, hΩ₀, hδ₀, hm, hkMm, hkM1, hm2, hmain⟩ :=
    cm1_spacer_corII37 hII31 hε hε1 hδp
  refine ⟨N_g, Ω₁, Ω₀, δ₀, m₀, k_M, m, hNg, hΩ₁, hΩ₀, hδ₀, hm, hkMm, hkM1, hm2, ?_⟩
  intro M _ _ _ ctx Ψ_g u_g r₂ r_E R₂ α τ₁ hr₂ h2r₂ hrER₂ hΩ₀R₂ hRf ha_slab hτ₁0 hτ₁1
    hmg_g hdec_g hht_g hthin_g hgap_g hpres_g hη_g
  obtain ⟨Ψ'_M, u'_M, hmg', hagree', hcurv', hord', hinj', hharn', hsublin'⟩ :=
    hmain ctx.reflZ hr₂ h2r₂ hrER₂ hΩ₀R₂ hRf ha_slab hτ₁0 hτ₁1
      (cm1_almostFlatMultigraph_reflZ ctx hmg_g)
      (fun w hw hw' => neg_lt_neg (hdec_g w hw hw'))
      (fun w hw => by simpa [abs_neg] using hht_g w hw)
      (fun t θ h1 h2 h3 h4 => by simpa [sub_neg_eq_add, neg_add_eq_sub] using hthin_g t θ h1 h2 h3 h4)
      (fun θ h1 h2 t ht => by simpa [sub_neg_eq_add, neg_add_eq_sub] using hgap_g θ h1 h2 t ht)
      (cm1_spacerVerticalPresence_reflZ_of_dec hpres_g)
      (let ⟨w_η, hw_η, hη⟩ := hη_g; ⟨w_η, hw_η, cm1_spacerEscape_reflZ hη⟩)
  refine ⟨ctx.reflZUnlift ∘ Ψ'_M, fun w => -u'_M w,
    cm1_almostFlatMultigraph_unreflZ ctx hmg', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨h1, h2⟩ := hagree' w hw
    refine ⟨Subtype.ext ?_, by linarith only [h2]⟩
    simpa [CM1SpacerDiskContext.reflZUnlift, CM1SpacerDiskContext.reflZLift] using
      congrArg Subtype.val h1
  · intro w hw
    have hinv : ctx.reflZLift (ctx.reflZUnlift (Ψ'_M w)) = Ψ'_M w := Subtype.ext rfl
    have hsc := ctx.reflZ_surfaceCurvatureScale (ctx.reflZUnlift (Ψ'_M w))
    rw [hinv] at hsc
    rw [Function.comp_apply, ← hsc]
    exact hcurv' w hw
  · intro w hw hw'
    exact neg_lt_neg (hord' w hw hw')
  · intro w₁ hw₁ w₂ hw₂ heq
    apply hinj' hw₁ hw₂
    apply Subtype.ext
    simpa [CM1SpacerDiskContext.reflZUnlift] using congrArg Subtype.val heq
  · intro w hw hw'
    have h := hharn' w hw hw'
    exact ⟨by linarith only [h.1], by linarith only [h.2]⟩
  · intro θ h1 h2 s hs1 hs2
    have h := hsublin' θ h1 h2 s hs1 hs2
    linarith only [h]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm1_isMorreyDisk_map_isometry
#print axioms TwoAxisHelicoid.CM1SpacerDiskContext.reflZ
#print axioms TwoAxisHelicoid.cm1_spacer_corII37_decreasing
