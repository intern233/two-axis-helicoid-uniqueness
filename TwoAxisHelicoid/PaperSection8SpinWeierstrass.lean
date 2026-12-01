import TwoAxisHelicoid.PaperGenusOneCurveLocality
import TwoAxisHelicoid.PaperActualGaussCoefficient
import TwoAxisHelicoid.PaperHeightHodgeDifferential
import TwoAxisHelicoid.PaperImmersionComplexStructure
import TwoAxisHelicoid.PaperIntegerSpinMeromorphic
import TwoAxisHelicoid.WeierstrassSpinors
import TwoAxisHelicoid.PaperStatements
import TwoAxisHelicoid.CompactPunctureHomeomorphism
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Section 8 Statement-Level Faithfulness Completions (Spin & Weierstrass Geometry)

This module closes the geometric-Weierstrass, universal-winding, intrinsic-extension, and
Arf-parity faithfulness gaps identified in the line-by-line audit of Section 8 of
`reference/main_sysv2.tex`:

* **Definition 8.1(4) (`defn:spin(4)`)** (`paper_definition_8_1_part_4_genus_one_universal`,
  `paper_definition_8_1_part_4_punctured_genus_one`): proves **both** existence of a `C¹` lift
  and closed spin lifting vector field `w` **and** independence of the choice of lift `γ` and
  lifting field `w` (`∀ γ w, q_S([u]) = wind(γ, w) + 1`) on every compact and punctured genus-1
  Riemann surface.
* **Definition 8.1(5) (`defn:spin(5)`)** (`genusOneSpinArf_eq_one_or_neg_one`): proves
  `genusOneSpinArf hY E μ hμ = 1 ∨ genusOneSpinArf hY E μ hμ = -1` (i.e. `Arf(q_S) ∈ {1, -1}`).
* **Lemma 8.2(2) (`lem:spin-forms(2)`)** (`paper_lemma_8_2_part_2_punctured_genus_one`):
  quadratic polarization identity on punctured compact genus-1 Riemann surfaces `Y \ {y₀}`.
* **Lemma 8.2(5) (`lem:spin-forms(5)`)** (`punctured_genus_one_biholomorphism_extends`,
  `paper_lemma_8_2_part_5_punctured_genus_one_intrinsic`): proves via Riemann's removable
  singularity theorem that every biholomorphism `F₀ : (Y₁ \ {y₁}) ≃ₘ^ω (Y \ {y₀})` between
  punctured compact genus-1 Riemann surfaces extends across the puncture, yielding
  `q_{F₀^* S} = q_S ∘ (F₀)_*` with **no** pre-assumed compact extension `F`.
* **Lemma 8.3(3) (`lem:spin-sections(3)`)** (`paper_lemma_8_3_part_3_geometric`): connects the
  holomorphic spinor section `ς = inducedSpinSection X hX 1` of `𝓢_X` literally to the geometric
  Weierstrass data `(stereoGauss (N b), paperHeightDifferentialAmbient (N b) ∘ dX_b)` of `(X, N)`
  at every point with `N b ≠ e3`: `μ_X(ς)(v) = g(b) * dh_b(v) / 4`.
* **Lemma 8.3(4) (`lem:spin-sections(4)`)** (`paper_lemma_8_3_part_4_induced_geometric`):
  for a minimal conformal immersion `(X, N)` with nonconstant height, any smooth spin structure
  `(E, μ)` admitting a nonzero meromorphic section `S` (in its canonical holomorphic atlas) whose
  square agrees with the literal geometric form `g dh / 4` away from `{N = e3}` satisfies
  `(E, μ) ≅ 𝓢_X` smoothly.
* **Definition-Proposition 8.5(2) scalar core & 8.5(4) genus-1** (`paper_defprop_8_5_part_2_scalar`,
  `paper_defprop_8_5_part_4_genus_one`): proves the literal Weierstrass-spinor factorization
  `g(z) * (i c (℘_t(z) - ℘_t(a))) = c σ_t(a)⁻² ψ_m(z)²` and `genusOneSpinArf S_m = if Even m then -1 else 1`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle Matrix CategoryTheory AlgebraicTopology
open scoped Topology ContDiff Manifold Bundle RealInnerProductSpace
set_option maxHeartbeats 4000000

section CrossProductAndImmersion

private theorem sec8_cross3_triple_right (a b : E3) :
    cross3 a (cross3 b a) = ‖a‖ ^ 2 • b - ⟪a, b⟫ • a := by
  have hasym (x y : E3) : cross3 x y = -cross3 y x := by
    apply PiLp.ext; intro j; fin_cases j <;> simp [cross3, cross_apply] <;> ring
  rw [hasym a (cross3 b a), cross3_cross_left, real_inner_comm b a, real_inner_self_eq_norm_sq,
    neg_sub]

private theorem sec8_cross3_antisymm (a b : E3) : cross3 a b = -cross3 b a := by
  apply PiLp.ext; intro j; fin_cases j <;> simp [cross3, cross_apply] <;> ring

private theorem sec8_cross3_neg_right (a b : E3) : cross3 a (-b) = -cross3 a b := by
  simpa only [neg_one_smul] using cross3_smul_right (-1) a b

private theorem sec8_norm_cross3_sq_of_orth {u v : E3} (horth : ⟪u, v⟫ = 0) :
    ‖cross3 u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  have h1 : ‖cross3 u v‖ ^ 2 = (u 1 * v 2 - u 2 * v 1) ^ 2 +
      (u 2 * v 0 - u 0 * v 2) ^ 2 + (u 0 * v 1 - u 1 * v 0) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_three, cross3, cross_apply]
    rfl
  have h2 : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_three]
  have h3 : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_three]
  have h4 : u 0 * v 0 + u 1 * v 1 + u 2 * v 2 = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct] at horth
    simpa only [star_trivial, dotProduct, Fin.sum_univ_three, mul_comm] using horth
  rw [h1, h2, h3]
  linear_combination -(u 0 * v 0 + u 1 * v 1 + u 2 * v 2) * h4

/-- From `IsImmersionComplexStructure (coordinateToEuclidean ∘ X) N S`, extract real
differentiability of the chart representation and the oriented tangent complex-structure identity
`cross3 (N b) (D v) = D (I * v)` for all `v : ℂ`. -/
theorem immersionComplexStructure_cross3 {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    {X : Y → Fin 3 → ℝ} {N : Y → E3}
    (hNu : ∀ b : Y, ‖N b‖ = 1)
    (hCS : IsImmersionComplexStructure (coordinateToEuclidean ∘ X) N ‹ChartedSpace ℂ Y›)
    (q b : Y) (hb : b ∈ (chartAt ℂ q).source) :
    DifferentiableAt ℝ (X ∘ (chartAt ℂ q).symm) (chartAt ℂ q b) ∧
    ∀ v : ℂ,
      cross3 (N b) (fderiv ℝ (coordinateToEuclidean ∘ X ∘ (chartAt ℂ q).symm) (chartAt ℂ q b) v) =
        fderiv ℝ (coordinateToEuclidean ∘ X ∘ (chartAt ℂ q).symm) (chartAt ℂ q b) (I * v) := by
  let c := chartAt ℂ q
  let z := c b
  have hzt : z ∈ c.target := c.map_source hb
  obtain ⟨D, hD, h1, horth, hlen, s, hs, hcross⟩ :=
    hCS.2 c (chart_mem_atlas ℂ q) z hzt
  have hcb : c.symm z = b := c.left_inv hb
  rw [hcb] at hcross
  have hfd : fderiv ℝ (coordinateToEuclidean ∘ X ∘ c.symm) z = D := hD.fderiv
  have hdiff_X : DifferentiableAt ℝ (X ∘ c.symm) z := by
    have hcomp := (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearEquiv.hasFDerivAt.comp z hD
    have heq : ((WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearEquiv ∘
        ((coordinateToEuclidean ∘ X) ∘ c.symm)) = X ∘ c.symm := by
      funext w
      rfl
    rw [heq] at hcomp
    exact hcomp.differentiableAt
  have hs_eq : s = ‖D 1‖ ^ 2 := by
    have hnsq : ‖cross3 (D 1) (D I)‖ ^ 2 = s ^ 2 := by
      rw [hcross, norm_smul, Real.norm_of_nonneg hs.le, hNu b, mul_one]
    have hcsq := sec8_norm_cross3_sq_of_orth horth
    rw [← hlen] at hcsq
    have heq : s ^ 2 = (‖D 1‖ ^ 2) ^ 2 := by linarith
    nlinarith [hs, sq_nonneg (‖D 1‖)]
  have hN1 : cross3 (N b) (D 1) = D I := by
    have hmul : s • cross3 (N b) (D 1) = s • D I := by
      rw [← cross3_smul_left, ← hcross, sec8_cross3_antisymm (cross3 (D 1) (D I)) (D 1),
        sec8_cross3_antisymm (D 1) (D I), sec8_cross3_neg_right, neg_neg,
        sec8_cross3_triple_right (D 1) (D I), horth, zero_smul, sub_zero, hs_eq]
    exact smul_right_injective E3 hs.ne' hmul
  have hNI : cross3 (N b) (D I) = -D 1 := by
    have hmul : s • cross3 (N b) (D I) = s • (-D 1) := by
      rw [← cross3_smul_left, ← hcross, sec8_cross3_antisymm (cross3 (D 1) (D I)) (D I),
        sec8_cross3_triple_right (D I) (D 1), ← real_inner_comm (D I) (D 1), horth,
        zero_smul, sub_zero, ← hlen, ← hs_eq, smul_neg]
    exact smul_right_injective E3 hs.ne' hmul
  refine ⟨hdiff_X, fun v => ?_⟩
  rw [hfd]
  have hv : v = v.re • (1 : ℂ) + v.im • I := by
    apply Complex.ext <;> simp [Complex.real_smul]
  have hIv : I * v = (-v.im) • (1 : ℂ) + v.re • I := by
    apply Complex.ext <;> simp [Complex.real_smul]
  have hDv : D v = v.re • D 1 + v.im • D I := by
    conv_lhs => rw [hv, map_add, map_smul, map_smul]
  have hDIv : D (I * v) = (-v.im) • D 1 + v.re • D I := by
    conv_lhs => rw [hIv, map_add, map_smul, map_smul]
  rw [hDv, hDIv, cross3_add_right, cross3_smul_right, cross3_smul_right, hN1, hNI,
    smul_neg, ← neg_smul, add_comm]

/-- At any point `b` with `N b ≠ e3`, the induced spinor quadratic differential `μ_X(ς₁)` equals
the literal geometric Weierstrass product `stereoGauss (N b) * dh_b / 4` on every tangent vector. -/
theorem inducedSpinSection_square_eq_geometric_weierstrass
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    {X : Y → Fin 3 → ℝ} (hX : IsConformalSurfaceImmersion X)
    {N : Y → E3} (hNu : ∀ b : Y, ‖N b‖ = 1)
    (hCS : IsImmersionComplexStructure (coordinateToEuclidean ∘ X) N ‹ChartedSpace ℂ Y›)
    (q b : Y) (hb : b ∈ (chartAt ℂ q).source) (hNe3 : N b ≠ e3) (v : ℂ) :
    (inducedSpinSquareFiber X hX b (inducedSpinSection X hX 1 b))
      ((trivializationAt ℂ (TangentSpace 𝓘(ℂ)) q).symmL ℂ b v) =
    stereoGauss (N b) *
      paperHeightDifferentialAmbient (N b)
        (fderiv ℝ (coordinateToEuclidean ∘ X ∘ (chartAt ℂ q).symm) (chartAt ℂ q b) v) / 4 := by
  let c := chartAt ℂ q
  let z := c b
  let p := immersionComplexCoefficient (X ∘ c.symm) z
  obtain ⟨hdiff_X, hcross⟩ := immersionComplexStructure_cross3 hNu hCS q b hb
  have hlin : (inducedSpinSquareFiber X hX b (inducedSpinSection X hX 1 b))
      ((trivializationAt ℂ (TangentSpace 𝓘(ℂ)) q).symmL ℂ b v) =
      v * (inducedSpinSquareFiber X hX b (inducedSpinSection X hX 1 b))
        ((trivializationAt ℂ (TangentSpace 𝓘(ℂ)) q).symmL ℂ b (1 : ℂ)) := by
    have hv : v = v • (1 : ℂ) := by simp
    conv_lhs => rw [hv, map_smul, map_smul]
    rfl
  have hdh : paperHeightDifferentialAmbient (N b)
      (fderiv ℝ (coordinateToEuclidean ∘ X ∘ c.symm) z v) = p 2 * v := by
    rw [paperHeightDifferentialAmbient_apply, hcross]
    have hD := (coordinateToEuclidean.hasFDerivAt.comp z
      (immersionComplexCoefficient_hasFDerivAt hdiff_X)).fderiv
    rw [hD]
    change (((v * p 2).re : ℝ) : ℂ) - I * ((((I * v) * p 2).re : ℝ) : ℂ) = p 2 * v
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
  rw [hdh]
  by_cases hp2 : p 2 = 0
  · -- When `p 2 = 0` and `N b ≠ e3`, necessarily `N b = -e3`, so both sides vanish.
    let D := fderiv ℝ (coordinateToEuclidean ∘ X ∘ c.symm) z
    have hcoeff (j : Fin 3) : p j = (D 1 j : ℂ) - I * (D I j : ℂ) := by
      have hD := (coordinateToEuclidean.hasFDerivAt.comp z hdiff_X.hasFDerivAt).fderiv
      have hj := ((ContinuousLinearMap.proj j : (Fin 3 → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp z
        hdiff_X.hasFDerivAt).fderiv
      change fderiv ℝ (fun w => (X ∘ c.symm) w j) z =
        (ContinuousLinearMap.proj j).comp (fderiv ℝ (X ∘ c.symm) z) at hj
      unfold p immersionComplexCoefficient scalarComplexCoefficient
      rw [hj]
      dsimp only [D]
      rw [hD]
      rfl
    have hp2' := hcoeff 2
    rw [hp2] at hp2'
    have hD12 : D 1 2 = 0 := by
      have hre := congrArg Complex.re hp2'
      simpa [Complex.sub_re, Complex.mul_re] using hre.symm
    have hDI2 : D I 2 = 0 := by
      have him := congrArg Complex.im hp2'
      simpa [Complex.sub_im, Complex.mul_im] using him.symm
    have hN1 : cross3 (N b) (D 1) = D I := by simpa only [mul_one] using hcross 1
    have hNI : cross3 (N b) (D I) = -D 1 := by
      simpa only [I_mul_I, map_neg] using hcross I
    obtain ⟨D₀, hD₀, hD₀1, _, _, s, hs, hcross0⟩ :=
      hCS.2 c (chart_mem_atlas ℂ q) z (c.map_source hb)
    rw [c.left_inv hb] at hcross0
    have hD_eq : D = D₀ := hD₀.fderiv
    rw [← hD_eq] at hcross0
    have hN0 : N b 0 = 0 := by
      have h0 := congrArg (fun x : E3 => x 0) hcross0
      simp only [cross3, cross_apply, coordinateToEuclidean, PiLp.smul_apply, smul_eq_mul,
        hD12, hDI2] at h0
      have h0' : s * N b 0 = 0 := by
        simpa [Matrix.cons_val_zero] using h0.symm
      exact (mul_eq_zero.mp h0').resolve_left hs.ne'
    have hN1c : N b 1 = 0 := by
      have h1 := congrArg (fun x : E3 => x 1) hcross0
      simp only [cross3, cross_apply, coordinateToEuclidean, PiLp.smul_apply, smul_eq_mul,
        hD12, hDI2] at h1
      have h1' : s * N b 1 = 0 := by
        simpa [Matrix.cons_val_one] using h1.symm
      exact (mul_eq_zero.mp h1').resolve_left hs.ne'
    have hN2 : N b 2 = -1 := by
      have hnsq : ‖N b‖ ^ 2 = 1 := by rw [hNu b]; norm_num
      rw [EuclideanSpace.real_norm_sq_eq] at hnsq
      simp only [Fin.sum_univ_three, hN0, hN1c, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_add] at hnsq
      rcases sq_eq_one_iff.mp hnsq with hpos | hneg
      · exfalso
        apply hNe3
        apply PiLp.ext; intro j; fin_cases j
        · simpa [e3, coordinateToEuclidean] using hN0
        · simpa [e3, coordinateToEuclidean] using hN1c
        · simpa [e3, coordinateToEuclidean] using hpos
      · exact hneg
    have hD_rel0 : D 1 1 = D I 0 := by
      have h0 := congrArg (fun x : E3 => x 0) hN1
      simp only [cross3, cross_apply, hN1c, hN2, hD12, mul_zero, zero_sub, neg_mul, one_mul,
        neg_neg] at h0
      exact h0
    have hD_rel1 : -D 1 0 = D I 1 := by
      have h1 := congrArg (fun x : E3 => x 1) hN1
      simp only [cross3, cross_apply, hN0, hN2, hD12, mul_zero, sub_zero, neg_mul, one_mul] at h1
      exact h1
    have hsum : p 0 + I * p 1 = 0 := by
      rw [hcoeff 0, hcoeff 1]
      apply Complex.ext
      · simp [Complex.add_re, Complex.sub_re, Complex.mul_re]; linarith [hD_rel1]
      · simp [Complex.add_im, Complex.sub_im, Complex.mul_im, hD_rel0]
    have hcomp := (cotangentPairForm_square_components (InducedSpinFiber X hX)
      (inducedSpinSquareFiber X hX) b (fun i => inducedSpinSection X hX i b)).2
    rw [inducedSpinSection_lifts_partialX X hX b] at hcomp
    have hcomp1 := congrArg (fun f : ℂ →L[ℂ] ℂ =>
      f ((trivializationAt ℂ (TangentSpace 𝓘(ℂ)) q).symmL ℂ b (1 : ℂ))) hcomp
    change (inducedSpinSquareFiber X hX b (inducedSpinSection X hX 1 b))
        ((trivializationAt ℂ (TangentSpace 𝓘(ℂ)) q).symmL ℂ b (1 : ℂ)) =
      (-1 / 2 : ℂ) * ((surfacePartialX X b 0)
        ((trivializationAt ℂ (TangentSpace 𝓘(ℂ)) q).symmL ℂ b (1 : ℂ)) +
        I * (surfacePartialX X b 1)
          ((trivializationAt ℂ (TangentSpace 𝓘(ℂ)) q).symmL ℂ b (1 : ℂ))) at hcomp1
    rw [conformalSurfacePartialX_chart_coefficient hX q b hb 0,
      conformalSurfacePartialX_chart_coefficient hX q b hb 1] at hcomp1
    rw [hlin, hcomp1]
    change v * ((-1 / 2 : ℂ) * (p 0 / 2 + I * (p 1 / 2))) = stereoGauss (N b) * (p 2 * v) / 4
    rw [hp2, zero_mul, mul_zero, zero_div]
    have hfactor : p 0 / 2 + I * (p 1 / 2) = (p 0 + I * p 1) / 2 := by ring
    rw [hfactor, hsum, zero_div, mul_zero, mul_zero]
  · have hg := actual_gauss_eq_immersionComplexCoefficient hdiff_X (hNu b) hcross hp2
    have hnull : ComplexNull p :=
      immersionComplexCoefficient_null (hX.2 q z (c.map_source hb))
    have hsq1 := cotangent_spin_second_gauss_height (InducedSpinFiber X hX)
      (inducedSpinSquareFiber X hX) b (fun i => inducedSpinSection X hX i b)
      ((trivializationAt ℂ (TangentSpace 𝓘(ℂ)) q).symmL ℂ b (1 : ℂ)) p hnull hp2
      (fun j => by
        rw [inducedSpinSection_lifts_partialX X hX b]
        exact conformalSurfacePartialX_chart_coefficient hX q b hb j)
    rw [hlin, hsq1, hg]
    ring

end CrossProductAndImmersion

section Lemma83Geometric

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
  [PreconnectedSpace Y]

/-- **Lemma 8.3(3) (Full Geometric Weierstrass Statement)**: for any connected Riemann surface `Y`,
any minimal conformal immersion `X : Y → ℝ³` with nonconstant height `x₃ ∘ X`, and any unit normal
field `N : Y → 𝕊²` inducing the complex structure of `Y`, the canonical holomorphic structure of
`𝓢_X` admits a nonzero global holomorphic section `ς = inducedSpinSection X hX 1` satisfying
`μ_X(ς)(v) = g(b) * dh_b(v) / 4` at every point `b` with `N b ≠ e3` and every tangent vector `v`,
where `g(b) = stereoGauss (N b)` and `dh_b = paperHeightDifferentialAmbient (N b) ∘ dX_b`. -/
theorem paper_lemma_8_3_part_3_geometric
    (X : Y → Fin 3 → ℝ) (hX : IsConformalSurfaceImmersion X)
    (hmin : IsMinimalSurfaceMap X)
    (hnc : ¬ ∃ a : ℝ, ∀ b : Y, X b 2 = a)
    (N : Y → E3) (hNu : ∀ b : Y, ‖N b‖ = 1)
    (hCS : IsImmersionComplexStructure (coordinateToEuclidean ∘ X) N ‹ChartedSpace ℂ Y›) :
    ∃ fb : FiberBundle ℂ (InducedSpinFiber X hX),
      ∃ vb : (letI := fb; VectorBundle ℂ ℂ (InducedSpinFiber X hX)),
      ∃ _ha : (letI := fb; letI := vb; ContMDiffVectorBundle ω ℂ (InducedSpinFiber X hX) 𝓘(ℂ)),
        (letI := fb; ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) (𝓘(ℂ).prod 𝓘(ℂ, ℂ →L[ℂ] ℂ)) ω
          (inducedSpinSquare X hX)) ∧
        ContMDiffBetweenBundleAtlases (InducedSpinFiber X hX) (InducedSpinFiber X hX) 𝓘(ℝ,ℂ)
          (inducedSpinBundleCore X hX).fiberBundle fb ∞ id ∧
        ContMDiffBetweenBundleAtlases (InducedSpinFiber X hX) (InducedSpinFiber X hX) 𝓘(ℝ,ℂ)
          fb (inducedSpinBundleCore X hX).fiberBundle ∞ id ∧
        (letI := fb; ContMDiff 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω
          (fun b => (⟨b, inducedSpinSection X hX 1 b⟩ :
            Bundle.TotalSpace ℂ (InducedSpinFiber X hX)))) ∧
        inducedSpinSection X hX 1 ≠ 0 ∧
        (∀ b : Y, inducedSpinSquareFiber X hX b (inducedSpinSection X hX 1 b) =
          (-1 / 2 : ℂ) • (surfacePartialX X b 0 + I • surfacePartialX X b 1)) ∧
        (∀ (q b : Y), b ∈ (chartAt ℂ q).source → N b ≠ e3 → ∀ v : ℂ,
          (inducedSpinSquareFiber X hX b (inducedSpinSection X hX 1 b))
            ((trivializationAt ℂ (TangentSpace 𝓘(ℂ)) q).symmL ℂ b v) =
          stereoGauss (N b) *
            paperHeightDifferentialAmbient (N b)
              (fderiv ℝ (coordinateToEuclidean ∘ X ∘ (chartAt ℂ q).symm) (chartAt ℂ q b) v) / 4) := by
  obtain ⟨fb, vb, ha, hhol, hsm1, hsm2, hsec_hol, hsec_ne, hcomp, -⟩ :=
    paper_lemma_8_3_part_3 X hX hmin hnc
  exact ⟨fb, vb, ha, hhol, hsm1, hsm2, hsec_hol, hsec_ne, hcomp,
    fun q b hb hNe3 v => inducedSpinSection_square_eq_geometric_weierstrass hX hNu hCS q b hb hNe3 v⟩

private def Sec8AtlasTag (α : Type*) (_tag : Nat) : Type _ := α

private theorem sec8_contMDiff_comp_charted
    {𝕜 E H E' H' E'' H'' M N P : Type*}
    [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
    [NormedAddCommGroup E''] [NormedSpace 𝕜 E''] [TopologicalSpace H''] {I'' : ModelWithCorners 𝕜 E'' H''}
    [tM : TopologicalSpace M] [tN : TopologicalSpace N] [tP : TopologicalSpace P]
    (cM : ChartedSpace H M) (cN : ChartedSpace H' N) (cP : ChartedSpace H'' P)
    {g : N → P} {f : M → N} {n : ℕ∞ω}
    (hg : @ContMDiff 𝕜 _ E' _ _ H' _ I' N tN cN E'' _ _ H'' _ I'' P tP cP n g)
    (hf : @ContMDiff 𝕜 _ E _ _ H _ I M tM cM E' _ _ H' _ I' N tN cN n f) :
    @ContMDiff 𝕜 _ E _ _ H _ I M tM cM E'' _ _ H'' _ I'' P tP cP n (g ∘ f) := by
  let _ : TopologicalSpace (Sec8AtlasTag M 1) := tM
  let _ : TopologicalSpace (Sec8AtlasTag N 2) := tN
  let _ : TopologicalSpace (Sec8AtlasTag P 3) := tP
  let _ : ChartedSpace H (Sec8AtlasTag M 1) := cM
  let _ : ChartedSpace H' (Sec8AtlasTag N 2) := cN
  let _ : ChartedSpace H'' (Sec8AtlasTag P 3) := cP
  have hg' : ContMDiff I' I'' n (g : Sec8AtlasTag N 2 → Sec8AtlasTag P 3) := hg
  have hf' : ContMDiff I I' n (f : Sec8AtlasTag M 1 → Sec8AtlasTag N 2) := hf
  exact hg'.comp hf'

private theorem covector_ext_of_symmL_one
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    {q x : Y} (hx : x ∈ (chartAt ℂ q).source)
    {η₁ η₂ : SurfaceCanonicalFiber x}
    (h1 : η₁ ((trivializationAt ℂ (TangentSpace 𝓘(ℂ)) q).symmL ℂ x (1 : ℂ)) =
          η₂ ((trivializationAt ℂ (TangentSpace 𝓘(ℂ)) q).symmL ℂ x (1 : ℂ))) :
    η₁ = η₂ := by
  apply ContinuousLinearMap.ext
  intro v
  let t := trivializationAt ℂ (TangentSpace 𝓘(ℂ)) q
  let a : ℂ := t.continuousLinearMapAt ℂ x v
  have hv : t.symmL ℂ x a = v := t.symmL_continuousLinearMapAt hx v
  have ha : a = a • (1 : ℂ) := by simp
  calc
    η₁ v = η₁ (t.symmL ℂ x (a • (1 : ℂ))) := by rw [← ha, hv]
    _ = a • η₁ (t.symmL ℂ x (1 : ℂ)) := by rw [map_smul, map_smul]
    _ = a • η₂ (t.symmL ℂ x (1 : ℂ)) := by rw [h1]
    _ = η₂ (t.symmL ℂ x (a • (1 : ℂ))) := by rw [map_smul, map_smul]
    _ = η₂ v := by rw [← ha, hv]

/-- On a connected Riemann surface, a minimal conformal immersion with nonconstant height has
`immersionComplexCoefficient (X ∘ (chartAt ℂ q).symm) z 2 ≠ 0` on a punctured neighborhood of
`chartAt ℂ q q` for every `q : Y`. -/
private theorem minimal_height_coeff_eventually_ne_zero
    (X : Y → Fin 3 → ℝ) (hX : IsConformalSurfaceImmersion X)
    (hmin : IsMinimalSurfaceMap X)
    (hnc : ¬ ∃ a : ℝ, ∀ b : Y, X b 2 = a) (q : Y) :
    ∀ᶠ z in 𝓝[≠] (chartAt ℂ q q),
      immersionComplexCoefficient (X ∘ (chartAt ℂ q).symm) z 2 ≠ 0 := by
  have harmonic := minimal_conformal_surface_harmonic hX hmin
  let Z : Set Y := {y : Y | ∀ᶠ x in 𝓝 y, surfacePartialX X x 2 = 0}
  have hZ_open : IsOpen Z := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    exact hy.eventually_nhds
  have hZc_open : IsOpen Zᶜ := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    let c := chartAt ℂ y
    have hyc : y ∈ c.source := mem_chart_source ℂ y
    let h : ℂ → ℂ := fun z => immersionComplexCoefficient (X ∘ c.symm) z 2
    have h_an : AnalyticAt ℂ h (c y) :=
      scalarComplexCoefficient_analyticAt (harmonic y (c y) (c.map_source hyc) 2)
    rcases h_an.eventually_eq_zero_or_eventually_ne_zero with hzero | hne
    · exfalso
      apply hy
      have hpull : ∀ᶠ x in 𝓝 y, x ∈ c.source ∧ h (c x) = 0 :=
        Filter.Eventually.and (c.open_source.mem_nhds hyc)
          ((c.continuousAt hyc).eventually hzero)
      filter_upwards [hpull] with x ⟨hxs, hx0⟩
      have hcoef := harmonicSurfacePartialX_chart_coefficient X harmonic y x hxs 2
      change (surfacePartialX X x 2)
        ((trivializationAt ℂ (TangentSpace 𝓘(ℂ)) y).symmL ℂ x (1 : ℂ)) = h (c x) / 2 at hcoef
      rw [hx0, zero_div] at hcoef
      exact covector_ext_of_symmL_one hxs hcoef
    · obtain ⟨U, hUopen, hUy, hUsub⟩ := mem_nhdsWithin.mp hne
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hUopen.mem_nhds hUy)
      have hnb : ∀ᶠ x in 𝓝 y, x ∈ c.source ∧ c x ∈ Metric.ball (c y) r :=
        Filter.Eventually.and (c.open_source.mem_nhds hyc)
          ((c.continuousAt hyc).eventually (Metric.ball_mem_nhds (c y) hr))
      filter_upwards [hnb] with x ⟨hxs, hxb⟩
      intro hxZ
      have hball_open : IsOpen (Metric.ball (c y) r) := Metric.isOpen_ball
      have hpre : c ⁻¹' Metric.ball (c y) r ∩ c.source ∈ 𝓝 x :=
        Filter.inter_mem ((c.continuousAt hxs).preimage_mem_nhds (hball_open.mem_nhds hxb))
          (c.open_source.mem_nhds hxs)
      have hzero_near : ∀ᶠ u in 𝓝 x, u ∈ c.source ∧ c u ∈ Metric.ball (c y) r ∧
          surfacePartialX X u 2 = 0 := by
        filter_upwards [hpre, hxZ] with u ⟨hub, hus⟩ hu0
        exact ⟨hus, hub, hu0⟩
      have h2 : ∀ᶠ z in 𝓝 (c x), z ∈ c.target ∧ z ∈ Metric.ball (c y) r ∧
          surfacePartialX X (c.symm z) 2 = 0 := by
        have hcx : c x ∈ c.target := c.map_source hxs
        have hcont : Tendsto c.symm (𝓝 (c x)) (𝓝 x) := by
          simpa only [c.left_inv hxs] using (c.continuousOn_symm.continuousAt
            (c.open_target.mem_nhds hcx)).tendsto
        filter_upwards [hcont.eventually hzero_near, c.open_target.mem_nhds hcx] with w hw hwt
        exact ⟨hwt, by simpa only [c.right_inv hwt] using hw.2.1, hw.2.2⟩
      obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp h2
      have hpt2 : ∃ w, w ≠ c y ∧ w ∈ c.target ∧ w ∈ Metric.ball (c y) r ∧
          surfacePartialX X (c.symm w) 2 = 0 := by
        by_cases hxy : c x = c y
        · refine ⟨c x + (δ / 2 : ℝ), ?_, hδsub ?_⟩
          · rw [hxy]
            intro heq
            have : ((δ / 2 : ℝ) : ℂ) = 0 := by linear_combination heq
            have : δ / 2 = 0 := Complex.ofReal_eq_zero.mp this
            linarith
          · simp only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
              Real.norm_of_nonneg (by linarith : 0 ≤ δ / 2)]
            linarith
        · exact ⟨c x, hxy, hδsub (Metric.mem_ball_self hδ)⟩
      obtain ⟨w, hwne, hwt, hwb, hw0⟩ := hpt2
      have hws : c.symm w ∈ c.source := c.map_target hwt
      have hcoefw := harmonicSurfacePartialX_chart_coefficient X harmonic y (c.symm w) hws 2
      rw [hw0, c.right_inv hwt] at hcoefw
      have hhw : h w = 0 :=
        (div_eq_zero_iff.mp hcoefw.symm).resolve_right (by norm_num)
      exact hUsub ⟨hball hwb, hwne⟩ hhw
  have hZ_empty : Z = ∅ := by
    have hclopen : IsClopen Z := ⟨isOpen_compl_iff.mp hZc_open, hZ_open⟩
    rcases isClopen_iff.mp hclopen with h0 | huniv
    · exact h0
    · exfalso
      have hnz := harmonicSurface_height_nonzero X harmonic hnc
      apply hnz
      funext y
      have hyZ : y ∈ Z := by rw [huniv]; trivial
      exact hyZ.self_of_nhds
  have hqnotZ : q ∉ Z := by simp [hZ_empty]
  let c := chartAt ℂ q
  have hqc : q ∈ c.source := mem_chart_source ℂ q
  let h : ℂ → ℂ := fun z => immersionComplexCoefficient (X ∘ c.symm) z 2
  have h_an : AnalyticAt ℂ h (c q) :=
    scalarComplexCoefficient_analyticAt (harmonic q (c q) (c.map_source hqc) 2)
  rcases h_an.eventually_eq_zero_or_eventually_ne_zero with hzero | hne
  · exfalso
    apply hqnotZ
    have hpull : ∀ᶠ x in 𝓝 q, x ∈ c.source ∧ h (c x) = 0 :=
      Filter.Eventually.and (c.open_source.mem_nhds hqc)
        ((c.continuousAt hqc).eventually hzero)
    filter_upwards [hpull] with x ⟨hxs, hx0⟩
    have hcoef := harmonicSurfacePartialX_chart_coefficient X harmonic q x hxs 2
    change (surfacePartialX X x 2)
      ((trivializationAt ℂ (TangentSpace 𝓘(ℂ)) q).symmL ℂ x (1 : ℂ)) = h (c x) / 2 at hcoef
    rw [hx0, zero_div] at hcoef
    exact covector_ext_of_symmL_one hxs hcoef
  · exact hne

/-- If `f` is `MeromorphicNFAt` at `z` and `f^2 =ᶠ[𝓝[≠] z] g` for an analytic function `g`, then
`f` is analytic at `z` (and hence continuous at `z`). -/
private theorem sec8_meromorphicNF_square_analytic {f g : ℂ → ℂ} {z : ℂ}
    (hf : MeromorphicNFAt f z) (hg : AnalyticAt ℂ g z)
    (he : (fun w => f w ^ 2) =ᶠ[𝓝[≠] z] g) : AnalyticAt ℂ f z := by
  apply hf.meromorphicOrderAt_nonneg_iff_analyticAt.mp
  have hp := meromorphicOrderAt_mul hf.meromorphicAt hf.meromorphicAt
  rw [← pow_two] at hp
  have ho := hg.meromorphicOrderAt_nonneg
  rw [← meromorphicOrderAt_congr he] at ho
  change 0 ≤ meromorphicOrderAt (f ^ 2) z at ho
  rw [hp] at ho
  cases h : meromorphicOrderAt f z with
  | top => simp
  | coe k =>
    rw [h] at ho
    have hk : 0 ≤ k + k := by
      simpa only [← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_le_coe] using ho
    exact_mod_cast (show (0 : ℤ) ≤ k by omega)

/-- **Lemma 8.3(4) (Second Sentence, Full Geometric Weierstrass Statement)**:
for a minimal conformal immersion `X : Y → ℝ³` of a connected Hausdorff Riemann surface `Y` with
nonconstant height `x₃ ∘ X` and unit normal `N : Y → 𝕊²` inducing the complex structure of `Y`,
any smooth spin structure `(E, μ)` on `Y` admitting a nonzero meromorphic section `S` (in its
canonical holomorphic atlas) whose square `μ(S)` agrees with the literal geometric form
`g dh / 4` away from `{b : Y | N b = e3}` is smoothly spin-isomorphic to `𝓢_X`. -/
theorem paper_lemma_8_3_part_4_induced_geometric [T2Space Y]
    (X : Y → Fin 3 → ℝ) (hX : IsConformalSurfaceImmersion X)
    (hmin : IsMinimalSurfaceMap X)
    (hnc : ¬ ∃ a : ℝ, ∀ b : Y, X b 2 = a)
    (N : Y → E3) (hNu : ∀ b : Y, ‖N b‖ = 1)
    (hCS : IsImmersionComplexStructure (coordinateToEuclidean ∘ X) N ‹ChartedSpace ℂ Y›)
    (E : Y → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [fbE : FiberBundle ℂ E]
    [vbE : VectorBundle ℂ ℂ E] [∀ b, Module ℝ (E b)]
    [vrE : VectorBundle ℝ ℂ E] [hsE : ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := Y))
    (hμ : IsSurfaceSpinSquare E μ)
    (fbE' : FiberBundle ℂ E) (vbE' : letI := fbE'; VectorBundle ℂ ℂ E)
    (haE' : letI := fbE'; letI := vbE'; ContMDiffVectorBundle ω ℂ E 𝓘(ℂ))
    (hcritE : letI := fbE'; ∀ (S : ∀ y, E y) (q : Y),
      (∀ᶠ y in 𝓝 q, ContinuousAt (fun b => (⟨b, S b⟩ : Bundle.TotalSpace ℂ E)) y) →
      (ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω (fun b => (⟨b, S b⟩ : Bundle.TotalSpace ℂ E)) q ↔
        ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ, ℂ →L[ℂ] ℂ)) ω (fun b => μ ⟨b, S b⟩) q))
    (S : ∀ b, E b)
    (hS : letI := fbE'; letI := vbE'; letI := haE'; MeromorphicNFBundleSection E S)
    (hne : S ≠ 0)
    (hsquare_geom : ∀ (q b : Y), b ∈ (chartAt ℂ q).source → N b ≠ e3 →
      (spinSquareFiber μ b (S b))
        ((trivializationAt ℂ (TangentSpace 𝓘(ℂ)) q).symmL ℂ b (1 : ℂ)) =
      stereoGauss (N b) *
        paperHeightDifferentialAmbient (N b)
          (fderiv ℝ (coordinateToEuclidean ∘ X ∘ (chartAt ℂ q).symm) (chartAt ℂ q b) 1) / 4) :
    @SurfaceSpinIsomorphic Y _ _ E _ _ _ _ fbE (InducedSpinFiber X hX) _ _ _ _
      (inducedSpinBundleCore X hX).fiberBundle μ (inducedSpinSquare X hX) := by
  -- Step 1: obtain the canonical holomorphic atlases for `(E, μ)` and `(InducedSpinFiber X hX, μ_X)`.
  obtain ⟨fbE0, vbE0, haE0, hholE0, -, -, -, huniqE⟩ :=
    @paper_definition_8_1_part_3 Y _ _ _ E _ _ _ _ _ fbE vbE vrE hsE μ hμ
  obtain ⟨hE_0_to_p, hE_p_to_0⟩ := huniqE fbE' vbE' haE' hcritE
  have hμholE' : letI := fbE'; ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) (𝓘(ℂ).prod 𝓘(ℂ, ℂ →L[ℂ] ℂ)) ω
      (fun v : Bundle.TotalSpace ℂ E =>
        (⟨v.1, spinSquareFiber μ v.1 v.2⟩ : SurfaceCotangentTotal (Y := Y))) := by
    have hnorm : (fun v : Bundle.TotalSpace ℂ E =>
        (⟨v.1, spinSquareFiber μ v.1 v.2⟩ : SurfaceCotangentTotal (Y := Y))) = μ := by
      funext v
      cases h : μ v with
      | mk b η =>
        have hb : b = v.1 := by simpa only [h] using hμ.1 v
        subst b
        refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
        change (show ℂ →L[ℂ] ℂ from (μ ⟨v.1, v.2⟩).2) = η
        have hv : (⟨v.1, v.2⟩ : Bundle.TotalSpace ℂ E) = v := rfl
        rw [hv, h]
    rw [hnorm]
    exact sec8_contMDiff_comp_charted
      (@FiberBundle.chartedSpace Y ℂ E _ _ _ ℂ _ _ _ fbE')
      (@FiberBundle.chartedSpace Y ℂ E _ _ _ ℂ _ _ _ fbE0)
      (inferInstance : ChartedSpace (ModelProd ℂ (ℂ →L[ℂ] ℂ)) (SurfaceCotangentTotal (Y := Y)))
      hholE0 hE_p_to_0
  obtain ⟨fbX, vbX, haX, hholX, -, -, hsecX_hol, -, -, hsecX_geom⟩ :=
    paper_lemma_8_3_part_3_geometric X hX hmin hnc N hNu hCS
  have hμhom (b : Y) (a : ℂ) (v : E b) :
      spinSquareFiber μ b (a • v) = a ^ 2 • spinSquareFiber μ b v := hμ.2.1 b a v
  have hμsurj (b : Y) : Function.Surjective (spinSquareFiber μ b) := by
    intro η
    obtain ⟨v, hv⟩ := hμ.2.2.1 ⟨b, η⟩
    have hb : v.1 = b := (hμ.1 v).symm.trans (congrArg Bundle.TotalSpace.proj hv)
    cases v with
    | mk c w =>
      dsimp only at hb
      subst c
      exact ⟨w, congrArg (fun p : SurfaceCotangentTotal (Y := Y) => (show ℂ →L[ℂ] ℂ from p.2)) hv⟩
  -- Step 2: deduce global equality `μ ⟨b, S b⟩ = inducedSpinSquare X hX ⟨b, ς₁ b⟩` for ALL `b : Y`.
  have hsquare_away (b : Y) (hNe3 : N b ≠ e3) :
      μ ⟨b, S b⟩ = inducedSpinSquare X hX ⟨b, inducedSpinSection X hX 1 b⟩ := by
    have h1 := hsquare_geom b b (mem_chart_source ℂ b) hNe3
    have h2 := hsecX_geom b b (mem_chart_source ℂ b) hNe3 1
    have hfib : spinSquareFiber μ b (S b) =
        inducedSpinSquareFiber X hX b (inducedSpinSection X hX 1 b) :=
      covector_ext_of_symmL_one (mem_chart_source ℂ b) (h1.trans h2.symm)
    refine Bundle.TotalSpace.ext (hμ.1 ⟨b, S b⟩) (heq_of_eq ?_)
    exact hfib
  have hsquare_all : ∀ q : Y,
      μ ⟨q, S q⟩ = inducedSpinSquare X hX ⟨q, inducedSpinSection X hX 1 q⟩ := by
    intro q
    by_cases hNe3 : N q ≠ e3
    · exact hsquare_away q hNe3
    · -- At a point where `N q = e3`, extend equality across the isolated zero of `dh` via `MeromorphicNFAt`.
      let c := chartAt ℂ q
      have hqc : q ∈ c.source := mem_chart_source ℂ q
      have hqt : c q ∈ c.target := c.map_source hqc
      let _ := fbE'
      let _ := vbE'
      let _ := haE'
      let e := trivializationAt ℂ E q
      let k := trivializationAt (ℂ →L[ℂ] ℂ) (SurfaceCanonicalFiber (Y := Y)) q
      have hqe : q ∈ e.baseSet := mem_baseSet_trivializationAt ℂ E q
      have hqk : q ∈ k.baseSet := mem_baseSet_trivializationAt (ℂ →L[ℂ] ℂ) SurfaceCanonicalFiber q
      let u : ℂ → ℂ := bundleSectionLocalCoefficient E S q q
      have hu : MeromorphicNFAt u (c q) :=
        hS q q (c q) hqt (by change c.symm (c q) ∈ e.baseSet; rw [c.left_inv hqc]; exact hqe)
      let p : ℂ → ℂ :=
        quadraticLocalFrameCoefficient complexCovectorCoefficientEquiv E SurfaceCanonicalFiber
          (spinSquareFiber μ) q ∘ c.symm
      have hci := contMDiffAt_symm_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) q) hqt
      have hp_an : AnalyticAt ℂ p (c q) := by
        have h := quadraticLocalFrameCoefficient_holomorphic complexCovectorCoefficientEquiv E
          SurfaceCanonicalFiber (spinSquareFiber μ) hμholE' q q hqe hqk
        have h' : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω
            (quadraticLocalFrameCoefficient complexCovectorCoefficientEquiv E
              SurfaceCanonicalFiber (spinSquareFiber μ) q) (c.symm (c q)) := by
          rwa [c.left_inv hqc]
        exact (h'.comp (c q) hci).contDiffAt.analyticAt
      have hp_ne : p (c q) ≠ 0 := by
        dsimp only [p, Function.comp_apply]
        rw [c.left_inv hqc]
        exact quadraticLocalFrameCoefficient_nonzero complexCovectorCoefficientEquiv E
          SurfaceCanonicalFiber (spinSquareFiber μ) hμhom hμsurj q q hqe hqk
      let ψ : ℂ → ℂ := fun z =>
        complexCovectorCoefficientEquiv
          (k ⟨c.symm z, inducedSpinSquareFiber X hX (c.symm z) (inducedSpinSection X hX 1 (c.symm z))⟩).2
      have hψ_an : AnalyticAt ℂ ψ (c q) := by
        have hsq_hol : ContMDiff 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ, ℂ →L[ℂ] ℂ)) ω
            (fun y : Y => inducedSpinSquare X hX ⟨y, inducedSpinSection X hX 1 y⟩) := by
          let _ := fbX
          exact hholX.comp hsecX_hol
        have hk_hol : ContMDiffAt (𝓘(ℂ).prod 𝓘(ℂ, ℂ →L[ℂ] ℂ)) (𝓘(ℂ).prod 𝓘(ℂ, ℂ →L[ℂ] ℂ)) ω k
            (inducedSpinSquare X hX ⟨q, inducedSpinSection X hX 1 q⟩) :=
          (k.contMDiffOn (IB := 𝓘(ℂ)) (n := ω)).contMDiffAt
            (k.open_source.mem_nhds (k.mem_source.mpr hqk))
        have hcomp1 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω
            (fun y : Y => complexCovectorCoefficientEquiv
              (k (inducedSpinSquare X hX ⟨y, inducedSpinSection X hX 1 y⟩)).2) q :=
          complexCovectorCoefficientEquiv.contDiff.contMDiff.contMDiffAt.comp q
            (hk_hol.comp q (hsq_hol.contMDiffAt)).snd
        have hcomp2 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω
            (fun y : Y => complexCovectorCoefficientEquiv
              (k (inducedSpinSquare X hX ⟨y, inducedSpinSection X hX 1 y⟩)).2) (c.symm (c q)) := by
          rwa [c.left_inv hqc]
        exact (hcomp2.comp (c q) hci).contDiffAt.analyticAt
      have hinv : Tendsto c.symm (𝓝 (c q)) (𝓝 q) := by
        simpa only [c.left_inv hqc] using (c.continuousOn_symm.continuousAt
          (c.open_target.mem_nhds hqt)).tendsto
      have hnear : ∀ᶠ z in 𝓝 (c q), z ∈ c.target ∧ c.symm z ∈ e.baseSet ∧ c.symm z ∈ k.baseSet :=
        Filter.Eventually.and (c.open_target.mem_nhds hqt)
          (hinv.eventually (inter_mem (e.open_baseSet.mem_nhds hqe) (k.open_baseSet.mem_nhds hqk)))
      have hnz_height := minimal_height_coeff_eventually_ne_zero X hX hmin hnc q
      have hsq_punct : (fun z => u z ^ 2 * p z) =ᶠ[𝓝[≠] (c q)] ψ := by
        filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, hnz_height] with z ⟨hztz, hze, hzk⟩ hdz
        have hzs : c.symm z ∈ c.source := c.map_target hztz
        have hNe3z : N (c.symm z) ≠ e3 := by
          intro hEq
          obtain ⟨hdiff_z, hcross_z⟩ := immersionComplexStructure_cross3 hNu hCS q (c.symm z) hzs
          rw [c.right_inv hztz] at hdiff_z hcross_z
          have h1 := hcross_z 1
          have hI := hcross_z I
          rw [hEq] at h1 hI
          have hD12 : fderiv ℝ (coordinateToEuclidean ∘ X ∘ c.symm) z 1 2 = 0 := by
            have h0 := congrArg (fun x : E3 => x 2) hI
            simp only [I_mul_I, map_neg, cross3, cross_apply, e3, coordinateToEuclidean,
              PiLp.neg_apply] at h0
            change (0 : ℝ) * _ - (0 : ℝ) * _ = -fderiv ℝ (coordinateToEuclidean ∘ X ∘ c.symm) z 1 2 at h0
            linarith
          have hDI2 : fderiv ℝ (coordinateToEuclidean ∘ X ∘ c.symm) z I 2 = 0 := by
            have h0 := congrArg (fun x : E3 => x 2) h1
            simp only [mul_one, cross3, cross_apply, e3, coordinateToEuclidean] at h0
            change (0 : ℝ) * _ - (0 : ℝ) * _ = fderiv ℝ (coordinateToEuclidean ∘ X ∘ c.symm) z I 2 at h0
            linarith
          have hcoeff2 : immersionComplexCoefficient (X ∘ c.symm) z 2 =
              (fderiv ℝ (coordinateToEuclidean ∘ X ∘ c.symm) z 1 2 : ℂ) -
              I * (fderiv ℝ (coordinateToEuclidean ∘ X ∘ c.symm) z I 2 : ℂ) := by
            have hD := (coordinateToEuclidean.hasFDerivAt.comp z hdiff_z.hasFDerivAt).fderiv
            have hj := ((ContinuousLinearMap.proj (2 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp z
              hdiff_z.hasFDerivAt).fderiv
            change fderiv ℝ (fun w => (X ∘ c.symm) w 2) z =
              (ContinuousLinearMap.proj (2 : Fin 3)).comp (fderiv ℝ (X ∘ c.symm) z) at hj
            unfold immersionComplexCoefficient scalarComplexCoefficient
            rw [hj, hD]
            rfl
          rw [hD12, hDI2] at hcoeff2
          exact hdz (by simpa using hcoeff2)
        have hfac := quadraticLocalFrameCoefficient_factor complexCovectorCoefficientEquiv E
          SurfaceCanonicalFiber (spinSquareFiber μ) hμhom q (c.symm z) hze hzk (S (c.symm z))
        have haw := hsquare_away (c.symm z) hNe3z
        have hfib_z : spinSquareFiber μ (c.symm z) (S (c.symm z)) =
            inducedSpinSquareFiber X hX (c.symm z) (inducedSpinSection X hX 1 (c.symm z)) :=
          congrArg (fun w : SurfaceCotangentTotal (Y := Y) => (show ℂ →L[ℂ] ℂ from w.2)) haw
        change u z ^ 2 * p z = ψ z
        exact hfac.symm.trans (congrArg (fun w : SurfaceCanonicalFiber (c.symm z) =>
          complexCovectorCoefficientEquiv (k ⟨c.symm z, w⟩).2) hfib_z)
      have hdiv_punct : (fun z => u z ^ 2) =ᶠ[𝓝[≠] (c q)] (fun z => ψ z / p z) := by
        filter_upwards [hsq_punct, (hp_an.continuousAt.eventually_ne hp_ne).filter_mono nhdsWithin_le_nhds]
          with z hsqz hpz
        exact eq_div_of_mul_eq hpz hsqz
      have hu_an : AnalyticAt ℂ u (c q) :=
        sec8_meromorphicNF_square_analytic hu (hψ_an.div hp_an hp_ne) hdiv_punct
      have hlim_eq : u (c q) ^ 2 * p (c q) = ψ (c q) := by
        have ht1 : Tendsto (fun z => u z ^ 2 * p z) (𝓝[≠] (c q)) (𝓝 (u (c q) ^ 2 * p (c q))) :=
          ((hu_an.continuousAt.pow 2).mul hp_an.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
        have ht2 : Tendsto ψ (𝓝[≠] (c q)) (𝓝 (ψ (c q))) :=
          hψ_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        exact tendsto_nhds_unique (ht1.congr' hsq_punct) ht2
      have hfac_q := quadraticLocalFrameCoefficient_factor complexCovectorCoefficientEquiv E
        SurfaceCanonicalFiber (spinSquareFiber μ) hμhom q q hqe hqk (S q)
      have huq : u (c q) = (e ⟨q, S q⟩).2 := by
        change (e ⟨c.symm (c q), S (c.symm (c q))⟩).2 = (e ⟨q, S q⟩).2
        rw [c.left_inv hqc]
      have hpq : p (c q) = quadraticLocalFrameCoefficient complexCovectorCoefficientEquiv E
          SurfaceCanonicalFiber (spinSquareFiber μ) q q := by
        change quadraticLocalFrameCoefficient complexCovectorCoefficientEquiv E
          SurfaceCanonicalFiber (spinSquareFiber μ) q (c.symm (c q)) = _
        rw [c.left_inv hqc]
      have hψq : ψ (c q) = complexCovectorCoefficientEquiv
          (k ⟨q, inducedSpinSquareFiber X hX q (inducedSpinSection X hX 1 q)⟩).2 := by
        change complexCovectorCoefficientEquiv
          (k ⟨c.symm (c q), inducedSpinSquareFiber X hX (c.symm (c q))
            (inducedSpinSection X hX 1 (c.symm (c q)))⟩).2 = _
        rw [c.left_inv hqc]
      rw [huq, hpq, hψq] at hlim_eq
      have heq_coeff : complexCovectorCoefficientEquiv (k ⟨q, spinSquareFiber μ q (S q)⟩).2 =
          complexCovectorCoefficientEquiv
            (k ⟨q, inducedSpinSquareFiber X hX q (inducedSpinSection X hX 1 q)⟩).2 :=
        hfac_q.trans hlim_eq
      have heq_triv : (k ⟨q, spinSquareFiber μ q (S q)⟩).2 =
          (k ⟨q, inducedSpinSquareFiber X hX q (inducedSpinSection X hX 1 q)⟩).2 :=
        complexCovectorCoefficientEquiv.injective heq_coeff
      have hfib_q : spinSquareFiber μ q (S q) =
          inducedSpinSquareFiber X hX q (inducedSpinSection X hX 1 q) :=
        (k.continuousLinearEquivAt ℂ q hqk).injective heq_triv
      exact Bundle.TotalSpace.ext (hμ.1 ⟨q, S q⟩) (heq_of_eq hfib_q)
  exact @paper_lemma_8_3_part_4_induced Y _ _ _ _ _ X hX hmin hnc
    E _ _ _ _ fbE vbE _ vrE hsE μ hμ fbE' vbE' haE' hcritE S hS hne hsquare_all

end Lemma83Geometric

section GenusOneUniversalWindingAndExtension

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-- **Definition 8.1(4) (Genus 1, Universal Independence + Existence)**: on every compact genus-1
Riemann surface `Y`, for every uniformization `φ : Y ≃ₘ^ω PeriodTorus L`, every smooth spin
structure `(E, μ)` on `Y`, and every regular `C¹` embedded closed curve `u : C(OrientationCircle, Y)`:
1. A regular `C¹` plane lift `γ` of `φ ∘ u` and a closed lifting spin direction field `w` exist; and
2. For **every** regular `C¹` plane lift `γ` of `φ ∘ u` and **every** closed lifting spin direction
   field `w` along `γ`, `genusOneSpinQuadratic hY E μ hμ [u] = wind(γ, w) + 1`. -/
theorem paper_definition_8_1_part_4_genus_one_universal
    (hY : IsCompactGenusOne Y)
    (L : PeriodPair) (φ : Y ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ PeriodTorus L)
    (E : Y → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := Y))
    (hμ : IsSurfaceSpinSquare E μ)
    (u : C(OrientationCircle, Y)) (embedded : IsEmbedding u)
    (smooth : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 (fun t : ℝ => u (t : OrientationCircle)))
    (regular : ∀ t : ℝ, deriv (fun r : ℝ =>
      chartAt ℂ (u (t : OrientationCircle)) (u (r : OrientationCircle))) t ≠ 0) :
    let v : C(OrientationCircle, PeriodTorus L) := (⟨φ, φ.continuous⟩ : C(Y, PeriodTorus L)).comp u
    (∃ (γ : ℝ → ℂ) (ν : L.lattice) (hγ : ContDiff ℝ 1 γ)
        (period : ∀ t, γ (t + 1) = γ t + ν.1),
        (∀ t, periodTorusProjection L (γ t) = v (t : OrientationCircle)) ∧
        ∃ (_hregular : ∀ t, deriv γ t ≠ 0) (w : C(unitInterval, Circle)),
          w 1 = w 0 ∧
          HasClosedSpinDirectionLift L (BiholomorphicSpinPullbackFiber φ.symm E)
            (surfaceSpinPullbackTotal φ.symm E μ)
            (periodicPlaneCurveLoop L γ hγ.continuous ν period) w) ∧
    (∀ (γ : ℝ → ℂ) (ν : L.lattice) (hγ : ContDiff ℝ 1 γ)
        (period : ∀ t, γ (t + 1) = γ t + ν.1)
        (_hproj : ∀ t, periodTorusProjection L (γ t) = v (t : OrientationCircle))
        (hregular : ∀ t, deriv γ t ≠ 0)
        (w : C(unitInterval, Circle)) (hw : w 1 = w 0),
        HasClosedSpinDirectionLift L (BiholomorphicSpinPullbackFiber φ.symm E)
          (surfaceSpinPullbackTotal φ.symm E μ)
          (periodicPlaneCurveLoop L γ hγ.continuous ν period) w →
        genusOneSpinQuadratic hY E μ hμ (geometricCircleHomologyClass u) =
          (circleLoopWinding (circleLoopQuotient (regularCurveDirection γ hγ hregular) w)
            (circleLoopQuotient_closed _ w (regularCurveDirection_closed hγ period hregular) hw) :
            ZMod 2) + 1) := by
  intro v
  constructor
  · obtain ⟨γ, ν, hγ, period, hproj, hreg, w, hw, hpos, -⟩ :=
      paper_definition_8_1_part_4_genus_one hY L φ E μ hμ u embedded smooth regular
    exact ⟨γ, ν, hγ, period, hproj, hreg, w, hw, hpos⟩
  · intro γ ν hγ period hproj hreg w hw hpos
    have hμ' := paper_definition_8_1_part_2 φ.symm E μ hμ
    have hq := genusOneSpinQuadratic_eq_of_uniformization hY L φ E μ hμ
      (geometricCircleHomologyClass u)
    dsimp only at hq
    have hH1 : geometricHomeomorphSingularH1Equiv φ.toHomeomorph (geometricCircleHomologyClass u) =
        torusCircleHomologyClass L v := by
      rw [geometricHomeomorphSingularH1Equiv_apply, geometricCircleHomologyClass_map]
      rfl
    have hc : torusCircleHomologyClass L v =
        torusLoopHomologyClass L (periodicPlaneCurveLoop L γ hγ.continuous ν period) :=
      torusLoopHomologyClass_congr L _ _ (fun s => (hproj s.1).symm)
    rw [hq, hH1, hc]
    exact actualSpinQuadratic_winding L
      (BiholomorphicSpinPullbackFiber φ.symm E)
      (surfaceSpinPullbackTotal φ.symm E μ)
      hμ'.2.2.2.continuous hμ'.1 hμ'.2.1 hμ'.2.2.1
      γ hγ ν period hreg v (φ.toHomeomorph.isEmbedding.comp embedded) hproj w hw hpos

/-- **Definition 8.1(4) (Punctured Genus 1)**: universal winding formula and existence of lifts on
a punctured compact genus-1 Riemann surface `Y \ {y₀}` via its compact extension. -/
theorem paper_definition_8_1_part_4_punctured_genus_one
    (hY : IsCompactGenusOne Y) (y₀ : Y)
    (L : PeriodPair) (φ : Y ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ PeriodTorus L)
    (E : (puncturedOpen y₀) → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := puncturedOpen y₀))
    (hμ : IsSurfaceSpinSquare E μ)
    (Ebar : Y → Type*)
    [∀ b, TopologicalSpace (Ebar b)] [∀ b, AddCommGroup (Ebar b)] [∀ b, Module ℂ (Ebar b)]
    [∀ b, Module ℝ (Ebar b)] [∀ b, IsScalarTower ℝ ℂ (Ebar b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ Ebar)] [FiberBundle ℂ Ebar] [VectorBundle ℂ ℂ Ebar]
    [VectorBundle ℝ ℂ Ebar] [ContMDiffVectorBundle ∞ ℂ Ebar 𝓘(ℝ,ℂ)]
    (μbar : Bundle.TotalSpace ℂ Ebar → SurfaceCotangentTotal (Y := Y))
    (hμbar : IsSurfaceSpinSquare Ebar μbar)
    (hres : SurfaceSpinIsomorphic
      (OpenSubsetSpinFiber (puncturedOpen y₀) Ebar) E
      (openSubsetSpinSquare (puncturedOpen y₀) Ebar μbar) μ)
    (u : C(OrientationCircle, puncturedOpen y₀)) (embedded : IsEmbedding u)
    (smooth : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 (fun t : ℝ => u (t : OrientationCircle)))
    (regular : ∀ t : ℝ, deriv (fun r : ℝ =>
      chartAt ℂ (u (t : OrientationCircle)) (u (r : OrientationCircle))) t ≠ 0) :
    let uY : C(OrientationCircle, Y) := (openSubsetContinuousInclusion (puncturedOpen y₀)).comp u
    let v : C(OrientationCircle, PeriodTorus L) := (⟨φ, φ.continuous⟩ : C(Y, PeriodTorus L)).comp uY
    (∃ (γ : ℝ → ℂ) (ν : L.lattice) (hγ : ContDiff ℝ 1 γ)
        (period : ∀ t, γ (t + 1) = γ t + ν.1),
        (∀ t, periodTorusProjection L (γ t) = v (t : OrientationCircle)) ∧
        ∃ (_hregular : ∀ t, deriv γ t ≠ 0) (w : C(unitInterval, Circle)),
          w 1 = w 0 ∧
          HasClosedSpinDirectionLift L (BiholomorphicSpinPullbackFiber φ.symm Ebar)
            (surfaceSpinPullbackTotal φ.symm Ebar μbar)
            (periodicPlaneCurveLoop L γ hγ.continuous ν period) w) ∧
    (∀ (γ : ℝ → ℂ) (ν : L.lattice) (hγ : ContDiff ℝ 1 γ)
        (period : ∀ t, γ (t + 1) = γ t + ν.1)
        (_hproj : ∀ t, periodTorusProjection L (γ t) = v (t : OrientationCircle))
        (hregular : ∀ t, deriv γ t ≠ 0)
        (w : C(unitInterval, Circle)) (hw : w 1 = w 0),
        HasClosedSpinDirectionLift L (BiholomorphicSpinPullbackFiber φ.symm Ebar)
          (surfaceSpinPullbackTotal φ.symm Ebar μbar)
          (periodicPlaneCurveLoop L γ hγ.continuous ν period) w →
        puncturedGenusOneSpinQuadratic hY y₀ E μ hμ (geometricCircleHomologyClass u) =
          (circleLoopWinding (circleLoopQuotient (regularCurveDirection γ hγ hregular) w)
            (circleLoopQuotient_closed _ w (regularCurveDirection_closed hγ period hregular) hw) :
            ZMod 2) + 1) := by
  intro uY v
  have huY_emb : IsEmbedding uY := Topology.IsEmbedding.subtypeVal.comp embedded
  have huY_sm : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 (fun t : ℝ => uY (t : OrientationCircle)) :=
    ((openSubsetRealInclusion (puncturedOpen y₀)).contMDiff.of_le (by simp)).comp smooth
  have huY_reg : ∀ t : ℝ, deriv (fun r : ℝ =>
      chartAt ℂ (uY (t : OrientationCircle)) (uY (r : OrientationCircle))) t ≠ 0 := by
    intro t
    have hEq : (fun r : ℝ => chartAt ℂ (uY (t : OrientationCircle)) (uY (r : OrientationCircle))) =
        (fun r : ℝ => chartAt ℂ (u (t : OrientationCircle)) (u (r : OrientationCircle))) := rfl
    rw [hEq]
    exact regular t
  have hq := puncturedGenusOneSpinQuadratic_eq_of_extension hY y₀ E μ hμ Ebar μbar hμbar hres
    (geometricCircleHomologyClass u)
  rw [hq, geometricCircleHomologyClass_map]
  exact paper_definition_8_1_part_4_genus_one_universal hY L φ Ebar μbar hμbar
    uY huY_emb huY_sm huY_reg

/-- **Definition 8.1(5) (`Arf ∈ {1, -1}`)**: the intrinsic genus-1 Arf invariant takes values in
`{1, -1}`. -/
theorem genusOneSpinArf_eq_one_or_neg_one (hY : IsCompactGenusOne Y)
    (E : Y → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := Y))
    (hμ : IsSurfaceSpinSquare E μ) :
    genusOneSpinArf hY E μ hμ = 1 ∨ genusOneSpinArf hY E μ hμ = -1 := by
  let L := genusOneUniformizationPair hY
  let φ := genusOneUniformization hY
  have hμ' := paper_definition_8_1_part_2 φ.symm E μ hμ
  rw [genusOneSpinArf_eq_of_uniformization hY L φ E μ hμ,
    actualSpinArf_eq_holomorphic_sections L
      (BiholomorphicSpinPullbackFiber φ.symm E) (surfaceSpinPullbackTotal φ.symm E μ)
      hμ'.2.2.2.continuous hμ'.1 hμ'.2.1 hμ'.2.2.1]
  exact neg_one_pow_eq_or ℝ _

/-- Mod-2 intersection pairing on `H₁(Y \ {y₀}; ℤ/2)` induced by the inclusion `Y \ {y₀} ↪ Y`. -/
def puncturedGenusOneIntersection (hY : IsCompactGenusOne Y) (y₀ : Y)
    (c₁ c₂ : geometricSingularH1 (puncturedOpen y₀)) : ZMod 2 :=
  genusOneIntersection hY
    (geometricSingularH1Map (openSubsetContinuousInclusion (puncturedOpen y₀)) c₁)
    (geometricSingularH1Map (openSubsetContinuousInclusion (puncturedOpen y₀)) c₂)

/-- **Lemma 8.2(2) (Punctured Genus 1)**: quadratic polarization identity
`q_S(c₁ + c₂) = q_S(c₁) + q_S(c₂) + c₁ · c₂` on every punctured compact genus-1 Riemann surface. -/
theorem paper_lemma_8_2_part_2_punctured_genus_one (hY : IsCompactGenusOne Y) (y₀ : Y)
    (E : (puncturedOpen y₀) → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := puncturedOpen y₀))
    (hμ : IsSurfaceSpinSquare E μ)
    (c₁ c₂ : geometricSingularH1 (puncturedOpen y₀)) :
    puncturedGenusOneSpinQuadratic hY y₀ E μ hμ (c₁ + c₂) =
      puncturedGenusOneSpinQuadratic hY y₀ E μ hμ c₁ +
      puncturedGenusOneSpinQuadratic hY y₀ E μ hμ c₂ +
      puncturedGenusOneIntersection hY y₀ c₁ c₂ := by
  obtain ⟨L, φ, χ, hsq, hres⟩ := paper_lemma_8_2_part_1_data hY.choose_spec.some y₀ E μ hμ
  rw [puncturedGenusOneSpinQuadratic_eq_of_extension hY y₀ E μ hμ _ _ hsq hres (c₁ + c₂),
    puncturedGenusOneSpinQuadratic_eq_of_extension hY y₀ E μ hμ _ _ hsq hres c₁,
    puncturedGenusOneSpinQuadratic_eq_of_extension hY y₀ E μ hμ _ _ hsq hres c₂,
    map_add]
  exact paper_lemma_8_2_part_2_genus_one hY _ _ hsq _ _

/-- Removable-singularity extension for any biholomorphism between punctured period tori. -/
private theorem sec8_punctured_torus_biholomorphism_extends (L₀ L₁ : PeriodPair)
    (f : (puncturedPeriodTorusOpen L₀) ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ (puncturedPeriodTorusOpen L₁)) :
    ∃ Φ : PeriodTorus L₀ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ PeriodTorus L₁,
      Φ 0 = 0 ∧ ∀ q : puncturedPeriodTorusOpen L₀, Φ q.1 = (f q).1 := by
  have hContMDiff (A B : PeriodPair)
      (g : (puncturedPeriodTorusOpen A) ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ (puncturedPeriodTorusOpen B)) :
      ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (compactPunctureExtension (X := PeriodTorus A) (Y := PeriodTorus B)
        (p := (0 : PeriodTorus A)) (q := (0 : PeriodTorus B)) g.toHomeomorph) := by
    let gH : {x : PeriodTorus A // x ≠ 0} ≃ₜ {y : PeriodTorus B // y ≠ 0} := g.toHomeomorph
    let H : PeriodTorus A ≃ₜ PeriodTorus B := compactPunctureExtension gH
    have hAway (q : PeriodTorus A) (hq : q ≠ 0) : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω H q := by
      let qU : puncturedPeriodTorusOpen A := ⟨q, hq⟩
      let c := chartAt ℂ q
      let cB := chartAt ℂ (H q)
      have hq' : qU ∈ (chartAt ℂ qU).source := mem_chart_source ℂ _
      have hgAt : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω
          ((Subtype.val : puncturedPeriodTorusOpen B → PeriodTorus B) ∘ g) qU :=
        ((contMDiff_subtype_val (U := puncturedPeriodTorusOpen B)).contMDiffAt).comp
          qU g.contMDiff.contMDiffAt
      have hg_iff := contMDiffAt_iff.mp hgAt
      refine contMDiffAt_iff.mpr ⟨H.continuous.continuousAt, ?_⟩
      have hsub_t : (chartAt ℂ qU).target ∈ 𝓝 (c q) :=
        (chartAt ℂ qU).open_target.mem_nhds ((chartAt ℂ qU).map_source hq')
      have hHq : H q = (g qU).1 := compactPunctureExtension_apply gH ⟨q, hq⟩
      have hev : (cB ∘ H ∘ c.symm) =ᶠ[𝓝 (c q)]
          (chartAt ℂ ((Subtype.val : puncturedPeriodTorusOpen B → PeriodTorus B) (g qU)) ∘
            ((Subtype.val : puncturedPeriodTorusOpen B → PeriodTorus B) ∘ g) ∘
            (chartAt ℂ qU).symm) := by
        filter_upwards [hsub_t] with w hw
        have hval : ((chartAt ℂ qU).symm w : PeriodTorus A) = c.symm w :=
          ((c.subtypeRestr_symm_eqOn ⟨qU⟩) hw).symm
        change cB (H (c.symm w)) =
          chartAt ℂ (g qU).1 (g ((chartAt ℂ qU).symm w)).1
        rw [← hval]
        have hpt := compactPunctureExtension_apply gH ⟨((chartAt ℂ qU).symm w).1, ((chartAt ℂ qU).symm w).2⟩
        change cB (compactPunctureExtension gH ((chartAt ℂ qU).symm w).1) = _
        rw [hpt]
        dsimp only [cB]
        rw [hHq]
        rfl
      have hcd := hg_iff.2
      simp only [mfld_simps, contDiffWithinAt_univ] at hcd ⊢
      exact hcd.congr_of_eventuallyEq hev
    intro q
    by_cases hq : q = 0
    · subst hq
      let cA := chartAt ℂ (0 : PeriodTorus A)
      let cB := chartAt ℂ (0 : PeriodTorus B)
      have h0A : (0 : PeriodTorus A) ∈ cA.source := mem_chart_source ℂ 0
      have h0t : cA 0 ∈ cA.target := cA.map_source h0A
      have hH0 : H 0 = 0 := compactPunctureExtension_at_end gH
      have h0B : (0 : PeriodTorus B) ∈ cB.source := mem_chart_source ℂ 0
      let u : ℂ → ℂ := cB ∘ H ∘ cA.symm
      have hu_cont : ContinuousAt u (cA 0) := by
        have h1 : ContinuousAt cA.symm (cA 0) := cA.continuousOn_symm.continuousAt (cA.open_target.mem_nhds h0t)
        have h2 : ContinuousAt H (cA.symm (cA 0)) := H.continuous.continuousAt
        have h12 : ContinuousAt (H ∘ cA.symm) (cA 0) := h2.comp h1
        have h3 : ContinuousAt cB ((H ∘ cA.symm) (cA 0)) := by
          change ContinuousAt cB (H (cA.symm (cA 0)))
          rw [cA.left_inv h0A, hH0]
          exact cB.continuousOn.continuousAt (cB.open_source.mem_nhds h0B)
        exact ContinuousAt.comp (g := cB) (f := H ∘ cA.symm) h3 h12
      have hpre_open : {w : ℂ | w ∈ cA.target ∧ H (cA.symm w) ∈ cB.source} ∈ 𝓝 (cA 0) := by
        have h1 : cA.target ∈ 𝓝 (cA 0) := cA.open_target.mem_nhds h0t
        have h2 : ContinuousAt (fun w => H (cA.symm w)) (cA 0) :=
          H.continuous.continuousAt.comp (cA.continuousOn_symm.continuousAt h1)
        have h3 : (fun w => H (cA.symm w)) ⁻¹' cB.source ∈ 𝓝 (cA 0) := by
          apply h2.preimage_mem_nhds
          rw [cA.left_inv h0A, hH0]
          exact cB.open_source.mem_nhds h0B
        exact Filter.inter_mem h1 h3
      have hu_diff : ∀ᶠ w in 𝓝[≠] (cA 0), DifferentiableAt ℂ u w := by
        filter_upwards [nhdsWithin_le_nhds hpre_open, self_mem_nhdsWithin] with w ⟨hwA, hwB⟩ hwne
        have hne0 : cA.symm w ≠ 0 := by
          intro hzero
          apply hwne
          have := congrArg cA hzero
          rw [cA.right_inv hwA] at this
          exact this
        have hcA_md : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω cA.symm w :=
          (contMDiffOn_chart_symm (I := 𝓘(ℂ)) (n := ω) (x := (0 : PeriodTorus A)) w hwA).contMDiffAt
            (cA.open_target.mem_nhds hwA)
        have hH_md : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω H (cA.symm w) := hAway (cA.symm w) hne0
        have hcB_md : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω cB (H (cA.symm w)) :=
          (contMDiffOn_chart (I := 𝓘(ℂ)) (n := ω) (x := (0 : PeriodTorus B)) _ hwB).contMDiffAt
            (cB.open_source.mem_nhds hwB)
        exact (hcB_md.comp w (hH_md.comp w hcA_md)).contDiffAt.differentiableAt (by simp)
      have hu_an : AnalyticAt ℂ u (cA 0) :=
        Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hu_diff hu_cont
      refine contMDiffAt_iff.mpr ⟨H.continuous.continuousAt, ?_⟩
      simp only [mfld_simps, contDiffWithinAt_univ]
      change ContDiffAt ℂ ω (chartAt ℂ (H 0) ∘ H ∘ cA.symm) (cA 0)
      rw [hH0]
      exact hu_an.contDiffAt
    · exact hAway q hq
  let fH : {x : PeriodTorus L₀ // x ≠ 0} ≃ₜ {y : PeriodTorus L₁ // y ≠ 0} := f.toHomeomorph
  let fsH : {x : PeriodTorus L₁ // x ≠ 0} ≃ₜ {y : PeriodTorus L₀ // y ≠ 0} := f.symm.toHomeomorph
  let H : PeriodTorus L₀ ≃ₜ PeriodTorus L₁ := compactPunctureExtension fH
  have hHsymm : H.symm = compactPunctureExtension fsH := by
    ext q
    apply H.injective
    rw [H.apply_symm_apply]
    symm
    by_cases hq : q = 0
    · subst hq
      change compactPunctureExtension fH (compactPunctureExtension fsH 0) = 0
      rw [compactPunctureExtension_at_end fsH, compactPunctureExtension_at_end fH]
    · have h1 := compactPunctureExtension_apply fsH ⟨q, hq⟩
      change compactPunctureExtension fH (compactPunctureExtension fsH q) = q
      rw [h1]
      have h2 := compactPunctureExtension_apply fH (fsH ⟨q, hq⟩)
      rw [h2]
      exact congrArg Subtype.val (f.apply_symm_apply ⟨q, hq⟩)
  refine ⟨biholomorphOfHomeomorph H (hContMDiff L₀ L₁ f) ?_,
    compactPunctureExtension_at_end fH,
    fun q => compactPunctureExtension_apply fH ⟨q.1, q.2⟩⟩
  rw [hHsymm]
  exact hContMDiff L₁ L₀ f.symm

/-- Every biholomorphism `F₀ : (Y₁ \ {y₁}) ≃ₘ^ω (Y \ {y₀})` between punctured compact genus-1
Riemann surfaces extends uniquely across the puncture to a biholomorphism `F : Y₁ ≃ₘ^ω Y` with
`F y₁ = y₀`. -/
theorem punctured_genus_one_biholomorphism_extends {Y₁ : Type}
    [TopologicalSpace Y₁] [T2Space Y₁] [CompactSpace Y₁] [ChartedSpace ℂ Y₁] [IsManifold 𝓘(ℂ) ω Y₁]
    (hY₁ : IsCompactGenusOne Y₁) (hY : IsCompactGenusOne Y)
    (y₁ : Y₁) (y₀ : Y)
    (F₀ : (puncturedOpen y₁) ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ (puncturedOpen y₀)) :
    ∃ F : Y₁ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Y,
      F y₁ = y₀ ∧ ∀ u : puncturedOpen y₁, (F₀ u).1 = F u.1 := by
  obtain ⟨L₁, hφ₁, hφ₁_y1, hφ₁_hol, hφ₁_ihol⟩ :=
    compact_uniformization_mark_point (compact_genus_one_uniformization hY₁.choose_spec.some) y₁
  obtain ⟨L, hφ, hφ_y0, hφ_hol, hφ_ihol⟩ :=
    compact_uniformization_mark_point (compact_genus_one_uniformization hY.choose_spec.some) y₀
  let φ₁ : Y₁ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ PeriodTorus L₁ := biholomorphOfHomeomorph hφ₁ hφ₁_hol hφ₁_ihol
  let φ : Y ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ PeriodTorus L := biholomorphOfHomeomorph hφ hφ_hol hφ_ihol
  let ψ₁ := puncturedBiholomorph φ₁ y₁ hφ₁_y1
  let ψ := puncturedBiholomorph φ y₀ hφ_y0
  let f : (puncturedPeriodTorusOpen L₁) ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ (puncturedPeriodTorusOpen L) :=
    ψ₁.symm.trans (F₀.trans ψ)
  obtain ⟨Φ, hΦ0, hΦeq⟩ := sec8_punctured_torus_biholomorphism_extends L₁ L f
  let F : Y₁ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Y := φ₁.trans (Φ.trans φ.symm)
  refine ⟨F, ?_, ?_⟩
  · change φ.symm (Φ (φ₁ y₁)) = y₀
    have h1 : φ₁ y₁ = 0 := hφ₁_y1
    rw [h1, hΦ0]
    exact φ.injective ((φ.apply_symm_apply 0).trans hφ_y0.symm)
  · intro u
    have hpt := hΦeq (ψ₁ u)
    change (F₀ u).1 = φ.symm (Φ (φ₁ u.1))
    have hψ1u : (ψ₁ u).1 = φ₁ u.1 := rfl
    rw [← hψ1u, hpt]
    have hfu : (f (ψ₁ u)).1 = φ (F₀ u).1 := by
      change (ψ (F₀ (ψ₁.symm (ψ₁ u)))).1 = φ (F₀ u).1
      rw [ψ₁.symm_apply_apply u]
      rfl
    rw [hfu, φ.symm_apply_apply]

/-- **Lemma 8.2(5) (Punctured Genus 1, Intrinsic without pre-assumed extension)**: for any
biholomorphism `F₀ : (Y₁ \ {y₁}) ≃ₘ^ω (Y \ {y₀})` between punctured compact genus-1 Riemann
surfaces and any smooth spin structure `(E, μ)` on `Y \ {y₀}`,
`q_{F₀^* S} = q_S ∘ (F₀)_*`. -/
theorem paper_lemma_8_2_part_5_punctured_genus_one_intrinsic {Y₁ : Type}
    [TopologicalSpace Y₁] [T2Space Y₁] [CompactSpace Y₁] [ChartedSpace ℂ Y₁] [IsManifold 𝓘(ℂ) ω Y₁]
    (hY₁ : IsCompactGenusOne Y₁) (hY : IsCompactGenusOne Y)
    (y₁ : Y₁) (y₀ : Y)
    (F₀ : (puncturedOpen y₁) ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ (puncturedOpen y₀))
    (E : (puncturedOpen y₀) → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := puncturedOpen y₀))
    (hμ : IsSurfaceSpinSquare E μ)
    (c : geometricSingularH1 (puncturedOpen y₁)) :
    let hμ' := paper_definition_8_1_part_2 F₀ E μ hμ
    puncturedGenusOneSpinQuadratic hY₁ y₁
      (BiholomorphicSpinPullbackFiber F₀ E) (surfaceSpinPullbackTotal F₀ E μ) hμ' c =
    puncturedGenusOneSpinQuadratic hY y₀ E μ hμ
      (geometricHomeomorphSingularH1Equiv F₀.toHomeomorph c) := by
  obtain ⟨F, -, hF⟩ := punctured_genus_one_biholomorphism_extends hY₁ hY y₁ y₀ F₀
  exact paper_lemma_8_2_part_5_punctured_genus_one hY₁ hY y₁ y₀ F F₀ hF E μ hμ c

end GenusOneUniversalWindingAndExtension

section DefProp85ScalarAndParity

/-- **Definition-Proposition 8.5(2) (Scalar Weierstrass-Spinor Factorization)**: for every
`t > 0`, `a ∈ (0, 1)`, `c : ℝ`, `m : ℤ`, and `z ∈ ℂ \ Λ_t` with `z + a ∉ Λ_t`,
`g(z) * (i c (℘_t(z) - ℘_t(a))) = c σ_t(a)⁻² ψ_m(z)²`. -/
theorem paper_defprop_8_5_part_2_scalar {t a c : ℝ} (ht : 0 < t)
    (ha : a ∈ Ioo (0 : ℝ) 1) (m : ℤ) {z : ℂ}
    (hz : z ∉ (rhombicPeriodPair t ht).lattice)
    (hp : z + (a : ℂ) ∉ (rhombicPeriodPair t ht).lattice) :
    thetaGauss t a m z *
        (I * (c : ℂ) * ((rhombicPeriodPair t ht).weierstrassP z -
          (rhombicPeriodPair t ht).weierstrassP a)) =
      (c : ℂ) * (thetaSigma t a)⁻¹ ^ 2 * (thetaSpinor t a m z) ^ 2 := by
  have haL : (a : ℂ) ∉ (rhombicPeriodPair t ht).lattice :=
    real_not_mem_rhombic_lattice_of_pos ht ha.1 (by linarith [ha.2])
  have hσa : thetaSigma t a ≠ 0 := mt (thetaSigma_zero_iff_lattice_of_pos ht ht a).mp haL
  have hsp : thetaSpinor t (-a) (-m) z ≠ 0 := by
    apply mt (thetaSpinor_zero_iff ht (-m) hz).mp
    simpa only [Complex.ofReal_neg, sub_neg_eq_add] using hp
  have hprod := thetaSpinor_pair_product ht m haL hz
  rw [thetaGauss_eq_spinor_ratio ht m hz hp]
  have hwp : (rhombicPeriodPair t ht).weierstrassP z - (rhombicPeriodPair t ht).weierstrassP a =
      -(thetaSpinor t a m z * thetaSpinor t (-a) (-m) z) / thetaSigma t a ^ 2 := by
    apply eq_div_of_mul_eq (pow_ne_zero 2 hσa)
    linear_combination hprod
  rw [hwp]
  field_simp [hσa, hsp]
  ring_nf
  simp [I_sq]

/-- **Definition-Proposition 8.5(4) (Intrinsic Genus-1 Arf Parity)**: for every `t > 0` and
`m : ℤ`, the intrinsic genus-1 Arf invariant of `(𝓢_m, μ_m)` on `𝕋_t` is `-1` (odd) if `m` is even
and `1` (even) if `m` is odd. -/
theorem paper_defprop_8_5_part_4_genus_one {t : ℝ} (ht : 0 < t) (m : ℤ) :
    let L := rhombicPeriodPair t ht
    let χ := latticeSpinParity L m
    let hL : IsCompactGenusOne (PeriodTorus L) := ⟨L, ⟨Homeomorph.refl _⟩⟩
    genusOneSpinArf hL
      (analyticMultiplierBundleCore L χ).Fiber
      (multiplierSpinCotangentMap L χ)
      (multiplierSpinCotangentMap_isSurfaceSpinSquare L χ) =
      if Even m then -1 else 1 := by
  intro L χ hL
  rw [genusOneSpinArf_torus_eq L hL _ _ (multiplierSpinCotangentMap_isSurfaceSpinSquare L χ)]
  have hq_eq : actualSpinQuadratic L (analyticMultiplierBundleCore L χ).Fiber
      (multiplierSpinCotangentMap L χ)
      (multiplierSpinCotangentMap_isSurfaceSpinSquare L χ).2.2.2.continuous
      (multiplierSpinCotangentMap_isSurfaceSpinSquare L χ).1
      (multiplierSpinCotangentMap_isSurfaceSpinSquare L χ).2.1
      (multiplierSpinCotangentMap_isSurfaceSpinSquare L χ).2.2.1 =
      torusHomologySpinQuadratic L χ :=
    actualSpinQuadratic_model_independent L _ _ _ _ _ _ χ (Homeomorph.refl _) (fun _ => rfl)
  have harf_eq : actualSpinArf L (analyticMultiplierBundleCore L χ).Fiber
      (multiplierSpinCotangentMap L χ)
      (multiplierSpinCotangentMap_isSurfaceSpinSquare L χ).2.2.2.continuous
      (multiplierSpinCotangentMap_isSurfaceSpinSquare L χ).1
      (multiplierSpinCotangentMap_isSurfaceSpinSquare L χ).2.1
      (multiplierSpinCotangentMap_isSurfaceSpinSquare L χ).2.2.1 =
      torusHomologySpinArf L χ := by
    unfold actualSpinArf torusHomologySpinArf
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [congrFun hq_eq a]
  rw [harf_eq]
  exact integer_spin_intrinsic_arf ht m

end DefProp85ScalarAndParity

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.immersionComplexStructure_cross3
#print axioms TwoAxisHelicoid.Paper.inducedSpinSection_square_eq_geometric_weierstrass
#print axioms TwoAxisHelicoid.Paper.paper_lemma_8_3_part_3_geometric
#print axioms TwoAxisHelicoid.Paper.paper_lemma_8_3_part_4_induced_geometric
#print axioms TwoAxisHelicoid.Paper.paper_definition_8_1_part_4_genus_one_universal
#print axioms TwoAxisHelicoid.Paper.paper_definition_8_1_part_4_punctured_genus_one
#print axioms TwoAxisHelicoid.Paper.genusOneSpinArf_eq_one_or_neg_one
#print axioms TwoAxisHelicoid.Paper.paper_lemma_8_2_part_2_punctured_genus_one
#print axioms TwoAxisHelicoid.Paper.punctured_genus_one_biholomorphism_extends
#print axioms TwoAxisHelicoid.Paper.paper_lemma_8_2_part_5_punctured_genus_one_intrinsic
#print axioms TwoAxisHelicoid.Paper.paper_defprop_8_5_part_2_scalar
#print axioms TwoAxisHelicoid.Paper.paper_defprop_8_5_part_4_genus_one
