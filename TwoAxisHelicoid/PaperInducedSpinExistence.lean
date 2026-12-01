import TwoAxisHelicoid.PaperMinimalConformalSurface
import TwoAxisHelicoid.PaperSurfaceSpinDefinitions
import TwoAxisHelicoid.ComplexVectorBundleRealGeneral
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Existence of the Induced Spin Structure `𝓢_X` on Any Riemann Surface (Definition 8.1(6))

Given any Riemann surface `Y` and any smooth conformal immersion `X : Y → ℝ³`
(`IsConformalSurfaceImmersion X`), this module constructs the canonical 2-chart smooth
complex line bundle `inducedSpinBundleCore X hX : VectorBundleCore ℂ Y ℂ (Fin 2)` over `Y`,
its smooth `ContMDiffVectorBundle ∞ ℂ _ 𝓘(ℝ,ℂ)` structure, the literal cotangent-valued
smooth quadratic map `inducedSpinSquare X hX` satisfying `IsSurfaceSpinSquare`, and two
global smooth sections `inducedSpinSection X hX` whose `cotangentPairForm` equals
`surfacePartialX X` everywhere on `Y`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology ContDiff Manifold Bundle
set_option maxHeartbeats 3600000

private theorem complex_exists_square (z : ℂ) : ∃ w : ℂ, w ^ 2 = z := by
  by_cases hz : z = 0
  · exact ⟨0, by simp [hz]⟩
  · refine ⟨Complex.exp (Complex.log z / 2), ?_⟩
    rw [pow_two, ← Complex.exp_add, add_halves, Complex.exp_log hz]

private theorem complex_contMDiffAt_toReal {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    {f : Y → ℂ} {y : Y} (hf : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω f y) :
    ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ f y := by
  obtain ⟨hc, hd⟩ := contMDiffAt_iff.mp hf
  exact contMDiffAt_iff.mpr ⟨hc, (hd.restrict_scalars ℝ).of_le le_top⟩

private theorem realSmoothAt_complex_mul {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {IM : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {f g : M → ℂ} {q : M}
    (hf : ContMDiffAt IM 𝓘(ℝ,ℂ) ∞ f q) (hg : ContMDiffAt IM 𝓘(ℝ,ℂ) ∞ g q) :
    ContMDiffAt IM 𝓘(ℝ,ℂ) ∞ (fun y => f y * g y) q := by
  rw [contMDiffAt_iff] at hf hg ⊢
  simp only [mfld_simps] at hf hg ⊢
  exact ⟨hf.1.mul hg.1, hf.2.mul hg.2⟩

private theorem realSmoothAt_complex_div {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {IM : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {f g : M → ℂ} {q : M}
    (hf : ContMDiffAt IM 𝓘(ℝ,ℂ) ∞ f q) (hg : ContMDiffAt IM 𝓘(ℝ,ℂ) ∞ g q)
    (hg0 : g q ≠ 0) :
    ContMDiffAt IM 𝓘(ℝ,ℂ) ∞ (fun y => f y / g y) q := by
  have hinv : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (fun z : ℂ => z⁻¹) (g q) :=
    (contDiffAt_inv ℝ hg0).contMDiffAt
  have hg_inv : ContMDiffAt IM 𝓘(ℝ,ℂ) ∞ (fun y => (g y)⁻¹) q := hinv.comp q hg
  simpa only [div_eq_mul_inv] using realSmoothAt_complex_mul hf hg_inv

private theorem realSmooth_complex_mul {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {IM : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {f g : M → ℂ} {s : Set M}
    (hf : ContMDiffOn IM 𝓘(ℝ,ℂ) ∞ f s) (hg : ContMDiffOn IM 𝓘(ℝ,ℂ) ∞ g s) :
    ContMDiffOn IM 𝓘(ℝ,ℂ) ∞ (fun y => f y * g y) s := by
  intro q hq
  have hfq := hf q hq
  have hgq := hg q hq
  rw [contMDiffWithinAt_iff] at hfq hgq ⊢
  simp only [mfld_simps] at hfq hgq ⊢
  exact ⟨hfq.1.mul hgq.1, hfq.2.mul hgq.2⟩

private theorem realSmooth_complex_add {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {IM : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {f g : M → ℂ} {s : Set M}
    (hf : ContMDiffOn IM 𝓘(ℝ,ℂ) ∞ f s) (hg : ContMDiffOn IM 𝓘(ℝ,ℂ) ∞ g s) :
    ContMDiffOn IM 𝓘(ℝ,ℂ) ∞ (fun y => f y + g y) s := by
  intro q hq
  have hfq := hf q hq
  have hgq := hg q hq
  rw [contMDiffWithinAt_iff] at hfq hgq ⊢
  simp only [mfld_simps] at hfq hgq ⊢
  exact ⟨hfq.1.add hgq.1, hfq.2.add hgq.2⟩

private theorem realSmooth_complex_sub {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {IM : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {f g : M → ℂ} {s : Set M}
    (hf : ContMDiffOn IM 𝓘(ℝ,ℂ) ∞ f s) (hg : ContMDiffOn IM 𝓘(ℝ,ℂ) ∞ g s) :
    ContMDiffOn IM 𝓘(ℝ,ℂ) ∞ (fun y => f y - g y) s := by
  intro q hq
  have hfq := hf q hq
  have hgq := hg q hq
  rw [contMDiffWithinAt_iff] at hfq hgq ⊢
  simp only [mfld_simps] at hfq hgq ⊢
  exact ⟨hfq.1.sub hgq.1, hfq.2.sub hgq.2⟩

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

section ConformalPartialX

variable {X : Y → Fin 3 → ℝ} (hX : IsConformalSurfaceImmersion X)

include hX in
theorem conformalSurfaceMap_mdifferentiable (q : Y) :
    MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) X q := by
  let c := chartAt ℂ q
  have hq : q ∈ c.source := mem_chart_source ℂ q
  have hd : DifferentiableAt ℝ (X ∘ c.symm) (c q) :=
    (hX.1 q (c q) (c.map_source hq)).1.differentiableAt (by simp)
  have hc : ContinuousAt X q := by
    have h := hd.continuousAt.comp (c.continuousAt hq)
    apply h.congr_of_eventuallyEq
    filter_upwards [c.open_source.mem_nhds hq] with y hy
    exact (congrArg X (c.left_inv hy)).symm
  apply (mdifferentiableAt_iff _ _).mpr
  refine ⟨hc, ?_⟩
  simpa only [mfld_simps] using hd.differentiableWithinAt (s := Set.univ)

include hX in
theorem conformalSurfacePartialX_chart_coefficient (q y : Y)
    (hy : y ∈ (chartAt ℂ q).source) (j : Fin 3) :
    (surfacePartialX X y j) ((trivializationAt ℂ (TangentSpace 𝓘(ℂ)) q).symmL ℂ y (1 : ℂ)) =
      immersionComplexCoefficient (X ∘ (chartAt ℂ q).symm) (chartAt ℂ q y) j / 2 := by
  let c := chartAt ℂ q
  have ht : c y ∈ c.target := c.map_source hy
  have hd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) c.symm (c y) :=
    ((contMDiffOn_chart_symm (I := 𝓘(ℂ)) (n := ω) (x := q)) (c y) ht).contMDiffAt
      (c.open_target.mem_nhds ht) |>.mdifferentiableAt (by simp)
  have hx := conformalSurfaceMap_mdifferentiable hX (c.symm (c y))
  have pull := surfacePartialX_holomorphic_pullback c.symm X (c y) hd hx j
  have D : (trivializationAt ℂ (TangentSpace 𝓘(ℂ)) q).symmL ℂ y =
      (show ℂ →L[ℂ] ℂ from mfderiv 𝓘(ℂ) 𝓘(ℂ) c.symm (c y)) := by
    rw [TangentBundle.symmL_trivializationAt hy]
    simp only [mfld_simps, mfderivWithin_univ]
    rfl
  rw [D]
  have pe := congrArg (fun f : ℂ →L[ℂ] ℂ => f 1) pull
  change surfacePartialX (X ∘ c.symm) (c y) j (1 : ℂ) =
    surfacePartialX X (c.symm (c y)) j (mfderiv 𝓘(ℂ) 𝓘(ℂ) c.symm (c y) (1 : ℂ)) at pe
  rw [c.left_inv hy] at pe
  erw [← pe, surfacePartialX_plane]
  have hdx : DifferentiableAt ℝ (X ∘ c.symm) (c y) :=
    (hX.1 q (c y) ht).1.differentiableAt (by simp)
  simpa only [mul_one] using
    paperPartialX_of_nullDerivative (immersionComplexCoefficient_hasFDerivAt hdx) (1 : ℂ) j

include hX in
theorem conformalSurface_chart_coeff_smooth (q : Y) (j : Fin 3) :
    ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞
      (fun y => immersionComplexCoefficient (X ∘ (chartAt ℂ q).symm) (chartAt ℂ q y) j / 2)
      (chartAt ℂ q).source := by
  let c := chartAt ℂ q
  intro y hy
  have ht : c y ∈ c.target := c.map_source hy
  have hcd : ContDiffAt ℝ ∞ (fun w => X (c.symm w) j) (c y) :=
    ((ContinuousLinearMap.proj j : (Fin 3 → ℝ) →L[ℝ] ℝ).contDiff.contDiffAt.comp (c y)
      (hX.1 q (c y) ht).1)
  have hfd : ContDiffAt ℝ ∞ (fderiv ℝ (fun w => X (c.symm w) j)) (c y) :=
    hcd.fderiv_right (m := ∞) (by simp)
  have h1 : ContDiffAt ℝ ∞ (fun w => fderiv ℝ (fun u => X (c.symm u) j) w (1 : ℂ)) (c y) :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).contDiff.contDiffAt.comp (c y) hfd
  have hI : ContDiffAt ℝ ∞ (fun w => fderiv ℝ (fun u => X (c.symm u) j) w I) (c y) :=
    (ContinuousLinearMap.apply ℝ ℝ I).contDiff.contDiffAt.comp (c y) hfd
  have hsc : ContDiffAt ℝ ∞ (fun w => immersionComplexCoefficient (X ∘ c.symm) w j / 2) (c y) := by
    have hre : ContDiffAt ℝ ∞ (fun w => (fderiv ℝ (fun u => X (c.symm u) j) w (1 : ℂ) : ℂ)) (c y) :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp (c y) h1
    have him : ContDiffAt ℝ ∞ (fun w => (fderiv ℝ (fun u => X (c.symm u) j) w I : ℂ)) (c y) :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp (c y) hI
    exact (hre.sub (contDiffAt_const.mul him)).div_const (2 : ℂ)
  have hc : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ c y :=
    complex_contMDiffAt_toReal
      ((contMDiffOn_chart (I := 𝓘(ℂ)) (n := ω) (x := q) y hy).contMDiffAt (c.open_source.mem_nhds hy))
  exact (hsc.contMDiffAt.comp y hc).contMDiffWithinAt

end ConformalPartialX

section NullComponents

/-- The three null quadratic cotangent components of `∂X`:
`α = (∂X₀ - i ∂X₁)/2`, `β = -(∂X₀ + i ∂X₁)/2`, `γ = ∂X₂/2`. -/
def spinAlphaForm (X : Y → Fin 3 → ℝ) (b : Y) : SurfaceCanonicalFiber b :=
  (1 / 2 : ℂ) • (surfacePartialX X b 0 - I • surfacePartialX X b 1)

def spinBetaForm (X : Y → Fin 3 → ℝ) (b : Y) : SurfaceCanonicalFiber b :=
  (-1 / 2 : ℂ) • (surfacePartialX X b 0 + I • surfacePartialX X b 1)

def spinGammaForm (X : Y → Fin 3 → ℝ) (b : Y) : SurfaceCanonicalFiber b :=
  (1 / 2 : ℂ) • surfacePartialX X b 2

def spinAlphaVal (X : Y → Fin 3 → ℝ) (b : Y) : ℂ :=
  (show ℂ →L[ℂ] ℂ from spinAlphaForm X b) 1

def spinBetaVal (X : Y → Fin 3 → ℝ) (b : Y) : ℂ :=
  (show ℂ →L[ℂ] ℂ from spinBetaForm X b) 1

def spinGammaVal (X : Y → Fin 3 → ℝ) (b : Y) : ℂ :=
  (show ℂ →L[ℂ] ℂ from spinGammaForm X b) 1

def spinRatio10 (X : Y → Fin 3 → ℝ) (b : Y) : ℂ :=
  spinGammaVal X b / spinAlphaVal X b

def spinRatio01 (X : Y → Fin 3 → ℝ) (b : Y) : ℂ :=
  spinGammaVal X b / spinBetaVal X b

def spinChartAlpha (X : Y → Fin 3 → ℝ) (q y : Y) : ℂ :=
  (1 / 2 : ℂ) * (immersionComplexCoefficient (X ∘ (chartAt ℂ q).symm) (chartAt ℂ q y) 0 / 2 -
    I * (immersionComplexCoefficient (X ∘ (chartAt ℂ q).symm) (chartAt ℂ q y) 1 / 2))

def spinChartBeta (X : Y → Fin 3 → ℝ) (q y : Y) : ℂ :=
  (-1 / 2 : ℂ) * (immersionComplexCoefficient (X ∘ (chartAt ℂ q).symm) (chartAt ℂ q y) 0 / 2 +
    I * (immersionComplexCoefficient (X ∘ (chartAt ℂ q).symm) (chartAt ℂ q y) 1 / 2))

def spinChartGamma (X : Y → Fin 3 → ℝ) (q y : Y) : ℂ :=
  (1 / 2 : ℂ) * (immersionComplexCoefficient (X ∘ (chartAt ℂ q).symm) (chartAt ℂ q y) 2 / 2)

variable {X : Y → Fin 3 → ℝ} (hX : IsConformalSurfaceImmersion X)

include hX in
theorem spinChart_scale (q y : Y) (hy : y ∈ (chartAt ℂ q).source) :
    ∃ lam : ℂ, lam ≠ 0 ∧
      spinChartAlpha X q y = lam * spinAlphaVal X y ∧
      spinChartBeta X q y = lam * spinBetaVal X y ∧
      spinChartGamma X q y = lam * spinGammaVal X y := by
  let c := chartAt ℂ q
  let v : ℂ := (trivializationAt ℂ (TangentSpace 𝓘(ℂ)) q).symmL ℂ y (1 : ℂ)
  have ht : c y ∈ c.target := c.map_source hy
  have hcs : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) c.symm (c y) :=
    ((contMDiffOn_chart_symm (I := 𝓘(ℂ)) (n := ω) (x := q)) (c y) ht).contMDiffAt
      (c.open_target.mem_nhds ht) |>.mdifferentiableAt (by simp)
  have hc : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) c (c.symm (c y)) := by
    rw [c.left_inv hy]
    exact ((contMDiffOn_chart (I := 𝓘(ℂ)) (n := ω) (x := q)) y hy).contMDiffAt
      (c.open_source.mem_nhds hy) |>.mdifferentiableAt (by simp)
  have hv_eq : v = (show ℂ →L[ℂ] ℂ from mfderiv 𝓘(ℂ) 𝓘(ℂ) c.symm (c y)) (1 : ℂ) := by
    change (trivializationAt ℂ (TangentSpace 𝓘(ℂ)) q).symmL ℂ y (1 : ℂ) = _
    rw [TangentBundle.symmL_trivializationAt hy]
    simp only [mfld_simps, mfderivWithin_univ]
    rfl
  have hv_ne : v ≠ 0 := by
    intro h0
    have hcomp : mfderiv 𝓘(ℂ) 𝓘(ℂ) (c ∘ c.symm) (c y) =
        (mfderiv 𝓘(ℂ) 𝓘(ℂ) c (c.symm (c y))).comp (mfderiv 𝓘(ℂ) 𝓘(ℂ) c.symm (c y)) :=
      mfderiv_comp (c y) hc hcs
    have hid : mfderiv 𝓘(ℂ) 𝓘(ℂ) (c ∘ c.symm) (c y) = ContinuousLinearMap.id ℂ ℂ := by
      have hev : (c ∘ c.symm) =ᶠ[𝓝 (c y)] id := by
        filter_upwards [c.open_target.mem_nhds ht] with w hw
        exact c.right_inv hw
      rw [hev.mfderiv_eq, mfderiv_id]
      rfl
    have h1 := congrArg (fun f : ℂ →L[ℂ] ℂ => f (1 : ℂ)) (hid.symm.trans hcomp)
    simp only [ContinuousLinearMap.id_apply] at h1
    have hzero : (show ℂ →L[ℂ] ℂ from mfderiv 𝓘(ℂ) 𝓘(ℂ) c.symm (c y)) (1 : ℂ) = 0 :=
      hv_eq.symm.trans h0
    change (1 : ℂ) = (show ℂ →L[ℂ] ℂ from mfderiv 𝓘(ℂ) 𝓘(ℂ) c (c.symm (c y)))
      ((show ℂ →L[ℂ] ℂ from mfderiv 𝓘(ℂ) 𝓘(ℂ) c.symm (c y)) (1 : ℂ)) at h1
    rw [hzero, map_zero] at h1
    exact one_ne_zero h1
  have hev (j : Fin 3) :
      immersionComplexCoefficient (X ∘ (chartAt ℂ q).symm) (chartAt ℂ q y) j / 2 =
        v * (show ℂ →L[ℂ] ℂ from surfacePartialX X y j) 1 := by
    rw [← conformalSurfacePartialX_chart_coefficient hX q y hy j]
    change (show ℂ →L[ℂ] ℂ from surfacePartialX X y j) v =
      v * (show ℂ →L[ℂ] ℂ from surfacePartialX X y j) (1 : ℂ)
    have hsm := (show ℂ →L[ℂ] ℂ from surfacePartialX X y j).map_smul v (1 : ℂ)
    simpa only [smul_eq_mul, mul_one] using hsm
  refine ⟨v, hv_ne, ?_, ?_, ?_⟩
  · unfold spinChartAlpha spinAlphaVal spinAlphaForm
    rw [hev 0, hev 1]
    change _ = v * ((1 / 2 : ℂ) * ((show ℂ →L[ℂ] ℂ from surfacePartialX X y 0) 1 -
      I * (show ℂ →L[ℂ] ℂ from surfacePartialX X y 1) 1))
    ring
  · unfold spinChartBeta spinBetaVal spinBetaForm
    rw [hev 0, hev 1]
    change _ = v * ((-1 / 2 : ℂ) * ((show ℂ →L[ℂ] ℂ from surfacePartialX X y 0) 1 +
      I * (show ℂ →L[ℂ] ℂ from surfacePartialX X y 1) 1))
    ring
  · unfold spinChartGamma spinGammaVal spinGammaForm
    rw [hev 2]
    change _ = v * ((1 / 2 : ℂ) * (show ℂ →L[ℂ] ℂ from surfacePartialX X y 2) 1)
    ring

include hX in
theorem spinAlphaBeta_eq_gamma_sq (b : Y) :
    spinAlphaVal X b * spinBetaVal X b = spinGammaVal X b ^ 2 := by
  have hb : b ∈ (chartAt ℂ b).source := mem_chart_source ℂ b
  obtain ⟨lam, hlam, hA, hB, hC⟩ := spinChart_scale hX b b hb
  have hnull := immersionComplexCoefficient_null (hX.2 b (chartAt ℂ b b) ((chartAt ℂ b).map_source hb))
  unfold ComplexNull at hnull
  have hI2 : I ^ 2 = -1 := Complex.I_sq
  have hchart : spinChartAlpha X b b * spinChartBeta X b b = spinChartGamma X b b ^ 2 := by
    unfold spinChartAlpha spinChartBeta spinChartGamma
    linear_combination -(1 / 16 : ℂ) * hnull +
      (1 / 16 : ℂ) * immersionComplexCoefficient (X ∘ (chartAt ℂ b).symm) (chartAt ℂ b b) 1 ^ 2 * hI2
  rw [hA, hB, hC] at hchart
  have hmul : lam ^ 2 * (spinAlphaVal X b * spinBetaVal X b - spinGammaVal X b ^ 2) = 0 := by
    linear_combination hchart
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hlam))

include hX in
theorem spinAlpha_or_beta_ne_zero (b : Y) :
    spinAlphaVal X b ≠ 0 ∨ spinBetaVal X b ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨hA0, hB0⟩ := h
  have hC0 : spinGammaVal X b = 0 := by
    have hsq := spinAlphaBeta_eq_gamma_sq hX b
    rw [hA0, zero_mul] at hsq
    exact sq_eq_zero_iff.mp hsq.symm
  have hb : b ∈ (chartAt ℂ b).source := mem_chart_source ℂ b
  have ht : chartAt ℂ b b ∈ (chartAt ℂ b).target := (chartAt ℂ b).map_source hb
  obtain ⟨lam, _, hA, hB, hC⟩ := spinChart_scale hX b b hb
  rw [hA0, mul_zero] at hA
  rw [hB0, mul_zero] at hB
  rw [hC0, mul_zero] at hC
  have hreg := immersionComplexCoefficient_regular
    ((hX.1 b _ ht).1.differentiableAt (by simp)) (hX.1 b _ ht).2
  apply hreg
  funext j
  fin_cases j
  · change immersionComplexCoefficient (X ∘ (chartAt ℂ b).symm) (chartAt ℂ b b) 0 = 0
    unfold spinChartAlpha at hA
    unfold spinChartBeta at hB
    linear_combination 2 * hA - 2 * hB
  · change immersionComplexCoefficient (X ∘ (chartAt ℂ b).symm) (chartAt ℂ b b) 1 = 0
    unfold spinChartAlpha at hA
    unfold spinChartBeta at hB
    have hI2 : I ^ 2 = -1 := Complex.I_sq
    linear_combination (2 * I) * hA + (2 * I) * hB +
      immersionComplexCoefficient (X ∘ (chartAt ℂ b).symm) (chartAt ℂ b b) 1 * hI2
  · change immersionComplexCoefficient (X ∘ (chartAt ℂ b).symm) (chartAt ℂ b b) 2 = 0
    unfold spinChartGamma at hC
    linear_combination 4 * hC

include hX in
theorem spinChartAlpha_smooth (q : Y) :
    ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (spinChartAlpha X q) (chartAt ℂ q).source :=
  realSmooth_complex_mul contMDiffOn_const
    (realSmooth_complex_sub (conformalSurface_chart_coeff_smooth hX q 0)
      (realSmooth_complex_mul contMDiffOn_const (conformalSurface_chart_coeff_smooth hX q 1)))

include hX in
theorem spinChartBeta_smooth (q : Y) :
    ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (spinChartBeta X q) (chartAt ℂ q).source :=
  realSmooth_complex_mul contMDiffOn_const
    (realSmooth_complex_add (conformalSurface_chart_coeff_smooth hX q 0)
      (realSmooth_complex_mul contMDiffOn_const (conformalSurface_chart_coeff_smooth hX q 1)))

include hX in
theorem spinChartGamma_smooth (q : Y) :
    ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (spinChartGamma X q) (chartAt ℂ q).source :=
  realSmooth_complex_mul contMDiffOn_const (conformalSurface_chart_coeff_smooth hX q 2)

include hX in
theorem spinAlpha_open : IsOpen {b : Y | spinAlphaVal X b ≠ 0} := by
  rw [isOpen_iff_mem_nhds]
  intro q hq
  have hqs : q ∈ (chartAt ℂ q).source := mem_chart_source ℂ q
  obtain ⟨lam, hlam, hA, -, -⟩ := spinChart_scale hX q q hqs
  have hAq : spinChartAlpha X q q ≠ 0 := by rw [hA]; exact mul_ne_zero hlam hq
  have hcont : ContinuousAt (spinChartAlpha X q) q :=
    ((spinChartAlpha_smooth hX q q hqs).contMDiffAt ((chartAt ℂ q).open_source.mem_nhds hqs)).continuousAt
  filter_upwards [(chartAt ℂ q).open_source.mem_nhds hqs,
    hcont.eventually (isOpen_ne.mem_nhds hAq)] with y hy hyA
  obtain ⟨μ, _, hAy, -, -⟩ := spinChart_scale hX q y hy
  intro h0
  rw [h0, mul_zero] at hAy
  exact hyA hAy

include hX in
theorem spinBeta_open : IsOpen {b : Y | spinBetaVal X b ≠ 0} := by
  rw [isOpen_iff_mem_nhds]
  intro q hq
  have hqs : q ∈ (chartAt ℂ q).source := mem_chart_source ℂ q
  obtain ⟨lam, hlam, -, hB, -⟩ := spinChart_scale hX q q hqs
  have hBq : spinChartBeta X q q ≠ 0 := by rw [hB]; exact mul_ne_zero hlam hq
  have hcont : ContinuousAt (spinChartBeta X q) q :=
    ((spinChartBeta_smooth hX q q hqs).contMDiffAt ((chartAt ℂ q).open_source.mem_nhds hqs)).continuousAt
  filter_upwards [(chartAt ℂ q).open_source.mem_nhds hqs,
    hcont.eventually (isOpen_ne.mem_nhds hBq)] with y hy hyB
  obtain ⟨μ, _, -, hBy, -⟩ := spinChart_scale hX q y hy
  intro h0
  rw [h0, mul_zero] at hBy
  exact hyB hBy

include hX in
theorem spinRatio10_smoothOn :
    ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (spinRatio10 X) {b : Y | spinAlphaVal X b ≠ 0} := by
  intro q hq
  have hqs : q ∈ (chartAt ℂ q).source := mem_chart_source ℂ q
  obtain ⟨lam, hlam, hA, -, -⟩ := spinChart_scale hX q q hqs
  have hAq : spinChartAlpha X q q ≠ 0 := by rw [hA]; exact mul_ne_zero hlam hq
  have hsm : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞
      (fun y => spinChartGamma X q y / spinChartAlpha X q y) q :=
    realSmoothAt_complex_div
      ((spinChartGamma_smooth hX q q hqs).contMDiffAt ((chartAt ℂ q).open_source.mem_nhds hqs))
      ((spinChartAlpha_smooth hX q q hqs).contMDiffAt ((chartAt ℂ q).open_source.mem_nhds hqs)) hAq
  refine (hsm.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [(chartAt ℂ q).open_source.mem_nhds hqs,
    (spinAlpha_open hX).mem_nhds hq] with y hy _
  obtain ⟨μ, hμ, hAy, -, hCy⟩ := spinChart_scale hX q y hy
  unfold spinRatio10
  rw [hAy, hCy, mul_div_mul_left _ _ hμ]

include hX in
theorem spinRatio01_smoothOn :
    ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (spinRatio01 X) {b : Y | spinBetaVal X b ≠ 0} := by
  intro q hq
  have hqs : q ∈ (chartAt ℂ q).source := mem_chart_source ℂ q
  obtain ⟨lam, hlam, -, hB, -⟩ := spinChart_scale hX q q hqs
  have hBq : spinChartBeta X q q ≠ 0 := by rw [hB]; exact mul_ne_zero hlam hq
  have hsm : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞
      (fun y => spinChartGamma X q y / spinChartBeta X q y) q :=
    realSmoothAt_complex_div
      ((spinChartGamma_smooth hX q q hqs).contMDiffAt ((chartAt ℂ q).open_source.mem_nhds hqs))
      ((spinChartBeta_smooth hX q q hqs).contMDiffAt ((chartAt ℂ q).open_source.mem_nhds hqs)) hBq
  refine (hsm.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [(chartAt ℂ q).open_source.mem_nhds hqs,
    (spinBeta_open hX).mem_nhds hq] with y hy _
  obtain ⟨μ, hμ, -, hBy, hCy⟩ := spinChart_scale hX q y hy
  unfold spinRatio01
  rw [hBy, hCy, mul_div_mul_left _ _ hμ]

include hX in
theorem spinRatio_mul_eq_one {b : Y} (hA : spinAlphaVal X b ≠ 0) (hB : spinBetaVal X b ≠ 0) :
    spinRatio10 X b * spinRatio01 X b = 1 := by
  unfold spinRatio10 spinRatio01
  rw [div_mul_div_comm, ← pow_two, ← spinAlphaBeta_eq_gamma_sq hX b,
    div_self (mul_ne_zero hA hB)]

end NullComponents

section BundleConstruction

variable (X : Y → Fin 3 → ℝ) (hX : IsConformalSurfaceImmersion X)

def inducedSpinTransition (i j : Fin 2) (b : Y) : ℂ →L[ℂ] ℂ :=
  if i = j then ContinuousLinearMap.id ℂ ℂ
  else if i = 0 then spinRatio01 X b • ContinuousLinearMap.id ℂ ℂ
  else spinRatio10 X b • ContinuousLinearMap.id ℂ ℂ

/-- The canonical 2-chart smooth complex line bundle `𝓢_X` of a conformal immersion
`X : Y → ℝ³` on any Riemann surface `Y`. -/
def inducedSpinBundleCore : VectorBundleCore ℂ Y ℂ (Fin 2) where
  baseSet i := if i = 0 then {b : Y | spinAlphaVal X b ≠ 0} else {b : Y | spinBetaVal X b ≠ 0}
  isOpen_baseSet i := by
    fin_cases i
    · simpa using spinAlpha_open hX
    · simpa using spinBeta_open hX
  indexAt b := by
    classical
    exact if spinAlphaVal X b ≠ 0 then 0 else 1
  mem_baseSet_at b := by
    classical
    by_cases hA : spinAlphaVal X b ≠ 0
    · simp [hA]
    · have hB := (spinAlpha_or_beta_ne_zero hX b).resolve_left hA
      simp [hA, hB]
  coordChange := inducedSpinTransition X
  coordChange_self i b _ v := by simp [inducedSpinTransition]
  continuousOn_coordChange i j := by
    have hsm01 := (spinRatio01_smoothOn hX).continuousOn
    have hsm10 := (spinRatio10_smoothOn hX).continuousOn
    fin_cases i <;> fin_cases j
    · change ContinuousOn (fun _ => ContinuousLinearMap.id ℂ ℂ) _
      exact continuousOn_const
    · change ContinuousOn (fun b => spinRatio01 X b • ContinuousLinearMap.id ℂ ℂ)
        ({b : Y | spinAlphaVal X b ≠ 0} ∩ {b : Y | spinBetaVal X b ≠ 0})
      exact (hsm01.mono inter_subset_right).smul continuousOn_const
    · change ContinuousOn (fun b => spinRatio10 X b • ContinuousLinearMap.id ℂ ℂ)
        ({b : Y | spinBetaVal X b ≠ 0} ∩ {b : Y | spinAlphaVal X b ≠ 0})
      exact (hsm10.mono inter_subset_right).smul continuousOn_const
    · change ContinuousOn (fun _ => ContinuousLinearMap.id ℂ ℂ) _
      exact continuousOn_const
  coordChange_comp i j k b hb v := by
    have hmul : spinAlphaVal X b ≠ 0 → spinBetaVal X b ≠ 0 →
        spinRatio10 X b * spinRatio01 X b = 1 :=
      fun hA hB => spinRatio_mul_eq_one hX hA hB
    fin_cases i <;> fin_cases j <;> fin_cases k
    · simp [inducedSpinTransition]
    · simp [inducedSpinTransition]
    · change spinRatio10 X b * (spinRatio01 X b * v) = v
      have hA : spinAlphaVal X b ≠ 0 := by simpa using hb.1.1
      have hB : spinBetaVal X b ≠ 0 := by simpa using hb.1.2
      rw [← mul_assoc, hmul hA hB, one_mul]
    · simp [inducedSpinTransition]
    · simp [inducedSpinTransition]
    · change spinRatio01 X b * (spinRatio10 X b * v) = v
      have hB : spinBetaVal X b ≠ 0 := by simpa using hb.1.1
      have hA : spinAlphaVal X b ≠ 0 := by simpa using hb.1.2
      rw [← mul_assoc, mul_comm (spinRatio01 X b), hmul hA hB, one_mul]
    · simp [inducedSpinTransition]
    · simp [inducedSpinTransition]

abbrev InducedSpinFiber : Y → Type := (inducedSpinBundleCore X hX).Fiber

instance inducedSpin_module_real (b : Y) : Module ℝ (InducedSpinFiber X hX b) :=
  inferInstanceAs (Module ℝ ℂ)

instance inducedSpin_isScalarTower_real (b : Y) : IsScalarTower ℝ ℂ (InducedSpinFiber X hX b) :=
  inferInstanceAs (IsScalarTower ℝ ℂ ℂ)

instance inducedSpin_vectorBundle_real : VectorBundle ℝ ℂ (InducedSpinFiber X hX) :=
  complexVectorBundleRealGeneral ℂ (InducedSpinFiber X hX)

instance inducedSpin_contMDiffVectorBundle_real :
    ContMDiffVectorBundle ∞ ℂ (InducedSpinFiber X hX) 𝓘(ℝ,ℂ) := by
  let Z := inducedSpinBundleCore X hX
  have hclm : ContDiff ℝ ∞ (fun c : ℂ => (c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) := by
    have hmul : ContDiff ℝ ∞ (fun c : ℂ => c • ContinuousLinearMap.id ℂ ℂ) :=
      ((contDiff_id (𝕜 := ℂ)).smul
        (contDiff_const (c := ContinuousLinearMap.id ℂ ℂ))).restrict_scalars ℝ
    have hres : ContDiff ℝ ∞ (fun f : ℂ →L[ℂ] ℂ => f.restrictScalars ℝ) :=
      (ContinuousLinearMap.restrictScalarsL ℂ ℂ ℂ ℝ ℝ).contDiff
    exact hres.comp hmul
  have hcoord (i j : Fin 2) :
      ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ, ℂ →L[ℝ] ℂ) ∞
        (fun b => (Z.coordChange i j b).restrictScalars ℝ) (Z.baseSet i ∩ Z.baseSet j) := by
    fin_cases i <;> fin_cases j
    · change ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ, ℂ →L[ℝ] ℂ) ∞
        (fun _ => (ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) _
      exact contMDiffOn_const
    · change ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ, ℂ →L[ℝ] ℂ) ∞
        (fun b => (spinRatio01 X b • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ)
        ({b : Y | spinAlphaVal X b ≠ 0} ∩ {b : Y | spinBetaVal X b ≠ 0})
      exact hclm.contMDiff.comp_contMDiffOn ((spinRatio01_smoothOn hX).mono inter_subset_right)
    · change ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ, ℂ →L[ℝ] ℂ) ∞
        (fun b => (spinRatio10 X b • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ)
        ({b : Y | spinBetaVal X b ≠ 0} ∩ {b : Y | spinAlphaVal X b ≠ 0})
      exact hclm.contMDiff.comp_contMDiffOn ((spinRatio10_smoothOn hX).mono inter_subset_right)
    · change ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ, ℂ →L[ℝ] ℂ) ∞
        (fun _ => (ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) _
      exact contMDiffOn_const
  constructor
  intro e e' he he'
  obtain ⟨i, rfl⟩ := he
  obtain ⟨j, rfl⟩ := he'
  let := complexTrivializationRealLinearGeneral ℂ (InducedSpinFiber X hX) (Z.localTriv i)
  let := complexTrivializationRealLinearGeneral ℂ (InducedSpinFiber X hX) (Z.localTriv j)
  refine (hcoord i j).congr fun b hb => ?_
  ext v
  change ((Z.localTriv i).coordChangeL ℝ (Z.localTriv j) b) v = Z.coordChange i j b v
  rw [Trivialization.coordChangeL_apply _ _ hb v]
  change Z.coordChange (Z.indexAt b) j b ((Z.localTriv i).symm b v) = Z.coordChange i j b v
  rw [Z.localTriv_symm_apply i hb.1]
  exact Z.coordChange_comp i (Z.indexAt b) j b ⟨⟨hb.1, Z.mem_baseSet_at b⟩, hb.2⟩ v

/-- The canonical quadratic map `μ_X : 𝓢_X → K_Y`. -/
def inducedSpinSquareFiber (b : Y) (v : InducedSpinFiber X hX b) : SurfaceCanonicalFiber b :=
  open Classical in
  let w : ℂ := v
  if spinAlphaVal X b ≠ 0 then w ^ 2 • spinAlphaForm X b
  else w ^ 2 • spinBetaForm X b

theorem inducedSpinSquareFiber_of_alpha {b : Y} (hA : spinAlphaVal X b ≠ 0)
    (v : InducedSpinFiber X hX b) :
    inducedSpinSquareFiber X hX b v = (show ℂ from v) ^ 2 • spinAlphaForm X b := by
  unfold inducedSpinSquareFiber
  exact ite_eq_left_iff.mpr fun h => False.elim (h hA)

theorem inducedSpinSquareFiber_of_not_alpha {b : Y} (hA : ¬ spinAlphaVal X b ≠ 0)
    (v : InducedSpinFiber X hX b) :
    inducedSpinSquareFiber X hX b v = (show ℂ from v) ^ 2 • spinBetaForm X b := by
  unfold inducedSpinSquareFiber
  exact ite_eq_right_iff.mpr fun h => False.elim (hA h)

def inducedSpinSquare (v : Bundle.TotalSpace ℂ (InducedSpinFiber X hX)) :
    SurfaceCotangentTotal (Y := Y) :=
  ⟨v.1, inducedSpinSquareFiber X hX v.1 v.2⟩

/-- The two canonical global smooth sections `ς₁, ς₂` of `𝓢_X` lifting `∂X`. -/
def inducedSpinSection (i : Fin 2) (b : Y) : InducedSpinFiber X hX b :=
  open Classical in
  match i with
  | 0 => if spinAlphaVal X b ≠ 0 then (1 : ℂ) else (0 : ℂ)
  | 1 => if spinAlphaVal X b ≠ 0 then spinRatio10 X b else (1 : ℂ)

theorem inducedSpinSection_zero_of_alpha {b : Y} (hA : spinAlphaVal X b ≠ 0) :
    (show ℂ from inducedSpinSection X hX 0 b) = 1 := by
  unfold inducedSpinSection
  exact ite_eq_left_iff.mpr fun h => False.elim (h hA)

theorem inducedSpinSection_zero_of_not_alpha {b : Y} (hA : ¬ spinAlphaVal X b ≠ 0) :
    (show ℂ from inducedSpinSection X hX 0 b) = 0 := by
  unfold inducedSpinSection
  exact ite_eq_right_iff.mpr fun h => False.elim (hA h)

theorem inducedSpinSection_one_of_alpha {b : Y} (hA : spinAlphaVal X b ≠ 0) :
    (show ℂ from inducedSpinSection X hX 1 b) = spinRatio10 X b := by
  unfold inducedSpinSection
  exact ite_eq_left_iff.mpr fun h => False.elim (h hA)

theorem inducedSpinSection_one_of_not_alpha {b : Y} (hA : ¬ spinAlphaVal X b ≠ 0) :
    (show ℂ from inducedSpinSection X hX 1 b) = 1 := by
  unfold inducedSpinSection
  exact ite_eq_right_iff.mpr fun h => False.elim (hA h)

theorem inducedSpin_indexAt_zero {b : Y} (hA : spinAlphaVal X b ≠ 0) :
    (inducedSpinBundleCore X hX).indexAt b = 0 := by
  unfold inducedSpinBundleCore
  exact ite_eq_left_iff.mpr fun h => False.elim (h hA)

theorem inducedSpin_indexAt_one {b : Y} (hA : ¬ spinAlphaVal X b ≠ 0) :
    (inducedSpinBundleCore X hX).indexAt b = 1 := by
  unfold inducedSpinBundleCore
  exact ite_eq_right_iff.mpr fun h => False.elim (hA h)

theorem inducedSpinSquare_in_triv0 {b : Y} (hA : spinAlphaVal X b ≠ 0)
    (v : InducedSpinFiber X hX b) :
    inducedSpinSquareFiber X hX b v =
      (((inducedSpinBundleCore X hX).localTriv 0 ⟨b, v⟩).2) ^ 2 • spinAlphaForm X b := by
  have hi := inducedSpin_indexAt_zero X hX hA
  have htriv : ((inducedSpinBundleCore X hX).localTriv 0 ⟨b, v⟩).2 = (show ℂ from v) := by
    change (inducedSpinBundleCore X hX).coordChange ((inducedSpinBundleCore X hX).indexAt b) 0 b v = v
    rw [hi]
    rfl
  rw [htriv, inducedSpinSquareFiber_of_alpha X hX hA v]

theorem inducedSpinSquare_in_triv1 {b : Y} (hB : spinBetaVal X b ≠ 0)
    (v : InducedSpinFiber X hX b) :
    inducedSpinSquareFiber X hX b v =
      (((inducedSpinBundleCore X hX).localTriv 1 ⟨b, v⟩).2) ^ 2 • spinBetaForm X b := by
  let w : ℂ := v
  by_cases hA : spinAlphaVal X b ≠ 0
  · have hi := inducedSpin_indexAt_zero X hX hA
    have htriv : ((inducedSpinBundleCore X hX).localTriv 1 ⟨b, v⟩).2 = spinRatio01 X b * w := by
      change (inducedSpinBundleCore X hX).coordChange ((inducedSpinBundleCore X hX).indexAt b) 1 b v = _
      rw [hi]
      rfl
    rw [htriv, inducedSpinSquareFiber_of_alpha X hX hA v]
    apply complex_covector_eq_of_unit
    change w ^ 2 * spinAlphaVal X b = (spinRatio01 X b * w) ^ 2 * spinBetaVal X b
    unfold spinRatio01
    have hsq := spinAlphaBeta_eq_gamma_sq hX b
    field_simp [hB]
    linear_combination w ^ 2 * hsq
  · have hi := inducedSpin_indexAt_one X hX hA
    have htriv : ((inducedSpinBundleCore X hX).localTriv 1 ⟨b, v⟩).2 = w := by
      change (inducedSpinBundleCore X hX).coordChange ((inducedSpinBundleCore X hX).indexAt b) 1 b v = w
      rw [hi]
      rfl
    rw [htriv, inducedSpinSquareFiber_of_not_alpha X hX hA v]

theorem inducedSpinSection_smooth (i : Fin 2) :
    ContMDiff 𝓘(ℝ,ℂ) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞
      (fun b => (⟨b, inducedSpinSection X hX i b⟩ : Bundle.TotalSpace ℂ (InducedSpinFiber X hX))) := by
  intro q
  by_cases hA : spinAlphaVal X q ≠ 0
  · have hidx := inducedSpin_indexAt_zero X hX hA
    rw [Bundle.contMDiffAt_totalSpace]
    refine ⟨contMDiffAt_id, ?_⟩
    have hopen : {b : Y | spinAlphaVal X b ≠ 0} ∈ 𝓝 q := (spinAlpha_open hX).mem_nhds hA
    fin_cases i
    · apply (contMDiffAt_const (c := (1 : ℂ))).congr_of_eventuallyEq
      filter_upwards [hopen] with b hb
      change ((inducedSpinBundleCore X hX).localTriv ((inducedSpinBundleCore X hX).indexAt q)
        ⟨b, inducedSpinSection X hX 0 b⟩).2 = 1
      rw [hidx]
      change (inducedSpinBundleCore X hX).coordChange ((inducedSpinBundleCore X hX).indexAt b) 0 b
        (inducedSpinSection X hX 0 b) = 1
      rw [inducedSpin_indexAt_zero X hX hb]
      exact inducedSpinSection_zero_of_alpha X hX hb
    · have h10 : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (spinRatio10 X) q :=
        (spinRatio10_smoothOn hX q hA).contMDiffAt hopen
      apply h10.congr_of_eventuallyEq
      filter_upwards [hopen] with b hb
      change ((inducedSpinBundleCore X hX).localTriv ((inducedSpinBundleCore X hX).indexAt q)
        ⟨b, inducedSpinSection X hX 1 b⟩).2 = spinRatio10 X b
      rw [hidx]
      change (inducedSpinBundleCore X hX).coordChange ((inducedSpinBundleCore X hX).indexAt b) 0 b
        (inducedSpinSection X hX 1 b) = spinRatio10 X b
      rw [inducedSpin_indexAt_zero X hX hb]
      exact inducedSpinSection_one_of_alpha X hX hb
  · have hB : spinBetaVal X q ≠ 0 := (spinAlpha_or_beta_ne_zero hX q).resolve_left hA
    have hidx := inducedSpin_indexAt_one X hX hA
    rw [Bundle.contMDiffAt_totalSpace]
    refine ⟨contMDiffAt_id, ?_⟩
    have hopen : {b : Y | spinBetaVal X b ≠ 0} ∈ 𝓝 q := (spinBeta_open hX).mem_nhds hB
    fin_cases i
    · have h01 : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (spinRatio01 X) q :=
        (spinRatio01_smoothOn hX q hB).contMDiffAt hopen
      apply h01.congr_of_eventuallyEq
      filter_upwards [hopen] with b hb
      change ((inducedSpinBundleCore X hX).localTriv ((inducedSpinBundleCore X hX).indexAt q)
        ⟨b, inducedSpinSection X hX 0 b⟩).2 = spinRatio01 X b
      rw [hidx]
      change (inducedSpinBundleCore X hX).coordChange ((inducedSpinBundleCore X hX).indexAt b) 1 b
        (inducedSpinSection X hX 0 b) = spinRatio01 X b
      by_cases hbA : spinAlphaVal X b ≠ 0
      · rw [inducedSpin_indexAt_zero X hX hbA]
        change spinRatio01 X b * (show ℂ from inducedSpinSection X hX 0 b) = spinRatio01 X b
        rw [inducedSpinSection_zero_of_alpha X hX hbA, mul_one]
      · rw [inducedSpin_indexAt_one X hX hbA]
        change (show ℂ from inducedSpinSection X hX 0 b) = spinRatio01 X b
        rw [inducedSpinSection_zero_of_not_alpha X hX hbA]
        have hC0 : spinGammaVal X b = 0 := by
          have hsq := spinAlphaBeta_eq_gamma_sq hX b
          rw [not_not.mp hbA, zero_mul] at hsq
          exact sq_eq_zero_iff.mp hsq.symm
        unfold spinRatio01
        rw [hC0, zero_div]
    · apply (contMDiffAt_const (c := (1 : ℂ))).congr_of_eventuallyEq
      filter_upwards [hopen] with b hb
      change ((inducedSpinBundleCore X hX).localTriv ((inducedSpinBundleCore X hX).indexAt q)
        ⟨b, inducedSpinSection X hX 1 b⟩).2 = 1
      rw [hidx]
      change (inducedSpinBundleCore X hX).coordChange ((inducedSpinBundleCore X hX).indexAt b) 1 b
        (inducedSpinSection X hX 1 b) = 1
      by_cases hbA : spinAlphaVal X b ≠ 0
      · rw [inducedSpin_indexAt_zero X hX hbA]
        change spinRatio01 X b * (show ℂ from inducedSpinSection X hX 1 b) = 1
        rw [inducedSpinSection_one_of_alpha X hX hbA, mul_comm, spinRatio_mul_eq_one hX hbA hb]
      · rw [inducedSpin_indexAt_one X hX hbA]
        exact inducedSpinSection_one_of_not_alpha X hX hbA

theorem inducedSpinSquare_isSurfaceSpinSquare :
    IsSurfaceSpinSquare (InducedSpinFiber X hX) (inducedSpinSquare X hX) := by
  refine ⟨fun _ => rfl, ?_, ?_, ?_⟩
  · intro b a v
    let w : ℂ := v
    change inducedSpinSquareFiber X hX b (a • v) = a ^ 2 • inducedSpinSquareFiber X hX b v
    by_cases hA : spinAlphaVal X b ≠ 0
    · rw [inducedSpinSquareFiber_of_alpha X hX hA, inducedSpinSquareFiber_of_alpha X hX hA]
      apply complex_covector_eq_of_unit
      change (a * w) ^ 2 * spinAlphaVal X b = a ^ 2 * (w ^ 2 * spinAlphaVal X b)
      ring
    · rw [inducedSpinSquareFiber_of_not_alpha X hX hA, inducedSpinSquareFiber_of_not_alpha X hX hA]
      apply complex_covector_eq_of_unit
      change (a * w) ^ 2 * spinBetaVal X b = a ^ 2 * (w ^ 2 * spinBetaVal X b)
      ring
  · rintro ⟨b, η⟩
    by_cases hA : spinAlphaVal X b ≠ 0
    · obtain ⟨w, hw⟩ := complex_exists_square ((show ℂ →L[ℂ] ℂ from η) 1 / spinAlphaVal X b)
      let v0 : InducedSpinFiber X hX b := w
      refine ⟨⟨b, v0⟩, Bundle.TotalSpace.ext rfl (heq_of_eq ?_)⟩
      change inducedSpinSquareFiber X hX b v0 = η
      rw [inducedSpinSquareFiber_of_alpha X hX hA v0]
      apply complex_covector_eq_of_unit
      change w ^ 2 * spinAlphaVal X b = (show ℂ →L[ℂ] ℂ from η) 1
      rw [hw, div_mul_cancel₀ _ hA]
    · have hB := (spinAlpha_or_beta_ne_zero hX b).resolve_left hA
      obtain ⟨w, hw⟩ := complex_exists_square ((show ℂ →L[ℂ] ℂ from η) 1 / spinBetaVal X b)
      let v0 : InducedSpinFiber X hX b := w
      refine ⟨⟨b, v0⟩, Bundle.TotalSpace.ext rfl (heq_of_eq ?_)⟩
      change inducedSpinSquareFiber X hX b v0 = η
      rw [inducedSpinSquareFiber_of_not_alpha X hX hA v0]
      apply complex_covector_eq_of_unit
      change w ^ 2 * spinBetaVal X b = (show ℂ →L[ℂ] ℂ from η) 1
      rw [hw, div_mul_cancel₀ _ hB]
  · intro v
    let q := v.1
    rw [Bundle.contMDiffAt_totalSpace]
    refine ⟨(Bundle.contMDiff_proj _).contMDiffAt, ?_⟩
    let c := chartAt ℂ q
    have hqs : q ∈ c.source := mem_chart_source ℂ q
    have hcoord : ContMDiffAt (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) 𝓘(ℝ,ℂ) ∞
        (fun w : Bundle.TotalSpace ℂ (InducedSpinFiber X hX) =>
          (trivializationAt ℂ (InducedSpinFiber X hX) q w).2) v :=
      (Bundle.contMDiffAt_totalSpace.mp
        (contMDiffAt_id : ContMDiffAt (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞ id v)).2
    have hproj : ContMDiffAt (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) 𝓘(ℝ,ℂ) ∞
        (fun w : Bundle.TotalSpace ℂ (InducedSpinFiber X hX) => w.1) v :=
      (Bundle.contMDiff_proj _).contMDiffAt
    have hsqCoord : ContMDiffAt (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) 𝓘(ℝ,ℂ) ∞
        (fun w : Bundle.TotalSpace ℂ (InducedSpinFiber X hX) =>
          (trivializationAt ℂ (InducedSpinFiber X hX) q w).2 ^ 2) v := by
      simpa only [pow_two] using realSmoothAt_complex_mul hcoord hcoord
    have hclm_eq (w : Bundle.TotalSpace ℂ (InducedSpinFiber X hX)) (hw : w.1 ∈ c.source) :
        (trivializationAt (ℂ →L[ℂ] ℂ)
          (fun b : Y => TangentSpace 𝓘(ℂ) b →L[ℂ] Bundle.Trivial Y ℂ b) q
          (inducedSpinSquare X hX w)).2 =
        complexCovectorCoefficientEquiv.symm
          ((inducedSpinSquareFiber X hX w.1 w.2)
            ((trivializationAt ℂ (TangentSpace 𝓘(ℂ)) q).symmL ℂ w.1 (1 : ℂ))) := by
      apply complexCovectorCoefficientEquiv.injective
      simp only [ContinuousLinearEquiv.apply_symm_apply]
      change (ContinuousLinearMap.inCoordinates ℂ (TangentSpace (M := Y) 𝓘(ℂ))
        ℂ (Bundle.Trivial Y ℂ) q w.1 q w.1 (inducedSpinSquareFiber X hX w.1 w.2)) (1 : ℂ) = _
      simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply]
      change (Bundle.Trivial.trivialization Y ℂ).continuousLinearMapAt ℂ w.1
        ((inducedSpinSquareFiber X hX w.1 w.2)
          ((trivializationAt ℂ (TangentSpace 𝓘(ℂ)) q).symmL ℂ w.1 (1 : ℂ))) = _
      rw [Bundle.Trivial.continuousLinearMapAt_trivialization]
      rfl
    by_cases hA : spinAlphaVal X q ≠ 0
    · have hidx := inducedSpin_indexAt_zero X hX hA
      have hA_sm : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (spinChartAlpha X q) q :=
        (spinChartAlpha_smooth hX q q hqs).contMDiffAt (c.open_source.mem_nhds hqs)
      have hA_comp : ContMDiffAt (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) 𝓘(ℝ,ℂ) ∞
          (fun w : Bundle.TotalSpace ℂ (InducedSpinFiber X hX) => spinChartAlpha X q w.1) v :=
        ContMDiffAt.comp (g := spinChartAlpha X q)
          (f := fun w : Bundle.TotalSpace ℂ (InducedSpinFiber X hX) => w.1) v hA_sm hproj
      have hprod : ContMDiffAt (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) 𝓘(ℝ,ℂ) ∞
          (fun w : Bundle.TotalSpace ℂ (InducedSpinFiber X hX) =>
            (trivializationAt ℂ (InducedSpinFiber X hX) q w).2 ^ 2 * spinChartAlpha X q w.1) v :=
        realSmoothAt_complex_mul hsqCoord hA_comp
      have hE := ((complexCovectorCoefficientEquiv.symm.toContinuousLinearMap.restrictScalars ℝ).contDiff.contMDiff.contMDiffAt).comp v hprod
      apply hE.congr_of_eventuallyEq
      filter_upwards [hproj.continuousAt.eventually
        (inter_mem (c.open_source.mem_nhds hqs) ((spinAlpha_open hX).mem_nhds hA))] with w hw
      change (trivializationAt (ℂ →L[ℂ] ℂ)
        (fun b : Y => TangentSpace 𝓘(ℂ) b →L[ℂ] Bundle.Trivial Y ℂ b) q
        (inducedSpinSquare X hX w)).2 = _
      rw [hclm_eq w hw.1]
      change complexCovectorCoefficientEquiv.symm _ =
        complexCovectorCoefficientEquiv.symm _
      congr 1
      have hsq := inducedSpinSquare_in_triv0 X hX hw.2 w.2
      rw [hsq]
      have hte : ((inducedSpinBundleCore X hX).localTriv 0 w).2 =
          (trivializationAt ℂ (InducedSpinFiber X hX) q w).2 := by
        change ((inducedSpinBundleCore X hX).localTriv 0 w).2 =
          ((inducedSpinBundleCore X hX).localTriv ((inducedSpinBundleCore X hX).indexAt q) w).2
        rw [hidx]
      rw [hte]
      change (trivializationAt ℂ (InducedSpinFiber X hX) q w).2 ^ 2 *
        (spinAlphaForm X w.1 ((trivializationAt ℂ (TangentSpace 𝓘(ℂ)) q).symmL ℂ w.1 (1 : ℂ))) =
        (trivializationAt ℂ (InducedSpinFiber X hX) q w).2 ^ 2 * spinChartAlpha X q w.1
      congr 1
      unfold spinAlphaForm spinChartAlpha
      simp only [FunLike.coe_smul, sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [conformalSurfacePartialX_chart_coefficient hX q w.1 hw.1 0,
        conformalSurfacePartialX_chart_coefficient hX q w.1 hw.1 1]
    · have hB := (spinAlpha_or_beta_ne_zero hX q).resolve_left hA
      have hidx := inducedSpin_indexAt_one X hX hA
      have hB_sm : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (spinChartBeta X q) q :=
        (spinChartBeta_smooth hX q q hqs).contMDiffAt (c.open_source.mem_nhds hqs)
      have hB_comp : ContMDiffAt (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) 𝓘(ℝ,ℂ) ∞
          (fun w : Bundle.TotalSpace ℂ (InducedSpinFiber X hX) => spinChartBeta X q w.1) v :=
        ContMDiffAt.comp (g := spinChartBeta X q)
          (f := fun w : Bundle.TotalSpace ℂ (InducedSpinFiber X hX) => w.1) v hB_sm hproj
      have hprod : ContMDiffAt (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) 𝓘(ℝ,ℂ) ∞
          (fun w : Bundle.TotalSpace ℂ (InducedSpinFiber X hX) =>
            (trivializationAt ℂ (InducedSpinFiber X hX) q w).2 ^ 2 * spinChartBeta X q w.1) v :=
        realSmoothAt_complex_mul hsqCoord hB_comp
      have hE := ((complexCovectorCoefficientEquiv.symm.toContinuousLinearMap.restrictScalars ℝ).contDiff.contMDiff.contMDiffAt).comp v hprod
      apply hE.congr_of_eventuallyEq
      filter_upwards [hproj.continuousAt.eventually
        (inter_mem (c.open_source.mem_nhds hqs) ((spinBeta_open hX).mem_nhds hB))] with w hw
      change (trivializationAt (ℂ →L[ℂ] ℂ)
        (fun b : Y => TangentSpace 𝓘(ℂ) b →L[ℂ] Bundle.Trivial Y ℂ b) q
        (inducedSpinSquare X hX w)).2 = _
      rw [hclm_eq w hw.1]
      change complexCovectorCoefficientEquiv.symm _ =
        complexCovectorCoefficientEquiv.symm _
      congr 1
      have hsq := inducedSpinSquare_in_triv1 X hX hw.2 w.2
      rw [hsq]
      have hte : ((inducedSpinBundleCore X hX).localTriv 1 w).2 =
          (trivializationAt ℂ (InducedSpinFiber X hX) q w).2 := by
        change ((inducedSpinBundleCore X hX).localTriv 1 w).2 =
          ((inducedSpinBundleCore X hX).localTriv ((inducedSpinBundleCore X hX).indexAt q) w).2
        rw [hidx]
      rw [hte]
      change (trivializationAt ℂ (InducedSpinFiber X hX) q w).2 ^ 2 *
        (spinBetaForm X w.1 ((trivializationAt ℂ (TangentSpace 𝓘(ℂ)) q).symmL ℂ w.1 (1 : ℂ))) =
        (trivializationAt ℂ (InducedSpinFiber X hX) q w).2 ^ 2 * spinChartBeta X q w.1
      congr 1
      unfold spinBetaForm spinChartBeta
      simp only [FunLike.coe_smul, add_apply, Pi.smul_apply, smul_eq_mul]
      rw [conformalSurfacePartialX_chart_coefficient hX q w.1 hw.1 0,
        conformalSurfacePartialX_chart_coefficient hX q w.1 hw.1 1]

theorem inducedSpinSection_lifts_partialX (b : Y) :
    cotangentPairForm (InducedSpinFiber X hX) (inducedSpinSquareFiber X hX) b
      (fun i => inducedSpinSection X hX i b) = surfacePartialX X b := by
  have hsq := spinAlphaBeta_eq_gamma_sq hX b
  let x0 : ℂ := (show ℂ →L[ℂ] ℂ from surfacePartialX X b 0) 1
  let x1 : ℂ := (show ℂ →L[ℂ] ℂ from surfacePartialX X b 1) 1
  let x2 : ℂ := (show ℂ →L[ℂ] ℂ from surfacePartialX X b 2) 1
  have hAval : spinAlphaVal X b = (1 / 2 : ℂ) * (x0 - I * x1) := rfl
  have hBval : spinBetaVal X b = (-1 / 2 : ℂ) * (x0 + I * x1) := rfl
  have hCval : spinGammaVal X b = (1 / 2 : ℂ) * x2 := rfl
  funext j
  apply complex_covector_eq_of_unit
  by_cases hA : spinAlphaVal X b ≠ 0
  · have hs0 := inducedSpinSection_zero_of_alpha X hX hA
    have hs1 := inducedSpinSection_one_of_alpha X hX hA
    fin_cases j
    · change (show ℂ →L[ℂ] ℂ from inducedSpinSquareFiber X hX b (inducedSpinSection X hX 0 b)) 1 -
        (show ℂ →L[ℂ] ℂ from inducedSpinSquareFiber X hX b (inducedSpinSection X hX 1 b)) 1 = x0
      rw [inducedSpinSquareFiber_of_alpha X hX hA, inducedSpinSquareFiber_of_alpha X hX hA]
      change (show ℂ from inducedSpinSection X hX 0 b) ^ 2 * spinAlphaVal X b -
        (show ℂ from inducedSpinSection X hX 1 b) ^ 2 * spinAlphaVal X b = x0
      rw [hs0, hs1]
      have hB : (spinRatio10 X b) ^ 2 * spinAlphaVal X b = spinBetaVal X b := by
        unfold spinRatio10; field_simp [hA]; linear_combination hsq.symm
      rw [one_pow, one_mul, hB, hAval, hBval]
      ring
    · change I * ((show ℂ →L[ℂ] ℂ from inducedSpinSquareFiber X hX b (inducedSpinSection X hX 0 b)) 1 +
        (show ℂ →L[ℂ] ℂ from inducedSpinSquareFiber X hX b (inducedSpinSection X hX 1 b)) 1) = x1
      rw [inducedSpinSquareFiber_of_alpha X hX hA, inducedSpinSquareFiber_of_alpha X hX hA]
      change I * ((show ℂ from inducedSpinSection X hX 0 b) ^ 2 * spinAlphaVal X b +
        (show ℂ from inducedSpinSection X hX 1 b) ^ 2 * spinAlphaVal X b) = x1
      rw [hs0, hs1]
      have hB : (spinRatio10 X b) ^ 2 * spinAlphaVal X b = spinBetaVal X b := by
        unfold spinRatio10; field_simp [hA]; linear_combination hsq.symm
      rw [one_pow, one_mul, hB, hAval, hBval]
      have hI2 : I ^ 2 = -1 := Complex.I_sq
      linear_combination -x1 * hI2
    · change (1 / 2 : ℂ) *
        ((show ℂ →L[ℂ] ℂ from inducedSpinSquareFiber X hX b
            (inducedSpinSection X hX 0 b + inducedSpinSection X hX 1 b)) 1 -
         (show ℂ →L[ℂ] ℂ from inducedSpinSquareFiber X hX b
            (inducedSpinSection X hX 0 b - inducedSpinSection X hX 1 b)) 1) = x2
      rw [inducedSpinSquareFiber_of_alpha X hX hA, inducedSpinSquareFiber_of_alpha X hX hA]
      change (1 / 2 : ℂ) *
        (((show ℂ from inducedSpinSection X hX 0 b) + (show ℂ from inducedSpinSection X hX 1 b)) ^ 2 *
            spinAlphaVal X b -
         ((show ℂ from inducedSpinSection X hX 0 b) - (show ℂ from inducedSpinSection X hX 1 b)) ^ 2 *
            spinAlphaVal X b) = x2
      rw [hs0, hs1]
      have hC : 2 * spinRatio10 X b * spinAlphaVal X b = 2 * spinGammaVal X b := by
        unfold spinRatio10; field_simp [hA]
      have hstep : (1 / 2 : ℂ) * ((1 + spinRatio10 X b) ^ 2 * spinAlphaVal X b -
          (1 - spinRatio10 X b) ^ 2 * spinAlphaVal X b) = 2 * spinRatio10 X b * spinAlphaVal X b := by
        ring
      rw [hstep, hC, hCval]
      ring
  · have hA0 : spinAlphaVal X b = 0 := not_not.mp hA
    have hAeq : (1 / 2 : ℂ) * (x0 - I * x1) = 0 := hAval.symm.trans hA0
    have hC0 : spinGammaVal X b = 0 := by
      rw [hA0, zero_mul] at hsq; exact sq_eq_zero_iff.mp hsq.symm
    have hCeq : (1 / 2 : ℂ) * x2 = 0 := hCval.symm.trans hC0
    have hs0 := inducedSpinSection_zero_of_not_alpha X hX hA
    have hs1 := inducedSpinSection_one_of_not_alpha X hX hA
    fin_cases j
    · change (show ℂ →L[ℂ] ℂ from inducedSpinSquareFiber X hX b (inducedSpinSection X hX 0 b)) 1 -
        (show ℂ →L[ℂ] ℂ from inducedSpinSquareFiber X hX b (inducedSpinSection X hX 1 b)) 1 = x0
      rw [inducedSpinSquareFiber_of_not_alpha X hX hA, inducedSpinSquareFiber_of_not_alpha X hX hA]
      change (show ℂ from inducedSpinSection X hX 0 b) ^ 2 * spinBetaVal X b -
        (show ℂ from inducedSpinSection X hX 1 b) ^ 2 * spinBetaVal X b = x0
      rw [hs0, hs1, hBval]
      linear_combination -hAeq
    · change I * ((show ℂ →L[ℂ] ℂ from inducedSpinSquareFiber X hX b (inducedSpinSection X hX 0 b)) 1 +
        (show ℂ →L[ℂ] ℂ from inducedSpinSquareFiber X hX b (inducedSpinSection X hX 1 b)) 1) = x1
      rw [inducedSpinSquareFiber_of_not_alpha X hX hA, inducedSpinSquareFiber_of_not_alpha X hX hA]
      change I * ((show ℂ from inducedSpinSection X hX 0 b) ^ 2 * spinBetaVal X b +
        (show ℂ from inducedSpinSection X hX 1 b) ^ 2 * spinBetaVal X b) = x1
      rw [hs0, hs1, hBval]
      have hI2 : I ^ 2 = -1 := Complex.I_sq
      linear_combination -I * hAeq - x1 * hI2
    · change (1 / 2 : ℂ) *
        ((show ℂ →L[ℂ] ℂ from inducedSpinSquareFiber X hX b
            (inducedSpinSection X hX 0 b + inducedSpinSection X hX 1 b)) 1 -
         (show ℂ →L[ℂ] ℂ from inducedSpinSquareFiber X hX b
            (inducedSpinSection X hX 0 b - inducedSpinSection X hX 1 b)) 1) = x2
      rw [inducedSpinSquareFiber_of_not_alpha X hX hA, inducedSpinSquareFiber_of_not_alpha X hX hA]
      change (1 / 2 : ℂ) *
        (((show ℂ from inducedSpinSection X hX 0 b) + (show ℂ from inducedSpinSection X hX 1 b)) ^ 2 *
            spinBetaVal X b -
         ((show ℂ from inducedSpinSection X hX 0 b) - (show ℂ from inducedSpinSection X hX 1 b)) ^ 2 *
            spinBetaVal X b) = x2
      rw [hs0, hs1]
      linear_combination -2 * hCeq

include hX in
theorem conformalSurfacePartialX_ne_zero (b : Y) :
    surfacePartialX X b ≠ 0 := by
  intro h0
  have hA : spinAlphaVal X b = 0 := by
    change (1 / 2 : ℂ) * ((show ℂ →L[ℂ] ℂ from surfacePartialX X b 0) 1 -
      I * (show ℂ →L[ℂ] ℂ from surfacePartialX X b 1) 1) = 0
    have h00 : surfacePartialX X b 0 = 0 := congrFun h0 0
    have h01 : surfacePartialX X b 1 = 0 := congrFun h0 1
    rw [h00, h01]
    change (1 / 2 : ℂ) * ((0 : ℂ →L[ℂ] ℂ) 1 - I * (0 : ℂ →L[ℂ] ℂ) 1) = 0
    simp
  have hB : spinBetaVal X b = 0 := by
    change (-1 / 2 : ℂ) * ((show ℂ →L[ℂ] ℂ from surfacePartialX X b 0) 1 +
      I * (show ℂ →L[ℂ] ℂ from surfacePartialX X b 1) 1) = 0
    have h00 : surfacePartialX X b 0 = 0 := congrFun h0 0
    have h01 : surfacePartialX X b 1 = 0 := congrFun h0 1
    rw [h00, h01]
    change (-1 / 2 : ℂ) * ((0 : ℂ →L[ℂ] ℂ) 1 + I * (0 : ℂ →L[ℂ] ℂ) 1) = 0
    simp
  rcases spinAlpha_or_beta_ne_zero hX b with ha | hb
  · exact ha hA
  · exact hb hB

/-- **Definition 8.1(6) (Existence)**: for every conformal immersion `X : Y → ℝ³` of any
Riemann surface `Y`, the canonical bundle `InducedSpinFiber X hX` with quadratic map
`inducedSpinSquare X hX` is a smooth spin structure to which `∂X` lifts via global smooth
sections `inducedSpinSection X hX`. -/
theorem paper_definition_8_1_part_6_exists :
    IsSurfaceSpinSquare (InducedSpinFiber X hX) (inducedSpinSquare X hX) ∧
    (∀ i, ContMDiff 𝓘(ℝ,ℂ) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞
      (fun b => (⟨b, inducedSpinSection X hX i b⟩ : Bundle.TotalSpace ℂ (InducedSpinFiber X hX)))) ∧
    (∀ b, cotangentPairForm (InducedSpinFiber X hX) (inducedSpinSquareFiber X hX) b
      (fun i => inducedSpinSection X hX i b) = surfacePartialX X b) :=
  ⟨inducedSpinSquare_isSurfaceSpinSquare X hX,
    inducedSpinSection_smooth X hX,
    inducedSpinSection_lifts_partialX X hX⟩

end BundleConstruction

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_definition_8_1_part_6_exists
#print axioms TwoAxisHelicoid.Paper.conformalSurfacePartialX_ne_zero
