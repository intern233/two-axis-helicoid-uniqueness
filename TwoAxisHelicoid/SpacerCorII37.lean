import TwoAxisHelicoid.TubeWallsPinchFree
import TwoAxisHelicoid.SectorHarnackChain
import TwoAxisHelicoid.SublinearSepSheetGradientWindow
import TwoAxisHelicoid.QuantitativeSmallMassCurvature
import TwoAxisHelicoid.SpacerCeiling

/-!
# Node H6: Corollary II.3.7-R1 (consecutive sheet ordering, Harnack bound, normal graph, sublinear separation & stability curvature)

Formalizes `spacer-route-constants.md` §2.4 (A3), §2.6 (`δ₀`, `Ω₀`), §3.6 (stability alternative
without Schauder), and `spacer-route-constants-fix.md` §3 slips 5 & 9:
* `spacerKappaPrime`: exact upper bound `κ' = 8.0000000003 × 10⁻⁶` (`cfix` §3 slip 9) dominating the
  R1′ tilt output `spacerKappa = 8 × 10⁻⁶` and satisfying `κ' ≤ 1 / 1600`.
* `spacerCorII37Delta0`, `spacerCorII37Omega0`: exact `(δ₀, Ω₀)` of `cst` §2.6 with
  `δ₀ = min{δ / 2, δ_p / (1.0001 · C_H^{⌊100 N_g⌋ + 1})}` and `Ω₀ = 4 Ω₁ e^{N_g}`.
* `spacer_corII37_radial_range` (`cfix` §3 slip 5): radial containment `[e^{-N_g} R₂, e^{N_g} R₂] ⊆
  [1.143 r₂, 2.133 e^{N_g} R₂]`.
* `spacer_corII37_consecutive_sheets_order_and_harnack` (`cst` §2.4 (A3)): applies R1
  (`f6_walls_pinch_free`) and `sector_harnack_trapped_walls` (`λ = 1/25`, `n' = ⌊100 N_g⌋ + 1`)
  to consecutive extended sheets `v₁, v₂`, proving strict ordering `v₁ < v₂` and
  `v₂ - v₁ ≤ δ_p R₂ / 1.0001 < δ_p R₂` across `[e^{-N_g} R₂, e^{N_g} R₂]`.
* `spacer_corII37_sublinear_growth_half`: unconditional CM I `(II.2.14)` at `α = 1/2`,
  `w(log s + iθ) ≤ √(s / R) · w(log R + iθ)` on `Σ^{0,2π}_{R,2R}` via F11
  (`sublinear_sep_sheet_grad_exact_growth_middle_sheet`), paired with the `SpacerCeiling` normal-graph
  bridge (`spacer_ordered_normal_graph_of_separation`).
* `spacer_corII37_curvature_of_small_mass`: stability alternative of `cst` §3.6 deriving
  `surfaceCurvatureScale Y q ≤ ε / (2 R)` from small curvature mass via
  `quantitative_small_mass_curvature_bound` (no Schauder needed).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Function Filter MeasureTheory Metric Topology Manifold Bundle
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Integral.Measure
open scoped ContDiff Topology Manifold TwoAxisHelicoid.PlateauOperators RealInnerProductSpace

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-! ## Constants for Corollary II.3.7-R1 (`cst` §2.6, `cfix` §3 slips 5 & 9) -/

/-- Exact R1′ gradient upper bound `κ' = 8.0000000003 × 10⁻⁶` (`cfix` §3 slip 9). -/
def spacerKappaPrime : ℝ := 80000000003 / 10 ^ 16

theorem spacerKappaPrime_pos : 0 < spacerKappaPrime := by norm_num [spacerKappaPrime]

theorem spacerKappa_lt_spacerKappaPrime : spacerKappa < spacerKappaPrime := by
  norm_num [spacerKappa, spacerKappaPrime]

theorem spacerKappaPrime_le_r1 : spacerKappaPrime ≤ 1 / 1600 := by
  norm_num [spacerKappaPrime]

/-- Radial Harnack chain step count `n'(N_g) = ⌊100 N_g⌋₊ + 1` of `cst` §2.4 (A3). -/
def spacerCorII37HarnackSteps (N_g : ℝ) : ℕ := ⌊100 * N_g⌋₊ + 1

/-- Corollary II.3.7-R1 separation constant
`δ₀ = min{δ / 2, δ_p / (1.0001 · C_H^{⌊100 N_g⌋₊ + 1})}` (`cst` §2.6). -/
def spacerCorII37Delta0 (δ δ_p N_g : ℝ) : ℝ :=
  min (δ / 2)
    (δ_p / ((10001 / 10000 : ℝ) *
      minimalGraphSeparationHarnackConstant ^ spacerCorII37HarnackSteps N_g))

/-- Corollary II.3.7-R1 radius factor `Ω₀ = 4 Ω₁ e^{N_g}` (`cst` §2.6). -/
def spacerCorII37Omega0 (Ω₁ N_g : ℝ) : ℝ := 4 * Ω₁ * Real.exp N_g

theorem spacerCorII37Delta0_pos {δ δ_p N_g : ℝ} (hδ : 0 < δ) (hδp : 0 < δ_p) :
    0 < spacerCorII37Delta0 δ δ_p N_g := by
  have hCH : 0 < minimalGraphSeparationHarnackConstant :=
    lt_of_lt_of_le one_pos sector_harnack_constant_one_le
  unfold spacerCorII37Delta0
  exact lt_min (half_pos hδ) (div_pos hδp (by positivity))

theorem spacerCorII37Delta0_lt_delta {δ δ_p N_g : ℝ} (hδ : 0 < δ) :
    spacerCorII37Delta0 δ δ_p N_g < δ :=
  lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)

theorem spacerCorII37Omega0_pos {Ω₁ N_g : ℝ} (hΩ : 0 < Ω₁) :
    0 < spacerCorII37Omega0 Ω₁ N_g := by
  unfold spacerCorII37Omega0
  positivity

/-- Under `δ₀ ≤ spacerCorII37Delta0 δ δ_p N_g`, the Harnack-propagated gap across `n'(N_g)` steps
stays strictly below `δ_p R₂` (and `≤ δ_p R₂ / 1.0001`). -/
theorem spacer_corII37_delta0_harnack_bound {δ δ_p N_g δ₀ R₂ : ℝ}
    (hR₂ : 0 < R₂) (hδ₀ : δ₀ ≤ spacerCorII37Delta0 δ δ_p N_g) :
    minimalGraphSeparationHarnackConstant ^ spacerCorII37HarnackSteps N_g * (δ₀ * R₂) ≤
      δ_p * R₂ / (10001 / 10000 : ℝ) ∧
    (10001 / 10000 : ℝ) *
      (minimalGraphSeparationHarnackConstant ^ spacerCorII37HarnackSteps N_g * (δ₀ * R₂)) ≤
      δ_p * R₂ := by
  have hCH : 0 < minimalGraphSeparationHarnackConstant :=
    lt_of_lt_of_le one_pos sector_harnack_constant_one_le
  have hpow : 0 < minimalGraphSeparationHarnackConstant ^ spacerCorII37HarnackSteps N_g :=
    pow_pos hCH _
  have h1 : δ₀ ≤ δ_p / ((10001 / 10000 : ℝ) *
      minimalGraphSeparationHarnackConstant ^ spacerCorII37HarnackSteps N_g) :=
    hδ₀.trans (min_le_right _ _)
  have h2 : (10001 / 10000 : ℝ) *
      minimalGraphSeparationHarnackConstant ^ spacerCorII37HarnackSteps N_g * δ₀ ≤ δ_p := by
    have hden : 0 < (10001 / 10000 : ℝ) *
        minimalGraphSeparationHarnackConstant ^ spacerCorII37HarnackSteps N_g := by positivity
    have := (le_div_iff₀ hden).mp h1
    linarith only [this]
  have h3 : (10001 / 10000 : ℝ) *
      (minimalGraphSeparationHarnackConstant ^ spacerCorII37HarnackSteps N_g * (δ₀ * R₂)) ≤
      δ_p * R₂ := by
    have hmul := mul_le_mul_of_nonneg_right h2 hR₂.le
    linarith only [hmul]
  refine ⟨?_, h3⟩
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 10001 / 10000)]
  linarith only [h3]

/-- Radial containment of `cfix` §3 slip 5: when `Ω₁ ≥ 1` and `R₂ / r₂ > 4 Ω₁ e^{N_g}`, the inner
margin `(8/7) r₂` lies strictly below `e^{-N_g} R₂`, and the outer margin `(8/9)(2.4 e^{N_g} R₂)`
lies strictly above `e^{N_g} R₂`. -/
theorem spacer_corII37_radial_range {r₂ R₂ Ω₁ N_g : ℝ}
    (hr₂ : 0 < r₂) (hR₂ : 0 < R₂) (hΩ₁ : 1 ≤ Ω₁)
    (hratio : spacerCorII37Omega0 Ω₁ N_g * r₂ < R₂) :
    (8 / 7 : ℝ) * r₂ < Real.exp (-N_g) * R₂ ∧
    Real.exp N_g * R₂ < (8 / 9 : ℝ) * ((24 / 10 : ℝ) * Real.exp N_g * R₂) := by
  have hexpPos : 0 < Real.exp N_g := Real.exp_pos N_g
  have hnegPos : 0 < Real.exp (-N_g) := Real.exp_pos (-N_g)
  refine ⟨?_, ?_⟩
  · have h1 : 4 * Real.exp N_g * r₂ < R₂ := by
      unfold spacerCorII37Omega0 at hratio
      have hle : 4 * Real.exp N_g * r₂ ≤ 4 * Ω₁ * Real.exp N_g * r₂ := by
        have : (1 : ℝ) * (4 * Real.exp N_g * r₂) ≤ Ω₁ * (4 * Real.exp N_g * r₂) :=
          mul_le_mul_of_nonneg_right hΩ₁ (by positivity)
        linarith only [this]
      linarith only [hle, hratio]
    have hmul := mul_lt_mul_of_pos_left h1 hnegPos
    have hcancel : Real.exp (-N_g) * (4 * Real.exp N_g * r₂) = 4 * r₂ := by
      calc Real.exp (-N_g) * (4 * Real.exp N_g * r₂)
          = 4 * (Real.exp (-N_g) * Real.exp N_g) * r₂ := by ring
        _ = 4 * 1 * r₂ := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        _ = 4 * r₂ := by ring
    linarith only [hmul, hcancel, hr₂]
  · nlinarith only [hexpPos, hR₂]

/-! ## Step (A3): Consecutive sheet strict ordering and radial Harnack bound -/

/-- **Step (A3) of Corollary II.3.7-R1 (`cst` §2.4 (A3)).**
For consecutive sheets `v₁, v₂` of the extended multivalued graph trapped by `Σ` (`TrappedWalls` +
`TrappedScale` on preconnected `V`), with smooth minimal graphs of slope `≤ 1/4` on `U`, initial
ordering & presence at `p₀ ∈ V`, and anchor separation `v₂(R₂ e^{iθ}) - v₁(R₂ e^{iθ}) ≤ δ₀ R₂`
along a ray `θ` whose log-radial segment `[log R₂ - N_g, log R₂ + N_g] × {θ}` has `1/25`-scale
balls inside `U` and `V`:
1. `v₁ < v₂` and `TrappedPresence` hold everywhere on `V`;
2. on every `r ∈ [e^{-N_g} R₂, e^{N_g} R₂]`,
   `0 < v₂(r e^{iθ}) - v₁(r e^{iθ}) ≤ C_H^{⌊100 N_g⌋₊ + 1} · δ₀ R₂`;
3. if moreover `δ₀ ≤ spacerCorII37Delta0 δ δ_p N_g`, then `v₂(r e^{iθ}) - v₁(r e^{iθ}) ≤ δ_p R₂ / 1.0001`. -/
theorem spacer_corII37_consecutive_sheets_order_and_harnack
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} {U : Set ℂ} {v₁ v₂ : ℂ → ℝ} {δw : ℝ}
    (walls : TrappedWalls Y U v₁ v₂ δw)
    {V : Set ℂ} {rScale : ℂ → ℝ} (scale : TrappedScale Y U v₁ v₂ V rScale)
    (connV : IsPreconnected V) {p₀ : ℂ} (hp₀ : p₀ ∈ V)
    (ordered₀ : v₁ p₀ < v₂ p₀) (present₀ : TrappedPresence Y U v₁ v₂ p₀ (rScale p₀))
    (smooth₁ : ∀ z ∈ U, ContDiffAt ℝ 2 v₁ z) (smooth₂ : ∀ z ∈ U, ContDiffAt ℝ 2 v₂ z)
    (minimal₁ : ∀ z ∈ U, MinimalGraphEquation v₁ z)
    (minimal₂ : ∀ z ∈ U, MinimalGraphEquation v₂ z)
    (grad₁ : ∀ z ∈ U, fderiv ℝ v₁ z 1 ^ 2 + fderiv ℝ v₁ z Complex.I ^ 2 ≤ 1 / 4)
    (grad₂ : ∀ z ∈ U, fderiv ℝ v₂ z 1 ^ 2 + fderiv ℝ v₂ z Complex.I ^ 2 ≤ 1 / 4)
    {R₂ N_g θ δ₀ : ℝ} (hR₂ : 0 < R₂) (hNg : 0 ≤ N_g)
    (insideRay : ∀ t ∈ Icc (Real.log R₂ - N_g) (Real.log R₂ + N_g),
      closedBall (Complex.exp ((t : ℂ) + (θ : ℂ) * I))
        ((1 / 25 : ℝ) * ‖Complex.exp ((t : ℂ) + (θ : ℂ) * I)‖) ⊆ U)
    (coveredRay : ∀ t ∈ Icc (Real.log R₂ - N_g) (Real.log R₂ + N_g),
      ball (Complex.exp ((t : ℂ) + (θ : ℂ) * I))
        ((1 / 25 : ℝ) * ‖Complex.exp ((t : ℂ) + (θ : ℂ) * I)‖) ⊆ V)
    (anchorGap : v₂ (Complex.exp ((Real.log R₂ : ℂ) + (θ : ℂ) * I)) -
      v₁ (Complex.exp ((Real.log R₂ : ℂ) + (θ : ℂ) * I)) ≤ δ₀ * R₂) :
    (∀ x ∈ V, v₁ x < v₂ x ∧ TrappedPresence Y U v₁ v₂ x (rScale x)) ∧
    (∀ t ∈ Icc (Real.log R₂ - N_g) (Real.log R₂ + N_g),
      0 < v₂ (Complex.exp ((t : ℂ) + (θ : ℂ) * I)) - v₁ (Complex.exp ((t : ℂ) + (θ : ℂ) * I)) ∧
      v₂ (Complex.exp ((t : ℂ) + (θ : ℂ) * I)) - v₁ (Complex.exp ((t : ℂ) + (θ : ℂ) * I)) ≤
        minimalGraphSeparationHarnackConstant ^ spacerCorII37HarnackSteps N_g * (δ₀ * R₂)) ∧
    (∀ {δ δ_p : ℝ}, δ₀ ≤ spacerCorII37Delta0 δ δ_p N_g →
      ∀ t ∈ Icc (Real.log R₂ - N_g) (Real.log R₂ + N_g),
        v₂ (Complex.exp ((t : ℂ) + (θ : ℂ) * I)) - v₁ (Complex.exp ((t : ℂ) + (θ : ℂ) * I)) ≤
          δ_p * R₂ / (10001 / 10000 : ℝ)) := by
  have hr1 := f6_walls_pinch_free walls scale connV hp₀ ordered₀ present₀
  let Rseg : Set ℂ := {ζ : ℂ | ζ.re ∈ Icc (Real.log R₂ - N_g) (Real.log R₂ + N_g) ∧ ζ.im = θ}
  have hconv : Convex ℝ Rseg := by
    intro x hx y hy a b ha hb hab
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp only [add_re, smul_re, smul_eq_mul]
      have h1 := mul_le_mul_of_nonneg_left hx.1.1 ha
      have h2 := mul_le_mul_of_nonneg_left hy.1.1 hb
      have h3 : Real.log R₂ - N_g = a * (Real.log R₂ - N_g) + b * (Real.log R₂ - N_g) := by
        rw [← add_mul, hab, one_mul]
      linarith only [h1, h2, h3]
    · simp only [add_re, smul_re, smul_eq_mul]
      have h1 := mul_le_mul_of_nonneg_left hx.1.2 ha
      have h2 := mul_le_mul_of_nonneg_left hy.1.2 hb
      have h3 : Real.log R₂ + N_g = a * (Real.log R₂ + N_g) + b * (Real.log R₂ + N_g) := by
        rw [← add_mul, hab, one_mul]
      linarith only [h1, h2, h3]
    · simp only [add_im, smul_im, smul_eq_mul, hx.2, hy.2, ← add_mul, hab, one_mul]
  have hzetaEq : ∀ ζ ∈ Rseg, ζ = (ζ.re : ℂ) + (θ : ℂ) * I := fun ζ hζ => by
    apply Complex.ext <;> simp [hζ.2]
  have hinside : ∀ ζ ∈ Rseg, closedBall (Complex.exp ζ) ((1 / 25 : ℝ) * ‖Complex.exp ζ‖) ⊆ U := by
    intro ζ hζ
    rw [hzetaEq ζ hζ]
    exact insideRay ζ.re hζ.1
  have hcovered : ∀ ζ ∈ Rseg, ball (Complex.exp ζ) ((1 / 25 : ℝ) * ‖Complex.exp ζ‖) ⊆ V := by
    intro ζ hζ
    rw [hzetaEq ζ hζ]
    exact coveredRay ζ.re hζ.1
  have hCH0 : 0 ≤ minimalGraphSeparationHarnackConstant :=
    (lt_of_lt_of_le one_pos sector_harnack_constant_one_le).le
  have hharnack : ∀ t ∈ Icc (Real.log R₂ - N_g) (Real.log R₂ + N_g),
      0 < v₂ (Complex.exp ((t : ℂ) + (θ : ℂ) * I)) - v₁ (Complex.exp ((t : ℂ) + (θ : ℂ) * I)) ∧
      v₂ (Complex.exp ((t : ℂ) + (θ : ℂ) * I)) - v₁ (Complex.exp ((t : ℂ) + (θ : ℂ) * I)) ≤
        minimalGraphSeparationHarnackConstant ^ spacerCorII37HarnackSteps N_g * (δ₀ * R₂) := by
    intro t ht
    let ζ : ℂ := (t : ℂ) + (θ : ℂ) * I
    let ζ' : ℂ := (Real.log R₂ : ℂ) + (θ : ℂ) * I
    have hζR : ζ ∈ Rseg := ⟨by simpa [ζ] using ht, by simp [ζ]⟩
    have hζ'R : ζ' ∈ Rseg :=
      ⟨by simpa [ζ'] using (⟨by linarith only [hNg], by linarith only [hNg]⟩ :
        Real.log R₂ ∈ Icc (Real.log R₂ - N_g) (Real.log R₂ + N_g)), by simp [ζ']⟩
    have hpos : 0 < v₂ (Complex.exp ζ) - v₁ (Complex.exp ζ) := by
      have hmemV : Complex.exp ζ ∈ V := hcovered ζ hζR (mem_ball_self
        (mul_pos (by norm_num) (norm_pos_iff.mpr (Complex.exp_ne_zero ζ))))
      exact sub_pos.mpr (hr1 _ hmemV).1
    have hdiffNorm : ‖ζ' - ζ‖ ≤ N_g := by
      have heq : ζ' - ζ = ((Real.log R₂ - t : ℝ) : ℂ) := by
        dsimp only [ζ, ζ']; push_cast; ring
      rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_le]
      exact ⟨by linarith only [ht.2], by linarith only [ht.1]⟩
    have hsteps : 4 * ‖ζ' - ζ‖ < (spacerCorII37HarnackSteps N_g : ℝ) * (1 / 25 : ℝ) := by
      have hfl := Nat.lt_floor_add_one (100 * N_g)
      unfold spacerCorII37HarnackSteps
      push_cast
      linarith only [hdiffNorm, hfl]
    have hchain := sector_harnack_trapped_walls walls scale connV hp₀ ordered₀ present₀
      smooth₁ smooth₂ minimal₁ minimal₂ grad₁ grad₂ hconv (by norm_num : (0 : ℝ) < 1 / 25)
      (by norm_num : (1 / 25 : ℝ) ≤ 1) hinside hcovered hζR hζ'R hsteps
    exact ⟨hpos, hchain.trans (mul_le_mul_of_nonneg_left anchorGap (pow_nonneg hCH0 _))⟩
  refine ⟨hr1, hharnack, fun {δ δ_p} hδ₀ t ht => ?_⟩
  exact (hharnack t ht).2.trans (spacer_corII37_delta0_harnack_bound hR₂ hδ₀).1

/-! ## Unconditional sublinear separation growth (CM I `(II.2.14)` at `α = 1/2`) -/

/-- **Unconditional CM I `(II.2.14)` at `α = 1/2` on CM's middle sheet `Σ^{0,2π}_{R,2R}`**
(delivering the exact `√(s / R)` separation growth consumed by Theorem II.0.21-R1 and Lemma II.4.1′). -/
theorem spacer_corII37_sublinear_growth_half :
    ∃ N : ℝ, 10 < N ∧ ∀ (R : ℝ) (u : ℂ → ℝ), 0 < R →
      SublinearSepMinimalGraph u (sublinearSepGraphRegion R N) →
      (∀ z ∈ sublinearSepSheetRegion R N, 0 < sublinearSepSeparation u z) →
      ∀ θ : ℝ, 0 ≤ θ → θ ≤ 2 * Real.pi → ∀ s : ℝ, R ≤ s → s ≤ 2 * R →
        sublinearSepSeparation u ((Real.log s : ℂ) + θ * I) ≤
          Real.sqrt (s / R) * sublinearSepSeparation u ((Real.log R : ℂ) + θ * I) := by
  obtain ⟨N, hN, hgrowth⟩ := sublinear_sep_sheet_grad_exact_growth_middle_sheet (α := 1 / 2)
    (by norm_num)
  refine ⟨N, hN, fun R u hR graph pos θ h0 h1 s hs₁ hs₂ => ?_⟩
  have h := hgrowth R u hR graph pos θ h0 h1 s hs₁ hs₂
  rwa [← Real.sqrt_eq_rpow (s / R)] at h

/-! ## Stability alternative for `|A| ≤ ε / r` without Schauder (`cst` §3.6) -/

/-- **Stability curvature bound without Schauder (`cst` §3.6).**
Whenever the curvature mass `∫_{B_{2R}(q)} (-2K)` on a compact intrinsic `2R`-ball of a minimal
immersion is bounded by `smallMassThreshold * (ε / 2)²` with `0 < ε ≤ 1`,
`quantitative_small_mass_curvature_bound` yields `surfaceCurvatureScale Y q ≤ ε / (2 R)`. -/
theorem spacer_corII37_curvature_of_small_mass
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ, ℂ) ∞ M]
    [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M] [T2Space (TangentBundle 𝓘(ℝ, ℂ) M)]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℂ) M) {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ, ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w) =
          g.inner p v w)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (nonpositive : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ, ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v ≤ 0)
    (q : M) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (compact : IsCompact {x | riemannianEDistOf g q x ≤ ENNReal.ofReal (2 * R)})
    (massBound : (∫ x in {x | riemannianEDistOf g q x ≤ ENNReal.ofReal (2 * R)},
      -2 * surfaceGaussianCurvature g x ∂riemannianVolumeMeasure (I := 𝓘(ℝ, ℂ)) (M := M) g) ≤
        smallMassThreshold * (ε / 2) ^ 2) :
    surfaceCurvatureScale Y q ≤ ε / (2 * R) := by
  have hthr : 0 < smallMassThreshold := smallMassThreshold_pos
  have hsmall : (∫ x in {x | riemannianEDistOf g q x ≤ ENNReal.ofReal (2 * R)},
      -2 * surfaceGaussianCurvature g x ∂riemannianVolumeMeasure (I := 𝓘(ℝ, ℂ)) (M := M) g) <
      smallMassThreshold := by
    have hsq : (ε / 2) ^ 2 < 1 := by nlinarith only [hε, hε1]
    have hlt : smallMassThreshold * (ε / 2) ^ 2 < smallMassThreshold * 1 :=
      mul_lt_mul_of_pos_left hsq hthr
    linarith only [massBound, hlt]
  have hq := quantitative_small_mass_curvature_bound g smooth isometric regular minimal nonpositive
    q hR compact hsmall
  have hdiv : (∫ x in {x | riemannianEDistOf g q x ≤ ENNReal.ofReal (2 * R)},
      -2 * surfaceGaussianCurvature g x ∂riemannianVolumeMeasure (I := 𝓘(ℝ, ℂ)) (M := M) g) /
      (smallMassThreshold * R ^ 2) ≤ (ε / (2 * R)) ^ 2 := by
    calc (∫ x in {x | riemannianEDistOf g q x ≤ ENNReal.ofReal (2 * R)},
            -2 * surfaceGaussianCurvature g x ∂riemannianVolumeMeasure (I := 𝓘(ℝ, ℂ)) (M := M) g) /
          (smallMassThreshold * R ^ 2)
        ≤ (smallMassThreshold * (ε / 2) ^ 2) / (smallMassThreshold * R ^ 2) :=
          div_le_div_of_nonneg_right massBound (by positivity)
      _ = (ε / (2 * R)) ^ 2 := by field_simp [hthr.ne', hR.ne']
  have hsqLe : surfaceCurvatureScale Y q ^ 2 ≤ (ε / (2 * R)) ^ 2 := hq.trans hdiv
  have hnonneg : 0 ≤ surfaceCurvatureScale Y q := surfaceCurvatureScale_nonnegative Y q
  have hradNonneg : 0 ≤ ε / (2 * R) := by positivity
  nlinarith only [hsqLe, hnonneg, hradNonneg]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.spacerKappa_lt_spacerKappaPrime
#print axioms TwoAxisHelicoid.spacerKappaPrime_le_r1
#print axioms TwoAxisHelicoid.spacerCorII37Delta0_pos
#print axioms TwoAxisHelicoid.spacerCorII37Delta0_lt_delta
#print axioms TwoAxisHelicoid.spacer_corII37_delta0_harnack_bound
#print axioms TwoAxisHelicoid.spacer_corII37_radial_range
#print axioms TwoAxisHelicoid.spacer_corII37_consecutive_sheets_order_and_harnack
#print axioms TwoAxisHelicoid.spacer_corII37_sublinear_growth_half
#print axioms TwoAxisHelicoid.spacer_corII37_curvature_of_small_mass
