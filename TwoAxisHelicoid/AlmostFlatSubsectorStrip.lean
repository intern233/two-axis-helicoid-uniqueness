import TwoAxisHelicoid.PolarDiagonalCurvature
import TwoAxisHelicoid.PolarLengthCalculus
import TwoAxisHelicoid.PlanarMetricEnergy
import TwoAxisHelicoid.LogarithmicGraphCoordinates
import TwoAxisHelicoid.MinimalChartCurvatureScale

/-!
# CM I §II.1, almost flat subsectors: the parameter-strip interface

Colding–Minicozzi (CM I, §II.1) work on the sector `S_R(γ)` swept out by the
normal geodesics of a curve `γ`.  We never use that the normal exponential map
is an embedding: all analysis takes place on the parameter strip
`{0 < t < R, 0 < s < L}` (`t = re`, the normal distance; `s = im`, the lateral
parameter) with the pulled-back metric `dt² + J² ds²`, which is
`polarDiagonalBilinear J`.

This module contains only the interface:
* the strip, closed strip and boxes;
* the potential `almostFlatPotential J = -2K` of the strip metric
  (`= |A|²` on a minimal surface), the level length `ℓ(t)`, the level total
  geodesic curvature `∫ k_g` and the total curvature of a box;
* `AlmostFlatFermiSurface`: a minimal map of the strip whose first fundamental
  form is `dt² + J² ds²`;
* `AlmostFlatMultigraph`: an `N`-valued graph inside a surface, in the
  log-polar format `logarithmicGraph u` used by `SublinearSepMinimalGraph`;
* `AlmostFlatSectorStatement`: the surface-free core of CM I Cor II.1.23
  (`N = 2`) and Cor II.1.34.

Every statement is about parameter domains, so it applies to immersed (not
necessarily embedded) stable minimal surfaces.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Matrix
open scoped ContDiff Interval

/-- The open parameter strip `0 < t < R`, `0 < s < L`, with `t = re`, `s = im`. -/
def almostFlatStrip (L R : ℝ) : Set ℂ :=
  {z | 0 < z.re ∧ z.re < R ∧ 0 < z.im ∧ z.im < L}

/-- The closed parameter strip `0 ≤ t ≤ R`, `0 ≤ s ≤ L`. -/
def almostFlatClosedStrip (L R : ℝ) : Set ℂ :=
  {z | 0 ≤ z.re ∧ z.re ≤ R ∧ 0 ≤ z.im ∧ z.im ≤ L}

/-- The open box `t₁ < t < t₂`, `s₁ < s < s₂`. -/
def almostFlatBox (t₁ t₂ s₁ s₂ : ℝ) : Set ℂ :=
  {z | t₁ < z.re ∧ z.re < t₂ ∧ s₁ < z.im ∧ z.im < s₂}

/-- The potential `-2K` of the strip metric `dt² + J² ds²`; on a minimal
surface in `ℝ³` this is `|A|²`. -/
def almostFlatPotential (J : ℂ → ℝ) (z : ℂ) : ℝ :=
  -2 * DifferentialGeometry.Analysis.coefficientSectional (polarDiagonalBilinear J) z 1 I

/-- The length `ℓ(t)` of the level arc `{t} × [s₁, s₂]`. -/
def almostFlatLevelLength (J : ℂ → ℝ) (s₁ s₂ t : ℝ) : ℝ :=
  ∫ s in s₁..s₂, J (polarParameterCLM (t, s))

/-- The total geodesic curvature `∫ k_g` of the level arc `{t} × [s₁, s₂]`
(`k_g = ∂_t J / J`, the length element is `J ds`). -/
def almostFlatLevelCurvature (J : ℂ → ℝ) (s₁ s₂ t : ℝ) : ℝ :=
  ∫ s in s₁..s₂, radialPartial J (polarParameterCLM (t, s))

/-- The total curvature `∫ |A|² = ∫ -2K` of the box `[t₁, t₂] × [s₁, s₂]`,
for the area element `J dt ds`. -/
def almostFlatTotalCurvature (J : ℂ → ℝ) (t₁ t₂ s₁ s₂ : ℝ) : ℝ :=
  ∫ t in t₁..t₂, ∫ s in s₁..s₂,
    almostFlatPotential J (polarParameterCLM (t, s)) * J (polarParameterCLM (t, s))

/-- The log-polar region of an `N`-valued graph over the annulus
`ρ₁ < r < ρ₂`, with angles `α < θ < α + 2πN`. -/
def almostFlatLogRegion (ρ₁ ρ₂ α : ℝ) (N : ℕ) : Set ℂ :=
  {w | Real.log ρ₁ < w.re ∧ w.re < Real.log ρ₂ ∧ α < w.im ∧ w.im < α + 2 * Real.pi * N}

/-- A minimal map of the strip whose first fundamental form is
`dt² + J² ds²` on an open set `W` containing the closed strip. The density
`J` is smooth and positive on all of `ℂ` (A10 extends it from `W`). -/
structure AlmostFlatFermiSurface (X : ℂ → Fin 3 → ℝ) (J : ℂ → ℝ) (W : Set ℂ) (L R : ℝ) :
    Prop where
  openW : IsOpen W
  closed : almostFlatClosedStrip L R ⊆ W
  smoothJ : ContDiff ℝ ∞ J
  positiveJ : ∀ z, 0 < J z
  smoothX : ContDiffOn ℝ ∞ X W
  metric : ∀ z ∈ W, ∀ u v : ℂ,
    inner ℝ (coordinateToEuclidean (fderiv ℝ X z u)) (coordinateToEuclidean (fderiv ℝ X z v)) =
      polarDiagonalBilinear J z u v
  minimal : ∀ z ∈ W, coordinateMeanCurvature X z = 0

/-- An `N`-valued graph inside the surface `X : P → ℝ³`. After the orthogonal
map `T`, the points `X (Ψ w)` form the graph `logarithmicGraph u` over the
log-polar region; `κ` is the principal curvature scale of the surface, so
`|A| = √2 κ`. The two estimates are `|∇U| ≤ ε` for the Cartesian height
`U (e^w) = u w`, and `|A| ≤ ε / r` with `r = e^{re w}`. -/
structure AlmostFlatMultigraph {P : Type*} [TopologicalSpace P] (X : P → Fin 3 → ℝ)
    (κ : P → ℝ) (T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (Ψ : ℂ → P) (u : ℂ → ℝ)
    (ρ₁ ρ₂ α : ℝ) (N : ℕ) (ε : ℝ) : Prop where
  orthogonal : ∀ a b, T a ⬝ᵥ T b = a ⬝ᵥ b
  continuous : ContinuousOn Ψ (almostFlatLogRegion ρ₁ ρ₂ α N)
  graph : ∀ w ∈ almostFlatLogRegion ρ₁ ρ₂ α N, T (X (Ψ w)) = logarithmicGraph u w
  smooth : ∀ w ∈ almostFlatLogRegion ρ₁ ρ₂ α N, ContDiffAt ℝ ∞ u w
  minimal : ∀ w ∈ almostFlatLogRegion ρ₁ ρ₂ α N,
    coordinateMeanCurvature (logarithmicGraph u) w = 0
  gradient : ∀ w ∈ almostFlatLogRegion ρ₁ ρ₂ α N,
    fderiv ℝ u w 1 ^ 2 + fderiv ℝ u w I ^ 2 ≤ ε ^ 2 * Real.exp (2 * w.re)
  curvature : ∀ w ∈ almostFlatLogRegion ρ₁ ρ₂ α N,
    Real.sqrt 2 * κ (Ψ w) * Real.exp w.re ≤ ε

/-- The surface-free core of CM I Cor II.1.23 (`N = 2`, `c = 1`) and
Cor II.1.34 (`c = 1/2`), for a Fermi-parametrized sector of height
`R = Ω₁² ω₀ r₁` over a base curve `t = 0` of length `Λ m₁ r₁`.
Hypotheses: `k_g ≥ 1/(2r₁)` on the base curve, `∫ k_g ≤ K₀ m₁`, the base
curve lies in the ball of radius `2r₁`, `0 ≤ |A|² ≤ Cs / r₁²` on the strip,
and stability with weight `c` for tests supported in the open strip.
Conclusion: after an orthogonal map `T`, the sector contains an `N`-valued
graph over `Ω₁ r₁ / 2 < r < 2 ω₀ Ω₁ r₁` with gradient and `r |A|` at most `ε`,
whose parameter points satisfy `t ≤ 2r + Ω₁ r₁ / 4`. -/
def AlmostFlatSectorStatement (ω₀ ε : ℝ) (N : ℕ) (c Λ K₀ Cs : ℝ) (m₁ : ℕ) (Ω₁ : ℝ) :
    Prop :=
  ∀ (X : ℂ → Fin 3 → ℝ) (J : ℂ → ℝ) (W : Set ℂ) (r₁ L : ℝ), 0 < r₁ → 0 < L →
    AlmostFlatFermiSurface X J W L (Ω₁ ^ 2 * ω₀ * r₁) →
    almostFlatLevelLength J 0 L 0 = Λ * m₁ * r₁ →
    (∀ s ∈ Icc 0 L,
      J (polarParameterCLM (0, s)) ≤ 2 * r₁ * radialPartial J (polarParameterCLM (0, s))) →
    almostFlatLevelCurvature J 0 L 0 ≤ K₀ * m₁ →
    (∀ s ∈ Icc 0 L, ‖coordinateToEuclidean (X (polarParameterCLM (0, s)))‖ ≤ 2 * r₁) →
    (∀ z ∈ almostFlatStrip L (Ω₁ ^ 2 * ω₀ * r₁),
      0 ≤ almostFlatPotential J z ∧ almostFlatPotential J z ≤ Cs / r₁ ^ 2) →
    (∀ f : ℂ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      tsupport f ⊆ almostFlatStrip L (Ω₁ ^ 2 * ω₀ * r₁) →
      0 ≤ planarMetricJacobiEnergy (polarDiagonalBilinear J)
        (fun z => c * almostFlatPotential J z) f) →
    ∃ (T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (Ψ : ℂ → ℂ) (u : ℂ → ℝ) (α : ℝ),
      AlmostFlatMultigraph X (chartCurvatureScale X) T Ψ u (Ω₁ * r₁ / 2) (2 * ω₀ * Ω₁ * r₁)
        α N ε ∧
      ∀ w ∈ almostFlatLogRegion (Ω₁ * r₁ / 2) (2 * ω₀ * Ω₁ * r₁) α N,
        Ψ w ∈ almostFlatStrip L (Ω₁ ^ 2 * ω₀ * r₁) ∧
          (Ψ w).re ≤ 2 * Real.exp w.re + Ω₁ * r₁ / 4

theorem almostFlatStrip_eq_box (L R : ℝ) : almostFlatStrip L R = almostFlatBox 0 R 0 L := rfl

theorem isOpen_almostFlatBox (t₁ t₂ s₁ s₂ : ℝ) : IsOpen (almostFlatBox t₁ t₂ s₁ s₂) := by
  have re : Continuous fun z : ℂ => z.re := Complex.continuous_re
  have im : Continuous fun z : ℂ => z.im := Complex.continuous_im
  exact (isOpen_lt continuous_const re).inter ((isOpen_lt re continuous_const).inter
    ((isOpen_lt continuous_const im).inter (isOpen_lt im continuous_const)))

theorem isOpen_almostFlatStrip (L R : ℝ) : IsOpen (almostFlatStrip L R) :=
  isOpen_almostFlatBox 0 R 0 L

theorem isClosed_almostFlatClosedStrip (L R : ℝ) : IsClosed (almostFlatClosedStrip L R) := by
  have re : Continuous fun z : ℂ => z.re := Complex.continuous_re
  have im : Continuous fun z : ℂ => z.im := Complex.continuous_im
  exact (isClosed_le continuous_const re).inter ((isClosed_le re continuous_const).inter
    ((isClosed_le continuous_const im).inter (isClosed_le im continuous_const)))

theorem almostFlatClosedStrip_subset_closedBall (L R : ℝ) :
    almostFlatClosedStrip L R ⊆ Metric.closedBall (0 : ℂ) (|R| + |L|) := by
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right]
  have hre : |z.re| ≤ |R| := by
    rw [abs_of_nonneg hz.1]
    exact hz.2.1.trans (le_abs_self R)
  have him : |z.im| ≤ |L| := by
    rw [abs_of_nonneg hz.2.2.1]
    exact hz.2.2.2.trans (le_abs_self L)
  exact (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add hre him)

theorem isCompact_almostFlatClosedStrip (L R : ℝ) : IsCompact (almostFlatClosedStrip L R) :=
  (isCompact_closedBall (0 : ℂ) (|R| + |L|)).of_isClosed_subset
    (isClosed_almostFlatClosedStrip L R) (almostFlatClosedStrip_subset_closedBall L R)

theorem almostFlatStrip_subset_closedStrip (L R : ℝ) :
    almostFlatStrip L R ⊆ almostFlatClosedStrip L R :=
  fun _ hz => ⟨hz.1.le, hz.2.1.le, hz.2.2.1.le, hz.2.2.2.le⟩

theorem almostFlatBox_subset_strip {t₁ t₂ s₁ s₂ L R : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : t₂ ≤ R)
    (hs₁ : 0 ≤ s₁) (hs₂ : s₂ ≤ L) : almostFlatBox t₁ t₂ s₁ s₂ ⊆ almostFlatStrip L R :=
  fun _ hz => ⟨ht₁.trans_lt hz.1, hz.2.1.trans_le ht₂, hs₁.trans_lt hz.2.2.1,
    hz.2.2.2.trans_le hs₂⟩

theorem almostFlatStrip_mono {L R L' R' : ℝ} (hL : L ≤ L') (hR : R ≤ R') :
    almostFlatStrip L R ⊆ almostFlatStrip L' R' :=
  fun _ hz => ⟨hz.1, hz.2.1.trans_le hR, hz.2.2.1, hz.2.2.2.trans_le hL⟩

theorem polarParameterCLM_re (t s : ℝ) : (polarParameterCLM (t, s)).re = t := by
  simp

theorem polarParameterCLM_im (t s : ℝ) : (polarParameterCLM (t, s)).im = s := by
  simp

theorem polarParameterCLM_mem_closedStrip {L R t s : ℝ} (ht : t ∈ Icc 0 R) (hs : s ∈ Icc 0 L) :
    polarParameterCLM (t, s) ∈ almostFlatClosedStrip L R := by
  simp only [almostFlatClosedStrip, mem_ofPred_eq, polarParameterCLM_re, polarParameterCLM_im]
  exact ⟨ht.1, ht.2, hs.1, hs.2⟩

theorem polarParameterCLM_mem_box {t₁ t₂ s₁ s₂ t s : ℝ} (ht : t ∈ Ioo t₁ t₂)
    (hs : s ∈ Ioo s₁ s₂) : polarParameterCLM (t, s) ∈ almostFlatBox t₁ t₂ s₁ s₂ := by
  simp only [almostFlatBox, mem_ofPred_eq, polarParameterCLM_re, polarParameterCLM_im]
  exact ⟨ht.1, ht.2, hs.1, hs.2⟩

theorem isOpen_almostFlatLogRegion (ρ₁ ρ₂ α : ℝ) (N : ℕ) :
    IsOpen (almostFlatLogRegion ρ₁ ρ₂ α N) := by
  have re : Continuous fun z : ℂ => z.re := Complex.continuous_re
  have im : Continuous fun z : ℂ => z.im := Complex.continuous_im
  exact (isOpen_lt continuous_const re).inter ((isOpen_lt re continuous_const).inter
    ((isOpen_lt continuous_const im).inter (isOpen_lt im continuous_const)))

/-- Shrinking the annulus or the angular window shrinks the log-polar region. -/
theorem almost_flat_log_region_mono {ρ₁ ρ₂ α ρ₁' ρ₂' α' : ℝ} {N N' : ℕ}
    (h₁ : 0 < ρ₁) (h₁' : ρ₁ ≤ ρ₁') (h₂' : 0 < ρ₂') (h₂ : ρ₂' ≤ ρ₂) (hα : α ≤ α')
    (hN : α' + 2 * Real.pi * N' ≤ α + 2 * Real.pi * N) :
    almostFlatLogRegion ρ₁' ρ₂' α' N' ⊆ almostFlatLogRegion ρ₁ ρ₂ α N := by
  intro w hw
  exact ⟨(Real.log_le_log h₁ h₁').trans_lt hw.1, hw.2.1.trans_le (Real.log_le_log h₂' h₂),
    hα.trans_lt hw.2.2.1, hw.2.2.2.trans_le hN⟩

theorem mem_almostFlatLogRegion_exp_re {ρ₁ ρ₂ α : ℝ} {N : ℕ} (h₁ : 0 < ρ₁) (h₂ : 0 < ρ₂)
    {w : ℂ} (hw : w ∈ almostFlatLogRegion ρ₁ ρ₂ α N) :
    ρ₁ < Real.exp w.re ∧ Real.exp w.re < ρ₂ :=
  ⟨(Real.log_lt_iff_lt_exp h₁).mp hw.1, (Real.lt_log_iff_exp_lt h₂).mp hw.2.1⟩

/-- Shrinking the region or raising `ε` keeps an almost flat multigraph. -/
theorem AlmostFlatMultigraph.mono {P : Type*} [TopologicalSpace P] {X : P → Fin 3 → ℝ}
    {κ : P → ℝ} {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} {Ψ : ℂ → P} {u : ℂ → ℝ}
    {ρ₁ ρ₂ α : ℝ} {N : ℕ} {ε : ℝ} (graph : AlmostFlatMultigraph X κ T Ψ u ρ₁ ρ₂ α N ε)
    {ρ₁' ρ₂' α' : ℝ} {N' : ℕ} {ε' : ℝ}
    (sub : almostFlatLogRegion ρ₁' ρ₂' α' N' ⊆ almostFlatLogRegion ρ₁ ρ₂ α N)
    (hε : 0 ≤ ε) (hεε : ε ≤ ε') : AlmostFlatMultigraph X κ T Ψ u ρ₁' ρ₂' α' N' ε' where
  orthogonal := graph.orthogonal
  continuous := graph.continuous.mono sub
  graph w hw := graph.graph w (sub hw)
  smooth w hw := graph.smooth w (sub hw)
  minimal w hw := graph.minimal w (sub hw)
  gradient w hw := by
    have h := graph.gradient w (sub hw)
    have hsq : ε ^ 2 ≤ ε' ^ 2 := pow_le_pow_left₀ hε hεε 2
    exact h.trans (mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le)
  curvature w hw := (graph.curvature w (sub hw)).trans hεε

/-- Pushing an almost flat multigraph forward along a continuous map `Φ` that
preserves the spatial position and the curvature scale. -/
theorem AlmostFlatMultigraph.comp {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q]
    {X : P → Fin 3 → ℝ} {κ : P → ℝ} {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} {Ψ : ℂ → P}
    {u : ℂ → ℝ} {ρ₁ ρ₂ α : ℝ} {N : ℕ} {ε : ℝ}
    (graph : AlmostFlatMultigraph X κ T Ψ u ρ₁ ρ₂ α N ε)
    {Y : Q → Fin 3 → ℝ} {κ' : Q → ℝ} {Φ : P → Q} {S : Set P}
    (continuousΦ : ContinuousOn Φ S) (maps : MapsTo Ψ (almostFlatLogRegion ρ₁ ρ₂ α N) S)
    (sameY : ∀ p ∈ S, Y (Φ p) = X p) (sameκ : ∀ p ∈ S, κ' (Φ p) = κ p) :
    AlmostFlatMultigraph Y κ' T (Φ ∘ Ψ) u ρ₁ ρ₂ α N ε where
  orthogonal := graph.orthogonal
  continuous := continuousΦ.comp graph.continuous maps
  graph w hw := by
    simp only [Function.comp_apply]
    rw [sameY _ (maps hw)]
    exact graph.graph w hw
  smooth := graph.smooth
  minimal := graph.minimal
  gradient := graph.gradient
  curvature w hw := by
    simp only [Function.comp_apply]
    rw [sameκ _ (maps hw)]
    exact graph.curvature w hw

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.almost_flat_log_region_mono
#print axioms TwoAxisHelicoid.AlmostFlatMultigraph.mono
#print axioms TwoAxisHelicoid.AlmostFlatMultigraph.comp
#print axioms TwoAxisHelicoid.isCompact_almostFlatClosedStrip
