import TwoAxisHelicoid.OtherHalfThinGraph
import TwoAxisHelicoid.OtherHalfLemmaA
import TwoAxisHelicoid.OtherHalfDiskData
import Mathlib.Analysis.Calculus.BumpFunction.Basic

/-!
# Lemma B Steps 1–2: 1-Lipschitz E-trap barrier and X23 tilted-slab horizontal graph

Formalizes Steps 1 and 2 of Lemma B (`cm3-case-i-and-ii13b.md` §1.3), fixing BOTH the Step-2
constant slips (`31ρ*/64` and `1/√2`) and the tilted base-plane slip (X23), via a completely
elementary globally `C^∞` 1-Lipschitz test function `F_k : barrierRegularLocus Q → ℝ` fed
directly into `edist_le_riemannianEDist_of_differential_bound`:

* `otherHalfSmoothTransBound`: universal upper bound `M ≥ 1` on `|deriv Real.smoothTransition t|`.
* `otherHalfLemmaBRs`, `otherHalfLemmaBRg`, `otherHalfLemmaBHMax`: universal geometric scales
  proportional to `ρ*`.
* `otherHalf_lemmaB_step2_compact_ball`: exact compactness of the closed intrinsic `2 * R_s`-ball
  around any `p` with `‖Π(Q p)‖ ∈ [63ρ*/64, 65ρ*/64]` that either lies in `E₁` at band angle
  distance `≥ π` from `φ₁, φ₂`, or lies outside `E₁` (remaining valid past the band ends `φ_a, φ_b`).
* `otherHalf_lemmaB_step12_local_graph`: combines Step 2 with
  `barrier_regular_intrinsic_tilted_slab_horizontal_graph` (X23) to produce a `1/1600`-Lipschitz
  horizontal smooth graph on `ball z_p (otherHalfLemmaBRg ρ*)` inside `Q '' ball 0 1`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Function Manifold Bundle Topology InnerProductSpace Metric
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Universal `Real.smoothTransition` derivative bound and Lemma B scales -/

/-- Universal upper bound `M ≥ 1` on `|deriv Real.smoothTransition t|` over all `t : ℝ`. -/
def otherHalfSmoothTransBound : ℝ :=
  max 1 (sSup ((fun t => |deriv Real.smoothTransition t|) '' Icc (0:ℝ) 1))

theorem otherHalfSmoothTransBound_ge_one : 1 ≤ otherHalfSmoothTransBound :=
  le_max_left _ _

theorem otherHalfSmoothTransBound_pos : 0 < otherHalfSmoothTransBound :=
  lt_of_lt_of_le zero_lt_one otherHalfSmoothTransBound_ge_one

theorem abs_deriv_smoothTransition_le (t : ℝ) :
    |deriv Real.smoothTransition t| ≤ otherHalfSmoothTransBound := by
  have hcont : Continuous (fun s => |deriv Real.smoothTransition s|) :=
    ((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).continuous_deriv le_rfl).abs
  have hbdd : BddAbove ((fun s => |deriv Real.smoothTransition s|) '' Icc (0:ℝ) 1) :=
    isCompact_Icc.bddAbove_image hcont.continuousOn
  by_cases ht : t ∈ Icc (0:ℝ) 1
  · exact (le_csSup hbdd ⟨t, ht, rfl⟩).trans (le_max_right _ _)
  · have hzero : deriv Real.smoothTransition t = 0 := by
      rcases not_and_or.mp ht with hlt | hgt
      · push Not at hlt
        have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
          filter_upwards [isOpen_Iio.mem_nhds hlt] with s hs
          exact Real.smoothTransition.zero_of_nonpos hs.le
        rw [hev.deriv_eq, deriv_const]
      · push Not at hgt
        have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
          filter_upwards [isOpen_Ioi.mem_nhds hgt] with s hs
          exact Real.smoothTransition.one_of_one_le hs.le
        rw [hev.deriv_eq, deriv_const]
    rw [hzero, abs_zero]
    exact otherHalfSmoothTransBound_pos.le

/-- Intrinsic compactness radius `R_s` for Lemma B Step 2 (`2 * R_s = ρ* / (40 * M)`). -/
def otherHalfLemmaBRs (ρstar : ℝ) : ℝ :=
  ρstar / (80 * otherHalfSmoothTransBound)

/-- Horizontal `1/1600`-graph radius `r_G` for Lemma B Step 1–2. -/
def otherHalfLemmaBRg (ρstar : ℝ) : ℝ :=
  otherHalfLemmaBRs ρstar / universalStableCurvatureConstant * ((1 / 1600 : ℝ) / 163577856)

/-- Maximum tilted-slab half-thickness `H` for Lemma B (satisfies both Step-1 `1/1600`-slope
and R1 thinness `4 * H ≤ (r_G / 16) / 100`). -/
def otherHalfLemmaBHMax (ρstar : ℝ) : ℝ :=
  otherHalfLemmaBRg ρstar / 10000

/-- Maximum slab normal tilt `θ_tilt` relative to `verticalUnit` for Lemma B (X23). -/
def otherHalfLemmaBTiltMax : ℝ := 1 / 480000

theorem otherHalfLemmaBRs_pos {ρstar : ℝ} (hρ : 0 < ρstar) : 0 < otherHalfLemmaBRs ρstar := by
  unfold otherHalfLemmaBRs
  have hM := otherHalfSmoothTransBound_pos
  positivity

theorem otherHalfLemmaBRg_pos {ρstar : ℝ} (hρ : 0 < ρstar) : 0 < otherHalfLemmaBRg ρstar := by
  unfold otherHalfLemmaBRg
  have hRs := otherHalfLemmaBRs_pos hρ
  have hC : 0 < universalStableCurvatureConstant :=
    lt_of_lt_of_le zero_lt_one universalStableCurvatureConstant_ge_one
  positivity

theorem otherHalfLemmaBHMax_pos {ρstar : ℝ} (hρ : 0 < ρstar) : 0 < otherHalfLemmaBHMax ρstar := by
  unfold otherHalfLemmaBHMax
  exact div_pos (otherHalfLemmaBRg_pos hρ) (by norm_num)

/-! ### 2. Smooth 1D bump helper -/

/-- Smooth double-sided bump `χ(x) = st((x - a)/(b - a)) * st((d - x)/(d - c))`:
`1` on `[b, c]`, `0` outside `(a, d)`, values in `[0, 1]`, derivative bounded by
`M * (1/(b - a) + 1/(d - c))`. -/
def otherHalfSmoothBump (a b c d x : ℝ) : ℝ :=
  Real.smoothTransition ((x - a) / (b - a)) * Real.smoothTransition ((d - x) / (d - c))

theorem otherHalfSmoothBump_contDiff (a b c d : ℝ) :
    ContDiff ℝ ∞ (otherHalfSmoothBump a b c d) := by
  unfold otherHalfSmoothBump
  exact (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))

theorem otherHalfSmoothBump_bounds (a b c d x : ℝ) :
    0 ≤ otherHalfSmoothBump a b c d x ∧ otherHalfSmoothBump a b c d x ≤ 1 := by
  unfold otherHalfSmoothBump
  have h1 := Real.smoothTransition.nonneg ((x - a) / (b - a))
  have h2 := Real.smoothTransition.le_one ((x - a) / (b - a))
  have h3 := Real.smoothTransition.nonneg ((d - x) / (d - c))
  have h4 := Real.smoothTransition.le_one ((d - x) / (d - c))
  exact ⟨mul_nonneg h1 h3, by nlinarith⟩

theorem otherHalfSmoothBump_eq_one {a b c d x : ℝ} (hab : a < b) (hcd : c < d)
    (hxb : b ≤ x) (hxc : x ≤ c) : otherHalfSmoothBump a b c d x = 1 := by
  unfold otherHalfSmoothBump
  have h1 : 1 ≤ (x - a) / (b - a) := (one_le_div (sub_pos.mpr hab)).mpr (by linarith)
  have h2 : 1 ≤ (d - x) / (d - c) := (one_le_div (sub_pos.mpr hcd)).mpr (by linarith)
  rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h2, mul_one]

theorem otherHalfSmoothBump_eq_zero_of_le {a b c d x : ℝ} (hab : a < b) (hxa : x ≤ a) :
    otherHalfSmoothBump a b c d x = 0 := by
  unfold otherHalfSmoothBump
  have h1 : (x - a) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.mpr hab).le
  rw [Real.smoothTransition.zero_of_nonpos h1, zero_mul]

theorem otherHalfSmoothBump_eq_zero_of_ge {a b c d x : ℝ} (hcd : c < d) (hdx : d ≤ x) :
    otherHalfSmoothBump a b c d x = 0 := by
  unfold otherHalfSmoothBump
  have h2 : (d - x) / (d - c) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.mpr hcd).le
  rw [Real.smoothTransition.zero_of_nonpos h2, mul_zero]

theorem otherHalfSmoothBump_abs_deriv_le {a b c d : ℝ} (hab : a < b) (hcd : c < d) (x : ℝ) :
    |deriv (otherHalfSmoothBump a b c d) x| ≤
      otherHalfSmoothTransBound * (1 / (b - a) + 1 / (d - c)) := by
  let f₁ : ℝ → ℝ := fun y => Real.smoothTransition ((y - a) / (b - a))
  let f₂ : ℝ → ℝ := fun y => Real.smoothTransition ((d - y) / (d - c))
  have hf₁ : HasDerivAt f₁ (deriv Real.smoothTransition ((x - a) / (b - a)) * (1 / (b - a))) x := by
    have hlin : HasDerivAt (fun y => (y - a) / (b - a)) (1 / (b - a)) x :=
      ((hasDerivAt_id x).sub_const a).div_const (b - a)
    have hst : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition ((x - a) / (b - a)))
        ((x - a) / (b - a)) :=
      ((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).contDiffAt.differentiableAt one_ne_zero).hasDerivAt
    exact hst.comp x hlin
  have hf₂ : HasDerivAt f₂ (deriv Real.smoothTransition ((d - x) / (d - c)) * (-(1 / (d - c)))) x := by
    have hlin : HasDerivAt (fun y => (d - y) / (d - c)) (-(1 / (d - c))) x := by
      have hsub : HasDerivAt (fun y => d - y) (-1) x := (hasDerivAt_id x).const_sub d
      simpa [neg_div] using hsub.div_const (d - c)
    have hst : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition ((d - x) / (d - c)))
        ((d - x) / (d - c)) :=
      ((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).contDiffAt.differentiableAt one_ne_zero).hasDerivAt
    exact hst.comp x hlin
  have hprod : HasDerivAt (otherHalfSmoothBump a b c d)
      (deriv Real.smoothTransition ((x - a) / (b - a)) * (1 / (b - a)) * f₂ x +
        f₁ x * (deriv Real.smoothTransition ((d - x) / (d - c)) * (-(1 / (d - c))))) x :=
    hf₁.mul hf₂
  rw [hprod.deriv]
  have h1 := abs_deriv_smoothTransition_le ((x - a) / (b - a))
  have h2 := abs_deriv_smoothTransition_le ((d - x) / (d - c))
  have hf₁_nn : 0 ≤ f₁ x := Real.smoothTransition.nonneg _
  have hf₁_le : f₁ x ≤ 1 := Real.smoothTransition.le_one _
  have hf₂_nn : 0 ≤ f₂ x := Real.smoothTransition.nonneg _
  have hf₂_le : f₂ x ≤ 1 := Real.smoothTransition.le_one _
  have hba : 0 < 1 / (b - a) := one_div_pos.mpr (sub_pos.mpr hab)
  have hdc : 0 < 1 / (d - c) := one_div_pos.mpr (sub_pos.mpr hcd)
  have hMpos : 0 < otherHalfSmoothTransBound := otherHalfSmoothTransBound_pos
  calc |deriv Real.smoothTransition ((x - a) / (b - a)) * (1 / (b - a)) * f₂ x +
          f₁ x * (deriv Real.smoothTransition ((d - x) / (d - c)) * -(1 / (d - c)))|
      ≤ |deriv Real.smoothTransition ((x - a) / (b - a)) * (1 / (b - a)) * f₂ x| +
          |f₁ x * (deriv Real.smoothTransition ((d - x) / (d - c)) * -(1 / (d - c)))| :=
        abs_add_le _ _
    _ = |deriv Real.smoothTransition ((x - a) / (b - a))| * (1 / (b - a)) * f₂ x +
          f₁ x * (|deriv Real.smoothTransition ((d - x) / (d - c))| * (1 / (d - c))) := by
        simp only [abs_mul, abs_neg, abs_of_pos hba, abs_of_pos hdc, abs_of_nonneg hf₁_nn,
          abs_of_nonneg hf₂_nn]
    _ ≤ otherHalfSmoothTransBound * (1 / (b - a)) * 1 +
          1 * (otherHalfSmoothTransBound * (1 / (d - c))) := by
        have hL : |deriv Real.smoothTransition ((x - a) / (b - a))| * (1 / (b - a)) * f₂ x ≤
            otherHalfSmoothTransBound * (1 / (b - a)) * 1 := by
          have hL1 : |deriv Real.smoothTransition ((x - a) / (b - a))| * (1 / (b - a)) ≤
              otherHalfSmoothTransBound * (1 / (b - a)) :=
            mul_le_mul_of_nonneg_right h1 hba.le
          exact mul_le_mul hL1 hf₂_le hf₂_nn (mul_nonneg hMpos.le hba.le)
        have hR : f₁ x * (|deriv Real.smoothTransition ((d - x) / (d - c))| * (1 / (d - c))) ≤
            1 * (otherHalfSmoothTransBound * (1 / (d - c))) := by
          have hR1 : |deriv Real.smoothTransition ((d - x) / (d - c))| * (1 / (d - c)) ≤
              otherHalfSmoothTransBound * (1 / (d - c)) :=
            mul_le_mul_of_nonneg_right h2 hdc.le
          exact mul_le_mul hf₁_le hR1 (mul_nonneg (abs_nonneg _) hdc.le) zero_le_one
        exact add_le_add hL hR
    _ = otherHalfSmoothTransBound * (1 / (b - a) + 1 / (d - c)) := by ring

/-! ### 3. Step 2: 1-Lipschitz E-trap barrier and intrinsic-ball compactness -/

/-- Horizontal projection `𝔼 →L[ℝ] ℂ` taking `(x₀, x₁, x₂)` to `x₀ + i x₁`. -/
def otherHalfStep2Proj : 𝔼 →L[ℝ] ℂ :=
  (spatialGraphProjection 0 1).comp surfaceCartesianEquiv.toContinuousLinearMap

theorem otherHalfStep2Proj_norm_le (x : 𝔼) : ‖otherHalfStep2Proj x‖ ≤ ‖x‖ := by
  have hsq : ‖otherHalfStep2Proj x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Complex.sq_norm, Complex.normSq_apply]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    change (x 0) * (x 0) + (x 1) * (x 1) ≤ (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2
    nlinarith
  nlinarith [norm_nonneg (otherHalfStep2Proj x), norm_nonneg x]

/-- The open wedge `W_k ⊆ E₁ \ Σ₁` around band angle `φ_k` (`|φ - φ_k| < π/4`, `ρ ∈ (ρ*/2, 5ρ*/4)`). -/
def otherHalfLemmaBWedge (r_in r_out φ_a φ_b : ℝ) (u : ℝ × ℝ → ℝ) (ρstar φ_k : ℝ) : Set 𝔼 :=
  coordinateToEuclidean ''
    (otherHalfBandMap ''
      {p ∈ otherHalfBandCoordSet r_in r_out φ_a φ_b u |
        p.1 ∈ Ioo (ρstar / 2) (5 * ρstar / 4) ∧ |p.2.1 - φ_k| < Real.pi / 4})

theorem otherHalfLemmaBWedge_isOpen {r_in r_out φ_a φ_b : ℝ} {u : ℝ × ℝ → ℝ}
    (hB : OtherHalfBand r_in r_out φ_a φ_b u) (ρstar φ_k : ℝ) :
    IsOpen (otherHalfLemmaBWedge r_in r_out φ_a φ_b u ρstar φ_k) := by
  have hU : IsOpen {p ∈ otherHalfBandCoordSet r_in r_out φ_a φ_b u |
      p.1 ∈ Ioo (ρstar / 2) (5 * ρstar / 4) ∧ |p.2.1 - φ_k| < Real.pi / 4} :=
    hB.coordSet_isOpen.inter
      ((isOpen_Ioo.preimage continuous_fst).inter
        (isOpen_lt (((continuous_fst.comp continuous_snd).sub continuous_const).abs) continuous_const))
  have him := hB.map_isOpen_image hU (fun _ h => h.1)
  have hopen := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toHomeomorph.isOpenMap _ him
  exact hopen

/-- The open sub-band wedge `W(k, φ_k) ⊆ R_k ⊆ E₁ \ Σ` around band angle `φ_k`
(`|φ - φ_k| < π/4`, `ρ ∈ (ρ*/2, 5ρ*/4)`). -/
def otherHalfLemmaBSubWedge {m : ℕ} (r_in r_out φ_a φ_b : ℝ) (u : ℝ × ℝ → ℝ)
    (g : Fin m → ℝ × ℝ → ℝ) (k : Fin (m + 1)) (ρstar φ_k : ℝ) : Set 𝔼 :=
  coordinateToEuclidean ''
    (otherHalfBandMap ''
      {p ∈ otherHalfSubBandCoord r_in r_out φ_a φ_b u g k |
        p.1 ∈ Ioo (ρstar / 2) (5 * ρstar / 4) ∧ |p.2.1 - φ_k| < Real.pi / 4})

theorem otherHalfLemmaBSubWedge_isOpen {m : ℕ} {r_in r_out φ_a φ_b : ℝ} {u : ℝ × ℝ → ℝ}
    {g : Fin m → ℝ × ℝ → ℝ} (hS : OtherHalfOrderedSheets r_in r_out φ_a φ_b u g)
    (k : Fin (m + 1)) (ρstar φ_k : ℝ) :
    IsOpen (otherHalfLemmaBSubWedge r_in r_out φ_a φ_b u g k ρstar φ_k) := by
  have hEq : otherHalfLemmaBSubWedge r_in r_out φ_a φ_b u g k ρstar φ_k =
      (coordinateToEuclidean '' otherHalfSubBand r_in r_out φ_a φ_b u g k) ∩
        otherHalfLemmaBWedge r_in r_out φ_a φ_b u ρstar φ_k := by
    ext y
    constructor
    · rintro ⟨P, ⟨p, ⟨hpk, hpr, hpφ⟩, rfl⟩, rfl⟩
      exact ⟨⟨otherHalfBandMap p, ⟨p, hpk, rfl⟩, rfl⟩,
        ⟨otherHalfBandMap p, ⟨p, ⟨hS.coord_subset k hpk, hpr, hpφ⟩, rfl⟩, rfl⟩⟩
    · rintro ⟨⟨P₁, ⟨p₁, hp₁, rfl⟩, hE₁⟩, ⟨P₂, ⟨p₂, ⟨hp₂b, hp₂r, hp₂φ⟩, rfl⟩, hE₂⟩⟩
      have hPeq : otherHalfBandMap p₁ = otherHalfBandMap p₂ := by
        have := hE₁.trans hE₂.symm
        simpa only [surfaceCartesian_toEuclidean] using congrArg surfaceCartesianEquiv this
      have hp_eq : p₁ = p₂ := hS.band.map_injOn (hS.coord_subset k hp₁) hp₂b hPeq
      subst hp_eq
      exact ⟨otherHalfBandMap p₁, ⟨p₁, ⟨hp₁, hp₂r, hp₂φ⟩, rfl⟩, hE₁⟩
  rw [hEq]
  have h1 : IsOpen (coordinateToEuclidean '' otherHalfSubBand r_in r_out φ_a φ_b u g k) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toHomeomorph.isOpenMap _
      (hS.subBand_isOpen k)
  exact h1.inter (otherHalfLemmaBWedge_isOpen hS.band ρstar φ_k)

set_option maxHeartbeats 800000 in
/-- **Lemma B Step 2 (exact sub-band 1-Lipschitz E-trap, fixing `31ρ*/64` and `1/√2`).**
Let `Q` be an unconditionally immersed F6 Morrey disk avoiding `u` and all sheets `g l` (`l : Fin m`),
with boundary `γU` covered by `{‖Π y‖ < ρ*/2} ∪ {‖Π y‖ > 5ρ*/4} ∪ W(k₁, φ₁) ∪ W(k₂, φ₂)` where
`φ₁, φ₂ ∈ [φ_a + 2π, φ_b - 2π]`. Then for ANY `p : barrierRegularLocus Q` with
`‖Π(Q p)‖ ∈ [63ρ*/64, 65ρ*/64]` that lies outside BOTH sub-band traps
`F₁ = R_{k₁} ∩ {|φ - φ₁| < π}` and `F₂ = R_{k₂} ∩ {|φ - φ₂| < π}` (including points outside `E₁`
or in any other sub-band `R_l`), the closed intrinsic ball
`{x | riemannianEDistOf (barrierRegularMetric hQ) p x ≤ ENNReal.ofReal (2 * otherHalfLemmaBRs ρ*)}`
is **compact**. -/
theorem otherHalf_lemmaB_step2_compact_ball
    {U : TopologicalSpace.Opens 𝔼} {gM : SmoothRiemannianMetric 𝓘(ℝ, 𝔼) U}
    {γU : freeLoop U} {q : C(closedDisk, U)} (hq : IsMorreyDisk gM γU q)
    {Q : ℂ → U} (hQ : SmoothDiskExtension (E := 𝔼) q Q)
    (hReg : (barrierRegularLocus Q : Set ℂ) = ball (0:ℂ) 1)
    {m : ℕ} {r_in r_out φ_a φ_b : ℝ} {u : ℝ × ℝ → ℝ} {g : Fin m → ℝ × ℝ → ℝ}
    (hS : OtherHalfOrderedSheets r_in r_out φ_a φ_b u g)
    {k₁ k₂ : Fin (m + 1)} {ρstar φ₁ φ₂ : ℝ} (hρ_pos : 0 < ρstar)
    (hr_in : r_in ≤ ρstar / 4) (hr_out : 3 * ρstar / 2 ≤ r_out)
    (hφ₁_in : φ_a + 2 * Real.pi ≤ φ₁ ∧ φ₁ ≤ φ_b - 2 * Real.pi)
    (hφ₂_in : φ_a + 2 * Real.pi ≤ φ₂ ∧ φ₂ ≤ φ_b - 2 * Real.pi)
    (avoidS1 : ∀ z ∈ ball (0:ℂ) 1,
      ∀ x ∈ Icc r_in r_out ×ˢ Icc φ_a (φ_b + 2 * Real.pi),
        (Q z : 𝔼) ≠ coordinateToEuclidean (otherHalfBandMap (x.1, x.2, u x)))
    (avoidG : ∀ z ∈ ball (0:ℂ) 1, ∀ l : Fin m,
      ∀ x ∈ otherHalfBandStrip r_in r_out φ_a φ_b,
        (Q z : 𝔼) ≠ coordinateToEuclidean (otherHalfBandMap (x.1, x.2, g l x)))
    (hγ_cover : ∀ θ : loopCircle,
      ‖otherHalfStep2Proj (γU θ : 𝔼)‖ < 3 * ρstar / 4 ∨
      9 * ρstar / 8 < ‖otherHalfStep2Proj (γU θ : 𝔼)‖ ∨
      (γU θ : 𝔼) ∈ otherHalfLemmaBSubWedge r_in r_out φ_a φ_b u g k₁ ρstar φ₁ ∨
      (γU θ : 𝔼) ∈ otherHalfLemmaBSubWedge r_in r_out φ_a φ_b u g k₂ ρstar φ₂)
    (p : barrierRegularLocus Q)
    (hp_rad : 63 * ρstar / 64 ≤ ‖otherHalfStep2Proj (Q p : 𝔼)‖ ∧
      ‖otherHalfStep2Proj (Q p : 𝔼)‖ ≤ 65 * ρstar / 64)
    (hp_out₁ : ∀ q_c ∈ otherHalfSubBandCoord r_in r_out φ_a φ_b u g k₁,
      (Q p : 𝔼) = coordinateToEuclidean (otherHalfBandMap q_c) → Real.pi ≤ |q_c.2.1 - φ₁|)
    (hp_out₂ : ∀ q_c ∈ otherHalfSubBandCoord r_in r_out φ_a φ_b u g k₂,
      (Q p : 𝔼) = coordinateToEuclidean (otherHalfBandMap q_c) → Real.pi ≤ |q_c.2.1 - φ₂|) :
    IsCompact {x : barrierRegularLocus Q |
      riemannianEDistOf (barrierRegularMetric hQ) p x ≤
        ENNReal.ofReal (2 * otherHalfLemmaBRs ρstar)} := by
  let hB := hS.band
  let N := barrierRegularLocus Q
  let R_s := otherHalfLemmaBRs ρstar
  have hRs_pos : 0 < R_s := otherHalfLemmaBRs_pos hρ_pos
  have hM1 : 1 ≤ otherHalfSmoothTransBound := otherHalfSmoothTransBound_ge_one
  have hMpos : 0 < otherHalfSmoothTransBound := otherHalfSmoothTransBound_pos
  let W_rad : Set 𝔼 :=
    {y : 𝔼 | ‖otherHalfStep2Proj y‖ < 3 * ρstar / 4 ∨ 9 * ρstar / 8 < ‖otherHalfStep2Proj y‖}
  let W₁ := otherHalfLemmaBSubWedge r_in r_out φ_a φ_b u g k₁ ρstar φ₁
  let W₂ := otherHalfLemmaBSubWedge r_in r_out φ_a φ_b u g k₂ ρstar φ₂
  let W : Set 𝔼 := W_rad ∪ (W₁ ∪ W₂)
  have hW_open : IsOpen W :=
    ((isOpen_lt otherHalfStep2Proj.continuous.norm continuous_const).union
      (isOpen_lt continuous_const otherHalfStep2Proj.continuous.norm)).union
      ((otherHalfLemmaBSubWedge_isOpen hS k₁ ρstar φ₁).union
        (otherHalfLemmaBSubWedge_isOpen hS k₂ ρstar φ₂))
  have hW_loop : ∀ θ : loopCircle, (γU θ : 𝔼) ∈ W := by
    intro θ
    rcases hγ_cover θ with h | h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  -- Key claim: for any sub-band `k` and `φ_k ∈ [φ_a + 2π, φ_b - 2π]` with `hp_out_k`, no `x` in the `2 R_s`-ball lies in `W(k, φ_k)`.
  have hmiss_wedge : ∀ (k : Fin (m + 1)) (φ_k : ℝ), φ_a + 2 * Real.pi ≤ φ_k → φ_k ≤ φ_b - 2 * Real.pi →
      (∀ q_c ∈ otherHalfSubBandCoord r_in r_out φ_a φ_b u g k,
        (Q p : 𝔼) = coordinateToEuclidean (otherHalfBandMap q_c) → Real.pi ≤ |q_c.2.1 - φ_k|) →
      ∀ x : N, riemannianEDistOf (barrierRegularMetric hQ) p x ≤ ENNReal.ofReal (2 * R_s) →
        (Q x : 𝔼) ∉ otherHalfLemmaBSubWedge r_in r_out φ_a φ_b u g k ρstar φ_k := by
    intro k φ_k hφk_lo hφk_hi hpk_far x hx_ball hx_W
    -- Build the globally `C^∞` 1-Lipschitz bump function `F : N → ℝ` supported inside `R_k`.
    let χ_r : ℝ → ℝ := otherHalfSmoothBump (ρstar / 3) (ρstar / 2) (5 * ρstar / 4) (4 * ρstar / 3)
    let χ_φ : ℝ → ℝ := otherHalfSmoothBump (φ_k - 3 * Real.pi / 4) (φ_k - Real.pi / 4)
      (φ_k + Real.pi / 4) (φ_k + 3 * Real.pi / 4)
    let A : ℝ := ρstar / (30 * otherHalfSmoothTransBound)
    have hA_pos : 0 < A := by dsimp [A]; positivity
    let Ek_E : Set 𝔼 := coordinateToEuclidean '' otherHalfSubBand r_in r_out φ_a φ_b u g k
    classical
    let F : N → ℝ := fun z =>
      if h : (Q z : 𝔼) ∈ Ek_E then
        let q_c := (hB.homeomorph.symm ⟨surfaceCartesianEquiv (Q z : 𝔼), by
          obtain ⟨P, ⟨qc, hqc, rfl⟩, hEq⟩ := h
          have : surfaceCartesianEquiv (Q z : 𝔼) = otherHalfBandMap qc := by
            rw [← hEq]; exact surfaceCartesian_toEuclidean _
          rw [this]; exact ⟨qc, hS.coord_subset k hqc, rfl⟩⟩).1
        A * χ_r q_c.1 * χ_φ q_c.2.1
      else 0
    -- Compute `F` on any `z : N` with `(Q z : 𝔼) = coordinateToEuclidean (otherHalfBandMap q_c)` (`q_c ∈ subBand k`).
    have hF_band : ∀ (z : N) (q_c : ℝ × ℝ × ℝ), q_c ∈ otherHalfSubBandCoord r_in r_out φ_a φ_b u g k →
        (Q z : 𝔼) = coordinateToEuclidean (otherHalfBandMap q_c) →
        F z = A * χ_r q_c.1 * χ_φ q_c.2.1 := by
      intro z q_c hqc hQz
      have hmem : (Q z : 𝔼) ∈ Ek_E := ⟨otherHalfBandMap q_c, ⟨q_c, hqc, rfl⟩, hQz.symm⟩
      dsimp only [F]
      rw [dite_eq_left hmem]
      have hsymm : ∀ h' : surfaceCartesianEquiv (Q z : 𝔼) ∈ otherHalfBandSpace r_in r_out φ_a φ_b u,
          (hB.homeomorph.symm ⟨surfaceCartesianEquiv (Q z : 𝔼), h'⟩).1 = q_c := by
        intro h'
        have hP : surfaceCartesianEquiv (Q z : 𝔼) = otherHalfBandMap q_c := by
          rw [hQz]; exact surfaceCartesian_toEuclidean _
        have h1 : (⟨surfaceCartesianEquiv (Q z : 𝔼), h'⟩ : otherHalfBandSpace r_in r_out φ_a φ_b u) =
            hB.homeomorph ⟨q_c, hS.coord_subset k hqc⟩ := Subtype.ext hP
        have h2 := congrArg (fun v => (hB.homeomorph.symm v).1) h1
        simpa only [Homeomorph.symm_apply_apply] using h2
      rw [hsymm]
    -- Show `F` is `C¹` (`ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 1 F`) and `1`-Lipschitz for `barrierRegularMetric hQ`.
    have hQ_sm : ContDiffOn ℝ ∞ (fun w : ℂ => (Q w : 𝔼)) (N : Set ℂ) :=
      canonical_domain_extension_smoothOn hQ N (barrierRegularLocus_inside Q)
    have hF_loc : ∀ z : N, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 1 F z ∧
        ∀ v : TangentSpace 𝓘(ℝ, ℂ) z,
          ‖mvfderiv 𝓘(ℝ, ℂ) F z v‖ ≤ ‖fderiv ℝ (fun w : ℂ => (Q w : 𝔼)) z.1 v‖ := by
      intro z
      by_cases hzE : (Q z : 𝔼) ∈ Ek_E
      · -- Case 1: `Q z ∈ R_k` (open!), locally expressed via smooth polar coordinates `(‖z_h‖, φloc z_h)`.
        obtain ⟨P, ⟨q_c, hqc_sub, rfl⟩, hQz_eq⟩ := hzE
        have hqc : q_c ∈ otherHalfBandCoordSet r_in r_out φ_a φ_b u := hS.coord_subset k hqc_sub
        have hQz : (Q z : 𝔼) = coordinateToEuclidean (otherHalfBandMap q_c) := hQz_eq.symm
        let φ₀ : ℝ := q_c.2.1
        have hρ_pos_c : 0 < q_c.1 := hB.r_in_pos.trans hqc.1.1
        have hEk_open : IsOpen Ek_E :=
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toHomeomorph.isOpenMap _
            (hS.subBand_isOpen k)
        have hQ_cont : Continuous (fun y : N => (Q y : 𝔼)) :=
          (hQ_sm.continuousOn).comp_continuous continuous_subtype_val (fun y => y.2)
        have hnhds_Ek : {y : N | (Q y : 𝔼) ∈ Ek_E} ∈ 𝓝 z :=
          (hEk_open.preimage hQ_cont).mem_nhds ⟨otherHalfBandMap q_c, ⟨q_c, hqc_sub, rfl⟩, hQz_eq⟩
        have hproj_z : otherHalfStep2Proj (Q z : 𝔼) = (q_c.1 : ℂ) * Complex.exp ((φ₀ : ℂ) * I) := by
          rw [hQz]; change spatialGraphProjection 0 1 (surfaceCartesianEquiv (coordinateToEuclidean (otherHalfBandMap q_c))) = _
          rw [surfaceCartesian_toEuclidean]; exact spatialGraphProjection_otherHalfBandMap q_c
        have hrot_z : otherHalfStep2Proj (Q z : 𝔼) * Complex.exp (-(φ₀ : ℂ) * I) = (q_c.1 : ℂ) := by
          rw [hproj_z, mul_assoc, ← Complex.exp_add]
          have h0 : (φ₀ : ℂ) * I + -(φ₀ : ℂ) * I = 0 := by ring
          rw [h0, Complex.exp_zero, mul_one]
        have hslit_z : otherHalfStep2Proj (Q z : 𝔼) * Complex.exp (-(φ₀ : ℂ) * I) ∈ Complex.slitPlane := by
          rw [hrot_z, Complex.mem_slitPlane_iff]; left; simp [hρ_pos_c]
        -- Continuity of band angle `q_y.2.1` near `z` keeps `|q_y.2.1 - φ₀| < π`, so `otherHalfLocalPolarInv φ₀` recovers `(q_y.1, q_y.2.1)`!
        have hnhds_ang : ∀ᶠ (y : N) in 𝓝 z,
            ∃ q_y ∈ otherHalfSubBandCoord r_in r_out φ_a φ_b u g k,
              (Q y : 𝔼) = coordinateToEuclidean (otherHalfBandMap q_y) ∧ |q_y.2.1 - φ₀| < Real.pi := by
          have hsymm_cont : ContinuousAt
              (fun P : otherHalfBandSpace r_in r_out φ_a φ_b u => (hB.homeomorph.symm P).1.2.1)
              ⟨otherHalfBandMap q_c, ⟨q_c, hqc, rfl⟩⟩ :=
            ((continuous_fst.comp continuous_snd).comp
              (continuous_subtype_val.comp hB.homeomorph.symm.continuous)).continuousAt
          have hval : (hB.homeomorph.symm ⟨otherHalfBandMap q_c, ⟨q_c, hqc, rfl⟩⟩).1.2.1 = φ₀ := by
            have : (⟨otherHalfBandMap q_c, ⟨q_c, hqc, rfl⟩⟩ : otherHalfBandSpace r_in r_out φ_a φ_b u) =
                hB.homeomorph ⟨q_c, hqc⟩ := rfl
            rw [this, Homeomorph.symm_apply_apply]
          have hopen_Ioo : {P : otherHalfBandSpace r_in r_out φ_a φ_b u |
              |(hB.homeomorph.symm P).1.2.1 - φ₀| < Real.pi} ∈
              𝓝 (⟨otherHalfBandMap q_c, ⟨q_c, hqc, rfl⟩⟩ : otherHalfBandSpace r_in r_out φ_a φ_b u) :=
            ((hsymm_cont.sub continuousAt_const).abs).preimage_mem_nhds
              (isOpen_Iio.mem_nhds (by
                change |(hB.homeomorph.symm ⟨otherHalfBandMap q_c, ⟨q_c, hqc, rfl⟩⟩).1.2.1 - φ₀| < Real.pi
                rw [hval, sub_self, abs_zero]; exact Real.pi_pos))
          rw [nhds_induced] at hopen_Ioo
          obtain ⟨V_s, hVs_nhds, hVs_sub⟩ := hopen_Ioo
          have hcart_cont : Continuous (fun y : N => surfaceCartesianEquiv (Q y : 𝔼)) :=
            surfaceCartesianEquiv.continuous.comp hQ_cont
          have hVs_y : (fun y : N => surfaceCartesianEquiv (Q y : 𝔼)) ⁻¹' V_s ∈ 𝓝 z :=
            hcart_cont.continuousAt.preimage_mem_nhds (by
              have : surfaceCartesianEquiv (Q z : 𝔼) = otherHalfBandMap q_c := by
                rw [hQz]; exact surfaceCartesian_toEuclidean _
              rwa [this])
          filter_upwards [hnhds_Ek, hVs_y] with y hyE hyV
          obtain ⟨Py, ⟨qy, hqy_sub, rfl⟩, hQy_eq⟩ := hyE
          have hqy : qy ∈ otherHalfBandCoordSet r_in r_out φ_a φ_b u := hS.coord_subset k hqy_sub
          have hQy : (Q y : 𝔼) = coordinateToEuclidean (otherHalfBandMap qy) := hQy_eq.symm
          have hcart_y : surfaceCartesianEquiv (Q y : 𝔼) = otherHalfBandMap qy := by
            rw [hQy]; exact surfaceCartesian_toEuclidean _
          have hyV' : otherHalfBandMap qy ∈ V_s := hcart_y ▸ hyV
          have hlt := hVs_sub (a := ⟨otherHalfBandMap qy, ⟨qy, hqy, rfl⟩⟩) hyV'
          have hqy_eq : (hB.homeomorph.symm ⟨otherHalfBandMap qy, ⟨qy, hqy, rfl⟩⟩).1.2.1 = qy.2.1 := by
            have : (⟨otherHalfBandMap qy, ⟨qy, hqy, rfl⟩⟩ : otherHalfBandSpace r_in r_out φ_a φ_b u) =
                hB.homeomorph ⟨qy, hqy⟩ := rfl
            rw [this, Homeomorph.symm_apply_apply]
          exact ⟨qy, hqy_sub, hQy, hqy_eq ▸ hlt⟩
        -- Local smooth formula `G : ℂ → ℝ` agreeing with `F` near `z`.
        let r_fn : ℂ → ℝ := fun w => ‖otherHalfStep2Proj (Q w : 𝔼)‖
        let φ_fn : ℂ → ℝ := fun w => φ₀ + Complex.arg (otherHalfStep2Proj (Q w : 𝔼) * Complex.exp (-(φ₀ : ℂ) * I))
        let G : ℂ → ℝ := fun w => A * χ_r (r_fn w) * χ_φ (φ_fn w)
        have hF_eq_G : F =ᶠ[𝓝 z] fun y : N => G y.1 := by
          filter_upwards [hnhds_ang] with y ⟨qy, hqy_sub, hQy, hlt⟩
          have hqy : qy ∈ otherHalfBandCoordSet r_in r_out φ_a φ_b u := hS.coord_subset k hqy_sub
          rw [hF_band y qy hqy_sub hQy]
          have hinv := otherHalfLocalPolarInv_left_inv (φ₀ := φ₀) (hB.r_in_pos.trans hqy.1.1) hlt
          have hcart_y : surfaceCartesianEquiv (Q y : 𝔼) = otherHalfBandMap qy := by
            rw [hQy]; exact surfaceCartesian_toEuclidean _
          have hr_eq : r_fn y.1 = qy.1 := by
            dsimp [r_fn, otherHalfStep2Proj]
            change ‖spatialGraphProjection 0 1 (surfaceCartesianEquiv (Q y : 𝔼))‖ = qy.1
            rw [hcart_y]
            exact congrArg Prod.fst hinv
          have hφ_eq : φ_fn y.1 = qy.2.1 := by
            dsimp [φ_fn, otherHalfStep2Proj]
            change φ₀ + Complex.arg (spatialGraphProjection 0 1 (surfaceCartesianEquiv (Q y : 𝔼)) *
              Complex.exp (-(φ₀ : ℂ) * I)) = qy.2.1
            rw [hcart_y]
            exact congrArg (fun t : ℝ × ℝ × ℝ => t.2.1) hinv
          dsimp [G]; rw [hr_eq, hφ_eq]
        -- Smoothness and derivative bound of `G` at `z.1`.
        have hQ_at : ContDiffAt ℝ ∞ (fun w : ℂ => (Q w : 𝔼)) z.1 :=
          hQ_sm.contDiffAt (N.isOpen.mem_nhds z.2)
        have hproj_at : ContDiffAt ℝ ∞ (fun w : ℂ => otherHalfStep2Proj (Q w : 𝔼)) z.1 :=
          otherHalfStep2Proj.contDiff.contDiffAt.comp z.1 hQ_at
        have hproj_ne : otherHalfStep2Proj (Q z : 𝔼) ≠ 0 := by
          intro h0
          have := congrArg norm h0
          rw [hproj_z, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos_c.le,
            Complex.norm_exp_ofReal_mul_I, mul_one, norm_zero] at this
          linarith
        have hr_at : ContDiffAt ℝ ∞ r_fn z.1 := hproj_at.norm ℝ hproj_ne
        have hφ_at : ContDiffAt ℝ ∞ φ_fn z.1 := by
          have hrot_at : ContDiffAt ℝ ∞ (fun w : ℂ => otherHalfStep2Proj (Q w : 𝔼) *
              Complex.exp (-(φ₀ : ℂ) * I)) z.1 := hproj_at.mul contDiffAt_const
          change ContDiffAt ℝ ∞ (fun w : ℂ => φ₀ + (Complex.arg ∘ fun w =>
            otherHalfStep2Proj (Q w : 𝔼) * Complex.exp (-(φ₀ : ℂ) * I)) w) z.1
          exact contDiffAt_const.add ((otherHalf_arg_contDiffAt_slitPlane hslit_z).comp z.1 hrot_at)
        have hG_at : ContDiffAt ℝ ∞ G z.1 :=
          (contDiffAt_const.mul ((otherHalfSmoothBump_contDiff _ _ _ _).contDiffAt.comp z.1 hr_at)).mul
            ((otherHalfSmoothBump_contDiff _ _ _ _).contDiffAt.comp z.1 hφ_at)
        have hF_mdiff : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 1 F z := by
          have hG_m : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 1 (fun y : N => G y.1) z :=
            (hG_at.of_le (by simp)).contMDiffAt.comp z contMDiff_subtype_val.contMDiffAt
          exact hG_m.congr_of_eventuallyEq hF_eq_G
        refine ⟨hF_mdiff, fun v => ?_⟩
        -- `mvfderiv F z v = fderiv ℝ G z.1 v`.
        have hmf : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) F z : ℂ →L[ℝ] ℝ) = fderiv ℝ G z.1 := by
          rw [hF_eq_G.mfderiv_eq]
          exact Eq.trans (mfderiv_restrict_open G N z) mfderiv_eq_fderiv
        have hmv : ‖mvfderiv 𝓘(ℝ, ℂ) F z v‖ = |fderiv ℝ G z.1 v| := by
          have hv : mvfderiv 𝓘(ℝ, ℂ) F z v = fderiv ℝ G z.1 v :=
            congrArg (fun L : ℂ →L[ℝ] ℝ => L v) hmf
          rw [hv, Real.norm_eq_abs]
        rw [hmv]
        -- Chain rule on `G = A * χ_r(r_fn) * χ_φ(φ_fn)` at `z.1`.
        have hχr_d : HasDerivAt χ_r (deriv χ_r (r_fn z.1)) (r_fn z.1) :=
          ((otherHalfSmoothBump_contDiff _ _ _ _).contDiffAt.differentiableAt (by simp)).hasDerivAt
        have hχφ_d : HasDerivAt χ_φ (deriv χ_φ (φ_fn z.1)) (φ_fn z.1) :=
          ((otherHalfSmoothBump_contDiff _ _ _ _).contDiffAt.differentiableAt (by simp)).hasDerivAt
        have hr_d : HasFDerivAt r_fn (fderiv ℝ r_fn z.1) z.1 :=
          (hr_at.differentiableAt (by simp)).hasFDerivAt
        have hφ_d : HasFDerivAt φ_fn (fderiv ℝ φ_fn z.1) z.1 :=
          (hφ_at.differentiableAt (by simp)).hasFDerivAt
        have h1d : HasFDerivAt (fun w => A * χ_r (r_fn w))
            (A • (deriv χ_r (r_fn z.1) • fderiv ℝ r_fn z.1)) z.1 :=
          (hχr_d.comp_hasFDerivAt z.1 hr_d).const_mul A
        have h2d : HasFDerivAt (fun w => χ_φ (φ_fn w))
            (deriv χ_φ (φ_fn z.1) • fderiv ℝ φ_fn z.1) z.1 :=
          hχφ_d.comp_hasFDerivAt z.1 hφ_d
        have hGd := h1d.mul h2d
        have hGv : fderiv ℝ G z.1 v =
            (A * χ_r (r_fn z.1)) * (deriv χ_φ (φ_fn z.1) * fderiv ℝ φ_fn z.1 v) +
            χ_φ (φ_fn z.1) * (A * (deriv χ_r (r_fn z.1) * fderiv ℝ r_fn z.1 v)) := by
          have hGd' : HasFDerivAt G _ z.1 := hGd
          have h1 := congrArg (fun L : ℂ →L[ℝ] ℝ => L v) hGd'.fderiv
          rw [h1]
          change (A * χ_r (r_fn z.1)) * (deriv χ_φ (φ_fn z.1) * fderiv ℝ φ_fn z.1 v) +
            χ_φ (φ_fn z.1) * (A * (deriv χ_r (r_fn z.1) * fderiv ℝ r_fn z.1 v)) = _
          rfl
        -- Bound `|fderiv ℝ r_fn z.1 v| ≤ ‖dQ v‖` and `|fderiv ℝ φ_fn z.1 v| ≤ ‖dQ v‖ / r_fn z.1`.
        have hQd : HasFDerivAt (fun w : ℂ => (Q w : 𝔼)) (fderiv ℝ (fun w : ℂ => (Q w : 𝔼)) z.1) z.1 :=
          (hQ_at.differentiableAt (by simp)).hasFDerivAt
        have hPd : HasFDerivAt (fun w : ℂ => otherHalfStep2Proj (Q w : 𝔼))
            (otherHalfStep2Proj.comp (fderiv ℝ (fun w : ℂ => (Q w : 𝔼)) z.1)) z.1 :=
          otherHalfStep2Proj.hasFDerivAt.comp z.1 hQd
        have hr_norm_le : |fderiv ℝ r_fn z.1 v| ≤ ‖fderiv ℝ (fun w : ℂ => (Q w : 𝔼)) z.1 v‖ := by
          have hpos_r : 0 < ‖otherHalfStep2Proj (Q z : 𝔼)‖ := norm_pos_iff.mpr hproj_ne
          have hsq_pos : 0 < ⟪otherHalfStep2Proj (Q z : 𝔼), otherHalfStep2Proj (Q z : 𝔼)⟫ := by
            rw [real_inner_self_eq_norm_sq]; positivity
          have hsq_d := hPd.inner ℝ hPd
          have hsqrt_d0 := (Real.hasDerivAt_sqrt hsq_pos.ne').comp_hasFDerivAt z.1 hsq_d
          have hEq_r : ((fun x => Real.sqrt x) ∘
              fun w => ⟪otherHalfStep2Proj (Q w : 𝔼), otherHalfStep2Proj (Q w : 𝔼)⟫) = r_fn := by
            funext w; change Real.sqrt ⟪otherHalfStep2Proj (Q w : 𝔼), otherHalfStep2Proj (Q w : 𝔼)⟫ = _
            rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
          have hsqrt_d : HasFDerivAt r_fn _ z.1 := hEq_r ▸ hsqrt_d0
          have hv : fderiv ℝ r_fn z.1 v =
              ‖otherHalfStep2Proj (Q z : 𝔼)‖⁻¹ *
                ⟪otherHalfStep2Proj (Q z : 𝔼), otherHalfStep2Proj (fderiv ℝ (fun w : ℂ => (Q w : 𝔼)) z.1 v)⟫ := by
            have h1 := congrArg (fun L : ℂ →L[ℝ] ℝ => L v) hsqrt_d.fderiv
            rw [h1]
            change (1 / (2 * Real.sqrt ⟪otherHalfStep2Proj (Q z : 𝔼), otherHalfStep2Proj (Q z : 𝔼)⟫)) *
              (⟪otherHalfStep2Proj (Q z : 𝔼), otherHalfStep2Proj (fderiv ℝ (fun w : ℂ => (Q w : 𝔼)) z.1 v)⟫ +
                ⟪otherHalfStep2Proj (fderiv ℝ (fun w : ℂ => (Q w : 𝔼)) z.1 v), otherHalfStep2Proj (Q z : 𝔼)⟫) = _
            rw [real_inner_self_eq_norm_sq, Real.sqrt_sq hpos_r.le,
              real_inner_comm (otherHalfStep2Proj (fderiv ℝ (fun w : ℂ => (Q w : 𝔼)) z.1 v))]
            ring
          rw [hv, abs_mul, abs_of_pos (inv_pos.mpr hpos_r)]
          have hcs := abs_real_inner_le_norm (otherHalfStep2Proj (Q z : 𝔼))
            (otherHalfStep2Proj (fderiv ℝ (fun w : ℂ => (Q w : 𝔼)) z.1 v))
          calc ‖otherHalfStep2Proj (Q z : 𝔼)‖⁻¹ *
                |⟪otherHalfStep2Proj (Q z : 𝔼), otherHalfStep2Proj (fderiv ℝ (fun w : ℂ => (Q w : 𝔼)) z.1 v)⟫|
              ≤ ‖otherHalfStep2Proj (Q z : 𝔼)‖⁻¹ *
                (‖otherHalfStep2Proj (Q z : 𝔼)‖ * ‖otherHalfStep2Proj (fderiv ℝ (fun w : ℂ => (Q w : 𝔼)) z.1 v)‖) :=
                mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hpos_r.le)
            _ = ‖otherHalfStep2Proj (fderiv ℝ (fun w : ℂ => (Q w : 𝔼)) z.1 v)‖ := by
                field_simp [hpos_r.ne']
            _ ≤ ‖fderiv ℝ (fun w : ℂ => (Q w : 𝔼)) z.1 v‖ := otherHalfStep2Proj_norm_le _
        have hφ_norm_le : |fderiv ℝ φ_fn z.1 v| ≤
            ‖fderiv ℝ (fun w : ℂ => (Q w : 𝔼)) z.1 v‖ / r_fn z.1 := by
          -- `φ_fn w = φ₀ + im (log (P(w) * e^{-iφ₀}))`, derivative is `im (dP(v) / P(z))`.
          let rot : ℂ →L[ℝ] ℂ :=
            ((ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp (-(φ₀ : ℂ) * I))).restrictScalars ℝ)
          have hrot_d : HasFDerivAt (fun w : ℂ => otherHalfStep2Proj (Q w : 𝔼) *
              Complex.exp (-(φ₀ : ℂ) * I))
              (rot.comp (otherHalfStep2Proj.comp (fderiv ℝ (fun w : ℂ => (Q w : 𝔼)) z.1))) z.1 := by
            have := rot.hasFDerivAt.comp z.1 hPd
            simpa only [Function.comp_def, rot, ContinuousLinearMap.coe_restrictScalars',
              ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm] using this
          have hlog_d : HasFDerivAt Complex.log
              ((ContinuousLinearMap.toSpanSingleton ℂ
                ((otherHalfStep2Proj (Q z : 𝔼) * Complex.exp (-(φ₀ : ℂ) * I))⁻¹)).restrictScalars ℝ)
              (otherHalfStep2Proj (Q z : 𝔼) * Complex.exp (-(φ₀ : ℂ) * I)) :=
            (Complex.hasDerivAt_log hslit_z).hasFDerivAt.restrictScalars ℝ
          have him_d : HasFDerivAt (fun w : ℂ => Complex.arg (otherHalfStep2Proj (Q w : 𝔼) *
              Complex.exp (-(φ₀ : ℂ) * I)))
              (Complex.imCLM.comp
                (((ContinuousLinearMap.toSpanSingleton ℂ
                  ((otherHalfStep2Proj (Q z : 𝔼) * Complex.exp (-(φ₀ : ℂ) * I))⁻¹)).restrictScalars ℝ).comp
                  (rot.comp (otherHalfStep2Proj.comp (fderiv ℝ (fun w : ℂ => (Q w : 𝔼)) z.1))))) z.1 := by
            have hcomp := Complex.imCLM.hasFDerivAt.comp _ (hlog_d.comp z.1 hrot_d)
            have hEq : (fun w : ℂ => Complex.imCLM (Complex.log (otherHalfStep2Proj (Q w : 𝔼) *
                Complex.exp (-(φ₀ : ℂ) * I)))) =
                (fun w : ℂ => Complex.arg (otherHalfStep2Proj (Q w : 𝔼) *
                  Complex.exp (-(φ₀ : ℂ) * I))) := by
              funext w; exact Complex.log_im _
            simpa only [Function.comp_def, hEq] using hcomp
          have hφ_fd : HasFDerivAt φ_fn _ z.1 := him_d.const_add φ₀
          have hv : fderiv ℝ φ_fn z.1 v =
              Complex.im ((otherHalfStep2Proj (Q z : 𝔼) * Complex.exp (-(φ₀ : ℂ) * I))⁻¹ *
                (Complex.exp (-(φ₀ : ℂ) * I) *
                  otherHalfStep2Proj (fderiv ℝ (fun w : ℂ => (Q w : 𝔼)) z.1 v))) := by
            have h1 := congrArg (fun L : ℂ →L[ℝ] ℝ => L v) hφ_fd.fderiv
            rw [h1]
            change Complex.im ((otherHalfStep2Proj (fderiv ℝ (fun w : ℂ => (Q w : 𝔼)) z.1 v) *
              Complex.exp (-(φ₀ : ℂ) * I)) *
              (otherHalfStep2Proj (Q z : 𝔼) * Complex.exp (-(φ₀ : ℂ) * I))⁻¹) = _
            congr 1; ring
          rw [hv]
          have hcancel : (otherHalfStep2Proj (Q z : 𝔼) * Complex.exp (-(φ₀ : ℂ) * I))⁻¹ *
              (Complex.exp (-(φ₀ : ℂ) * I) * otherHalfStep2Proj (fderiv ℝ (fun w : ℂ => (Q w : 𝔼)) z.1 v)) =
              otherHalfStep2Proj (fderiv ℝ (fun w : ℂ => (Q w : 𝔼)) z.1 v) / otherHalfStep2Proj (Q z : 𝔼) := by
            have hexp_ne : Complex.exp (-(φ₀ : ℂ) * I) ≠ 0 := Complex.exp_ne_zero _
            field_simp [hproj_ne, hexp_ne]
          rw [hcancel]
          exact (Complex.abs_im_le_norm _).trans (by
            rw [norm_div]; exact div_le_div_of_nonneg_right (otherHalfStep2Proj_norm_le _) (norm_nonneg _))
        -- Combine: if `r_fn z.1 ≤ ρ*/3` then `χ_r = 0` and `deriv χ_r = 0` (derivative is `0`), else `r_fn z.1 > ρ*/3`.
        by_cases hsmall : r_fn z.1 ≤ ρstar / 3
        · have hχr0 : χ_r (r_fn z.1) = 0 :=
            otherHalfSmoothBump_eq_zero_of_le (by linarith) hsmall
          have hdχr0 : deriv χ_r (r_fn z.1) = 0 := by
            by_cases hlt : r_fn z.1 < ρstar / 3
            · have hev : χ_r =ᶠ[𝓝 (r_fn z.1)] fun _ => (0 : ℝ) := by
                filter_upwards [isOpen_Iio.mem_nhds hlt] with s hs
                exact otherHalfSmoothBump_eq_zero_of_le (by linarith) hs.le
              rw [hev.deriv_eq, deriv_const]
            · have heq : r_fn z.1 = ρstar / 3 := le_antisymm hsmall (not_lt.mp hlt)
              have hmin : IsLocalMin χ_r (r_fn z.1) := Filter.Eventually.of_forall fun s => by
                rw [hχr0]; exact (otherHalfSmoothBump_bounds _ _ _ _ s).1
              exact hmin.deriv_eq_zero
          rw [hGv, hχr0, hdχr0]
          simp [norm_nonneg]
        · push Not at hsmall
          have hdχr := otherHalfSmoothBump_abs_deriv_le (a := ρstar / 3) (b := ρstar / 2)
            (c := 5 * ρstar / 4) (d := 4 * ρstar / 3) (by linarith) (by linarith) (r_fn z.1)
          have hdχφ := otherHalfSmoothBump_abs_deriv_le (a := φ_k - 3 * Real.pi / 4)
            (b := φ_k - Real.pi / 4) (c := φ_k + Real.pi / 4) (d := φ_k + 3 * Real.pi / 4)
            (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (φ_fn z.1)
          have h1 : 1 / (ρstar / 2 - ρstar / 3) + 1 / (4 * ρstar / 3 - 5 * ρstar / 4) = 18 / ρstar := by
            have hs1 : ρstar / 2 - ρstar / 3 = ρstar / 6 := by ring
            have hs2 : 4 * ρstar / 3 - 5 * ρstar / 4 = ρstar / 12 := by ring
            rw [hs1, hs2]; field_simp [hρ_pos.ne']; ring
          have h2 : 1 / (φ_k - Real.pi / 4 - (φ_k - 3 * Real.pi / 4)) +
              1 / (φ_k + 3 * Real.pi / 4 - (φ_k + Real.pi / 4)) = 4 / Real.pi := by
            have hs1 : φ_k - Real.pi / 4 - (φ_k - 3 * Real.pi / 4) = Real.pi / 2 := by ring
            have hs2 : φ_k + 3 * Real.pi / 4 - (φ_k + Real.pi / 4) = Real.pi / 2 := by ring
            rw [hs1, hs2]; field_simp [Real.pi_pos.ne']; ring
          rw [h1] at hdχr
          rw [h2] at hdχφ
          have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
          have hdχφ' : |deriv χ_φ (φ_fn z.1)| ≤ 2 * otherHalfSmoothTransBound := by
            have h4 : 4 / Real.pi ≤ 2 := by rw [div_le_iff₀ Real.pi_pos]; linarith
            exact hdχφ.trans (by
              have := mul_le_mul_of_nonneg_left h4 hMpos.le
              linarith)
          have hb_r : 0 ≤ χ_r (r_fn z.1) ∧ χ_r (r_fn z.1) ≤ 1 :=
            otherHalfSmoothBump_bounds (ρstar / 3) (ρstar / 2) (5 * ρstar / 4) (4 * ρstar / 3) (r_fn z.1)
          have hb_φ : 0 ≤ χ_φ (φ_fn z.1) ∧ χ_φ (φ_fn z.1) ≤ 1 :=
            otherHalfSmoothBump_bounds (φ_k - 3 * Real.pi / 4) (φ_k - Real.pi / 4)
              (φ_k + Real.pi / 4) (φ_k + 3 * Real.pi / 4) (φ_fn z.1)
          have hφ_le2 : |fderiv ℝ φ_fn z.1 v| ≤
              ‖fderiv ℝ (fun w : ℂ => (Q w : 𝔼)) z.1 v‖ / (ρstar / 3) :=
            hφ_norm_le.trans (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hsmall.le)
          rw [hGv]
          have htri := abs_add_le
            ((A * χ_r (r_fn z.1)) * (deriv χ_φ (φ_fn z.1) * fderiv ℝ φ_fn z.1 v))
            (χ_φ (φ_fn z.1) * (A * (deriv χ_r (r_fn z.1) * fderiv ℝ r_fn z.1 v)))
          have ht1 : |(A * χ_r (r_fn z.1)) * (deriv χ_φ (φ_fn z.1) * fderiv ℝ φ_fn z.1 v)| ≤
              (6 / 30 : ℝ) * ‖fderiv ℝ (fun w : ℂ => (Q w : 𝔼)) z.1 v‖ := by
            simp only [abs_mul, abs_of_pos hA_pos, abs_of_nonneg hb_r.1]
            have hA_mul : A * (2 * otherHalfSmoothTransBound) / (ρstar / 3) = 6 / 30 := by
              dsimp [A]; field_simp [hMpos.ne', hρ_pos.ne']; ring
            have hprod1 : A * χ_r (r_fn z.1) ≤ A * 1 := mul_le_mul_of_nonneg_left hb_r.2 hA_pos.le
            have hprod2 : |deriv χ_φ (φ_fn z.1)| * |fderiv ℝ φ_fn z.1 v| ≤
                (2 * otherHalfSmoothTransBound) * (‖fderiv ℝ (fun w : ℂ => (Q w : 𝔼)) z.1 v‖ / (ρstar / 3)) :=
              mul_le_mul hdχφ' hφ_le2 (abs_nonneg _) (by positivity)
            calc A * χ_r (r_fn z.1) * (|deriv χ_φ (φ_fn z.1)| * |fderiv ℝ φ_fn z.1 v|)
                ≤ A * 1 * ((2 * otherHalfSmoothTransBound) *
                    (‖fderiv ℝ (fun w : ℂ => (Q w : 𝔼)) z.1 v‖ / (ρstar / 3))) :=
                  mul_le_mul hprod1 hprod2 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
              _ = (A * (2 * otherHalfSmoothTransBound) / (ρstar / 3)) *
                    ‖fderiv ℝ (fun w : ℂ => (Q w : 𝔼)) z.1 v‖ := by ring
              _ = (6 / 30 : ℝ) * ‖fderiv ℝ (fun w : ℂ => (Q w : 𝔼)) z.1 v‖ := by rw [hA_mul]
          have ht2 : |χ_φ (φ_fn z.1) * (A * (deriv χ_r (r_fn z.1) * fderiv ℝ r_fn z.1 v))| ≤
              (18 / 30 : ℝ) * ‖fderiv ℝ (fun w : ℂ => (Q w : 𝔼)) z.1 v‖ := by
            simp only [abs_mul, abs_of_pos hA_pos, abs_of_nonneg hb_φ.1]
            have hA_mul : A * (otherHalfSmoothTransBound * (18 / ρstar)) = 18 / 30 := by
              dsimp [A]; field_simp [hMpos.ne', hρ_pos.ne']
            have hprod1 : |deriv χ_r (r_fn z.1)| * |fderiv ℝ r_fn z.1 v| ≤
                (otherHalfSmoothTransBound * (18 / ρstar)) * ‖fderiv ℝ (fun w : ℂ => (Q w : 𝔼)) z.1 v‖ :=
              mul_le_mul hdχr hr_norm_le (abs_nonneg _) (by positivity)
            have hprod2 : A * (|deriv χ_r (r_fn z.1)| * |fderiv ℝ r_fn z.1 v|) ≤
                A * ((otherHalfSmoothTransBound * (18 / ρstar)) * ‖fderiv ℝ (fun w : ℂ => (Q w : 𝔼)) z.1 v‖) :=
              mul_le_mul_of_nonneg_left hprod1 hA_pos.le
            calc χ_φ (φ_fn z.1) * (A * (|deriv χ_r (r_fn z.1)| * |fderiv ℝ r_fn z.1 v|))
                ≤ 1 * (A * ((otherHalfSmoothTransBound * (18 / ρstar)) *
                    ‖fderiv ℝ (fun w : ℂ => (Q w : 𝔼)) z.1 v‖)) :=
                  mul_le_mul hb_φ.2 hprod2 (mul_nonneg hA_pos.le (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
                    zero_le_one
              _ = (A * (otherHalfSmoothTransBound * (18 / ρstar))) *
                    ‖fderiv ℝ (fun w : ℂ => (Q w : 𝔼)) z.1 v‖ := by ring
              _ = (18 / 30 : ℝ) * ‖fderiv ℝ (fun w : ℂ => (Q w : 𝔼)) z.1 v‖ := by rw [hA_mul]
          linarith [norm_nonneg (fderiv ℝ (fun w : ℂ => (Q w : 𝔼)) z.1 v)]
      · -- Case 2: `Q z ∉ R_k`. Since `Q z` avoids `u` and all `g l`, `F = 0` on an open neighborhood of `z`!
        let K_coord : Set (ℝ × ℝ × ℝ) :=
          {q_c | q_c.1 ∈ Icc (ρstar / 3) (4 * ρstar / 3) ∧
            q_c.2.1 ∈ Icc (φ_k - 3 * Real.pi / 4) (φ_k + 3 * Real.pi / 4) ∧
            otherHalfSubBandLower u g k (q_c.1, q_c.2.1) ≤ q_c.2.2 ∧
            q_c.2.2 ≤ otherHalfSubBandUpper u g k (q_c.1, q_c.2.1)}
        let R0 : Set (ℝ × ℝ) := Icc (ρstar / 3) (4 * ρstar / 3) ×ˢ
          Icc (φ_k - 3 * Real.pi / 4) (φ_k + 3 * Real.pi / 4)
        have hR0_strip : R0 ⊆ otherHalfBandStrip r_in r_out φ_a φ_b :=
          prod_mono (fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩)
            (fun φ hφ => ⟨by linarith [hφ.1, Real.pi_pos], by linarith [hφ.2, Real.pi_pos]⟩)
        have hR0_closed : R0 ⊆ Icc r_in r_out ×ˢ Icc φ_a φ_b :=
          hR0_strip.trans (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
        have hK_comp : IsCompact K_coord := by
          have hR0_comp : IsCompact R0 := isCompact_Icc.prod isCompact_Icc
          have hu_top_c : ContinuousOn (otherHalfSubBandUpper u g k) R0 := by
            unfold otherHalfSubBandUpper
            split_ifs with hk0
            · exact hB.continuousU.mono (hR0_closed.trans
                (prod_mono Subset.rfl (fun φ hφ => ⟨hφ.1, by linarith [hφ.2, Real.pi_pos]⟩)))
            · exact (hS.continuousG ⟨k.1 - 1, by omega⟩).mono hR0_strip
          have hu_bot_c : ContinuousOn (otherHalfSubBandLower u g k) R0 := by
            unfold otherHalfSubBandLower
            split_ifs with hkm
            · exact (hS.continuousG ⟨k.1, hkm⟩).mono hR0_strip
            · exact hB.continuousU.comp
                (continuousOn_fst.prodMk (continuousOn_snd.add continuousOn_const))
                (fun x hx => ⟨(hR0_closed hx).1,
                  ⟨by linarith [(hR0_closed hx).2.1, Real.pi_pos], by linarith [(hR0_closed hx).2.2]⟩⟩)
          obtain ⟨M_hi, hM_hi⟩ := hR0_comp.bddAbove_image hu_top_c
          obtain ⟨M_lo, hM_lo⟩ := hR0_comp.bddBelow_image hu_bot_c
          let Box : Set (ℝ × ℝ × ℝ) := Icc (ρstar / 3) (4 * ρstar / 3) ×ˢ
            (Icc (φ_k - 3 * Real.pi / 4) (φ_k + 3 * Real.pi / 4) ×ˢ Icc M_lo M_hi)
          have hBox_comp : IsCompact Box := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
          have hK_sub_Box : K_coord ⊆ Box := fun q_c hq => by
            have hx : (q_c.1, q_c.2.1) ∈ R0 := ⟨hq.1, hq.2.1⟩
            exact ⟨hq.1, hq.2.1, (hM_lo ⟨_, hx, rfl⟩).trans hq.2.2.1, hq.2.2.2.trans (hM_hi ⟨_, hx, rfl⟩)⟩
          have hK_cl : IsClosed K_coord := by
            have hbot_s : Continuous (fun q_c : Box => otherHalfSubBandLower u g k (q_c.1.1, q_c.1.2.1)) :=
              continuousOn_iff_continuous_domRestrict.mp
                (hu_bot_c.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
                  (fun _ h => ⟨h.1, h.2.1⟩))
            have htop_s : Continuous (fun q_c : Box => otherHalfSubBandUpper u g k (q_c.1.1, q_c.1.2.1)) :=
              continuousOn_iff_continuous_domRestrict.mp
                (hu_top_c.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
                  (fun _ h => ⟨h.1, h.2.1⟩))
            have ht_s : Continuous (fun q_c : Box => q_c.1.2.2) :=
              (continuous_snd.comp continuous_snd).comp continuous_subtype_val
            have hsub : IsClosed {q_c : Box | otherHalfSubBandLower u g k (q_c.1.1, q_c.1.2.1) ≤ q_c.1.2.2 ∧
                q_c.1.2.2 ≤ otherHalfSubBandUpper u g k (q_c.1.1, q_c.1.2.1)} :=
              (isClosed_le hbot_s ht_s).inter (isClosed_le ht_s htop_s)
            have hEq : K_coord = (Subtype.val : Box → ℝ × ℝ × ℝ) ''
                {q_c : Box | otherHalfSubBandLower u g k (q_c.1.1, q_c.1.2.1) ≤ q_c.1.2.2 ∧
                  q_c.1.2.2 ≤ otherHalfSubBandUpper u g k (q_c.1.1, q_c.1.2.1)} := by
              ext q_c
              constructor
              · intro hq; exact ⟨⟨q_c, hK_sub_Box hq⟩, ⟨hq.2.2.1, hq.2.2.2⟩, rfl⟩
              · rintro ⟨⟨q_c, hbox⟩, ⟨h1, h2⟩, rfl⟩; exact ⟨hbox.1, hbox.2.1, h1, h2⟩
            rw [hEq]
            exact hBox_comp.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ hsub
          exact hBox_comp.of_isClosed_subset hK_cl hK_sub_Box
        let S_supp : Set 𝔼 := (coordinateToEuclidean ∘ otherHalfBandMap) '' K_coord
        have hS_cl : IsClosed S_supp :=
          (hK_comp.image (coordinateToEuclidean.continuous.comp otherHalfBandMap_continuous)).isClosed
        have hz_not_S : (Q z : 𝔼) ∉ S_supp := by
          rintro ⟨⟨qr, qφ, qt⟩, hqc, hEq⟩
          have hz_ball : z.1 ∈ ball (0:ℂ) 1 := by rw [← hReg]; exact z.2
          have hqR0 : (qr, qφ) ∈ R0 := ⟨hqc.1, hqc.2.1⟩
          have hstrip := hR0_strip hqR0
          have hrect := hR0_closed hqR0
          have hlt1 : otherHalfSubBandLower u g k (qr, qφ) < qt := by
            refine lt_of_le_of_ne hqc.2.2.1 fun he => ?_
            unfold otherHalfSubBandLower at he
            split_ifs at he with hkm
            · exact avoidG z.1 hz_ball ⟨k.1, hkm⟩ (qr, qφ) hstrip
                (by rw [← hEq, comp_apply, ← he])
            · apply avoidS1 z.1 hz_ball (qr, qφ + 2 * Real.pi)
                ⟨hrect.1, ⟨by linarith [hrect.2.1, Real.pi_pos], by linarith [hrect.2.2]⟩⟩
              rw [← hEq, comp_apply, ← he]
              congr 1; ext i; fin_cases i
              · change qr * Real.cos qφ = qr * Real.cos (qφ + 2 * Real.pi)
                rw [Real.cos_add_two_pi]
              · change qr * Real.sin qφ = qr * Real.sin (qφ + 2 * Real.pi)
                rw [Real.sin_add_two_pi]
              · rfl
          have hlt2 : qt < otherHalfSubBandUpper u g k (qr, qφ) := by
            refine lt_of_le_of_ne hqc.2.2.2 fun he => ?_
            unfold otherHalfSubBandUpper at he
            split_ifs at he with hk0
            · exact avoidS1 z.1 hz_ball (qr, qφ)
                ⟨hrect.1, ⟨hrect.2.1, by linarith [hrect.2.2, Real.pi_pos]⟩⟩
                (by rw [← hEq, comp_apply, he])
            · exact avoidG z.1 hz_ball ⟨k.1 - 1, by omega⟩ (qr, qφ) hstrip
                (by rw [← hEq, comp_apply, he])
          have hqc_sub : (qr, qφ, qt) ∈ otherHalfSubBandCoord r_in r_out φ_a φ_b u g k :=
            ⟨hstrip.1, hstrip.2, hlt1, hlt2⟩
          exact hzE ⟨otherHalfBandMap (qr, qφ, qt), ⟨(qr, qφ, qt), hqc_sub, rfl⟩, hEq⟩
        have hQ_cont : Continuous (fun y : N => (Q y : 𝔼)) :=
          (hQ_sm.continuousOn).comp_continuous continuous_subtype_val (fun y => y.2)
        have hF_zero_nhds : F =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
          filter_upwards [(hS_cl.isOpen_compl.preimage hQ_cont).mem_nhds hz_not_S] with y hy
          by_cases hyE : (Q y : 𝔼) ∈ Ek_E
          · obtain ⟨Py, ⟨qy, hqy, rfl⟩, hQy_eq⟩ := hyE
            rw [hF_band y qy hqy hQy_eq.symm]
            by_cases hr1 : qy.1 ≤ ρstar / 3
            · dsimp only [χ_r]; rw [otherHalfSmoothBump_eq_zero_of_le (by linarith) hr1]; ring
            · by_cases hr2 : 4 * ρstar / 3 ≤ qy.1
              · dsimp only [χ_r]; rw [otherHalfSmoothBump_eq_zero_of_ge (by linarith) hr2]; ring
              · by_cases hφ1 : qy.2.1 ≤ φ_k - 3 * Real.pi / 4
                · dsimp only [χ_φ]; rw [otherHalfSmoothBump_eq_zero_of_le (by linarith [Real.pi_pos]) hφ1]; ring
                · by_cases hφ2 : φ_k + 3 * Real.pi / 4 ≤ qy.2.1
                  · dsimp only [χ_φ]; rw [otherHalfSmoothBump_eq_zero_of_ge (by linarith [Real.pi_pos]) hφ2]; ring
                  · exfalso
                    push Not at hr1 hr2 hφ1 hφ2
                    exact hy ⟨qy, ⟨⟨hr1.le, hr2.le⟩, ⟨hφ1.le, hφ2.le⟩, hqy.2.2.1.le, hqy.2.2.2.le⟩, hQy_eq⟩
          · dsimp only [F]; rw [dite_eq_right hyE]
        refine ⟨contMDiffAt_const.congr_of_eventuallyEq hF_zero_nhds, fun v => ?_⟩
        have hmf : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) F z = 0 := by
          rw [hF_zero_nhds.mfderiv_eq]; exact mfderiv_const (x := z) (c := (0 : ℝ))
        have hv0 : mvfderiv 𝓘(ℝ, ℂ) F z v = 0 := by
          change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) F z v = 0
          rw [hmf, zero_apply]
        rw [hv0, norm_zero]
        exact norm_nonneg _
    -- Apply `edist_le_riemannianEDist_of_differential_bound` to `F : N → ℝ`!
    have hF_edist : edist (F p) (F x) ≤ riemannianEDistOf (barrierRegularMetric hQ) p x := by
      let g := barrierRegularMetric hQ
      let instRB : Bundle.RiemannianBundle (TangentSpace 𝓘(ℝ, ℂ) : N → Type _) :=
        ⟨g.toRiemannianMetric⟩
      refine edist_le_riemannianEDist_of_differential_bound (I := 𝓘(ℝ, ℂ)) (X := F)
        (fun z => (hF_loc z).1) (fun z v => ?_) p x
      have h1 := (hF_loc z).2 v
      have hnorm_v : ‖v‖ = ‖fderiv ℝ (fun w : ℂ => (Q w : 𝔼)) z.1 v‖ := by
        rw [norm_eq_sqrt_real_inner]
        have hinner : g.inner z v v =
            inner ℝ (mvfderiv 𝓘(ℝ, ℂ) (fun y : N => (Q y : 𝔼)) z v)
              (mvfderiv 𝓘(ℝ, ℂ) (fun y : N => (Q y : 𝔼)) z v) := by
          change inner ℝ (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, 𝔼) (fun y : N => (Q y : 𝔼)) z v)
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, 𝔼) (fun y : N => (Q y : 𝔼)) z v) = _
          rfl
        have hmfQ : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, 𝔼) (fun y : N => (Q y : 𝔼)) z : ℂ →L[ℝ] 𝔼) =
            fderiv ℝ (fun w : ℂ => (Q w : 𝔼)) z.1 :=
          Eq.trans (mfderiv_restrict_open (fun w : ℂ => (Q w : 𝔼)) N z) mfderiv_eq_fderiv
        have hmvQ : mvfderiv 𝓘(ℝ, ℂ) (fun y : N => (Q y : 𝔼)) z v =
            fderiv ℝ (fun w : ℂ => (Q w : 𝔼)) z.1 v :=
          congrArg (fun L : ℂ →L[ℝ] 𝔼 => L v) hmfQ
        change Real.sqrt (g.inner z v v) = _
        rw [hinner, hmvQ, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
      rwa [hnorm_v]
    -- Compute `F p = 0` and `F x = A = ρ* / (30 * M) > 2 * R_s = ρ* / (40 * M)` ⇒ contradiction!
    have hFp : F p = 0 := by
      by_cases hpE : (Q p : 𝔼) ∈ Ek_E
      · obtain ⟨Pp, ⟨qp, hqp, rfl⟩, hQp_eq⟩ := hpE
        rw [hF_band p qp hqp hQp_eq.symm]
        have hfar := hpk_far qp hqp hQp_eq.symm
        rcases le_abs.mp hfar with h1 | h2
        · dsimp only [χ_φ]; rw [otherHalfSmoothBump_eq_zero_of_ge (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]; ring
        · dsimp only [χ_φ]; rw [otherHalfSmoothBump_eq_zero_of_le (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]; ring
      · dsimp only [F]; rw [dite_eq_right hpE]
    have hFx : F x = A := by
      rcases hx_W with ⟨Px, ⟨qx, ⟨hqx_b, hqx_r, hqx_φ⟩, rfl⟩, hQx_eq⟩
      rw [hF_band x qx hqx_b hQx_eq.symm]
      have h1 : χ_r qx.1 = 1 :=
        otherHalfSmoothBump_eq_one (by linarith) (by linarith) hqx_r.1.le hqx_r.2.le
      have h2 : χ_φ qx.2.1 = 1 :=
        otherHalfSmoothBump_eq_one (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
          (by linarith [(abs_lt.mp hqx_φ).1]) (by linarith [(abs_lt.mp hqx_φ).2])
      rw [h1, h2, mul_one, mul_one]
    have hle := hF_edist.trans hx_ball
    rw [hFp, hFx, edist_dist, Real.dist_eq, zero_sub, abs_neg, abs_of_pos hA_pos] at hle
    have hA_le := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 2 * R_s)).mp hle
    have hcontra : 2 * R_s < A := by
      dsimp [A, R_s, otherHalfLemmaBRs]
      rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  -- Assemble `barrier_regular_intrinsic_ball_isCompact_of_avoid_nhds`!
  refine barrier_regular_intrinsic_ball_isCompact_of_avoid_nhds hq hQ hReg p (by positivity)
    hW_open hW_loop ?_
  intro x hx hQxW
  rcases hQxW with hrad | hW12
  · have hdist := barrier_regular_dist_le_riemannianEDist hQ (by positivity) hx
    have hproj_diff : ‖otherHalfStep2Proj (Q x : 𝔼) - otherHalfStep2Proj (Q p : 𝔼)‖ ≤ 2 * R_s := by
      rw [← map_sub]
      exact (otherHalfStep2Proj_norm_le _).trans (by rwa [← dist_eq_norm, dist_comm])
    have h2Rs_le : 2 * R_s ≤ ρstar / 40 := by
      dsimp [R_s, otherHalfLemmaBRs]
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have h1 := norm_sub_norm_le (otherHalfStep2Proj (Q p : 𝔼)) (otherHalfStep2Proj (Q x : 𝔼))
    rw [norm_sub_rev] at h1
    have h2 := norm_sub_norm_le (otherHalfStep2Proj (Q x : 𝔼)) (otherHalfStep2Proj (Q p : 𝔼))
    rcases hrad with hlo | hhi <;> linarith [hp_rad.1, hp_rad.2]
  · rcases hW12 with h1 | h2
    · exact hmiss_wedge k₁ φ₁ hφ₁_in.1 hφ₁_in.2 hp_out₁ x hx h1
    · exact hmiss_wedge k₂ φ₂ hφ₂_in.1 hφ₂_in.2 hp_out₂ x hx h2

/-! ### 4. Steps 1 + 2 combined: horizontal `1/1600`-graph inside tilted slab (X23) -/

/-- **Lemma B Steps 1 + 2 combined (X23 + X24 + fixed Step 2).**
Under the sub-band E-trap hypotheses of `otherHalf_lemmaB_step2_compact_ball` and a tilted slab
bound `|⟪V_s, Q x - c_s⟫| ≤ H` (`‖verticalUnit - V_s‖ ≤ otherHalfLemmaBTiltMax`,
`0 < H ≤ otherHalfLemmaBHMax ρ*`), produces a `1/1600`-Lipschitz smooth horizontal graph
`f : ℂ → barrierRegularLocus Q` on `ball z_p (otherHalfLemmaBRg ρ*)` with `f z_p = p` and
height function `v(z) = (Q (f z)) 2`. -/
theorem otherHalf_lemmaB_step12_local_graph
    {δb : 𝔼 → ℝ} {hδ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ δb}
    {U : TopologicalSpace.Opens 𝔼} {hU : ∀ x : 𝔼, x ∈ U ↔ 0 < δb x}
    (flat : ∃ C ρ : ℝ, 0 < ρ ∧ ∀ x : 𝔼, δb x = 1 → ∀ w : 𝔼, ‖w‖ ≤ ρ → 1 - C * ‖w‖ ^ 4 ≤ δb (x + w))
    {γU : freeLoop U} (hγ : IsSmoothEmbeddedLoop (E := 𝔼) γU)
    {q : C(closedDisk, U)}
    (hq : IsMorreyDisk (canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼)) hδ U hU) γU q)
    {Q : ℂ → U} (hQ : SmoothDiskExtension (E := 𝔼) q Q)
    (core : ∀ z ∈ closedBall (0:ℂ) 1, δb (Q z) = 1)
    (harmonic : ∀ z ∈ ball (0:ℂ) 1, HarmonicAt (fun w => (Q w : 𝔼)) z)
    (hReg : (barrierRegularLocus Q : Set ℂ) = ball (0:ℂ) 1)
    {m : ℕ} {r_in r_out φ_a φ_b : ℝ} {u : ℝ × ℝ → ℝ} {g : Fin m → ℝ × ℝ → ℝ}
    (hS : OtherHalfOrderedSheets r_in r_out φ_a φ_b u g)
    {k₁ k₂ : Fin (m + 1)} {ρstar φ₁ φ₂ : ℝ} (hρ_pos : 0 < ρstar)
    (hr_in : r_in ≤ ρstar / 4) (hr_out : 3 * ρstar / 2 ≤ r_out)
    (hφ₁_in : φ_a + 2 * Real.pi ≤ φ₁ ∧ φ₁ ≤ φ_b - 2 * Real.pi)
    (hφ₂_in : φ_a + 2 * Real.pi ≤ φ₂ ∧ φ₂ ≤ φ_b - 2 * Real.pi)
    (avoidS1 : ∀ z ∈ ball (0:ℂ) 1,
      ∀ x ∈ Icc r_in r_out ×ˢ Icc φ_a (φ_b + 2 * Real.pi),
        (Q z : 𝔼) ≠ coordinateToEuclidean (otherHalfBandMap (x.1, x.2, u x)))
    (avoidG : ∀ z ∈ ball (0:ℂ) 1, ∀ l : Fin m,
      ∀ x ∈ otherHalfBandStrip r_in r_out φ_a φ_b,
        (Q z : 𝔼) ≠ coordinateToEuclidean (otherHalfBandMap (x.1, x.2, g l x)))
    (hγ_cover : ∀ θ : loopCircle,
      ‖otherHalfStep2Proj (γU θ : 𝔼)‖ < 3 * ρstar / 4 ∨
      9 * ρstar / 8 < ‖otherHalfStep2Proj (γU θ : 𝔼)‖ ∨
      (γU θ : 𝔼) ∈ otherHalfLemmaBSubWedge r_in r_out φ_a φ_b u g k₁ ρstar φ₁ ∨
      (γU θ : 𝔼) ∈ otherHalfLemmaBSubWedge r_in r_out φ_a φ_b u g k₂ ρstar φ₂)
    {V_s c_s : SurfaceEuclideanSpace} {H : ℝ} (hH_pos : 0 < H)
    (hH_le : H ≤ otherHalfLemmaBHMax ρstar)
    (hV_tilt : ‖verticalUnit - V_s‖ ≤ otherHalfLemmaBTiltMax)
    (hSlab : ∀ z ∈ ball (0:ℂ) 1, |⟪V_s, (Q z : 𝔼) - c_s⟫| ≤ H)
    (p : barrierRegularLocus Q)
    (hp_rad : 63 * ρstar / 64 ≤ ‖otherHalfStep2Proj (Q p : 𝔼)‖ ∧
      ‖otherHalfStep2Proj (Q p : 𝔼)‖ ≤ 65 * ρstar / 64)
    (hp_out₁ : ∀ q_c ∈ otherHalfSubBandCoord r_in r_out φ_a φ_b u g k₁,
      (Q p : 𝔼) = coordinateToEuclidean (otherHalfBandMap q_c) → Real.pi ≤ |q_c.2.1 - φ₁|)
    (hp_out₂ : ∀ q_c ∈ otherHalfSubBandCoord r_in r_out φ_a φ_b u g k₂,
      (Q p : 𝔼) = coordinateToEuclidean (otherHalfBandMap q_c) → Real.pi ≤ |q_c.2.1 - φ₂|) :
    let z_p := spatialGraphProjection 0 1 (regularLocusCartesian Q p)
    let rG := otherHalfLemmaBRg ρstar
    ∃ f : ℂ → barrierRegularLocus Q,
      f z_p = p ∧
      ∀ z ∈ ball z_p rG,
        spatialGraphProjection 0 1 (regularLocusCartesian Q (f z)) = z ∧
        ContinuousAt f z ∧
        ContDiffAt ℝ ∞ (fun w => regularLocusCartesian Q (f w)) z ∧
        (∀ v, |fderiv ℝ (fun w => regularLocusCartesian Q (f w) 2) z v| ≤ (1 / 1600 : ℝ) * ‖v‖) ∧
        LocallyInjectiveAt (fun y => spatialGraphProjection 0 1 (regularLocusCartesian Q y)) (f z) ∧
        ∀ x ρ, closedBall x ρ ⊆ ball z_p rG → ∀ w ∈ closedBall x ρ,
          |regularLocusCartesian Q (f w) 2 - regularLocusCartesian Q (f x) 2| ≤
            (1 / 1600 : ℝ) * ‖w - x‖ := by
  intro z_p rG
  let instPreconn : PreconnectedSpace (barrierRegularLocus Q) :=
    isPreconnected_iff_preconnectedSpace.mp (by rw [hReg]; exact (convex_ball (0:ℂ) 1).isPreconnected)
  have hcomp := otherHalf_lemmaB_step2_compact_ball hq hQ hReg hS hρ_pos hr_in hr_out hφ₁_in hφ₂_in
    avoidS1 avoidG hγ_cover p hp_rad hp_out₁ hp_out₂
  have hlocalSlab : ∀ x : barrierRegularLocus Q,
      riemannianEDistOf (barrierRegularMetric hQ) p x ≤ ENNReal.ofReal (otherHalfLemmaBRs ρstar) →
      |⟪V_s, (Q x : 𝔼) - (Q p : 𝔼)⟫| ≤ 2 * H := by
    intro x _
    have hx1 : |⟪V_s, (Q x : 𝔼) - c_s⟫| ≤ H := hSlab x.1 (hReg ▸ x.2)
    have hp1 : |⟪V_s, (Q p : 𝔼) - c_s⟫| ≤ H := hSlab p.1 (hReg ▸ p.2)
    have hrew : (Q x : 𝔼) - (Q p : 𝔼) = ((Q x : 𝔼) - c_s) - ((Q p : 𝔼) - c_s) := by abel
    rw [hrew, inner_sub_right]
    exact (abs_sub _ _).trans (by linarith)
  have hthin : 2 * H ≤ (1 / 1600 : ℝ) * otherHalfLemmaBRs ρstar /
      (20000000 * universalStableCurvatureConstant) := by
    have h1 : otherHalfLemmaBHMax ρstar =
        otherHalfLemmaBRs ρstar / universalStableCurvatureConstant *
          ((1 / 1600 : ℝ) / 163577856) / 10000 := rfl
    have hCpos : 0 < universalStableCurvatureConstant :=
      lt_of_lt_of_le zero_lt_one universalStableCurvatureConstant_ge_one
    have hRs := otherHalfLemmaBRs_pos hρ_pos
    have h2 : 2 * otherHalfLemmaBHMax ρstar ≤
        (1 / 1600 : ℝ) * otherHalfLemmaBRs ρstar / (20000000 * universalStableCurvatureConstant) := by
      rw [h1]
      have hdiv : otherHalfLemmaBRs ρstar / universalStableCurvatureConstant *
            ((1 / 1600 : ℝ) / 163577856) / 10000 * 2 =
          otherHalfLemmaBRs ρstar / universalStableCurvatureConstant * (2 / (1600 * 163577856 * 10000)) := by
        ring
      have hdiv2 : (1 / 1600 : ℝ) * otherHalfLemmaBRs ρstar / (20000000 * universalStableCurvatureConstant) =
          otherHalfLemmaBRs ρstar / universalStableCurvatureConstant * (1 / (1600 * 20000000)) := by
        ring
      rw [mul_comm 2, hdiv, hdiv2]
      exact mul_le_mul_of_nonneg_left (by norm_num) (div_nonneg hRs.le hCpos.le)
    linarith
  obtain ⟨f, hcenter, hsheet⟩ := barrier_regular_intrinsic_tilted_slab_horizontal_graph hδ U hU flat hγ hq hQ
    core harmonic p (otherHalfLemmaBRs_pos hρ_pos) hcomp (by positivity : 0 < 2 * H)
    (by norm_num : (0 : ℝ) < 1 / 1600) (by norm_num : (1 / 1600 : ℝ) < 1)
    hlocalSlab hV_tilt (by unfold otherHalfLemmaBTiltMax; norm_num) hthin
  refine ⟨f, hcenter, fun z hz => ?_⟩
  obtain ⟨-, hproj, hcont, hsm, hslp, -, hinj⟩ := hsheet z hz
  refine ⟨hproj, hcont, hsm, hslp, hinj, fun x ρ hcb w hw => ?_⟩
  -- Mean value theorem on convex `closedBall x ρ ⊆ ball z_p rG`.
  let hfn : ℂ → ℝ := fun y => regularLocusCartesian Q (f y) 2
  have hdiff : ∀ y ∈ closedBall x ρ,
      HasFDerivWithinAt hfn (fderiv ℝ hfn y) (closedBall x ρ) y := fun y hy =>
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) (2 : Fin 3)).contDiff.contDiffAt.comp y
        (hsheet y (hcb hy)).2.2.2.1).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  have hnorm_bd : ∀ y ∈ closedBall x ρ, ‖fderiv ℝ hfn y‖ ≤ (1 / 1600 : ℝ) := fun y hy =>
    ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => by
      rw [Real.norm_eq_abs]
      exact (hsheet y (hcb hy)).2.2.2.2.1 v
  have hmvt := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hdiff hnorm_bd
    (convex_closedBall x ρ) (mem_closedBall_self (by
      have := mem_closedBall.mp hw
      exact dist_nonneg.trans this)) hw
  rwa [Real.norm_eq_abs] at hmvt

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.abs_deriv_smoothTransition_le
#print axioms TwoAxisHelicoid.otherHalfSmoothBump_abs_deriv_le
#print axioms TwoAxisHelicoid.otherHalf_lemmaB_step2_compact_ball
#print axioms TwoAxisHelicoid.otherHalf_lemmaB_step12_local_graph
