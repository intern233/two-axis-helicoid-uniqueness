import TwoAxisHelicoid.OtherHalfStep2Trap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Smooth `C^∞` Polygonal Loop Construction from Cyclic Ball Chains in `ℂ`

Given any cyclic chain of `k ≥ 3` open balls `B_0, …, B_{k-1}` in `ℂ` with nonempty consecutive
intersections `B_i ∩ B_{i+1}` and pairwise disjoint non-adjacent balls (`Disjoint B_i B_j`),
constructs a `C^∞`, `1`-periodic, injective, immersed loop `c : ℝ → ℂ` staying inside `⋃ i, B_i`
such that segment `i` (including its smooth corner transitions) stays inside `B_i`.

Components:
* `otherHalf_contDiff_intervalIntegral`: `t ↦ ∫ u in a..t, f u` is `C^∞` whenever `f : ℝ → ℝ` is `C^∞`.
* `otherHalf_smooth_edge_reparam`: `C^∞` strictly increasing reparametrization of `[0, 1]` with
  prescribed endpoint velocity `v₀` and total length `L > v₀`, flat to all orders at `0` and `1`.
* `otherHalf_exists_avoid_lines`: parabola + pigeonhole selection of a point in any open ball
  avoiding all real lines through pairs in a finite set (general position).
* `otherHalf_smooth_loop_of_ball_chain`: picks general-position vertices `v_i ∈ B_i ∩ B_{i+1}`
  and glues `C^∞` integral corners (`a(t) = ∫₁ᵗ (1 - s)`, `b(t) = ∫_{-1}ᵗ s`) to `C^∞` speed-matched
  straight edges, yielding `ContDiff ℝ ∞ c`, `c (t + 1) = c t`, `InjOn c (Ico 0 1)`, `deriv c t ≠ 0`,
  and exact per-ball localization.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Function Topology Metric MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace

/-! ### 1. `C^∞` antiderivatives and smooth speed-matching edge reparametrization -/

/-- The antiderivative `t ↦ ∫ u in a..t, f u` of a `C^∞` function `f : ℝ → ℝ` is `C^∞`. -/
theorem otherHalf_contDiff_intervalIntegral {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (a : ℝ) :
    ContDiff ℝ ∞ (fun t : ℝ => ∫ u in a..t, f u) := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun x : ℝ => ∫ u in a..x, f u) (f t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hf.continuous.intervalIntegrable a t)
      (hf.continuous.stronglyMeasurableAtFilter volume (𝓝 t)) hf.continuous.continuousAt
  have hdiff : Differentiable ℝ (fun x : ℝ => ∫ u in a..x, f u) := fun t => (hderiv t).differentiableAt
  have hderiv_eq : deriv (fun x : ℝ => ∫ u in a..x, f u) = f := funext fun t => (hderiv t).deriv
  rw [contDiff_infty]
  intro n
  cases n with
  | zero => exact contDiff_zero.mpr hdiff.continuous
  | succ m =>
    push_cast
    rw [contDiff_succ_iff_deriv]
    exact ⟨hdiff, by simp, by rw [hderiv_eq]; exact hf.of_le (by simp)⟩

/-- Smooth nonnegative bump supported strictly inside `(0, 1)` and equal to `1` at `1/2`. -/
def otherHalfUnitBump (t : ℝ) : ℝ :=
  Real.smoothTransition (4 * t - 1) * Real.smoothTransition (3 - 4 * t)

theorem otherHalfUnitBump_contDiff : ContDiff ℝ ∞ otherHalfUnitBump := by
  unfold otherHalfUnitBump
  exact (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))

theorem otherHalfUnitBump_nonneg (t : ℝ) : 0 ≤ otherHalfUnitBump t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem otherHalfUnitBump_zero_left {t : ℝ} (ht : t ≤ 1 / 4) : otherHalfUnitBump t = 0 := by
  unfold otherHalfUnitBump
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

theorem otherHalfUnitBump_zero_right {t : ℝ} (ht : 3 / 4 ≤ t) : otherHalfUnitBump t = 0 := by
  unfold otherHalfUnitBump
  rw [Real.smoothTransition.zero_of_nonpos (x := 3 - 4 * t) (by linarith), mul_zero]

theorem otherHalfUnitBump_integral_pos : 0 < ∫ u in (0:ℝ)..1, otherHalfUnitBump u := by
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  have hval_half : otherHalfUnitBump (1 / 2) = 1 := by
    unfold otherHalfUnitBump
    have h1 : Real.smoothTransition (4 * (1 / 2 : ℝ) - 1) = 1 :=
      Real.smoothTransition.one_of_one_le (by norm_num)
    have h2 : Real.smoothTransition (3 - 4 * (1 / 2 : ℝ)) = 1 :=
      Real.smoothTransition.one_of_one_le (by norm_num)
    rw [h1, h2]; norm_num
  have hnhd := (otherHalfUnitBump_contDiff.continuous.continuousAt (x := (1 / 2 : ℝ))).eventually
    (Ioi_mem_nhds (by linarith : (1 / 2 : ℝ) < otherHalfUnitBump (1 / 2)))
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.eventually_nhds_iff.mp hnhd
  let ε : ℝ := min (δ / 2) (1 / 4)
  have hε_pos : 0 < ε := lt_min (half_pos hδ_pos) (by norm_num)
  have hsub : Icc (1 / 2 - ε) (1 / 2 + ε) ⊆ Ioc (0:ℝ) 1 := fun x hx => by
    have hε4 : ε ≤ 1 / 4 := min_le_right _ _
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hle : ∫ x in Icc (1 / 2 - ε) (1 / 2 + ε), (1 / 2 : ℝ) ≤ ∫ x in Ioc (0:ℝ) 1, otherHalfUnitBump x := by
    have h1 : ∫ x in Icc (1 / 2 - ε) (1 / 2 + ε), (1 / 2 : ℝ) ≤
        ∫ x in Icc (1 / 2 - ε) (1 / 2 + ε), otherHalfUnitBump x := by
      refine setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
        (otherHalfUnitBump_contDiff.continuous.continuousOn.integrableOn_Icc) measurableSet_Icc ?_
      intro x hx
      have hdist : dist x (1 / 2 : ℝ) < δ := by
        rw [Real.dist_eq, abs_lt]
        have hεδ : ε ≤ δ / 2 := min_le_left _ _
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      exact (hδ_sub hdist).le
    have h2 : ∫ x in Icc (1 / 2 - ε) (1 / 2 + ε), otherHalfUnitBump x ≤
        ∫ x in Ioc (0:ℝ) 1, otherHalfUnitBump x :=
      setIntegral_mono_set
        (otherHalfUnitBump_contDiff.continuous.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        (Filter.Eventually.of_forall otherHalfUnitBump_nonneg) hsub.eventuallyLE
    exact h1.trans h2
  have hconst_val : ∫ x in Icc (1 / 2 - ε) (1 / 2 + ε), (1 / 2 : ℝ) = ε := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc]
    have hmax : max ((1 / 2 + ε) - (1 / 2 - ε)) 0 = 2 * ε := by
      rw [max_eq_left (by linarith)]; ring
    rw [hmax]; ring
  linarith

/-- Smooth `C^∞` speed-matched reparametrization `ρ : ℝ → ℝ` with `ρ(t) = v₀ * t` for `t ≤ 1/4`,
`ρ(t) = L + v₀ * (t - 1)` for `t ≥ 3/4`, and `ρ'(t) ≥ v₀ > 0` everywhere (for `0 < v₀ ≤ L`). -/
def otherHalfEdgeReparam (v₀ L t : ℝ) : ℝ :=
  v₀ * t + ((L - v₀) / ∫ u in (0:ℝ)..1, otherHalfUnitBump u) * ∫ u in (0:ℝ)..t, otherHalfUnitBump u

theorem otherHalfEdgeReparam_contDiff (v₀ L : ℝ) : ContDiff ℝ ∞ (otherHalfEdgeReparam v₀ L) :=
  (contDiff_const.mul contDiff_id).add
    (contDiff_const.mul (otherHalf_contDiff_intervalIntegral otherHalfUnitBump_contDiff 0))

theorem otherHalfEdgeReparam_hasDerivAt (v₀ L t : ℝ) :
    HasDerivAt (otherHalfEdgeReparam v₀ L)
      (v₀ + ((L - v₀) / ∫ u in (0:ℝ)..1, otherHalfUnitBump u) * otherHalfUnitBump t) t := by
  have h1 : HasDerivAt (fun x : ℝ => v₀ * x) v₀ t := by
    simpa using (hasDerivAt_id t).const_mul v₀
  have h2 : HasDerivAt (fun x : ℝ => ∫ u in (0:ℝ)..x, otherHalfUnitBump u) (otherHalfUnitBump t) t :=
    intervalIntegral.integral_hasDerivAt_right
      (otherHalfUnitBump_contDiff.continuous.intervalIntegrable 0 t)
      (otherHalfUnitBump_contDiff.continuous.stronglyMeasurableAtFilter volume (𝓝 t))
      otherHalfUnitBump_contDiff.continuous.continuousAt
  exact h1.add (h2.const_mul _)

theorem otherHalfEdgeReparam_deriv_ge {v₀ L : ℝ} (hvL : v₀ ≤ L) (t : ℝ) :
    v₀ ≤ deriv (otherHalfEdgeReparam v₀ L) t := by
  rw [(otherHalfEdgeReparam_hasDerivAt v₀ L t).deriv]
  have hJ := otherHalfUnitBump_integral_pos
  have hnn : 0 ≤ ((L - v₀) / ∫ u in (0:ℝ)..1, otherHalfUnitBump u) * otherHalfUnitBump t :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr hvL) hJ.le) (otherHalfUnitBump_nonneg t)
  linarith

theorem otherHalfEdgeReparam_left {v₀ L t : ℝ} (ht : t ≤ 1 / 4) :
    otherHalfEdgeReparam v₀ L t = v₀ * t := by
  unfold otherHalfEdgeReparam
  have h0 : ∫ u in (0:ℝ)..t, otherHalfUnitBump u = 0 := by
    by_cases ht0 : 0 ≤ t
    · rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) fun x hx => by
        rw [uIcc_of_le ht0] at hx; exact otherHalfUnitBump_zero_left (hx.2.trans ht)]
      simp
    · push Not at ht0
      rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) fun x hx => by
        rw [uIcc_of_ge ht0.le] at hx; exact otherHalfUnitBump_zero_left (hx.2.trans (by norm_num))]
      simp
  rw [h0, mul_zero, add_zero]

theorem otherHalfEdgeReparam_right {v₀ L t : ℝ} (ht : 3 / 4 ≤ t) :
    otherHalfEdgeReparam v₀ L t = L + v₀ * (t - 1) := by
  unfold otherHalfEdgeReparam
  have hsplit : ∫ u in (0:ℝ)..t, otherHalfUnitBump u =
      (∫ u in (0:ℝ)..1, otherHalfUnitBump u) + ∫ u in (1:ℝ)..t, otherHalfUnitBump u :=
    (intervalIntegral.integral_add_adjacent_intervals
      (otherHalfUnitBump_contDiff.continuous.intervalIntegrable 0 1)
      (otherHalfUnitBump_contDiff.continuous.intervalIntegrable 1 t)).symm
  have htail : ∫ u in (1:ℝ)..t, otherHalfUnitBump u = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) fun x hx => by
      have hmin : 3 / 4 ≤ min 1 t := le_min (by norm_num) ht
      exact otherHalfUnitBump_zero_right (hmin.trans hx.1)]
    simp
  rw [hsplit, htail, add_zero]
  have hJ := otherHalfUnitBump_integral_pos
  field_simp [hJ.ne']
  ring

/-! ### 2. `C^∞` corner-rounding curves (`a(t) = ∫₁ᵗ (1 - s)`, `b(t) = ∫_{-1}ᵗ s`) -/

/-- Smooth ramp from `0` (for `t ≤ -1`) to `1` (for `t ≥ 1`). -/
def otherHalfCornerRamp (t : ℝ) : ℝ :=
  Real.smoothTransition ((t + 1) / 2)

theorem otherHalfCornerRamp_contDiff : ContDiff ℝ ∞ otherHalfCornerRamp :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const 2)

/-- Incoming corner displacement `a(t) = ∫₁ᵗ (1 - ramp u) du`: vanishes for `t ≥ 1`, linear with
slope `1` for `t ≤ -1`. -/
def otherHalfCornerA (t : ℝ) : ℝ :=
  ∫ u in (1:ℝ)..t, (1 - otherHalfCornerRamp u)

/-- Outgoing corner displacement `b(t) = ∫_{-1}ᵗ ramp u du`: vanishes for `t ≤ -1`, linear with
slope `1` for `t ≥ 1`. -/
def otherHalfCornerB (t : ℝ) : ℝ :=
  ∫ u in (-1:ℝ)..t, otherHalfCornerRamp u

/-- Corner integral constant `c_A := ∫_{-1}^1 (1 - ramp u) du ∈ (0, 2)`. -/
def otherHalfCornerCA : ℝ := ∫ u in (-1:ℝ)..1, (1 - otherHalfCornerRamp u)

/-- Corner integral constant `c_B := ∫_{-1}^1 ramp u du ∈ (0, 2)`. -/
def otherHalfCornerCB : ℝ := ∫ u in (-1:ℝ)..1, otherHalfCornerRamp u

theorem otherHalfCornerA_contDiff : ContDiff ℝ ∞ otherHalfCornerA :=
  otherHalf_contDiff_intervalIntegral (contDiff_const.sub otherHalfCornerRamp_contDiff) 1

theorem otherHalfCornerB_contDiff : ContDiff ℝ ∞ otherHalfCornerB :=
  otherHalf_contDiff_intervalIntegral otherHalfCornerRamp_contDiff (-1)

theorem otherHalfCornerA_hasDerivAt (t : ℝ) :
    HasDerivAt otherHalfCornerA (1 - otherHalfCornerRamp t) t :=
  intervalIntegral.integral_hasDerivAt_right
    ((continuous_const.sub otherHalfCornerRamp_contDiff.continuous).intervalIntegrable 1 t)
    ((continuous_const.sub otherHalfCornerRamp_contDiff.continuous).stronglyMeasurableAtFilter volume (𝓝 t))
    (continuous_const.sub otherHalfCornerRamp_contDiff.continuous).continuousAt

theorem otherHalfCornerB_hasDerivAt (t : ℝ) :
    HasDerivAt otherHalfCornerB (otherHalfCornerRamp t) t :=
  intervalIntegral.integral_hasDerivAt_right
    (otherHalfCornerRamp_contDiff.continuous.intervalIntegrable (-1) t)
    (otherHalfCornerRamp_contDiff.continuous.stronglyMeasurableAtFilter volume (𝓝 t))
    otherHalfCornerRamp_contDiff.continuous.continuousAt

theorem otherHalfCornerA_right {t : ℝ} (ht : 1 ≤ t) : otherHalfCornerA t = 0 := by
  unfold otherHalfCornerA
  rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) fun u hu => by
    rw [uIcc_of_le ht] at hu
    unfold otherHalfCornerRamp
    rw [Real.smoothTransition.one_of_one_le (by linarith [hu.1]), sub_self]]
  simp

theorem otherHalfCornerB_left {t : ℝ} (ht : t ≤ -1) : otherHalfCornerB t = 0 := by
  unfold otherHalfCornerB
  rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) fun u hu => by
    rw [uIcc_of_ge ht] at hu
    unfold otherHalfCornerRamp
    rw [Real.smoothTransition.zero_of_nonpos (by linarith [hu.2])]]
  simp

theorem otherHalfCornerA_left {t : ℝ} (ht : t ≤ -1) :
    otherHalfCornerA t = t + 1 - otherHalfCornerCA := by
  unfold otherHalfCornerA otherHalfCornerCA
  have hsplit : ∫ u in (1:ℝ)..t, (1 - otherHalfCornerRamp u) =
      (∫ u in (1:ℝ)..(-1), (1 - otherHalfCornerRamp u)) +
      ∫ u in (-1:ℝ)..t, (1 - otherHalfCornerRamp u) :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((continuous_const.sub otherHalfCornerRamp_contDiff.continuous).intervalIntegrable 1 (-1))
      ((continuous_const.sub otherHalfCornerRamp_contDiff.continuous).intervalIntegrable (-1) t)).symm
  have h1 : ∫ u in (1:ℝ)..(-1), (1 - otherHalfCornerRamp u) =
      -∫ u in (-1:ℝ)..1, (1 - otherHalfCornerRamp u) := intervalIntegral.integral_symm (-1) 1
  have h2 : ∫ u in (-1:ℝ)..t, (1 - otherHalfCornerRamp u) = t + 1 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (1:ℝ)) fun u hu => by
      rw [uIcc_of_ge ht] at hu
      unfold otherHalfCornerRamp
      rw [Real.smoothTransition.zero_of_nonpos (by linarith [hu.2]), sub_zero]]
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]; ring
  rw [hsplit, h1, h2]; ring

theorem otherHalfCornerB_right {t : ℝ} (ht : 1 ≤ t) :
    otherHalfCornerB t = otherHalfCornerCB + (t - 1) := by
  unfold otherHalfCornerB otherHalfCornerCB
  have hsplit : ∫ u in (-1:ℝ)..t, otherHalfCornerRamp u =
      (∫ u in (-1:ℝ)..1, otherHalfCornerRamp u) + ∫ u in (1:ℝ)..t, otherHalfCornerRamp u :=
    (intervalIntegral.integral_add_adjacent_intervals
      (otherHalfCornerRamp_contDiff.continuous.intervalIntegrable (-1) 1)
      (otherHalfCornerRamp_contDiff.continuous.intervalIntegrable 1 t)).symm
  have h2 : ∫ u in (1:ℝ)..t, otherHalfCornerRamp u = t - 1 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (1:ℝ)) fun u hu => by
      rw [uIcc_of_le ht] at hu
      unfold otherHalfCornerRamp
      exact Real.smoothTransition.one_of_one_le (by linarith [hu.1])]
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
  rw [hsplit, h2]

theorem otherHalfCornerAB_bounds {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) :
    otherHalfCornerA t ∈ Icc (-2:ℝ) 0 ∧ otherHalfCornerB t ∈ Icc (0:ℝ) 2 := by
  have hcA : Continuous (fun u => 1 - otherHalfCornerRamp u) :=
    continuous_const.sub otherHalfCornerRamp_contDiff.continuous
  have hcB : Continuous otherHalfCornerRamp := otherHalfCornerRamp_contDiff.continuous
  have h01 : ∀ u, otherHalfCornerRamp u ∈ Icc (0:ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  constructor
  · unfold otherHalfCornerA
    rw [intervalIntegral.integral_symm]
    have hlo : 0 ≤ ∫ u in t..1, (1 - otherHalfCornerRamp u) :=
      intervalIntegral.integral_nonneg ht.2 (fun u _ => by linarith [(h01 u).2])
    have hhi : ∫ u in t..1, (1 - otherHalfCornerRamp u) ≤ 2 := by
      have h1 : ∫ u in t..1, (1 - otherHalfCornerRamp u) ≤ ∫ u in t..1, (1 : ℝ) :=
        intervalIntegral.integral_mono_on ht.2 (hcA.intervalIntegrable t 1)
          (continuous_const.intervalIntegrable t 1) (fun u _ => by linarith [(h01 u).1])
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h1
      linarith [ht.1]
    exact ⟨by linarith, by linarith⟩
  · unfold otherHalfCornerB
    have hlo : 0 ≤ ∫ u in (-1:ℝ)..t, otherHalfCornerRamp u :=
      intervalIntegral.integral_nonneg ht.1 (fun u _ => (h01 u).1)
    have hhi : ∫ u in (-1:ℝ)..t, otherHalfCornerRamp u ≤ 2 := by
      have h1 : ∫ u in (-1:ℝ)..t, otherHalfCornerRamp u ≤ ∫ u in (-1:ℝ)..t, (1 : ℝ) :=
        intervalIntegral.integral_mono_on ht.1 (hcB.intervalIntegrable (-1) t)
          (continuous_const.intervalIntegrable (-1) t) (fun u _ => (h01 u).2)
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h1
      linarith [ht.2]
    exact ⟨hlo, hhi⟩

theorem otherHalfCornerC_bounds :
    otherHalfCornerCA ∈ Icc (0:ℝ) 2 ∧ otherHalfCornerCB ∈ Icc (0:ℝ) 2 := by
  have hA := (otherHalfCornerAB_bounds ⟨le_rfl, (by norm_num : (-1:ℝ) ≤ 1)⟩).1
  rw [otherHalfCornerA_left le_rfl] at hA
  have hB := (otherHalfCornerAB_bounds ⟨(by norm_num : (-1:ℝ) ≤ 1), le_rfl⟩).2
  rw [otherHalfCornerB_right le_rfl] at hB
  exact ⟨⟨by linarith [hA.2], by linarith [hA.1]⟩, ⟨by linarith [hB.1], by linarith [hB.2]⟩⟩

/-- The `C^∞` corner curve rounding vertex `q` between incoming unit direction `e₁` and outgoing
unit direction `e₂` at scale `δ > 0`. -/
def otherHalfCornerCurve (q e₁ e₂ : ℂ) (δ t : ℝ) : ℂ :=
  q + (δ * otherHalfCornerA t) • e₁ + (δ * otherHalfCornerB t) • e₂

theorem otherHalfCornerCurve_contDiff (q e₁ e₂ : ℂ) (δ : ℝ) :
    ContDiff ℝ ∞ (otherHalfCornerCurve q e₁ e₂ δ) :=
  (contDiff_const.add ((contDiff_const.mul otherHalfCornerA_contDiff).smul contDiff_const)).add
    ((contDiff_const.mul otherHalfCornerB_contDiff).smul contDiff_const)

theorem otherHalfCornerCurve_hasDerivAt (q e₁ e₂ : ℂ) (δ t : ℝ) :
    HasDerivAt (otherHalfCornerCurve q e₁ e₂ δ)
      ((δ * (1 - otherHalfCornerRamp t)) • e₁ + (δ * otherHalfCornerRamp t) • e₂) t := by
  have hA : HasDerivAt (fun x => (δ * otherHalfCornerA x) • e₁)
      ((δ * (1 - otherHalfCornerRamp t)) • e₁) t :=
    ((otherHalfCornerA_hasDerivAt t).const_mul δ).smul_const e₁
  have hB : HasDerivAt (fun x => (δ * otherHalfCornerB x) • e₂)
      ((δ * otherHalfCornerRamp t) • e₂) t :=
    ((otherHalfCornerB_hasDerivAt t).const_mul δ).smul_const e₂
  exact (hA.const_add q).add hB

/-- Constant positive velocity projection along the bisector `e₁ + e₂` whenever `‖e₁‖ = ‖e₂‖ = 1`
and `e₁ + e₂ ≠ 0`, yielding both `deriv ≠ 0` and global strict injectivity! -/
theorem otherHalfCornerCurve_bisector_deriv {q e₁ e₂ : ℂ} {δ : ℝ}
    (hδ : 0 < δ) (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (hsum : e₁ + e₂ ≠ 0) (t : ℝ) :
    0 < inner ℝ (deriv (otherHalfCornerCurve q e₁ e₂ δ) t) (e₁ + e₂) := by
  rw [(otherHalfCornerCurve_hasDerivAt q e₁ e₂ δ t).deriv]
  have hpos : 0 < 1 + inner ℝ e₁ e₂ := by
    have hsq : 0 < ‖e₁ + e₂‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hsum)
    rw [norm_add_sq_real, he₁, he₂] at hsq
    linarith
  have h1 : inner ℝ e₁ (e₁ + e₂) = 1 + inner ℝ e₁ e₂ := by
    rw [inner_add_right, real_inner_self_eq_norm_sq, he₁]; ring
  have h2 : inner ℝ e₂ (e₁ + e₂) = 1 + inner ℝ e₁ e₂ := by
    rw [inner_add_right, real_inner_self_eq_norm_sq, he₂, real_inner_comm]; ring
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, h1, h2]
  have hfac : δ * (1 - otherHalfCornerRamp t) * (1 + inner ℝ e₁ e₂) +
      δ * otherHalfCornerRamp t * (1 + inner ℝ e₁ e₂) = δ * (1 + inner ℝ e₁ e₂) := by ring
  rw [hfac]
  exact mul_pos hδ hpos

theorem otherHalfCornerCurve_strictMono_bisector {q e₁ e₂ : ℂ} {δ : ℝ}
    (hδ : 0 < δ) (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (hsum : e₁ + e₂ ≠ 0) :
    StrictMono (fun t : ℝ => inner ℝ (otherHalfCornerCurve q e₁ e₂ δ t) (e₁ + e₂)) := by
  refine strictMono_of_deriv_pos fun t => ?_
  have hd : HasDerivAt (fun x => inner ℝ (otherHalfCornerCurve q e₁ e₂ δ x) (e₁ + e₂))
      (inner ℝ (deriv (otherHalfCornerCurve q e₁ e₂ δ) t) (e₁ + e₂)) t := by
    have h1 := (otherHalfCornerCurve_hasDerivAt q e₁ e₂ δ t)
    have h2 := (innerSL ℝ (e₁ + e₂)).hasFDerivAt.comp_hasDerivAt t h1
    rw [h1.deriv]
    simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm] using h2
  rw [hd.deriv]
  exact otherHalfCornerCurve_bisector_deriv hδ he₁ he₂ hsum t

theorem otherHalfCornerCurve_dist_le {q e₁ e₂ : ℂ} {δ t : ℝ}
    (hδ : 0 ≤ δ) (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (ht : t ∈ Icc (-1:ℝ) 1) :
    ‖otherHalfCornerCurve q e₁ e₂ δ t - q‖ ≤ 4 * δ := by
  obtain ⟨hA, hB⟩ := otherHalfCornerAB_bounds ht
  unfold otherHalfCornerCurve
  have hrew : q + (δ * otherHalfCornerA t) • e₁ + (δ * otherHalfCornerB t) • e₂ - q =
      (δ * otherHalfCornerA t) • e₁ + (δ * otherHalfCornerB t) • e₂ := by abel
  rw [hrew]
  calc ‖(δ * otherHalfCornerA t) • e₁ + (δ * otherHalfCornerB t) • e₂‖
      ≤ ‖(δ * otherHalfCornerA t) • e₁‖ + ‖(δ * otherHalfCornerB t) • e₂‖ := norm_add_le _ _
    _ = |δ * otherHalfCornerA t| * ‖e₁‖ + |δ * otherHalfCornerB t| * ‖e₂‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ 2 * δ + 2 * δ := by
        rw [he₁, he₂, mul_one, mul_one, abs_mul, abs_mul, abs_of_nonneg hδ]
        have hAabs : |otherHalfCornerA t| ≤ 2 := abs_le.mpr ⟨hA.1, by linarith [hA.2]⟩
        have hBabs : |otherHalfCornerB t| ≤ 2 := abs_le.mpr ⟨by linarith [hB.1], hB.2⟩
        linarith [mul_le_mul_of_nonneg_left hAabs hδ, mul_le_mul_of_nonneg_left hBabs hδ]
    _ = 4 * δ := by ring

/-! ### 3. General-position selection in an open ball via parabola + pigeonhole -/

/-- Determinant test for collinearity of three points `a, b, c ∈ ℂ`: vanishes iff `c` lies on
the real line through `a, b`. -/
def otherHalfCross (a b c : ℂ) : ℝ :=
  (c - a).re * (b - a).im - (c - a).im * (b - a).re

theorem otherHalfCross_ne_zero_implies_not_antiparallel {a b c : ℂ}
    (h : otherHalfCross a b c ≠ 0) :
    b ≠ a ∧ c ≠ b ∧
    (b - a) / (‖b - a‖ : ℂ) + (c - b) / (‖c - b‖ : ℂ) ≠ 0 := by
  have hba : b ≠ a := by
    intro heq; subst heq; simp [otherHalfCross] at h
  have hcb : c ≠ b := by
    intro heq; subst heq; unfold otherHalfCross at h; ring_nf at h; exact h rfl
  refine ⟨hba, hcb, fun hsum => ?_⟩
  have h1pos : 0 < ‖b - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hba)
  have h2pos : 0 < ‖c - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hcb)
  have hmul : (‖c - b‖ : ℂ) * (b - a) + (‖b - a‖ : ℂ) * (c - b) = 0 := by
    have h1 := congrArg (fun z : ℂ => ((‖b - a‖ : ℂ) * (‖c - b‖ : ℂ)) * z) hsum
    simp only [mul_zero, mul_add] at h1
    have hne1 : (‖b - a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1pos.ne'
    have hne2 : (‖c - b‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2pos.ne'
    have hs1 : (‖b - a‖ : ℂ) * (‖c - b‖ : ℂ) * ((b - a) / (‖b - a‖ : ℂ)) = (‖c - b‖ : ℂ) * (b - a) := by
      field_simp [hne1]
    have hs2 : (‖b - a‖ : ℂ) * (‖c - b‖ : ℂ) * ((c - b) / (‖c - b‖ : ℂ)) = (‖b - a‖ : ℂ) * (c - b) := by
      field_simp [hne2]
    rw [hs1, hs2] at h1; exact h1
  have hre : ‖c - b‖ * (b - a).re + ‖b - a‖ * (c - b).re = 0 := by
    have := congrArg Complex.re hmul
    simpa [Complex.add_re, Complex.mul_re] using this
  have him : ‖c - b‖ * (b - a).im + ‖b - a‖ * (c - b).im = 0 := by
    have := congrArg Complex.im hmul
    simpa [Complex.add_im, Complex.mul_im] using this
  have hca_re : (c - a).re = (c - b).re + (b - a).re := by simp [Complex.sub_re]
  have hca_im : (c - a).im = (c - b).im + (b - a).im := by simp [Complex.sub_im]
  have hzero : ‖b - a‖ * otherHalfCross a b c = 0 := by
    unfold otherHalfCross; rw [hca_re, hca_im]
    linear_combination (b - a).im * hre - (b - a).re * him
  exact h ((mul_eq_zero.mp hzero).resolve_left h1pos.ne')

/-- Parabola + pigeonhole: inside any nonempty open ball `ball z r` (`r > 0`), for any finite set
`S : Finset ℂ`, there exists `w ∈ ball z r` not in `S` and not collinear with any distinct pair
`a ≠ b` in `S`. -/
theorem otherHalf_exists_avoid_lines (z : ℂ) {r : ℝ} (hr : 0 < r) (S : Finset ℂ) :
    ∃ w ∈ ball z r, w ∉ S ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → otherHalfCross a b w ≠ 0 := by
  classical
  let δ : ℝ := min (r / 4) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  let p : ℝ → ℂ := fun x => z + ⟨x, x ^ 2⟩
  have hp_ball : ∀ x ∈ Ioo (0:ℝ) δ, p x ∈ ball z r := fun x hx => by
    rw [mem_ball, dist_eq_norm]
    have hsub : p x - z = ⟨x, x ^ 2⟩ := by simp [p]
    rw [hsub]
    have hle : ‖(⟨x, x ^ 2⟩ : ℂ)‖ ≤ |x| + |x ^ 2| := Complex.norm_le_abs_re_add_abs_im _
    have hδ4 : δ ≤ r / 4 := min_le_left _ _
    have hδ1 : δ ≤ 1 / 4 := min_le_right _ _
    have hx2 : x ^ 2 ≤ x := by nlinarith [hx.1, hx.2]
    rw [abs_of_pos hx.1, abs_of_nonneg (sq_nonneg x)] at hle
    linarith [hx.2, hδ4, hx2]
  have hp_inj : Injective p := fun x₁ x₂ h => by
    have := congrArg (fun w : ℂ => (w - z).re) h
    simpa [p] using this
  let pairs : Finset (ℂ × ℂ) := (S ×ˢ S).filter fun ab => ab.1 ≠ ab.2
  let N : ℕ := S.card + 2 * pairs.card + 1
  let xs : Fin N → ℝ := fun j => ((j.1 : ℝ) + 1) * δ / ((N : ℝ) + 1)
  have hxs_in : ∀ j : Fin N, xs j ∈ Ioo (0:ℝ) δ := fun j => by
    have hNpos : (0:ℝ) < (N : ℝ) + 1 := by positivity
    have hj_lt : (j.1 : ℝ) + 1 < (N : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ j.2
    refine ⟨by dsimp [xs]; positivity, ?_⟩
    dsimp [xs]; rw [div_lt_iff₀ hNpos]
    nlinarith
  have hxs_inj : Injective xs := fun j₁ j₂ h => by
    have hNpos : (0:ℝ) < (N : ℝ) + 1 := by positivity
    dsimp [xs] at h
    have h1 := (div_left_inj' hNpos.ne').mp h
    have h2 : (j₁.1 : ℝ) + 1 = (j₂.1 : ℝ) + 1 := mul_right_cancel₀ hδ_pos.ne' h1
    have h3 : (j₁.1 : ℝ) = (j₂.1 : ℝ) := by linarith
    exact Fin.ext (by exact_mod_cast h3)
  let badS : Finset (Fin N) := Finset.univ.filter fun j => p (xs j) ∈ S
  have hbadS_card : badS.card ≤ S.card := by
    have h1 : (badS.image (fun j => p (xs j))).card ≤ S.card :=
      Finset.card_le_card fun w hw => by
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hw
        exact (Finset.mem_filter.mp hj).2
    rwa [Finset.card_image_of_injective badS (fun j₁ j₂ h => hxs_inj (hp_inj h))] at h1
  let badLine : (ℂ × ℂ) → Finset (Fin N) := fun ab =>
    Finset.univ.filter fun j => otherHalfCross ab.1 ab.2 (p (xs j)) = 0
  have hbadLine_card : ∀ ab ∈ pairs, (badLine ab).card ≤ 2 := by
    intro ⟨a, b⟩ hab
    have hne : a ≠ b := (Finset.mem_filter.mp hab).2
    by_contra hgt; push Not at hgt
    obtain ⟨j₁, hj₁, j₂, hj₂, j₃, hj₃, h12, h13, h23⟩ := Finset.two_lt_card.mp hgt
    have heq : ∀ j ∈ badLine (a, b),
        -(b - a).re * (xs j) ^ 2 + (b - a).im * (xs j) + otherHalfCross a b z = 0 := fun j hj => by
      have h0 := (Finset.mem_filter.mp hj).2
      unfold otherHalfCross at h0 ⊢
      have hre : (p (xs j) - a).re = (z - a).re + xs j := by simp [p]; ring
      have him : (p (xs j) - a).im = (z - a).im + (xs j) ^ 2 := by simp [p]; ring
      rw [hre, him] at h0; linarith
    have e1 := heq j₁ hj₁; have e2 := heq j₂ hj₂; have e3 := heq j₃ hj₃
    have hx12 : xs j₁ - xs j₂ ≠ 0 := sub_ne_zero.mpr fun h => h12 (hxs_inj h)
    have hx13 : xs j₁ - xs j₃ ≠ 0 := sub_ne_zero.mpr fun h => h13 (hxs_inj h)
    have hx23 : xs j₂ - xs j₃ ≠ 0 := sub_ne_zero.mpr fun h => h23 (hxs_inj h)
    have d12 : (xs j₁ - xs j₂) * (-(b - a).re * (xs j₁ + xs j₂) + (b - a).im) = 0 := by
      linear_combination e1 - e2
    have d23 : (xs j₂ - xs j₃) * (-(b - a).re * (xs j₂ + xs j₃) + (b - a).im) = 0 := by
      linear_combination e2 - e3
    have f12 := (mul_eq_zero.mp d12).resolve_left hx12
    have f23 := (mul_eq_zero.mp d23).resolve_left hx23
    have d13 : (xs j₁ - xs j₃) * (-(b - a).re) = 0 := by linear_combination f12 - f23
    have hre0 : (b - a).re = 0 := by linarith [(mul_eq_zero.mp d13).resolve_left hx13]
    have him0 : (b - a).im = 0 := by rw [hre0] at f12; linarith
    exact hne (sub_eq_zero.mp (Complex.ext hre0 him0)).symm
  let badAll : Finset (Fin N) := badS ∪ pairs.biUnion badLine
  have hbadAll_lt : badAll.card < (Finset.univ : Finset (Fin N)).card := by
    have h1 : badAll.card ≤ badS.card + (pairs.biUnion badLine).card := Finset.card_union_le _ _
    have h2 : (pairs.biUnion badLine).card ≤ ∑ ab ∈ pairs, (badLine ab).card := Finset.card_biUnion_le
    have h3 : ∑ ab ∈ pairs, (badLine ab).card ≤ ∑ _ab ∈ pairs, 2 := Finset.sum_le_sum hbadLine_card
    simp only [Finset.sum_const, smul_eq_mul, Finset.card_fin] at h3 ⊢
    omega
  obtain ⟨j, -, hjnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hbadAll_lt
  refine ⟨p (xs j), hp_ball (xs j) (hxs_in j), fun hmem => hjnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hmem⟩)),
    fun a ha b hb hne hcr => hjnot (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hne⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ j, hcr⟩⟩))⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.otherHalf_contDiff_intervalIntegral
#print axioms TwoAxisHelicoid.otherHalfEdgeReparam_contDiff
#print axioms TwoAxisHelicoid.otherHalfEdgeReparam_left
#print axioms TwoAxisHelicoid.otherHalfEdgeReparam_right
#print axioms TwoAxisHelicoid.otherHalfCornerCurve_contDiff
#print axioms TwoAxisHelicoid.otherHalfCornerCurve_strictMono_bisector
#print axioms TwoAxisHelicoid.otherHalfCross_ne_zero_implies_not_antiparallel
#print axioms TwoAxisHelicoid.otherHalf_exists_avoid_lines
