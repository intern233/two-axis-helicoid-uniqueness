import TwoAxisHelicoid.TubeOssermanVSlitSymmetric
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Measure.Area.ManifoldEuclidean
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Convex.Deriv

/-!
# V-slit straightening chart, sector homeomorphism, and half-plane gluing

This module provides the planar bi-Lipschitz building blocks that connect the symmetric V-slit
model (`TubeOssermanVSlitModel`, `TubeOssermanVSlitSymmetric`) to a general tame double-point
arc (`tube_arc_tame_datum`):

* `vslit_chart_lipschitzOn_of_closed_cover`: gluing metric-Lipschitz bounds over a finite closed
  cover of any convex subset of `ℂ`, built on `riemannian_unit_interval_bound`.
* `vslitChartAngle`, `vslitChartArgPos`, `vslitChartSector`, `vslitChartSectorInv`: the global
  norm-preserving bi-Lipschitz homeomorphism mapping the upper/lower half-planes onto the two
  complementary sectors of angle `α` and `2π - α` (`0 < α < 2π`).
* `vslitChartHalfGlue`: evaluating `tubeVSlitModel` against separate upper and lower half-plane
  maps `Wup`, `Wdn` that agree on `{‖w‖ ≥ 1, Im w = 0}` and satisfy the symmetric fold condition
  on `[0, 1]`. It is globally metric-Lipschitz and decomposes its area on `closedBall 0 3` into
  the upper and lower half-ball areas of `Wup` and `Wdn`.
* `vslit_chart_local_bilipschitz` and `vslit_chart_shrink`: packaging a local bi-Lipschitz
  chart into the global 5-conjunct `chart` format consumed by `fold_rounding_competitor`.
* `vslitChartSeam` and `vslitChartSeamInv`: the bi-Lipschitz fold chart along the
  imaginary-axis seam of `tubeVSlitModel` near `(1/2) * I` (used when the arc angle is constant).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Function Manifold MeasureTheory Topology Metric
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Topology
open scoped Topology ContDiff Manifold NNReal ENNReal ComplexConjugate

/-! ### Closed-cover Lipschitz gluing on convex subsets of `ℂ` -/

section ClosedCover

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- **Piecewise gluing of metric-Lipschitz maps on a convex set.** If a convex set `B ⊆ ℂ` is
covered by finitely many closed sets on each of which `f` is `L`-Lipschitz, then `f` is
`L`-Lipschitz on `B`. -/
theorem vslit_chart_lipschitzOn_of_closed_cover (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {B : Set ℂ} (hB : Convex ℝ B) {ι : Type*} [Finite ι] {K : ι → Set ℂ}
    (hK : ∀ i, IsClosed (K i)) (cover : ∀ z ∈ B, ∃ i, z ∈ K i) {f : ℂ → M} {L : ℝ≥0}
    (lip : ∀ i, ∀ x ∈ K i, ∀ y ∈ K i, riemannianEDistOf g (f x) (f y) ≤ (L : ℝ≥0∞) * edist x y) :
    ∀ x ∈ B, ∀ y ∈ B, riemannianEDistOf g (f x) (f y) ≤ (L : ℝ≥0∞) * edist x y := by
  intro x hx y hy
  set p : ℝ → ℂ := fun t => x + (t : ℂ) * (y - x) with hp
  have pcont : Continuous p := by
    rw [hp]
    fun_prop
  have pB : ∀ t ∈ Icc (0 : ℝ) 1, p t ∈ B := by
    intro t ht
    have := hB.add_smul_sub_mem hx hy ht
    simpa [hp, Complex.real_smul] using this
  have hpd : ∀ s t : ℝ, edist (p s) (p t) = ENNReal.ofReal |s - t| * edist x y := by
    intro s t
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← ENNReal.ofReal_mul (abs_nonneg _)]
    congr 1
    have e : p s - p t = ((s - t : ℝ) : ℂ) * (y - x) := by
      simp only [hp]
      push_cast
      ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_sub_rev y x]
  have loc : ∀ t₀ ∈ Icc (0 : ℝ) 1, ∃ δ > 0, ∀ t ∈ Icc (0 : ℝ) 1, |t - t₀| < δ →
      riemannianEDistOf g (f (p t₀)) (f (p t)) ≤ ENNReal.ofReal |t - t₀| * ((L : ℝ≥0∞) * edist x y) := by
    intro t₀ _
    have ev : ∀ᶠ t in 𝓝 t₀, ∀ i, p t ∈ K i → p t₀ ∈ K i := by
      rw [Filter.eventually_all]
      intro i
      by_cases hi : p t₀ ∈ K i
      · exact Filter.Eventually.of_forall fun _ _ => hi
      · exact Filter.mem_of_superset
          (pcont.continuousAt.preimage_mem_nhds ((hK i).isOpen_compl.mem_nhds hi))
          (fun t ht h => absurd h ht)
    obtain ⟨δ, δpos, hδ⟩ := Metric.eventually_nhds_iff.mp ev
    refine ⟨δ, δpos, fun t ht hlt => ?_⟩
    obtain ⟨i, hi⟩ := cover (p t) (pB t ht)
    have hi₀ := hδ (show dist t t₀ < δ by rwa [Real.dist_eq]) i hi
    calc riemannianEDistOf g (f (p t₀)) (f (p t))
        ≤ (L : ℝ≥0∞) * edist (p t₀) (p t) := lip i _ hi₀ _ hi
      _ = ENNReal.ofReal |t - t₀| * ((L : ℝ≥0∞) * edist x y) := by
          rw [hpd, abs_sub_comm]
          ring
  have key := riemannian_unit_interval_bound g (F := fun t => f (p t)) loc 1 ⟨zero_le_one, le_rfl⟩
  have e0 : p 0 = x := by simp [hp]
  have e1 : p 1 = y := by simp [hp]
  simp only [e0, e1, ENNReal.ofReal_one, one_mul] at key
  exact key

/-- Euclidean `ℂ → ℂ` specialization of closed-cover Lipschitz gluing. -/
theorem vslit_chart_complex_lipschitz_of_closed_cover {ι : Type*} [Finite ι] {K : ι → Set ℂ}
    (hK : ∀ i, IsClosed (K i)) (cover : ∀ z : ℂ, ∃ i, z ∈ K i) {f : ℂ → ℂ} {L : ℝ≥0}
    (lip : ∀ i, LipschitzOnWith L f (K i)) : LipschitzWith L f := by
  intro x y
  have h := vslit_chart_lipschitzOn_of_closed_cover (standardEuclideanMetric ℂ) convex_univ hK
    (fun z _ => cover z) (L := L)
    (fun i a ha b hb => by
      rw [riemannianEDistOf_standardEuclideanMetric]
      exact lip i ha hb)
    x (mem_univ x) y (mem_univ y)
  rwa [riemannianEDistOf_standardEuclideanMetric] at h

/-- A norm-preserving continuous map on `ℂ` sends closed sets to closed sets. -/
theorem vslit_chart_isClosed_image_of_norm_eq {f : ℂ → ℂ} (hf : Continuous f)
    (hnorm : ∀ w, ‖f w‖ = ‖w‖) {S : Set ℂ} (hS : IsClosed S) : IsClosed (f '' S) := by
  apply IsSeqClosed.isClosed
  intro u z hu hlim
  choose w hw hfw using hu
  have hbdd : ∃ R : ℝ, ∀ n, w n ∈ closedBall (0 : ℂ) R := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
    let R : ℝ := max (‖z‖ + 1) ((Finset.range (N + 1)).sup' ⟨0, by simp⟩ (fun n => ‖w n‖))
    refine ⟨R, fun n => ?_⟩
    rw [mem_closedBall, dist_zero_right]
    by_cases hn : n ≤ N
    · exact le_trans (Finset.le_sup' (f := fun k => ‖w k‖) (Finset.mem_range.mpr (by omega)))
        (le_max_right _ _)
    · have h1 := hN n (by omega)
      rw [dist_eq_norm] at h1
      have h2 : ‖u n‖ ≤ ‖z‖ + 1 := by
        have := norm_sub_norm_le (u n) z
        linarith
      rw [← hfw n, hnorm] at h2
      exact h2.trans (le_max_left _ _)
  obtain ⟨R, hR⟩ := hbdd
  have hcomp : IsCompact (closedBall (0 : ℂ) R ∩ S) := (isCompact_closedBall (0 : ℂ) R).inter_right hS
  obtain ⟨w₀, hw₀, φ, hφ, hwlim⟩ := hcomp.tendsto_subseq (fun n => ⟨hR n, hw n⟩)
  have hflim : Tendsto (fun n => f (w (φ n))) atTop (𝓝 (f w₀)) :=
    (hf.tendsto w₀).comp hwlim
  have hulim : Tendsto (fun n => f (w (φ n))) atTop (𝓝 z) := by
    have := hlim.comp hφ.tendsto_atTop
    simpa only [Function.comp_def, hfw] using this
  have hz : f w₀ = z := tendsto_nhds_unique hflim hulim
  exact ⟨w₀, hw₀.2, hz⟩

end ClosedCover

/-! ### Polar distance identity and sector scaling inequality -/

section PolarGeometry

theorem vslit_chart_polar_dist_sq (r₁ r₂ φ₁ φ₂ : ℝ) :
    ‖(r₁ : ℂ) * exp ((φ₁ : ℂ) * I) - (r₂ : ℂ) * exp ((φ₂ : ℂ) * I)‖ ^ 2 =
      (r₁ - r₂) ^ 2 + 4 * r₁ * r₂ * Real.sin ((φ₁ - φ₂) / 2) ^ 2 := by
  have h1 : ‖(r₁ : ℂ) * exp ((φ₁ : ℂ) * I)‖ ^ 2 = r₁ ^ 2 := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h2 : ‖(r₂ : ℂ) * exp ((φ₂ : ℂ) * I)‖ ^ 2 = r₂ ^ 2 := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hconj : conj ((r₂ : ℂ) * exp ((φ₂ : ℂ) * I)) = (r₂ : ℂ) * exp (((-φ₂ : ℝ) : ℂ) * I) := by
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I]
    congr 1
    push_cast
    ring
  have hmul : ((r₁ : ℂ) * exp ((φ₁ : ℂ) * I) * conj ((r₂ : ℂ) * exp ((φ₂ : ℂ) * I))).re =
      r₁ * r₂ * Real.cos (φ₁ - φ₂) := by
    rw [hconj]
    have e : (r₁ : ℂ) * exp ((φ₁ : ℂ) * I) * ((r₂ : ℂ) * exp (((-φ₂ : ℝ) : ℂ) * I)) =
        ((r₁ * r₂ : ℝ) : ℂ) * exp (((φ₁ - φ₂ : ℝ) : ℂ) * I) := by
      have hexp : exp ((φ₁ : ℂ) * I) * exp (((-φ₂ : ℝ) : ℂ) * I) =
          exp (((φ₁ - φ₂ : ℝ) : ℂ) * I) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      calc (r₁ : ℂ) * exp ((φ₁ : ℂ) * I) * ((r₂ : ℂ) * exp (((-φ₂ : ℝ) : ℂ) * I))
          = ((r₁ : ℂ) * (r₂ : ℂ)) * (exp ((φ₁ : ℂ) * I) * exp (((-φ₂ : ℝ) : ℂ) * I)) := by ring
        _ = ((r₁ * r₂ : ℝ) : ℂ) * exp (((φ₁ - φ₂ : ℝ) : ℂ) * I) := by rw [hexp]; push_cast; rfl
    rw [e, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  rw [tube_vslit_sq_norm_sub, h1, h2, hmul]
  have hcos : Real.cos (φ₁ - φ₂) = 1 - 2 * Real.sin ((φ₁ - φ₂) / 2) ^ 2 := by
    have h := Real.cos_two_mul ((φ₁ - φ₂) / 2)
    have hsq := Real.sin_sq_add_cos_sq ((φ₁ - φ₂) / 2)
    rw [show 2 * ((φ₁ - φ₂) / 2) = φ₁ - φ₂ by ring] at h
    linarith
  rw [hcos]
  ring

/-- Concavity lower bound for `sin` on `[0, M]` (`0 < M < π`). -/
theorem vslit_chart_sin_chord_lower {M x : ℝ} (hM0 : 0 < M) (hMpi : M < Real.pi)
    (hx0 : 0 ≤ x) (hxM : x ≤ M) : Real.sin M / M * x ≤ Real.sin x := by
  have hconc : ConcaveOn ℝ (Icc 0 Real.pi) Real.sin := by
    apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc 0 Real.pi) (f' := Real.cos)
      (f'' := fun t => -Real.sin t)
    · exact Real.continuous_sin.continuousOn
    · exact fun t _ => (Real.hasDerivAt_sin t).hasDerivWithinAt
    · exact fun t _ => (Real.hasDerivAt_cos t).hasDerivWithinAt
    · intro t ht
      have ht' := interior_subset ht
      exact neg_nonpos.mpr (Real.sin_nonneg_of_nonneg_of_le_pi ht'.1 ht'.2)
  have ha : (0 : ℝ) ∈ Icc 0 Real.pi := ⟨le_rfl, Real.pi_pos.le⟩
  have hb : M ∈ Icc 0 Real.pi := ⟨hM0.le, hMpi.le⟩
  have ht0 : 0 ≤ x / M := div_nonneg hx0 hM0.le
  have ht1 : 0 ≤ 1 - x / M := sub_nonneg.mpr ((div_le_one hM0).mpr hxM)
  have hsum : (1 - x / M) + x / M = 1 := by ring
  have hcomb : (1 - x / M) • (0 : ℝ) + (x / M) • M = x := by
    simp only [smul_eq_mul, mul_zero, zero_add]
    exact div_mul_cancel₀ x hM0.ne'
  have h := hconc.2 ha hb ht1 ht0 hsum
  rw [hcomb, Real.sin_zero, smul_eq_mul, smul_eq_mul, mul_zero, zero_add] at h
  have eq : x / M * Real.sin M = Real.sin M / M * x := by ring
  linarith

/-- **Angular scaling is Lipschitz on any sector of opening `2M < 2π`.** -/
theorem vslit_chart_polar_scale_le {M c : ℝ} (hM0 : 0 < M) (hMpi : M < Real.pi) (hc : 0 < c)
    {r₁ r₂ φ₁ φ₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hφ : |φ₁ - φ₂| ≤ 2 * M) :
    ‖(r₁ : ℂ) * exp (((c * φ₁ : ℝ) : ℂ) * I) - (r₂ : ℂ) * exp (((c * φ₂ : ℝ) : ℂ) * I)‖ ≤
      max 1 (c * M / Real.sin M) *
        ‖(r₁ : ℂ) * exp ((φ₁ : ℂ) * I) - (r₂ : ℂ) * exp ((φ₂ : ℂ) * I)‖ := by
  set L : ℝ := max 1 (c * M / Real.sin M) with hL
  have hL1 : 1 ≤ L := le_max_left _ _
  have hLnn : 0 ≤ L := by linarith
  have hsinM : 0 < Real.sin M := Real.sin_pos_of_pos_of_lt_pi hM0 hMpi
  set u : ℝ := |φ₁ - φ₂| / 2 with hu
  have hu0 : 0 ≤ u := by positivity
  have huM : u ≤ M := by rw [hu]; linarith
  have hsin_low : Real.sin M / M * u ≤ Real.sin u :=
    vslit_chart_sin_chord_lower hM0 hMpi hu0 huM
  have hsin_nn : 0 ≤ Real.sin u := Real.sin_nonneg_of_nonneg_of_le_pi hu0 (huM.trans hMpi.le)
  have hcu : |Real.sin ((c * φ₁ - c * φ₂) / 2)| ≤ L * Real.sin u := by
    have h1 : |Real.sin ((c * φ₁ - c * φ₂) / 2)| ≤ |(c * φ₁ - c * φ₂) / 2| :=
      Real.abs_sin_le_abs
    have h2 : |(c * φ₁ - c * φ₂) / 2| = c * u := by
      rw [show (c * φ₁ - c * φ₂) / 2 = c * ((φ₁ - φ₂) / 2) by ring, abs_mul, abs_of_pos hc,
        abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), hu]
    have h3 : c * u ≤ (c * M / Real.sin M) * Real.sin u := by
      have hm := mul_le_mul_of_nonneg_left hsin_low (show (0 : ℝ) ≤ c * M / Real.sin M by positivity)
      have heq : c * M / Real.sin M * (Real.sin M / M * u) = c * u := by
        field_simp [hsinM.ne', hM0.ne']
      linarith
    have h4 : (c * M / Real.sin M) * Real.sin u ≤ L * Real.sin u :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hsin_nn
    linarith
  have hsin_sq : Real.sin ((c * φ₁ - c * φ₂) / 2) ^ 2 ≤ L ^ 2 * Real.sin ((φ₁ - φ₂) / 2) ^ 2 := by
    have hsq := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hLnn hsin_nn)).mpr hcu
    rw [sq_abs, mul_pow] at hsq
    have hsin_eq : Real.sin u ^ 2 = Real.sin ((φ₁ - φ₂) / 2) ^ 2 := by
      rw [hu]
      rcases le_total 0 (φ₁ - φ₂) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, neg_div, Real.sin_neg, neg_sq]
    rwa [hsin_eq] at hsq
  have key : ‖(r₁ : ℂ) * exp (((c * φ₁ : ℝ) : ℂ) * I) - (r₂ : ℂ) * exp (((c * φ₂ : ℝ) : ℂ) * I)‖ ^ 2 ≤
      (L * ‖(r₁ : ℂ) * exp ((φ₁ : ℂ) * I) - (r₂ : ℂ) * exp ((φ₂ : ℂ) * I)‖) ^ 2 := by
    rw [mul_pow, vslit_chart_polar_dist_sq, vslit_chart_polar_dist_sq]
    have hrr : (r₁ - r₂) ^ 2 ≤ L ^ 2 * (r₁ - r₂) ^ 2 := by
      have hL2 : 1 ≤ L ^ 2 := by nlinarith
      nlinarith [sq_nonneg (r₁ - r₂)]
    have hterm : 4 * r₁ * r₂ * Real.sin ((c * φ₁ - c * φ₂) / 2) ^ 2 ≤
        L ^ 2 * (4 * r₁ * r₂ * Real.sin ((φ₁ - φ₂) / 2) ^ 2) := by
      have h4 : 0 ≤ 4 * r₁ * r₂ := by positivity
      calc 4 * r₁ * r₂ * Real.sin ((c * φ₁ - c * φ₂) / 2) ^ 2
          ≤ 4 * r₁ * r₂ * (L ^ 2 * Real.sin ((φ₁ - φ₂) / 2) ^ 2) :=
            mul_le_mul_of_nonneg_left hsin_sq h4
        _ = L ^ 2 * (4 * r₁ * r₂ * Real.sin ((φ₁ - φ₂) / 2) ^ 2) := by ring
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hLnn (norm_nonneg _))).mp key

/-- Polar angle difference bound on a positive-radius right half-plane region. -/
theorem vslit_chart_arg_sub_le {r₀ : ℝ} (hr₀ : 0 < r₀) {w₁ w₂ : ℂ}
    (hn₁ : r₀ ≤ ‖w₁‖) (hn₂ : r₀ ≤ ‖w₂‖) (hre₁ : 0 < w₁.re) (hre₂ : 0 < w₂.re) :
    |Complex.arg w₁ - Complex.arg w₂| ≤ Real.pi / (2 * r₀) * ‖w₁ - w₂‖ := by
  have ha₁ : |Complex.arg w₁| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre₁)
  have ha₂ : |Complex.arg w₂| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre₂)
  set u : ℝ := |Complex.arg w₁ - Complex.arg w₂| / 2 with hu
  have hu0 : 0 ≤ u := by positivity
  have hupi : u ≤ Real.pi / 2 := by
    rw [hu]
    have h1 := (abs_lt.mp ha₁)
    have h2 := (abs_lt.mp ha₂)
    have h3 : |Complex.arg w₁ - Complex.arg w₂| ≤ Real.pi := by
      rw [abs_le]; constructor <;> linarith
    linarith
  have hlow : (2 / Real.pi) * u ≤ Real.sin u := by
    have h := vslit_chart_sin_chord_lower (half_pos Real.pi_pos) (half_lt_self Real.pi_pos) hu0 hupi
    rw [Real.sin_pi_div_two, one_div_div] at h
    exact h
  have hsq : 4 * r₀ ^ 2 * Real.sin u ^ 2 ≤ ‖w₁ - w₂‖ ^ 2 := by
    have heq := vslit_chart_polar_dist_sq ‖w₁‖ ‖w₂‖ (Complex.arg w₁) (Complex.arg w₂)
    rw [Complex.norm_mul_exp_arg_mul_I w₁, Complex.norm_mul_exp_arg_mul_I w₂] at heq
    have hsin_eq : Real.sin u ^ 2 = Real.sin ((Complex.arg w₁ - Complex.arg w₂) / 2) ^ 2 := by
      rw [hu]
      rcases le_total 0 (Complex.arg w₁ - Complex.arg w₂) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, neg_div, Real.sin_neg, neg_sq]
    rw [heq, hsin_eq]
    have hrprod : r₀ ^ 2 ≤ ‖w₁‖ * ‖w₂‖ := by nlinarith
    nlinarith [sq_nonneg (‖w₁‖ - ‖w₂‖), sq_nonneg (Real.sin ((Complex.arg w₁ - Complex.arg w₂) / 2))]
  have hsin_nn : 0 ≤ Real.sin u :=
    Real.sin_nonneg_of_nonneg_of_le_pi hu0 (hupi.trans (half_le_self Real.pi_pos.le))
  have hlin : 2 * r₀ * Real.sin u ≤ ‖w₁ - w₂‖ := by
    have h1 : (2 * r₀ * Real.sin u) ^ 2 ≤ ‖w₁ - w₂‖ ^ 2 := by nlinarith
    exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp h1
  have h2 : 2 * r₀ * ((2 / Real.pi) * u) ≤ ‖w₁ - w₂‖ :=
    le_trans (mul_le_mul_of_nonneg_left hlow (by positivity)) hlin
  have hrew : 2 * r₀ * ((2 / Real.pi) * u) = (2 * r₀ / Real.pi) * |Complex.arg w₁ - Complex.arg w₂| := by
    rw [hu]; ring
  rw [hrew] at h2
  have hmul := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ Real.pi / (2 * r₀) by positivity)
  have hcancel : Real.pi / (2 * r₀) * (2 * r₀ / Real.pi * |Complex.arg w₁ - Complex.arg w₂|) =
      |Complex.arg w₁ - Complex.arg w₂| := by
    field_simp [Real.pi_ne_zero, hr₀.ne']
  linarith

end PolarGeometry

/-! ### The `[0, 2π)` argument and the angular sector homeomorphism -/

section SectorMap

/-- Rotation angle in `(0, 2π)` for a unit complex number `w ≠ 1`. -/
def vslitChartAngle (w : ℂ) : ℝ :=
  if 0 < Complex.arg w then Complex.arg w else Complex.arg w + 2 * Real.pi

theorem vslit_chart_angle_pos {w : ℂ} (_hw1 : w ≠ 1) (_hwn : ‖w‖ = 1) :
    0 < vslitChartAngle w := by
  unfold vslitChartAngle
  split_ifs with h
  · exact h
  · linarith [Complex.neg_pi_lt_arg w, Real.pi_pos]

theorem vslit_chart_angle_lt {w : ℂ} (hw1 : w ≠ 1) (hwn : ‖w‖ = 1) :
    vslitChartAngle w < 2 * Real.pi := by
  unfold vslitChartAngle
  split_ifs with h
  · linarith [Complex.arg_le_pi w, Real.pi_pos]
  · have hne : Complex.arg w ≠ 0 := by
      intro h0
      apply hw1
      have := Complex.norm_mul_exp_arg_mul_I w
      rw [hwn, h0] at this
      simpa using this.symm
    have hlt : Complex.arg w < 0 := lt_of_le_of_ne (not_lt.mp h) hne
    linarith

theorem vslit_chart_angle_exp {w : ℂ} (hwn : ‖w‖ = 1) :
    exp ((vslitChartAngle w : ℂ) * I) = w := by
  have hbase : exp ((Complex.arg w : ℂ) * I) = w := by
    have := Complex.norm_mul_exp_arg_mul_I w
    rw [hwn, Complex.ofReal_one, one_mul] at this
    exact this
  unfold vslitChartAngle
  split_ifs with h
  · exact hbase
  · rw [show ((Complex.arg w + 2 * Real.pi : ℝ) : ℂ) * I =
        (Complex.arg w : ℂ) * I + 2 * Real.pi * I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, hbase]

/-- The `[0, 2π)`-valued argument of a complex number. -/
def vslitChartArgPos (z : ℂ) : ℝ :=
  if 0 ≤ Complex.arg z then Complex.arg z else Complex.arg z + 2 * Real.pi

theorem vslit_chart_argPos_nonneg (z : ℂ) : 0 ≤ vslitChartArgPos z := by
  unfold vslitChartArgPos
  split_ifs with h
  · exact h
  · linarith [Complex.neg_pi_lt_arg z, Real.pi_pos]

theorem vslit_chart_argPos_lt (z : ℂ) : vslitChartArgPos z < 2 * Real.pi := by
  unfold vslitChartArgPos
  split_ifs with h
  · linarith [Complex.arg_le_pi z, Real.pi_pos]
  · linarith [not_le.mp h]

theorem vslit_chart_argPos_mul_exp (z : ℂ) :
    (‖z‖ : ℂ) * exp ((vslitChartArgPos z : ℂ) * I) = z := by
  unfold vslitChartArgPos
  split_ifs with h
  · exact Complex.norm_mul_exp_arg_mul_I z
  · rw [show ((Complex.arg z + 2 * Real.pi : ℝ) : ℂ) * I =
        (Complex.arg z : ℂ) * I + 2 * Real.pi * I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    exact Complex.norm_mul_exp_arg_mul_I z

/-- Principal argument of a polar complex number `r * exp (φ * I)` with `r > 0` and
`φ ∈ (-π, π]`. -/
theorem vslit_chart_arg_of_polar {r φ : ℝ} (hr : 0 < r) (h1 : -Real.pi < φ) (h2 : φ ≤ Real.pi) :
    Complex.arg ((r : ℂ) * exp ((φ : ℂ) * I)) = φ := by
  set w : ℂ := (r : ℂ) * exp ((φ : ℂ) * I) with hw
  have hnw : ‖w‖ = r := by
    rw [hw, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr.le]
  have hpol := Complex.norm_mul_exp_arg_mul_I w
  rw [hnw] at hpol
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hexp : exp ((Complex.arg w : ℂ) * I) = exp ((φ : ℂ) * I) :=
    mul_left_cancel₀ hrC (hpol.trans hw)
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have hn' : ((Complex.arg w : ℝ) : ℂ) * I = ((φ + 2 * Real.pi * n : ℝ) : ℂ) * I := by
    rw [hn]; push_cast; ring
  have hreal : Complex.arg w = φ + 2 * Real.pi * n := by
    have := mul_right_cancel₀ Complex.I_ne_zero hn'
    exact_mod_cast this
  have hlo := Complex.neg_pi_lt_arg w
  have hhi := Complex.arg_le_pi w
  have hlt1 : (n : ℝ) < 1 := by
    by_contra hge
    have hge' : (1 : ℝ) ≤ n := not_lt.mp hge
    have : 2 * Real.pi * 1 ≤ 2 * Real.pi * n := mul_le_mul_of_nonneg_left hge' (by positivity)
    linarith
  have hgt1 : (-1 : ℝ) < n := by
    by_contra hle
    have hle' : (n : ℝ) ≤ -1 := not_lt.mp hle
    have : 2 * Real.pi * n ≤ 2 * Real.pi * (-1) := mul_le_mul_of_nonneg_left hle' (by positivity)
    linarith
  have hn0 : n = 0 := by
    have a : n < 1 := by exact_mod_cast hlt1
    have b : -1 < n := by exact_mod_cast hgt1
    omega
  rw [hn0, Int.cast_zero, mul_zero, add_zero] at hreal
  exact hreal

theorem vslit_chart_argPos_polar {r φ : ℝ} (hr : 0 < r) (h0 : 0 ≤ φ) (h2pi : φ < 2 * Real.pi) :
    vslitChartArgPos ((r : ℂ) * exp ((φ : ℂ) * I)) = φ := by
  rcases le_or_gt φ Real.pi with hle | hgt
  · have harg : Complex.arg ((r : ℂ) * exp ((φ : ℂ) * I)) = φ :=
      vslit_chart_arg_of_polar hr (by linarith [Real.pi_pos]) hle
    unfold vslitChartArgPos
    rw [harg, ite_eq_left h0]
  · have hexp : exp ((φ : ℂ) * I) = exp (((φ - 2 * Real.pi : ℝ) : ℂ) * I) := by
      rw [show ((φ - 2 * Real.pi : ℝ) : ℂ) * I = (φ : ℂ) * I + -(2 * Real.pi * I) by
        push_cast; ring, Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one,
        mul_one]
    have harg : Complex.arg ((r : ℂ) * exp ((φ : ℂ) * I)) = φ - 2 * Real.pi := by
      rw [hexp]
      exact vslit_chart_arg_of_polar hr (by linarith) (by linarith)
    unfold vslitChartArgPos
    rw [harg, ite_eq_right (by linarith)]
    ring

/-- The piecewise-angular sector homeomorphism mapping `{Im ≥ 0}` onto `{0 ≤ argPos ≤ α}` and
`{Im ≤ 0}` onto `{α ≤ argPos ≤ 2π}`. -/
def vslitChartSector (α : ℝ) (w : ℂ) : ℂ :=
  if 0 ≤ w.im
  then (‖w‖ : ℂ) * exp (((α / Real.pi * Complex.arg w : ℝ) : ℂ) * I)
  else (‖w‖ : ℂ) * exp ((((2 * Real.pi - α) / Real.pi * Complex.arg w : ℝ) : ℂ) * I)

/-- The inverse sector homeomorphism. -/
def vslitChartSectorInv (α : ℝ) (z : ℂ) : ℂ :=
  if vslitChartArgPos z ≤ α
  then (‖z‖ : ℂ) * exp (((Real.pi / α * vslitChartArgPos z : ℝ) : ℂ) * I)
  else (‖z‖ : ℂ) * exp (((Real.pi / (2 * Real.pi - α) * (vslitChartArgPos z - 2 * Real.pi) : ℝ) : ℂ) * I)

theorem vslit_chart_sector_zero (α : ℝ) : vslitChartSector α 0 = 0 := by
  simp [vslitChartSector]

theorem vslit_chart_sector_inv_zero (α : ℝ) : vslitChartSectorInv α 0 = 0 := by
  simp [vslitChartSectorInv]

theorem vslit_chart_sector_norm (α : ℝ) (w : ℂ) : ‖vslitChartSector α w‖ = ‖w‖ := by
  unfold vslitChartSector
  split_ifs <;>
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _)]

theorem vslit_chart_sector_inv_norm (α : ℝ) (z : ℂ) : ‖vslitChartSectorInv α z‖ = ‖z‖ := by
  unfold vslitChartSectorInv
  split_ifs <;>
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _)]

theorem vslit_chart_sector_nonneg_real (α : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    vslitChartSector α x = x := by
  have him : (x : ℂ).im = 0 := Complex.ofReal_im x
  unfold vslitChartSector
  rw [ite_eq_left (by linarith), Complex.arg_ofReal_of_nonneg hx, mul_zero, Complex.ofReal_zero,
    zero_mul, Complex.exp_zero, mul_one, Complex.norm_real, Real.norm_of_nonneg hx]

theorem vslit_chart_sector_nonpos_real (α : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    vslitChartSector α (-(x : ℂ)) = (x : ℂ) * exp ((α : ℂ) * I) := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp [vslitChartSector]
  · have him : (-(x : ℂ)).im = 0 := by simp
    have hpol : -(x : ℂ) = (x : ℂ) * exp ((Real.pi : ℂ) * I) := by
      rw [Complex.exp_pi_mul_I]; ring
    have harg : Complex.arg (-(x : ℂ)) = Real.pi := by
      rw [hpol]
      exact vslit_chart_arg_of_polar hpos (by linarith [Real.pi_pos]) le_rfl
    unfold vslitChartSector
    rw [ite_eq_left (by linarith), harg, norm_neg, Complex.norm_real, Real.norm_of_nonneg hx,
      div_mul_cancel₀ α Real.pi_ne_zero]

/-- On the closed upper half-plane, `vslitChartSector α` scales angles by `α / π`. -/
theorem vslit_chart_sector_upper (α : ℝ) {w : ℂ} (hw : 0 ≤ w.im) :
    vslitChartSector α w = (‖w‖ : ℂ) * exp (((α / Real.pi * Complex.arg w : ℝ) : ℂ) * I) := by
  simp [vslitChartSector, hw]

/-- On the closed lower half-plane, every `w` has a polar representation with angle in `[-π, 0]`
whose angle scales by `(2π - α) / π` under `vslitChartSector α`. -/
theorem vslit_chart_sector_lower_polar (α : ℝ) {w : ℂ} (hw : w.im ≤ 0) :
    ∃ ψ ∈ Icc (-Real.pi) 0,
      w = (‖w‖ : ℂ) * exp ((ψ : ℂ) * I) ∧
      vslitChartSector α w = (‖w‖ : ℂ) * exp ((((2 * Real.pi - α) / Real.pi * ψ : ℝ) : ℂ) * I) := by
  rcases lt_or_eq_of_le hw with hlt | heq
  · refine ⟨Complex.arg w, ⟨(Complex.neg_pi_lt_arg w).le, (Complex.arg_neg_iff.mpr hlt).le⟩,
      (Complex.norm_mul_exp_arg_mul_I w).symm, ?_⟩
    simp [vslitChartSector, not_le.mpr hlt]
  · have hwre : w = (w.re : ℂ) := Complex.ext rfl (by simp [heq])
    rcases le_total 0 w.re with hre | hre
    · refine ⟨0, ⟨by linarith [Real.pi_pos], le_rfl⟩, ?_, ?_⟩
      · rw [hwre, Complex.norm_real, Real.norm_of_nonneg hre, Complex.ofReal_zero, zero_mul,
          Complex.exp_zero, mul_one]
      · rw [hwre, vslit_chart_sector_nonneg_real α hre, Complex.norm_real, Real.norm_of_nonneg hre]
        simp
    · refine ⟨-Real.pi, ⟨le_rfl, by linarith [Real.pi_pos]⟩, ?_, ?_⟩
      · rw [hwre, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hre]
        rw [show ((-Real.pi : ℝ) : ℂ) * I = -(Real.pi * I) by push_cast; ring,
          Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
        push_cast
        ring
      · have hpos : 0 ≤ -w.re := by linarith
        have hw' : w = -((-w.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [heq])
        rw [hw', vslit_chart_sector_nonpos_real α hpos, norm_neg, Complex.norm_real,
          Real.norm_of_nonneg hpos]
        congr 1
        have hangle : (2 * Real.pi - α) / Real.pi * (-Real.pi) = α - 2 * Real.pi := by
          field_simp [Real.pi_ne_zero]
          ring
        rw [hangle, show ((α - 2 * Real.pi : ℝ) : ℂ) * I = (α : ℂ) * I + -(2 * Real.pi * I) by
          push_cast; ring, Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one,
          mul_one]

/-- Left inverse identity: `vslitChartSectorInv α (vslitChartSector α w) = w`. -/
theorem vslit_chart_sector_left_inv {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2 * Real.pi) (w : ℂ) :
    vslitChartSectorInv α (vslitChartSector α w) = w := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [vslit_chart_sector_zero, vslit_chart_sector_inv_zero]
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  by_cases him : 0 ≤ w.im
  · have harg0 : 0 ≤ Complex.arg w := Complex.arg_nonneg_iff.mpr him
    have hargpi : Complex.arg w ≤ Real.pi := Complex.arg_le_pi w
    set φ : ℝ := α / Real.pi * Complex.arg w with hφ
    have hφ0 : 0 ≤ φ := mul_nonneg (by positivity) harg0
    have hφα : φ ≤ α := by
      rw [hφ, div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos]
      nlinarith
    have hsec : vslitChartSector α w = (‖w‖ : ℂ) * exp ((φ : ℂ) * I) := by
      simp [vslitChartSector, him, hφ]
    have hpos : vslitChartArgPos (vslitChartSector α w) = φ := by
      rw [hsec]
      exact vslit_chart_argPos_polar hn hφ0 (hφα.trans_lt hα2)
    unfold vslitChartSectorInv
    rw [hpos, ite_eq_left hφα, vslit_chart_sector_norm]
    have hback : Real.pi / α * φ = Complex.arg w := by
      rw [hφ]
      field_simp [hα0.ne', Real.pi_ne_zero]
    rw [hback]
    exact Complex.norm_mul_exp_arg_mul_I w
  · have him' : w.im < 0 := not_le.mp him
    have hargneg : Complex.arg w < 0 := Complex.arg_neg_iff.mpr him'
    have harglow : -Real.pi < Complex.arg w := Complex.neg_pi_lt_arg w
    set ψ : ℝ := (2 * Real.pi - α) / Real.pi * Complex.arg w with hψ
    have hψneg : ψ < 0 := mul_neg_of_pos_of_neg (by positivity) hargneg
    have hψlow : -(2 * Real.pi - α) < ψ := by
      rw [hψ, div_mul_eq_mul_div, lt_div_iff₀ Real.pi_pos]
      nlinarith
    set φ : ℝ := ψ + 2 * Real.pi with hφ
    have hφα : α < φ := by linarith
    have hφ2pi : φ < 2 * Real.pi := by linarith
    have hsec : vslitChartSector α w = (‖w‖ : ℂ) * exp ((φ : ℂ) * I) := by
      have hexp : exp ((ψ : ℂ) * I) = exp ((φ : ℂ) * I) := by
        rw [hφ, show ((ψ + 2 * Real.pi : ℝ) : ℂ) * I = (ψ : ℂ) * I + 2 * Real.pi * I by
          push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      simp only [vslitChartSector, him, ↓reduceIte, ← hψ, hexp]
    have hpos : vslitChartArgPos (vslitChartSector α w) = φ := by
      rw [hsec]
      exact vslit_chart_argPos_polar hn (by linarith) hφ2pi
    unfold vslitChartSectorInv
    rw [hpos, ite_eq_right (not_le.mpr hφα), vslit_chart_sector_norm]
    have hback : Real.pi / (2 * Real.pi - α) * (φ - 2 * Real.pi) = Complex.arg w := by
      have hsub : φ - 2 * Real.pi = ψ := by linarith
      rw [hsub, hψ, ← mul_assoc, div_mul_div_cancel₀ (sub_pos.mpr hα2).ne',
        div_self Real.pi_ne_zero, one_mul]
    rw [hback]
    exact Complex.norm_mul_exp_arg_mul_I w

/-- Right inverse identity: `vslitChartSector α (vslitChartSectorInv α z) = z`. -/
theorem vslit_chart_sector_right_inv {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2 * Real.pi) (z : ℂ) :
    vslitChartSector α (vslitChartSectorInv α z) = z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [vslit_chart_sector_zero, vslit_chart_sector_inv_zero]
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hp0 : 0 ≤ vslitChartArgPos z := vslit_chart_argPos_nonneg z
  have hp2 : vslitChartArgPos z < 2 * Real.pi := vslit_chart_argPos_lt z
  by_cases hle : vslitChartArgPos z ≤ α
  · set ψ : ℝ := Real.pi / α * vslitChartArgPos z with hψ
    have hψ0 : 0 ≤ ψ := mul_nonneg (by positivity) hp0
    have hψpi : ψ ≤ Real.pi := by
      rw [hψ, div_mul_eq_mul_div, div_le_iff₀ hα0]
      nlinarith [Real.pi_pos]
    have hinv : vslitChartSectorInv α z = (‖z‖ : ℂ) * exp ((ψ : ℂ) * I) := by
      simp [vslitChartSectorInv, hle, hψ]
    have him : 0 ≤ (vslitChartSectorInv α z).im := by
      rw [hinv, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
      exact mul_nonneg (norm_nonneg _) (Real.sin_nonneg_of_nonneg_of_le_pi hψ0 hψpi)
    have harg : Complex.arg (vslitChartSectorInv α z) = ψ := by
      rw [hinv]
      exact vslit_chart_arg_of_polar hn (by linarith [Real.pi_pos]) hψpi
    rw [vslit_chart_sector_upper α him, vslit_chart_sector_inv_norm, harg]
    have hback : α / Real.pi * ψ = vslitChartArgPos z := by
      rw [hψ]
      field_simp [hα0.ne', Real.pi_ne_zero]
    rw [hback]
    exact vslit_chart_argPos_mul_exp z
  · have hgt : α < vslitChartArgPos z := not_le.mp hle
    set ψ : ℝ := Real.pi / (2 * Real.pi - α) * (vslitChartArgPos z - 2 * Real.pi) with hψ
    have hψneg : ψ < 0 := mul_neg_of_pos_of_neg (by positivity) (by linarith)
    have hψlow : -Real.pi < ψ := by
      rw [hψ, div_mul_eq_mul_div, lt_div_iff₀ (sub_pos.mpr hα2)]
      nlinarith [Real.pi_pos]
    have hinv : vslitChartSectorInv α z = (‖z‖ : ℂ) * exp ((ψ : ℂ) * I) := by
      simp [vslitChartSectorInv, hle, hψ]
    have him : (vslitChartSectorInv α z).im < 0 := by
      rw [hinv, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
      have hsin : Real.sin ψ < 0 := by
        have := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < -ψ) (by linarith : -ψ < Real.pi)
        rw [Real.sin_neg] at this
        linarith
      exact mul_neg_of_pos_of_neg hn hsin
    have harg : Complex.arg (vslitChartSectorInv α z) = ψ := by
      rw [hinv]
      exact vslit_chart_arg_of_polar hn hψlow (by linarith [Real.pi_pos])
    unfold vslitChartSector
    rw [ite_eq_right (not_le.mpr him), vslit_chart_sector_inv_norm, harg]
    have hback : (2 * Real.pi - α) / Real.pi * ψ = vslitChartArgPos z - 2 * Real.pi := by
      rw [hψ, ← mul_assoc, div_mul_div_cancel₀ Real.pi_ne_zero,
        div_self (sub_pos.mpr hα2).ne', one_mul]
    rw [hback, show ((vslitChartArgPos z - 2 * Real.pi : ℝ) : ℂ) * I =
        (vslitChartArgPos z : ℂ) * I + -(2 * Real.pi * I) by push_cast; ring,
      Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, mul_one]
    exact vslit_chart_argPos_mul_exp z

/-- **Global Lipschitz bound for `vslitChartSector α`.** -/
theorem vslit_chart_sector_lipschitz {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2 * Real.pi) :
    ∃ K : ℝ≥0, LipschitzWith K (vslitChartSector α) := by
  set L : ℝ := max (max 1 (α / 2)) (max 1 ((2 * Real.pi - α) / 2)) with hL
  have hLnn : 0 ≤ L := le_trans zero_le_one ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨Real.toNNReal L, ?_⟩
  let Ks : Fin 2 → Set ℂ := ![{w : ℂ | 0 ≤ w.im}, {w : ℂ | w.im ≤ 0}]
  have hKs : ∀ i, IsClosed (Ks i) := by
    intro i; fin_cases i
    · exact isClosed_le continuous_const Complex.continuous_im
    · exact isClosed_le Complex.continuous_im continuous_const
  have cover : ∀ w : ℂ, ∃ i, w ∈ Ks i := by
    intro w
    rcases le_total 0 w.im with h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
  have hM0 : (0 : ℝ) < Real.pi / 2 := half_pos Real.pi_pos
  have hMpi : Real.pi / 2 < Real.pi := half_lt_self Real.pi_pos
  have hsin : Real.sin (Real.pi / 2) = 1 := Real.sin_pi_div_two
  refine vslit_chart_complex_lipschitz_of_closed_cover hKs cover fun i => ?_
  fin_cases i
  · refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hLnn]
    have hx' : 0 ≤ x.im := hx
    have hy' : 0 ≤ y.im := hy
    rw [vslit_chart_sector_upper α hx', vslit_chart_sector_upper α hy']
    have hdiff : |Complex.arg x - Complex.arg y| ≤ 2 * (Real.pi / 2) := by
      rw [abs_le]
      have ax0 := Complex.arg_nonneg_iff.mpr hx'
      have ay0 := Complex.arg_nonneg_iff.mpr hy'
      have axp := Complex.arg_le_pi x
      have ayp := Complex.arg_le_pi y
      constructor <;> linarith
    have h := vslit_chart_polar_scale_le hM0 hMpi (div_pos hα0 Real.pi_pos)
      (norm_nonneg x) (norm_nonneg y) hdiff
    rw [Complex.norm_mul_exp_arg_mul_I x, Complex.norm_mul_exp_arg_mul_I y, hsin, div_one,
      show α / Real.pi * (Real.pi / 2) = α / 2 by field_simp [Real.pi_ne_zero]] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hLnn]
    obtain ⟨ψ₁, hψ₁, hx1, hx2⟩ := vslit_chart_sector_lower_polar α hx
    obtain ⟨ψ₂, hψ₂, hy1, hy2⟩ := vslit_chart_sector_lower_polar α hy
    rw [hx2, hy2]
    have hdiff : |ψ₁ - ψ₂| ≤ 2 * (Real.pi / 2) := by
      rw [abs_le]
      constructor <;> linarith [hψ₁.1, hψ₁.2, hψ₂.1, hψ₂.2]
    have h := vslit_chart_polar_scale_le hM0 hMpi (div_pos (sub_pos.mpr hα2) Real.pi_pos)
      (norm_nonneg x) (norm_nonneg y) hdiff
    rw [← hx1, ← hy1, hsin, div_one,
      show (2 * Real.pi - α) / Real.pi * (Real.pi / 2) = (2 * Real.pi - α) / 2 by
        field_simp [Real.pi_ne_zero]] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

/-- **Global Lipschitz bound for `vslitChartSectorInv α`.** -/
theorem vslit_chart_sector_inv_lipschitz {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2 * Real.pi) :
    ∃ K : ℝ≥0, LipschitzWith K (vslitChartSectorInv α) := by
  obtain ⟨Ks, hKs⟩ := vslit_chart_sector_lipschitz hα0 hα2
  set M₁ : ℝ := α / 2 with hM₁
  set M₂ : ℝ := (2 * Real.pi - α) / 2 with hM₂
  have hM₁0 : 0 < M₁ := half_pos hα0
  have hM₁pi : M₁ < Real.pi := by linarith
  have hM₂0 : 0 < M₂ := half_pos (sub_pos.mpr hα2)
  have hM₂pi : M₂ < Real.pi := by linarith
  set L₁ : ℝ := max 1 (Real.pi / α * M₁ / Real.sin M₁) with hL₁
  set L₂ : ℝ := max 1 (Real.pi / (2 * Real.pi - α) * M₂ / Real.sin M₂) with hL₂
  set L : ℝ := max L₁ L₂ with hL
  have hLnn : 0 ≤ L := le_trans zero_le_one ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨Real.toNNReal L, ?_⟩
  let Kc : Fin 2 → Set ℂ :=
    ![vslitChartSector α '' {w : ℂ | 0 ≤ w.im}, vslitChartSector α '' {w : ℂ | w.im ≤ 0}]
  have hKc : ∀ i, IsClosed (Kc i) := by
    intro i; fin_cases i
    · exact vslit_chart_isClosed_image_of_norm_eq hKs.continuous (vslit_chart_sector_norm α)
        (isClosed_le continuous_const Complex.continuous_im)
    · exact vslit_chart_isClosed_image_of_norm_eq hKs.continuous (vslit_chart_sector_norm α)
        (isClosed_le Complex.continuous_im continuous_const)
  have cover : ∀ z : ℂ, ∃ i, z ∈ Kc i := by
    intro z
    rcases le_total 0 (vslitChartSectorInv α z).im with h | h
    · exact ⟨0, vslitChartSectorInv α z, h, vslit_chart_sector_right_inv hα0 hα2 z⟩
    · exact ⟨1, vslitChartSectorInv α z, h, vslit_chart_sector_right_inv hα0 hα2 z⟩
  refine vslit_chart_complex_lipschitz_of_closed_cover hKc cover fun i => ?_
  fin_cases i
  · refine LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ => ?_
    rcases hz₁ with ⟨w₁, hw₁, rfl⟩
    rcases hz₂ with ⟨w₂, hw₂, rfl⟩
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hLnn,
      vslit_chart_sector_left_inv hα0 hα2 w₁, vslit_chart_sector_left_inv hα0 hα2 w₂]
    set φ₁ : ℝ := α / Real.pi * Complex.arg w₁
    set φ₂ : ℝ := α / Real.pi * Complex.arg w₂
    have hφ₁0 : 0 ≤ φ₁ := mul_nonneg (by positivity) (Complex.arg_nonneg_iff.mpr hw₁)
    have hφ₂0 : 0 ≤ φ₂ := mul_nonneg (by positivity) (Complex.arg_nonneg_iff.mpr hw₂)
    have hφ₁α : φ₁ ≤ α := by
      have := Complex.arg_le_pi w₁
      have h : α / Real.pi * Complex.arg w₁ ≤ α / Real.pi * Real.pi :=
        mul_le_mul_of_nonneg_left this (by positivity)
      rwa [div_mul_cancel₀ _ Real.pi_ne_zero] at h
    have hφ₂α : φ₂ ≤ α := by
      have := Complex.arg_le_pi w₂
      have h : α / Real.pi * Complex.arg w₂ ≤ α / Real.pi * Real.pi :=
        mul_le_mul_of_nonneg_left this (by positivity)
      rwa [div_mul_cancel₀ _ Real.pi_ne_zero] at h
    have hdiff : |φ₁ - φ₂| ≤ 2 * M₁ := by
      rw [abs_le, hM₁]
      constructor <;> linarith
    have h := vslit_chart_polar_scale_le hM₁0 hM₁pi (div_pos Real.pi_pos hα0)
      (norm_nonneg w₁) (norm_nonneg w₂) hdiff
    have heq₁ : Real.pi / α * φ₁ = Complex.arg w₁ := by
      change Real.pi / α * (α / Real.pi * Complex.arg w₁) = Complex.arg w₁
      field_simp [hα0.ne', Real.pi_ne_zero]
    have heq₂ : Real.pi / α * φ₂ = Complex.arg w₂ := by
      change Real.pi / α * (α / Real.pi * Complex.arg w₂) = Complex.arg w₂
      field_simp [hα0.ne', Real.pi_ne_zero]
    rw [heq₁, heq₂, Complex.norm_mul_exp_arg_mul_I w₁, Complex.norm_mul_exp_arg_mul_I w₂,
      ← vslit_chart_sector_upper α hw₁, ← vslit_chart_sector_upper α hw₂] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · refine LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ => ?_
    rcases hz₁ with ⟨w₁, hw₁, rfl⟩
    rcases hz₂ with ⟨w₂, hw₂, rfl⟩
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hLnn,
      vslit_chart_sector_left_inv hα0 hα2 w₁, vslit_chart_sector_left_inv hα0 hα2 w₂]
    obtain ⟨ψ₁, hψ₁, hw₁eq, hs₁eq⟩ := vslit_chart_sector_lower_polar α hw₁
    obtain ⟨ψ₂, hψ₂, hw₂eq, hs₂eq⟩ := vslit_chart_sector_lower_polar α hw₂
    set φ₁ : ℝ := (2 * Real.pi - α) / Real.pi * ψ₁
    set φ₂ : ℝ := (2 * Real.pi - α) / Real.pi * ψ₂
    have hdiff : |φ₁ - φ₂| ≤ 2 * M₂ := by
      have h1 : |ψ₁ - ψ₂| ≤ Real.pi := by
        rw [abs_le]; constructor <;> linarith [hψ₁.1, hψ₁.2, hψ₂.1, hψ₂.2]
      have he : φ₁ - φ₂ = (2 * Real.pi - α) / Real.pi * (ψ₁ - ψ₂) := by ring
      rw [he, abs_mul, abs_of_pos (div_pos (sub_pos.mpr hα2) Real.pi_pos), hM₂]
      calc (2 * Real.pi - α) / Real.pi * |ψ₁ - ψ₂|
          ≤ (2 * Real.pi - α) / Real.pi * Real.pi :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 2 * ((2 * Real.pi - α) / 2) := by field_simp [Real.pi_ne_zero]
    have h := vslit_chart_polar_scale_le hM₂0 hM₂pi (div_pos Real.pi_pos (sub_pos.mpr hα2))
      (norm_nonneg w₁) (norm_nonneg w₂) hdiff
    have heq₁ : Real.pi / (2 * Real.pi - α) * φ₁ = ψ₁ := by
      change Real.pi / (2 * Real.pi - α) * ((2 * Real.pi - α) / Real.pi * ψ₁) = ψ₁
      rw [← mul_assoc, div_mul_div_cancel₀ (sub_pos.mpr hα2).ne', div_self Real.pi_ne_zero, one_mul]
    have heq₂ : Real.pi / (2 * Real.pi - α) * φ₂ = ψ₂ := by
      change Real.pi / (2 * Real.pi - α) * ((2 * Real.pi - α) / Real.pi * ψ₂) = ψ₂
      rw [← mul_assoc, div_mul_div_cancel₀ (sub_pos.mpr hα2).ne', div_self Real.pi_ne_zero, one_mul]
    rw [heq₁, heq₂, ← hw₁eq, ← hw₂eq, ← hs₁eq, ← hs₂eq] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

end SectorMap

/-! ### Half-plane reflections and split gluing on `tubeVSlitModel` -/

section HalfGlue

/-- Reflection into the closed upper half-plane (`1`-Lipschitz). -/
def vslitChartReflectUp (w : ℂ) : ℂ := ⟨w.re, |w.im|⟩

/-- Reflection into the closed lower half-plane (`1`-Lipschitz). -/
def vslitChartReflectDn (w : ℂ) : ℂ := ⟨w.re, -|w.im|⟩

theorem vslit_chart_reflectUp_im (w : ℂ) : 0 ≤ (vslitChartReflectUp w).im := abs_nonneg _

theorem vslit_chart_reflectDn_im (w : ℂ) : (vslitChartReflectDn w).im ≤ 0 :=
  neg_nonpos.mpr (abs_nonneg _)

theorem vslit_chart_reflectUp_of_nonneg {w : ℂ} (hw : 0 ≤ w.im) : vslitChartReflectUp w = w :=
  Complex.ext rfl (abs_of_nonneg hw)

theorem vslit_chart_reflectDn_of_nonpos {w : ℂ} (hw : w.im ≤ 0) : vslitChartReflectDn w = w :=
  Complex.ext rfl (by simp [vslitChartReflectDn, abs_of_nonpos hw])

theorem vslit_chart_reflectUp_lipschitz : LipschitzWith 1 vslitChartReflectUp := by
  refine LipschitzWith.of_dist_le_mul fun a b => ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have h1 : (|a.im| - |b.im|) ^ 2 ≤ (a.im - b.im) ^ 2 :=
    sq_le_sq.mpr (abs_abs_sub_abs_le_abs_sub a.im b.im)
  have key : ‖vslitChartReflectUp a - vslitChartReflectUp b‖ ^ 2 ≤ ‖a - b‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [vslitChartReflectUp, Complex.sub_re, Complex.sub_im]
    nlinarith [h1]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp key

theorem vslit_chart_reflectDn_lipschitz : LipschitzWith 1 vslitChartReflectDn := by
  refine LipschitzWith.of_dist_le_mul fun a b => ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have h1 : (-|a.im| - -|b.im|) ^ 2 ≤ (a.im - b.im) ^ 2 := by
    rw [show -|a.im| - -|b.im| = -(|a.im| - |b.im|) by ring, neg_sq]
    exact sq_le_sq.mpr (abs_abs_sub_abs_le_abs_sub a.im b.im)
  have key : ‖vslitChartReflectDn a - vslitChartReflectDn b‖ ^ 2 ≤ ‖a - b‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [vslitChartReflectDn, Complex.sub_re, Complex.sub_im]
    nlinarith [h1]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp key

/-- On the positive real axis, `tubeVSlitQuarter x` lies in `[1, ∞)`. -/
theorem vslit_chart_quarter_real_ge_one {x : ℝ} (hx : 0 ≤ x) : 1 ≤ x + tubeVSlitBump x := by
  unfold tubeVSlitBump
  rcases le_total x 1 with h1 | h1
  · have h2 : (1 : ℝ) ≤ (3 - x) / 2 := by linarith
    have h3 : max (0 : ℝ) ((3 - x) / 2) = (3 - x) / 2 := max_eq_right (by linarith)
    rw [h3, min_eq_left h2]
    linarith
  · linarith [le_min zero_le_one (le_max_left (0 : ℝ) ((3 - x) / 2))]

/-- Evaluating `tubeVSlitModel` against separate upper and lower half-plane maps `Wup, Wdn`. -/
def vslitChartHalfGlue {M : Type*} (Wup Wdn : ℂ → M) (s : ℂ) : M :=
  if 0 ≤ s.im then Wup (tubeVSlitModel s) else Wdn (tubeVSlitModel s)

theorem vslit_chart_halfGlue_of_three_le {M : Type*} {Wup Wdn : ℂ → M} {s : ℂ}
    (h3 : 3 ≤ ‖s‖) :
    vslitChartHalfGlue Wup Wdn s = if 0 ≤ s.im then Wup s else Wdn s := by
  simp [vslitChartHalfGlue, tube_vslit_model_of_three_le h3]

section HalfGlueMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]

omit [FiniteDimensional ℝ E] [T3Space M] in
/-- **Split-half-plane V-slit competitor is globally metric-Lipschitz.** -/
theorem vslit_chart_halfGlue_lipschitz (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {Wup Wdn : ℂ → M} {C : ℝ≥0}
    (hup : ∀ x y, 0 ≤ x.im → 0 ≤ y.im → riemannianEDistOf g (Wup x) (Wup y) ≤ (C : ℝ≥0∞) * edist x y)
    (hdn : ∀ x y, x.im ≤ 0 → y.im ≤ 0 → riemannianEDistOf g (Wdn x) (Wdn y) ≤ (C : ℝ≥0∞) * edist x y)
    (realAgree : ∀ x : ℝ, 1 ≤ |x| → Wup x = Wdn x)
    (foldUp : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → Wup x = Wup (-(x : ℂ)))
    (foldDn : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → Wdn x = Wdn (-(x : ℂ))) :
    ∀ x y, riemannianEDistOf g (vslitChartHalfGlue Wup Wdn x) (vslitChartHalfGlue Wup Wdn y) ≤
      ((C * 3 : ℝ≥0) : ℝ≥0∞) * edist x y := by
  set Uup : ℂ → M := Wup ∘ vslitChartReflectUp with hUup
  set Udn : ℂ → M := Wdn ∘ vslitChartReflectDn with hUdn
  have hUupLip : ∀ x y, riemannianEDistOf g (Uup x) (Uup y) ≤ (C : ℝ≥0∞) * edist x y := by
    intro x y
    calc riemannianEDistOf g (Uup x) (Uup y)
        ≤ (C : ℝ≥0∞) * edist (vslitChartReflectUp x) (vslitChartReflectUp y) :=
          hup _ _ (vslit_chart_reflectUp_im x) (vslit_chart_reflectUp_im y)
      _ ≤ (C : ℝ≥0∞) * ((1 : ℝ≥0∞) * edist x y) := by
          gcongr; exact vslit_chart_reflectUp_lipschitz x y
      _ = (C : ℝ≥0∞) * edist x y := by simp
  have hUdnLip : ∀ x y, riemannianEDistOf g (Udn x) (Udn y) ≤ (C : ℝ≥0∞) * edist x y := by
    intro x y
    calc riemannianEDistOf g (Udn x) (Udn y)
        ≤ (C : ℝ≥0∞) * edist (vslitChartReflectDn x) (vslitChartReflectDn y) :=
          hdn _ _ (vslit_chart_reflectDn_im x) (vslit_chart_reflectDn_im y)
      _ ≤ (C : ℝ≥0∞) * ((1 : ℝ≥0∞) * edist x y) := by
          gcongr; exact vslit_chart_reflectDn_lipschitz x y
      _ = (C : ℝ≥0∞) * edist x y := by simp
  have hUupEq : ∀ w : ℂ, 0 ≤ w.im → Uup w = Wup w := fun w hw =>
    congrArg Wup (vslit_chart_reflectUp_of_nonneg hw)
  have hUdnEq : ∀ w : ℂ, w.im ≤ 0 → Udn w = Wdn w := fun w hw =>
    congrArg Wdn (vslit_chart_reflectDn_of_nonpos hw)
  let qs : Fin 4 → ℂ → ℂ := ![id, fun z => -conj z, fun z => -z, fun z => conj z]
  have isos : ∀ i a b, ‖qs i a - qs i b‖ = ‖a - b‖ := by
    intro i; fin_cases i
    · exact tube_vslit_iso_id
    · exact tube_vslit_iso_negConj
    · exact tube_vslit_iso_neg
    · exact tube_vslit_iso_conj
  have conts : ∀ i, Continuous (qs i) := by
    intro i; fin_cases i
    · exact continuous_id
    · exact Complex.continuous_conj.neg
    · exact continuous_neg
    · exact Complex.continuous_conj
  have closed : ∀ i, IsClosed {s : ℂ | qs i s ∈ tubeVSlitQuadrant} := fun i =>
    (isClosed_le continuous_const (Complex.continuous_re.comp (conts i))).inter
      (isClosed_le continuous_const (Complex.continuous_im.comp (conts i)))
  have cover : ∀ z, ∃ i, z ∈ {s : ℂ | qs i s ∈ tubeVSlitQuadrant} := by
    intro z
    rcases le_total 0 z.re with hr | hr <;> rcases le_total 0 z.im with hi | hi
    · exact ⟨0, ⟨hr, hi⟩⟩
    · exact ⟨3, ⟨by simpa [qs] using hr, by simpa [qs] using hi⟩⟩
    · exact ⟨1, ⟨by simpa [qs] using hr, by simpa [qs] using hi⟩⟩
    · exact ⟨2, ⟨by simpa [qs] using hr, by simpa [qs] using hi⟩⟩
  let Fs : Fin 4 → ℂ → M := ![fun z => Uup (tubeVSlitBranchExt (qs 0) z),
    fun z => Uup (tubeVSlitBranchExt (qs 1) z),
    fun z => Udn (tubeVSlitBranchExt (qs 2) z),
    fun z => Udn (tubeVSlitBranchExt (qs 3) z)]
  have agree : ∀ i, ∀ z ∈ {s : ℂ | qs i s ∈ tubeVSlitQuadrant},
      vslitChartHalfGlue Wup Wdn z = Fs i z := by
    intro i z hz
    fin_cases i
    · change vslitChartHalfGlue Wup Wdn z = Uup (tubeVSlitBranchExt id z)
      have hz' : id z ∈ tubeVSlitQuadrant := hz
      rw [tube_vslit_branchExt_eq hz']
      have hre : 0 ≤ z.re := hz'.1
      have him : 0 ≤ z.im := hz'.2
      simp only [vslitChartHalfGlue, him, ↓reduceIte]
      rw [tube_vslit_model_one hre him]
      exact (hUupEq _ (tube_vslit_quarter_mem hz').2).symm
    · change vslitChartHalfGlue Wup Wdn z = Uup (tubeVSlitBranchExt (fun w => -conj w) z)
      have hz' : (fun w => -conj w) z ∈ tubeVSlitQuadrant := hz
      rw [tube_vslit_branchExt_eq (q := fun w => -conj w) hz']
      have hre : z.re ≤ 0 := by simpa using hz'.1
      have him : 0 ≤ z.im := by simpa using hz'.2
      simp only [vslitChartHalfGlue, him, ↓reduceIte]
      have hfold := tube_vslit_model_two foldUp hre him
      have him' : 0 ≤ (tubeVSlitBranch (fun w => -conj w) z).im := by
        show 0 ≤ (-conj (tubeVSlitQuarter (-conj z))).im
        simpa using (tube_vslit_quarter_mem hz').2
      rw [hfold, hUupEq _ him']
    · change vslitChartHalfGlue Wup Wdn z = Udn (tubeVSlitBranchExt (fun w => -w) z)
      have hz' : (fun w => -w) z ∈ tubeVSlitQuadrant := hz
      rw [tube_vslit_branchExt_eq hz']
      have hre : z.re ≤ 0 := by simpa using hz'.1
      have him : z.im ≤ 0 := by simpa using hz'.2
      have him' : (tubeVSlitBranch (fun w => -w) z).im ≤ 0 := by
        show (-tubeVSlitQuarter (-z)).im ≤ 0
        simpa using (tube_vslit_quarter_mem hz').2
      rw [hUdnEq _ him']
      rcases lt_or_eq_of_le him with himlt | himeq
      · simp only [vslitChartHalfGlue, not_le.mpr himlt, ↓reduceIte]
        exact tube_vslit_model_three foldDn hre him
      · simp only [vslitChartHalfGlue, himeq, le_refl, ↓reduceIte]
        have hpos : 0 ≤ -z.re := by linarith
        have hneg : -z = ((-z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [himeq])
        have hreal := tube_vslit_quarter_real hpos
        have hge : 1 ≤ -z.re + tubeVSlitBump (-z.re) := vslit_chart_quarter_real_ge_one hpos
        rcases lt_or_eq_of_le hre with hlt | heq
        · have hnc : -conj z = ((-z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [himeq])
          have hmod : tubeVSlitModel z = ((-(-z.re + tubeVSlitBump (-z.re)) : ℝ) : ℂ) := by
            simp only [tubeVSlitModel, not_le.mpr hlt, himeq, le_refl, ↓reduceIte]
            rw [hnc, hreal, Complex.conj_ofReal]
            push_cast
            ring
          have hbr : tubeVSlitBranch (fun w => -w) z = ((-(-z.re + tubeVSlitBump (-z.re)) : ℝ) : ℂ) := by
            change -tubeVSlitQuarter (-z) = _
            rw [hneg, hreal]
            push_cast
            ring
          rw [hmod, hbr]
          exact realAgree _ (by rw [abs_neg, abs_of_nonneg (by linarith)]; exact hge)
        · have hz0 : z = 0 := Complex.ext heq himeq
          have hb0 : tubeVSlitBump 0 = 1 := by unfold tubeVSlitBump; norm_num
          have hq0 : tubeVSlitQuarter 0 = (1 : ℝ) := by
            have h := tube_vslit_quarter_real (le_refl (0 : ℝ))
            simpa [hb0] using h
          have hmod0 : tubeVSlitModel z = (1 : ℝ) := by
            rw [hz0]
            simp only [tubeVSlitModel, Complex.zero_re, Complex.zero_im, le_refl, ↓reduceIte]
            exact hq0
          have hbr0 : tubeVSlitBranch (fun w => -w) z = -((1 : ℝ) : ℂ) := by
            change -tubeVSlitQuarter (-z) = _
            rw [hz0, neg_zero, hq0]
          rw [hmod0, hbr0]
          exact (realAgree 1 (by norm_num)).trans (foldDn 1 zero_le_one le_rfl)
    · change vslitChartHalfGlue Wup Wdn z = Udn (tubeVSlitBranchExt (fun w => conj w) z)
      have hz' : (fun w => conj w) z ∈ tubeVSlitQuadrant := hz
      rw [tube_vslit_branchExt_eq hz']
      have hre : 0 ≤ z.re := by simpa using hz'.1
      have him : z.im ≤ 0 := by simpa using hz'.2
      have him' : (tubeVSlitBranch (fun w => conj w) z).im ≤ 0 := by
        show (conj (tubeVSlitQuarter (conj z))).im ≤ 0
        simpa using (tube_vslit_quarter_mem hz').2
      rw [hUdnEq _ him']
      rcases lt_or_eq_of_le him with himlt | himeq
      · simp only [vslitChartHalfGlue, not_le.mpr himlt, ↓reduceIte]
        exact congrArg Wdn (tube_vslit_model_four hre him)
      · simp only [vslitChartHalfGlue, himeq, le_refl, ↓reduceIte]
        have hzre : z = (z.re : ℂ) := Complex.ext rfl (by simp [himeq])
        have hreal := tube_vslit_quarter_real hre
        have hge : 1 ≤ z.re + tubeVSlitBump z.re := vslit_chart_quarter_real_ge_one hre
        have hmod : tubeVSlitModel z = ((z.re + tubeVSlitBump z.re : ℝ) : ℂ) := by
          simp only [tubeVSlitModel, hre, himeq, le_refl, ↓reduceIte]
          conv_lhs => rw [hzre]
          exact hreal
        have hbr : tubeVSlitBranch (fun w => conj w) z = ((z.re + tubeVSlitBump z.re : ℝ) : ℂ) := by
          change conj (tubeVSlitQuarter (conj z)) = _
          conv_lhs => rw [hzre]
          rw [Complex.conj_ofReal, hreal, Complex.conj_ofReal]
        rw [hmod, hbr]
        exact realAgree _ (by rw [abs_of_nonneg (by linarith)]; exact hge)
  refine riemannian_lipschitz_of_closed_cover g closed cover agree ?_
  intro i x y
  fin_cases i
  · exact tube_vslit_comp_lipschitz g hUupLip (isos 0) x y
  · exact tube_vslit_comp_lipschitz g hUupLip (isos 1) x y
  · exact tube_vslit_comp_lipschitz g hUdnLip (isos 2) x y
  · exact tube_vslit_comp_lipschitz g hUdnLip (isos 3) x y

/-- **Area decomposition of the split-half-plane V-slit competitor on `closedBall 0 3`.** -/
theorem vslit_chart_halfGlue_area (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {Wup Wdn : ℂ → M} {C : ℝ≥0}
    (hup : ∀ x y, 0 ≤ x.im → 0 ≤ y.im → riemannianEDistOf g (Wup x) (Wup y) ≤ (C : ℝ≥0∞) * edist x y)
    (hdn : ∀ x y, x.im ≤ 0 → y.im ≤ 0 → riemannianEDistOf g (Wdn x) (Wdn y) ≤ (C : ℝ≥0∞) * edist x y)
    (realAgree : ∀ x : ℝ, 1 ≤ |x| → Wup x = Wdn x)
    (foldUp : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → Wup x = Wup (-(x : ℂ)))
    (foldDn : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → Wdn x = Wdn (-(x : ℂ))) :
    riemannianArea g (vslitChartHalfGlue Wup Wdn) (closedBall 0 3) =
      riemannianArea g (Wup ∘ vslitChartReflectUp) (ball 0 3 ∩ {w : ℂ | 0 < w.im}) +
      riemannianArea g (Wdn ∘ vslitChartReflectDn) (ball 0 3 ∩ {w : ℂ | w.im < 0}) := by
  set Uup : ℂ → M := Wup ∘ vslitChartReflectUp
  set Udn : ℂ → M := Wdn ∘ vslitChartReflectDn
  have hUupLip : ∀ x y, riemannianEDistOf g (Uup x) (Uup y) ≤ (C : ℝ≥0∞) * edist x y := by
    intro x y
    calc riemannianEDistOf g (Uup x) (Uup y)
        ≤ (C : ℝ≥0∞) * edist (vslitChartReflectUp x) (vslitChartReflectUp y) :=
          hup _ _ (vslit_chart_reflectUp_im x) (vslit_chart_reflectUp_im y)
      _ ≤ (C : ℝ≥0∞) * ((1 : ℝ≥0∞) * edist x y) := by
          gcongr; exact vslit_chart_reflectUp_lipschitz x y
      _ = (C : ℝ≥0∞) * edist x y := by simp
  have hUdnLip : ∀ x y, riemannianEDistOf g (Udn x) (Udn y) ≤ (C : ℝ≥0∞) * edist x y := by
    intro x y
    calc riemannianEDistOf g (Udn x) (Udn y)
        ≤ (C : ℝ≥0∞) * edist (vslitChartReflectDn x) (vslitChartReflectDn y) :=
          hdn _ _ (vslit_chart_reflectDn_im x) (vslit_chart_reflectDn_im y)
      _ ≤ (C : ℝ≥0∞) * ((1 : ℝ≥0∞) * edist x y) := by
          gcongr; exact vslit_chart_reflectDn_lipschitz x y
      _ = (C : ℝ≥0∞) * edist x y := by simp
  have hGlueLip := vslit_chart_halfGlue_lipschitz g hup hdn realAgree foldUp foldDn
  have hfin : IsFiniteMeasure (volume.restrict (ball (0 : ℂ) 3)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  rw [riemannianArea_closedBall_eq_ball]
  have iv := integrableOn_riemannianAreaDensity_of_lipschitz g hGlueLip (ball 0 3)
  have iup := integrableOn_riemannianAreaDensity_of_lipschitz g hUupLip (ball 0 3)
  have idn := integrableOn_riemannianAreaDensity_of_lipschitz g hUdnLip (ball 0 3)
  have p₁ : riemannianArea g (vslitChartHalfGlue Wup Wdn) (ball 0 3 ∩ tubeVSlitOpenQuadrant id) =
      riemannianArea g Uup (ball 0 3 ∩ tubeVSlitOpenQuadrant id) := by
    rw [riemannianArea_congr_on_open g
      (isOpen_ball.inter (tube_vslit_openQuadrant_isOpen continuous_id))
      (u := vslitChartHalfGlue Wup Wdn) (v := Uup ∘ tubeVSlitBranch id) (fun s hs => by
        have h1 : 0 ≤ s.re := hs.2.1.le
        have h2 : 0 ≤ s.im := hs.2.2.le
        simp only [vslitChartHalfGlue, h2, ↓reduceIte, Function.comp_apply]
        rw [tube_vslit_model_one h1 h2]
        exact (congrArg Wup (vslit_chart_reflectUp_of_nonneg (tube_vslit_quarter_mem ⟨h1, h2⟩).2)).symm)]
    exact tube_vslit_branch_area tube_vslit_iso_id tube_vslit_invol_id rfl g hUupLip
      continuous_id le_rfl
  have p₂ : riemannianArea g (vslitChartHalfGlue Wup Wdn)
      (ball 0 3 ∩ tubeVSlitOpenQuadrant (fun z => -conj z)) =
      riemannianArea g Uup (ball 0 3 ∩ tubeVSlitOpenQuadrant (fun z => -conj z)) := by
    have hcont2 : Continuous (fun z : ℂ => -conj z) := Complex.continuous_conj.neg
    rw [riemannianArea_congr_on_open g
      (isOpen_ball.inter (tube_vslit_openQuadrant_isOpen hcont2))
      (u := vslitChartHalfGlue Wup Wdn) (v := Uup ∘ tubeVSlitBranch (fun z => -conj z))
      (fun s hs => by
        have h1 : s.re < 0 := by simpa using hs.2.1
        have h2 : 0 < s.im := by simpa using hs.2.2
        simp only [vslitChartHalfGlue, h2.le, ↓reduceIte, Function.comp_apply]
        have hm : tubeVSlitModel s = tubeVSlitBranch (fun z => -conj z) s := by
          simp [tubeVSlitModel, tubeVSlitBranch, not_le.mpr h1, h2.le]
        rw [hm]
        have hq : -conj s ∈ tubeVSlitQuadrant := ⟨by simp; linarith, by simpa using h2.le⟩
        have him' : 0 ≤ (tubeVSlitBranch (fun z => -conj z) s).im := by
          show 0 ≤ (-conj (tubeVSlitQuarter (-conj s))).im
          simpa using (tube_vslit_quarter_mem hq).2
        exact (congrArg Wup (vslit_chart_reflectUp_of_nonneg him')).symm)]
    exact tube_vslit_branch_area tube_vslit_iso_negConj tube_vslit_invol_negConj (by simp)
      g hUupLip hcont2 le_rfl
  have p₃ : riemannianArea g (vslitChartHalfGlue Wup Wdn)
      (ball 0 3 ∩ tubeVSlitOpenQuadrant (fun z => -z)) =
      riemannianArea g Udn (ball 0 3 ∩ tubeVSlitOpenQuadrant (fun z => -z)) := by
    rw [riemannianArea_congr_on_open g
      (isOpen_ball.inter (tube_vslit_openQuadrant_isOpen continuous_neg))
      (u := vslitChartHalfGlue Wup Wdn) (v := Udn ∘ tubeVSlitBranch (fun z => -z))
      (fun s hs => by
        have h1 : s.re < 0 := by simpa using hs.2.1
        have h2 : s.im < 0 := by simpa using hs.2.2
        simp only [vslitChartHalfGlue, not_le.mpr h2, ↓reduceIte, Function.comp_apply]
        have hm : tubeVSlitModel s = tubeVSlitBranch (fun z => -z) s := by
          simp [tubeVSlitModel, tubeVSlitBranch, not_le.mpr h1, not_le.mpr h2]
        rw [hm]
        have hq : -s ∈ tubeVSlitQuadrant := ⟨by simp; linarith, by simp; linarith⟩
        have him' : (tubeVSlitBranch (fun z => -z) s).im ≤ 0 := by
          show (-tubeVSlitQuarter (-s)).im ≤ 0
          simpa using (tube_vslit_quarter_mem hq).2
        exact (congrArg Wdn (vslit_chart_reflectDn_of_nonpos him')).symm)]
    exact tube_vslit_branch_area tube_vslit_iso_neg tube_vslit_invol_neg neg_zero
      g hUdnLip continuous_neg le_rfl
  have p₄ : riemannianArea g (vslitChartHalfGlue Wup Wdn)
      (ball 0 3 ∩ tubeVSlitOpenQuadrant (fun z => conj z)) =
      riemannianArea g Udn (ball 0 3 ∩ tubeVSlitOpenQuadrant (fun z => conj z)) := by
    rw [riemannianArea_congr_on_open g
      (isOpen_ball.inter (tube_vslit_openQuadrant_isOpen Complex.continuous_conj))
      (u := vslitChartHalfGlue Wup Wdn) (v := Udn ∘ tubeVSlitBranch (fun z => conj z))
      (fun s hs => by
        have h1 : 0 < s.re := by simpa using hs.2.1
        have h2 : s.im < 0 := by simpa using hs.2.2
        simp only [vslitChartHalfGlue, not_le.mpr h2, ↓reduceIte, Function.comp_apply]
        have hm : tubeVSlitModel s = tubeVSlitBranch (fun z => conj z) s := by
          simp [tubeVSlitModel, tubeVSlitBranch, h1.le, not_le.mpr h2]
        rw [hm]
        have hq : conj s ∈ tubeVSlitQuadrant := ⟨by simpa using h1.le, by simp; linarith⟩
        have him' : (tubeVSlitBranch (fun z => conj z) s).im ≤ 0 := by
          show (conj (tubeVSlitQuarter (conj s))).im ≤ 0
          simpa using (tube_vslit_quarter_mem hq).2
        exact (congrArg Wdn (vslit_chart_reflectDn_of_nonpos him')).symm)]
    exact tube_vslit_branch_area tube_vslit_iso_conj tube_vslit_invol_conj (by simp)
      g hUdnLip Complex.continuous_conj le_rfl
  -- Combine O₁ ∪ O₂ = ball 0 3 ∩ {0 < Im} a.e., and O₃ ∪ O₄ = ball 0 3 ∩ {Im < 0} a.e.
  have hup_ae : (ball (0 : ℂ) 3 ∩ {w : ℂ | 0 < w.im}) =ᵐ[volume]
      (ball 0 3 ∩ tubeVSlitOpenQuadrant id) ∪
      (ball 0 3 ∩ tubeVSlitOpenQuadrant (fun z => -conj z)) := by
    refine Filter.eventuallyEqSet_iff.mpr ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp tube_vslit_null_re] with z hz
    have hre : z.re ≠ 0 := hz
    constructor
    · rintro ⟨hb, him⟩
      rcases lt_or_gt_of_ne hre with hr | hr
      · exact Or.inr ⟨hb, by simp; linarith, by simpa using him⟩
      · exact Or.inl ⟨hb, hr, him⟩
    · rintro (⟨hb, _, him⟩ | ⟨hb, _, him⟩)
      · exact ⟨hb, him⟩
      · exact ⟨hb, by simpa using him⟩
  have hdn_ae : (ball (0 : ℂ) 3 ∩ {w : ℂ | w.im < 0}) =ᵐ[volume]
      (ball 0 3 ∩ tubeVSlitOpenQuadrant (fun z => -z)) ∪
      (ball 0 3 ∩ tubeVSlitOpenQuadrant (fun z => conj z)) := by
    refine Filter.eventuallyEqSet_iff.mpr ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp tube_vslit_null_re] with z hz
    have hre : z.re ≠ 0 := hz
    constructor
    · rintro ⟨hb, him⟩
      have him' : z.im < 0 := him
      rcases lt_or_gt_of_ne hre with hr | hr
      · exact Or.inl ⟨hb, by simp; linarith, by simp; linarith⟩
      · exact Or.inr ⟨hb, by simpa using hr, by simp; linarith⟩
    · rintro (⟨hb, _, him⟩ | ⟨hb, _, him⟩)
      · exact ⟨hb, by simpa using him⟩
      · exact ⟨hb, by simpa using him⟩
  have d12 : Disjoint (ball (0 : ℂ) 3 ∩ tubeVSlitOpenQuadrant id)
      (ball 0 3 ∩ tubeVSlitOpenQuadrant (fun z => -conj z)) := by
    rw [Set.disjoint_left]; rintro z ⟨-, h1, -⟩ ⟨-, h2, -⟩; simp at h1 h2; linarith
  have d34 : Disjoint (ball (0 : ℂ) 3 ∩ tubeVSlitOpenQuadrant (fun z => -z))
      (ball 0 3 ∩ tubeVSlitOpenQuadrant (fun z => conj z)) := by
    rw [Set.disjoint_left]; rintro z ⟨-, h1, -⟩ ⟨-, h2, -⟩; simp at h1 h2; linarith
  have m₂ : MeasurableSet (ball (0 : ℂ) 3 ∩ tubeVSlitOpenQuadrant (fun z => -conj z)) :=
    isOpen_ball.measurableSet.inter
      (tube_vslit_openQuadrant_isOpen Complex.continuous_conj.neg).measurableSet
  have m₄ : MeasurableSet (ball (0 : ℂ) 3 ∩ tubeVSlitOpenQuadrant (fun z => conj z)) :=
    isOpen_ball.measurableSet.inter
      (tube_vslit_openQuadrant_isOpen Complex.continuous_conj).measurableSet
  have hup_sum : riemannianArea g Uup (ball 0 3 ∩ {w : ℂ | 0 < w.im}) =
      riemannianArea g Uup (ball 0 3 ∩ tubeVSlitOpenQuadrant id) +
      riemannianArea g Uup (ball 0 3 ∩ tubeVSlitOpenQuadrant (fun z => -conj z)) := by
    unfold riemannianArea
    rw [setIntegral_congr_set hup_ae,
      setIntegral_union d12 m₂ (iup.mono_set inter_subset_left) (iup.mono_set inter_subset_left)]
  have hdn_sum : riemannianArea g Udn (ball 0 3 ∩ {w : ℂ | w.im < 0}) =
      riemannianArea g Udn (ball 0 3 ∩ tubeVSlitOpenQuadrant (fun z => -z)) +
      riemannianArea g Udn (ball 0 3 ∩ tubeVSlitOpenQuadrant (fun z => conj z)) := by
    unfold riemannianArea
    rw [setIntegral_congr_set hdn_ae,
      setIntegral_union d34 m₄ (idn.mono_set inter_subset_left) (idn.mono_set inter_subset_left)]
  unfold riemannianArea at p₁ p₂ p₃ p₄ hup_sum hdn_sum ⊢
  rw [tube_vslit_integral_quadrants iv, p₁, p₂, p₃, p₄, hup_sum, hdn_sum]

end HalfGlueMetric

end HalfGlue

/-! ### Packaging local bi-Lipschitz charts for `fold_rounding_competitor` -/

section LocalChart

/-- Extend a local bi-Lipschitz inverse pair `(ψ₀, φ₀)` between `closedBall p ρ₁` and
`closedBall 0 δ₁` (`ψ₀ p = 0`, `φ₀ 0 = p`) into the exact global 5-conjunct `chart` required
by `fold_rounding_competitor`. -/
theorem vslit_chart_local_bilipschitz {p : ℂ} {ρ₁ δ₁ : ℝ} (hρ₁ : 0 < ρ₁) (hδ₁ : 0 < δ₁)
    {ψ₀ φ₀ : ℂ → ℂ} {K₁ K₂ : ℝ≥0}
    (hψp : ψ₀ p = 0) (hφ0 : φ₀ 0 = p)
    (hψLip : LipschitzOnWith K₁ ψ₀ (closedBall p ρ₁))
    (hφLip : LipschitzOnWith K₂ φ₀ (closedBall 0 δ₁))
    (hleft : ∀ z ∈ closedBall p ρ₁, φ₀ (ψ₀ z) = z)
    (hright : ∀ y ∈ closedBall (0 : ℂ) δ₁, φ₀ y ∈ closedBall p ρ₁ ∧ ψ₀ (φ₀ y) = y) :
    ∃ (ρ₀ : ℝ) (ψf φf : ℂ → ℂ) (Kψ : ℝ≥0),
      0 < ρ₀ ∧ ρ₀ ≤ ρ₁ ∧
      (∀ z ∈ closedBall p ρ₀, ψf z = ψ₀ z) ∧
      LipschitzWith Kψ ψf ∧ LipschitzWith Kψ φf ∧ ψf p = 0 ∧
      (∀ z ∈ closedBall p ρ₀, φf (ψf z) = z) ∧
      ball (0 : ℂ) (ρ₀ / Kψ) ⊆ ψf '' ball p ρ₀ := by
  obtain ⟨ψf, hψf, hψeq⟩ := hψLip.extend_finite_dimension
  obtain ⟨φf, hφf, hφeq⟩ := hφLip.extend_finite_dimension
  set Kψ : ℝ≥0 := max 1 (max (lipschitzExtensionConstant ℂ * K₁) (lipschitzExtensionConstant ℂ * K₂))
  have hKψ1 : (1 : ℝ≥0) ≤ Kψ := le_max_left _ _
  have hψLipG : LipschitzWith Kψ ψf :=
    hψf.weaken ((le_max_left _ _).trans (le_max_right _ _))
  have hφLipG : LipschitzWith Kψ φf :=
    hφf.weaken ((le_max_right _ _).trans (le_max_right _ _))
  set ρ₀ : ℝ := min ρ₁ (δ₁ / ((K₁ : ℝ) + 1)) with hρ₀
  have hρ₀pos : 0 < ρ₀ := lt_min hρ₁ (div_pos hδ₁ (by positivity))
  have hρ₀le : ρ₀ ≤ ρ₁ := min_le_left _ _
  have hρ₀δ : ρ₀ ≤ δ₁ / ((K₁ : ℝ) + 1) := min_le_right _ _
  have hψf_p : ψf p = 0 := (hψeq (mem_closedBall_self hρ₁.le)).symm.trans hψp
  have hφf_0 : φf 0 = p := (hφeq (mem_closedBall_self hδ₁.le)).symm.trans hφ0
  refine ⟨ρ₀, ψf, φf, Kψ, hρ₀pos, hρ₀le,
    fun z hz => (hψeq (closedBall_subset_closedBall hρ₀le hz)).symm,
    hψLipG, hφLipG, hψf_p, ?_, ?_⟩
  · intro z hz
    have hz1 : z ∈ closedBall p ρ₁ := closedBall_subset_closedBall hρ₀le hz
    have hψz : ψf z = ψ₀ z := (hψeq hz1).symm
    have hdist : ‖ψ₀ z‖ ≤ δ₁ := by
      have h1 := hψLip.dist_le_mul z hz1 p (mem_closedBall_self hρ₁.le)
      rw [hψp, dist_zero_right] at h1
      have h2 : dist z p ≤ ρ₀ := mem_closedBall.mp hz
      have h3 : (K₁ : ℝ) * ρ₀ ≤ δ₁ := by
        have h4 : ρ₀ * ((K₁ : ℝ) + 1) ≤ δ₁ := (le_div_iff₀ (by positivity)).mp hρ₀δ
        nlinarith [hρ₀pos]
      exact h1.trans ((mul_le_mul_of_nonneg_left h2 K₁.coe_nonneg).trans h3)
    rw [hψz, ← hφeq (mem_closedBall_zero_iff.mpr hdist), hleft z hz1]
  · intro y hy
    have hKψ_pos : (0 : ℝ) < Kψ := by
      have : (1 : ℝ) ≤ Kψ := by exact_mod_cast hKψ1
      linarith
    have hyn : ‖y‖ < ρ₀ / Kψ := mem_ball_zero_iff.mp hy
    have hyδ : y ∈ closedBall (0 : ℂ) δ₁ := by
      rw [mem_closedBall_zero_iff]
      have h1 : ρ₀ / (Kψ : ℝ) ≤ ρ₀ := div_le_self hρ₀pos.le (by exact_mod_cast hKψ1)
      have h2 : ρ₀ ≤ δ₁ := by
        have h3 : ρ₀ * ((K₁ : ℝ) + 1) ≤ δ₁ := (le_div_iff₀ (by positivity)).mp hρ₀δ
        nlinarith [hρ₀pos, K₁.coe_nonneg]
      linarith
    have hφy_eq : φf y = φ₀ y := (hφeq hyδ).symm
    have hφy_ball : φf y ∈ ball p ρ₀ := by
      rw [Metric.mem_ball]
      have h1 := hφLipG.dist_le_mul y 0
      rw [hφf_0, dist_zero_right] at h1
      have h2 : (Kψ : ℝ) * ‖y‖ < Kψ * (ρ₀ / Kψ) := mul_lt_mul_of_pos_left hyn hKψ_pos
      rw [mul_div_cancel₀ _ hKψ_pos.ne'] at h2
      linarith
    refine ⟨φf y, hφy_ball, ?_⟩
    rw [← hψeq (closedBall_subset_closedBall hρ₀le (ball_subset_closedBall hφy_ball)), hφy_eq]
    exact (hright y hyδ).2

/-- The 5-conjunct `chart` condition of `fold_rounding_competitor` survives shrinking `ρ₀`. -/
theorem vslit_chart_shrink {p : ℂ} {ρ₀ ρ₁ : ℝ} {ψf φf : ℂ → ℂ} {Kψ : ℝ≥0}
    (hρ₁ : 0 < ρ₁) (hle : ρ₁ ≤ ρ₀)
    (chart : LipschitzWith Kψ ψf ∧ LipschitzWith Kψ φf ∧ ψf p = 0 ∧
      (∀ z ∈ closedBall p ρ₀, φf (ψf z) = z) ∧ ball (0 : ℂ) (ρ₀ / Kψ) ⊆ ψf '' ball p ρ₀) :
    LipschitzWith Kψ ψf ∧ LipschitzWith Kψ φf ∧ ψf p = 0 ∧
      (∀ z ∈ closedBall p ρ₁, φf (ψf z) = z) ∧ ball (0 : ℂ) (ρ₁ / Kψ) ⊆ ψf '' ball p ρ₁ := by
  obtain ⟨hψ, hφ, hψp, hleft, hsurj⟩ := chart
  have hsub : closedBall p ρ₁ ⊆ closedBall p ρ₀ := closedBall_subset_closedBall hle
  refine ⟨hψ, hφ, hψp, fun z hz => hleft z (hsub hz), fun y hy => ?_⟩
  have hKpos : (0 : ℝ) < Kψ := by
    by_contra hle0
    have h0 : (Kψ : ℝ) = 0 := le_antisymm (not_lt.mp hle0) Kψ.coe_nonneg
    rw [mem_ball_zero_iff, h0, div_zero] at hy
    exact not_lt_of_ge (norm_nonneg y) hy
  have hy0 : y ∈ ball (0 : ℂ) (ρ₀ / Kψ) :=
    ball_subset_ball (div_le_div_of_nonneg_right hle hKpos.le) hy
  obtain ⟨z, hz, rfl⟩ := hsurj hy0
  have hzcl : z ∈ closedBall p ρ₀ := ball_subset_closedBall hz
  have hdist : dist z p < ρ₁ := by
    have h1 := hφ.dist_le_mul (ψf z) (ψf p)
    rw [hleft z hzcl, hleft p (hsub (mem_closedBall_self hρ₁.le)), hψp, dist_zero_right] at h1
    have h2 : ‖ψf z‖ < ρ₁ / Kψ := mem_ball_zero_iff.mp hy
    have h3 : (Kψ : ℝ) * ‖ψf z‖ < Kψ * (ρ₁ / Kψ) := mul_lt_mul_of_pos_left h2 hKpos
    rw [mul_div_cancel₀ _ hKpos.ne'] at h3
    linarith
  exact ⟨z, Metric.mem_ball.mpr hdist, rfl⟩

end LocalChart

/-! ### The smooth bi-Lipschitz seam chart along the imaginary axis of `tubeVSlitModel` -/

section SeamChart

/-- `tubeVSlitHalf` is `1`-Lipschitz on the closed right half-plane `{Re w ≥ 0}`. -/
theorem vslit_chart_half_lipschitz_re_nonneg {w₁ w₂ : ℂ} (h₁ : 0 ≤ w₁.re) (h₂ : 0 ≤ w₂.re) :
    ‖tubeVSlitHalf w₁ - tubeVSlitHalf w₂‖ ≤ ‖w₁ - w₂‖ := by
  have harg_re : ∀ w : ℂ, 0 ≤ w.re → |Complex.arg w| ≤ Real.pi / 2 := by
    intro w hw
    rcases eq_or_lt_of_le hw with h0 | hpos
    · have hwre : w.re = 0 := h0.symm
      rcases lt_trichotomy w.im 0 with hi | hi | hi
      · have h2 : w = ((-w.im : ℝ) : ℂ) * exp (((-Real.pi / 2 : ℝ) : ℂ) * I) := by
          apply Complex.ext
          · rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, neg_div, Real.cos_neg,
              Real.cos_pi_div_two, mul_zero, hwre]
          · rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, neg_div, Real.sin_neg,
              Real.sin_pi_div_two, mul_neg_one, neg_neg]
        have harg : Complex.arg w = -Real.pi / 2 := by
          rw [h2]
          exact vslit_chart_arg_of_polar (by linarith) (by linarith [Real.pi_pos])
            (by linarith [Real.pi_pos])
        rw [harg, neg_div, abs_neg, abs_of_pos (half_pos Real.pi_pos)]
      · have hw0 : w = 0 := Complex.ext hwre hi
        rw [hw0, Complex.arg_zero, abs_zero]
        exact (half_pos Real.pi_pos).le
      · have h2 : w = ((w.im : ℝ) : ℂ) * exp (((Real.pi / 2 : ℝ) : ℂ) * I) := by
          apply Complex.ext
          · rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_two, mul_zero, hwre]
          · rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_two, mul_one]
        have harg : Complex.arg w = Real.pi / 2 := by
          rw [h2]
          exact vslit_chart_arg_of_polar hi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
        rw [harg, abs_of_pos (half_pos Real.pi_pos)]
    · exact (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hpos)).le
  have ha₁ : |Complex.arg w₁| ≤ Real.pi / 2 := harg_re w₁ h₁
  have ha₂ : |Complex.arg w₂| ≤ Real.pi / 2 := harg_re w₂ h₂
  have hacute : 0 ≤ (tubeVSlitHalf w₁ * conj (tubeVSlitHalf w₂)).re := by
    have hconj : conj (tubeVSlitHalf w₂) =
        (‖w₂‖ : ℂ) * exp (((-(Complex.arg w₂ / 2) : ℝ) : ℂ) * I) := by
      rw [tubeVSlitHalf, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
        Complex.conj_ofReal, Complex.conj_I]
      congr 1; push_cast; ring
    rw [tubeVSlitHalf, hconj]
    have e : (‖w₁‖ : ℂ) * exp (((Complex.arg w₁ / 2 : ℝ) : ℂ) * I) *
        ((‖w₂‖ : ℂ) * exp (((-(Complex.arg w₂ / 2) : ℝ) : ℂ) * I)) =
        ((‖w₁‖ * ‖w₂‖ : ℝ) : ℂ) * exp ((((Complex.arg w₁ - Complex.arg w₂) / 2 : ℝ) : ℂ) * I) := by
      have hexp : exp (((Complex.arg w₁ / 2 : ℝ) : ℂ) * I) *
          exp (((-(Complex.arg w₂ / 2) : ℝ) : ℂ) * I) =
          exp ((((Complex.arg w₁ - Complex.arg w₂) / 2 : ℝ) : ℂ) * I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      calc (‖w₁‖ : ℂ) * exp (((Complex.arg w₁ / 2 : ℝ) : ℂ) * I) *
            ((‖w₂‖ : ℂ) * exp (((-(Complex.arg w₂ / 2) : ℝ) : ℂ) * I))
          = ((‖w₁‖ : ℂ) * (‖w₂‖ : ℂ)) * (exp (((Complex.arg w₁ / 2 : ℝ) : ℂ) * I) *
            exp (((-(Complex.arg w₂ / 2) : ℝ) : ℂ) * I)) := by ring
        _ = ((‖w₁‖ * ‖w₂‖ : ℝ) : ℂ) *
            exp ((((Complex.arg w₁ - Complex.arg w₂) / 2 : ℝ) : ℂ) * I) := by
            rw [hexp]; push_cast; rfl
    rw [e, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    refine mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (Real.cos_nonneg_of_neg_pi_div_two_le_of_le ?_ ?_)
    · linarith [(abs_le.mp ha₁).1, (abs_le.mp ha₂).2]
    · linarith [(abs_le.mp ha₁).2, (abs_le.mp ha₂).1]
  have hrev := tube_vslit_double_reverse hacute
  rwa [tube_vslit_double_half, tube_vslit_double_half] at hrev

/-- Conjugation commutes with `tubeVSlitHalf` on the open right half-plane. -/
theorem vslit_chart_half_conj {w : ℂ} (hre : 0 < w.re) :
    conj (tubeVSlitHalf w) = tubeVSlitHalf (conj w) := by
  have hw0 : w ≠ 0 := by
    intro h; rw [h, Complex.zero_re] at hre; exact lt_irrefl 0 hre
  have ha : |Complex.arg w| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  have hpol : conj w = (‖w‖ : ℂ) * exp (((-Complex.arg w : ℝ) : ℂ) * I) := by
    have h := congrArg (starRingEnd ℂ) (Complex.norm_mul_exp_arg_mul_I w)
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I] at h
    convert h.symm using 2
    push_cast; ring
  have harg : Complex.arg (conj w) = -Complex.arg w := by
    rw [hpol]
    exact vslit_chart_arg_of_polar (norm_pos_iff.mpr hw0)
      (by linarith [(abs_lt.mp ha).2, Real.pi_pos])
      (by linarith [(abs_lt.mp ha).1, Real.pi_pos])
  rw [tubeVSlitHalf, tubeVSlitHalf, Complex.norm_conj, harg, map_mul, Complex.conj_ofReal,
    ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1; push_cast; ring

/-- `tubeVSlitHalf ∘ tubeVSlitDouble = id` on the open right half-plane `{Re t > 0}`. -/
theorem vslit_chart_half_double_re_pos {t : ℂ} (hre : 0 < t.re) :
    tubeVSlitHalf (tubeVSlitDouble t) = t := by
  have ht0 : t ≠ 0 := by
    intro h; rw [h, Complex.zero_re] at hre; exact lt_irrefl 0 hre
  have hn : 0 < ‖t‖ := norm_pos_iff.mpr ht0
  have hnC : (‖t‖ : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have ha : |Complex.arg t| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  have hpol : tubeVSlitDouble t = (‖t‖ : ℂ) * exp (((2 * Complex.arg t : ℝ) : ℂ) * I) := by
    have hsq : t ^ 2 = (‖t‖ : ℂ) ^ 2 * exp (((2 * Complex.arg t : ℝ) : ℂ) * I) := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I t]
      rw [mul_pow, ← Complex.exp_nat_mul]
      congr 2; push_cast; ring
    rw [tubeVSlitDouble, hsq]
    field_simp [hnC]
  have harg : Complex.arg (tubeVSlitDouble t) = 2 * Complex.arg t := by
    rw [hpol]
    exact vslit_chart_arg_of_polar hn (by linarith [(abs_lt.mp ha).1]) (by linarith [(abs_lt.mp ha).2])
  rw [tubeVSlitHalf, tube_vslit_double_norm, harg,
    show 2 * Complex.arg t / 2 = Complex.arg t by ring]
  exact Complex.norm_mul_exp_arg_mul_I t

/-- The smooth bi-Lipschitz seam chart along the positive imaginary axis of `tubeVSlitModel`. -/
def vslitChartSeam (s : ℂ) : ℂ := tubeVSlitHalf (tubeVSlitDouble s + 1)

/-- The explicit inverse seam chart near `w = 1/2`. -/
def vslitChartSeamInv (w : ℂ) : ℂ := I * tubeVSlitHalf (1 - tubeVSlitDouble w)

theorem vslit_chart_seam_at_center : vslitChartSeam (((1 / 2 : ℝ) : ℂ) * I) = (1 / 2 : ℝ) := by
  unfold vslitChartSeam
  rw [tube_vslit_double_imag (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have e : -((1 / 2 : ℝ) : ℂ) + 1 = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [e]
  exact tube_vslit_half_real (by norm_num : (0 : ℝ) ≤ 1 / 2)

theorem vslit_chart_seamInv_at_center : vslitChartSeamInv (1 / 2 : ℝ) = ((1 / 2 : ℝ) : ℂ) * I := by
  unfold vslitChartSeamInv
  rw [tube_vslit_double_real (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have e : (1 : ℂ) - ((1 / 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [e, tube_vslit_half_real (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  ring

theorem vslit_chart_seam_double_re_pos {s : ℂ} (hs : s ∈ closedBall (((1 / 2 : ℝ) : ℂ) * I) (1 / 4)) :
    1 / 4 ≤ (tubeVSlitDouble s + 1).re ∧ ‖s‖ ≤ 3 / 4 ∧ 1 / 4 ≤ s.im := by
  have hd : ‖s - ((1 / 2 : ℝ) : ℂ) * I‖ ≤ 1 / 4 := by
    rwa [mem_closedBall, dist_eq_norm] at hs
  have hnorm : ‖s‖ ≤ 3 / 4 := by
    have h1 := norm_add_le (s - ((1 / 2 : ℝ) : ℂ) * I) (((1 / 2 : ℝ) : ℂ) * I)
    rw [sub_add_cancel, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h1
    linarith
  have him : 1 / 4 ≤ s.im := by
    have h1 := Complex.abs_im_le_norm (s - ((1 / 2 : ℝ) : ℂ) * I)
    simp only [Complex.sub_im, Complex.mul_I_im, Complex.ofReal_re] at h1
    linarith [(abs_le.mp (h1.trans hd)).1]
  have hre : 1 / 4 ≤ (tubeVSlitDouble s + 1).re := by
    have h1 := Complex.abs_re_le_norm (tubeVSlitDouble s)
    rw [tube_vslit_double_norm] at h1
    simp only [Complex.add_re, Complex.one_re]
    linarith [(abs_le.mp (h1.trans hnorm)).1]
  exact ⟨hre, hnorm, him⟩

/-- Near `(1/2) * I`, `tubeVSlitModel s` equals `vslitChartSeam s` on `{Re s ≥ 0}` and
`-vslitChartSeam s` on `{Re s < 0}`. -/
theorem vslit_chart_seam_eq_model {s : ℂ} (hs : s ∈ closedBall (((1 / 2 : ℝ) : ℂ) * I) (1 / 4)) :
    tubeVSlitModel s = if 0 ≤ s.re then vslitChartSeam s else -vslitChartSeam s := by
  obtain ⟨hreD, hnorm, him⟩ := vslit_chart_seam_double_re_pos hs
  have hbump : tubeVSlitBump ‖s‖ = 1 := by
    unfold tubeVSlitBump
    have h1 : (1 : ℝ) ≤ (3 - ‖s‖) / 2 := by linarith
    rw [max_eq_right (by linarith), min_eq_left h1]
  have hshift : ∀ z : ℂ, ‖z‖ = ‖s‖ → tubeVSlitShift (tubeVSlitDouble z) = tubeVSlitDouble z + 1 := by
    intro z hz
    rw [tubeVSlitShift, tube_vslit_double_norm, hz, hbump, Complex.ofReal_one]
  by_cases hre : 0 ≤ s.re
  · simp only [tubeVSlitModel, hre, (by linarith : (0 : ℝ) ≤ s.im), ↓reduceIte, tubeVSlitQuarter,
      vslitChartSeam, hshift s rfl]
  · simp only [tubeVSlitModel, hre, (by linarith : (0 : ℝ) ≤ s.im), ↓reduceIte, tubeVSlitQuarter,
      vslitChartSeam]
    have hnc : ‖-conj s‖ = ‖s‖ := by rw [norm_neg, Complex.norm_conj]
    rw [hshift (-conj s) hnc, tube_vslit_double_neg, tube_vslit_double_conj]
    have hconj1 : conj (tubeVSlitDouble s) + 1 = conj (tubeVSlitDouble s + 1) := by simp
    rw [hconj1, ← vslit_chart_half_conj (by linarith), Complex.conj_conj]

/-- Sign and position properties of `vslitChartSeam` on `closedBall ((1/2) * I) (1/4)`. -/
theorem vslit_chart_seam_props {s : ℂ} (hs : s ∈ closedBall (((1 / 2 : ℝ) : ℂ) * I) (1 / 4)) :
    0 < (vslitChartSeam s).re ∧
    1 / 4 ≤ ‖vslitChartSeam s‖ ∧
    ‖vslitChartSeam s‖ ≤ 7 / 4 ∧
    (0 ≤ (vslitChartSeam s).im ↔ 0 ≤ s.re) := by
  obtain ⟨hreD, hnorm, him⟩ := vslit_chart_seam_double_re_pos hs
  set w : ℂ := tubeVSlitDouble s + 1 with hw
  have hwre : 0 < w.re := by linarith
  have hwnorm_lo : 1 / 4 ≤ ‖w‖ := hreD.trans ((le_abs_self _).trans (Complex.abs_re_le_norm w))
  have hwnorm_hi : ‖w‖ ≤ 7 / 4 := by
    have h1 := norm_add_le (tubeVSlitDouble s) 1
    rw [tube_vslit_double_norm, norm_one] at h1
    linarith
  have ha : |Complex.arg w| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hwre)
  have hre_pos : 0 < (vslitChartSeam s).re := by
    rw [vslitChartSeam, ← hw, tube_vslit_half_re]
    refine mul_pos (by linarith) (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩)
    · linarith [(abs_lt.mp ha).1, Real.pi_pos]
    · linarith [(abs_lt.mp ha).2, Real.pi_pos]
  have hspos : 0 < ‖s‖ := by
    have := Complex.abs_im_le_norm s
    linarith [le_abs_self s.im]
  have hwim : w.im = 2 * s.re * s.im / ‖s‖ := by
    rw [hw, Complex.add_im, Complex.one_im, add_zero, tube_vslit_double_im]
  have him_iff : 0 ≤ (vslitChartSeam s).im ↔ 0 ≤ s.re := by
    rw [vslitChartSeam, ← hw, tube_vslit_half_im]
    constructor
    · intro h
      have hsin : 0 ≤ Real.sin (Complex.arg w / 2) := nonneg_of_mul_nonneg_right h (by linarith)
      have harg : 0 ≤ Complex.arg w := by
        by_contra hlt
        have hlt' : Complex.arg w < 0 := not_le.mp hlt
        have hneg : Real.sin (Complex.arg w / 2) < 0 := by
          have := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < -(Complex.arg w / 2))
            (by linarith [(abs_lt.mp ha).1, Real.pi_pos])
          rw [Real.sin_neg] at this
          linarith
        linarith
      have hwim0 : 0 ≤ w.im := Complex.arg_nonneg_iff.mp harg
      rw [hwim] at hwim0
      have hprod : 0 ≤ 2 * s.re * s.im := (div_nonneg_iff.mp hwim0).elim (fun h => h.1)
        (fun h => by linarith)
      nlinarith
    · intro hre
      have hwim0 : 0 ≤ w.im := by rw [hwim]; exact div_nonneg (by positivity) hspos.le
      have harg : 0 ≤ Complex.arg w := Complex.arg_nonneg_iff.mpr hwim0
      exact mul_nonneg (norm_nonneg _) (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
        (by linarith [(abs_lt.mp ha).2, Real.pi_pos]))
  exact ⟨hre_pos, by rwa [vslitChartSeam, tube_vslit_half_norm],
    by rwa [vslitChartSeam, tube_vslit_half_norm], him_iff⟩

/-- `vslitChartSeam` is `2`-Lipschitz on `closedBall ((1/2) * I) (1/4)`. -/
theorem vslit_chart_seam_lipschitz :
    LipschitzOnWith 2 vslitChartSeam (closedBall (((1 / 2 : ℝ) : ℂ) * I) (1 / 4)) := by
  refine LipschitzOnWith.of_dist_le_mul fun s₁ hs₁ s₂ hs₂ => ?_
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_ofNat]
  have h1 := (vslit_chart_seam_double_re_pos hs₁).1
  have h2 := (vslit_chart_seam_double_re_pos hs₂).1
  calc ‖vslitChartSeam s₁ - vslitChartSeam s₂‖
      ≤ ‖(tubeVSlitDouble s₁ + 1) - (tubeVSlitDouble s₂ + 1)‖ :=
        vslit_chart_half_lipschitz_re_nonneg (by linarith) (by linarith)
    _ = ‖tubeVSlitDouble s₁ - tubeVSlitDouble s₂‖ := by ring_nf
    _ ≤ 2 * ‖s₁ - s₂‖ := tube_vslit_double_lipschitz s₁ s₂

/-- `vslitChartSeamInv` is `2`-Lipschitz on `closedBall (1/2 : ℂ) (1/4)`. -/
theorem vslit_chart_seamInv_lipschitz :
    LipschitzOnWith 2 vslitChartSeamInv (closedBall ((1 / 2 : ℝ) : ℂ) (1 / 4)) := by
  refine LipschitzOnWith.of_dist_le_mul fun w₁ hw₁ w₂ hw₂ => ?_
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_ofNat]
  have hre : ∀ w ∈ closedBall ((1 / 2 : ℝ) : ℂ) (1 / 4), 0 ≤ (1 - tubeVSlitDouble w).re := by
    intro w hw
    have hd : ‖w - (1 / 2 : ℝ)‖ ≤ 1 / 4 := by rwa [mem_closedBall, dist_eq_norm] at hw
    have hwn : ‖w‖ ≤ 3 / 4 := by
      have h := norm_add_le (w - (1 / 2 : ℝ)) (1 / 2 : ℝ)
      rw [sub_add_cancel, Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h
      linarith
    have hr := Complex.abs_re_le_norm (tubeVSlitDouble w)
    rw [tube_vslit_double_norm] at hr
    simp only [Complex.sub_re, Complex.one_re]
    linarith [(abs_le.mp (hr.trans hwn)).2]
  have hsub : vslitChartSeamInv w₁ - vslitChartSeamInv w₂ =
      I * (tubeVSlitHalf (1 - tubeVSlitDouble w₁) - tubeVSlitHalf (1 - tubeVSlitDouble w₂)) := by
    unfold vslitChartSeamInv; ring
  rw [hsub, norm_mul, Complex.norm_I, one_mul]
  calc ‖tubeVSlitHalf (1 - tubeVSlitDouble w₁) - tubeVSlitHalf (1 - tubeVSlitDouble w₂)‖
      ≤ ‖(1 - tubeVSlitDouble w₁) - (1 - tubeVSlitDouble w₂)‖ :=
        vslit_chart_half_lipschitz_re_nonneg (hre w₁ hw₁) (hre w₂ hw₂)
    _ = ‖tubeVSlitDouble w₁ - tubeVSlitDouble w₂‖ := by
        rw [show (1 - tubeVSlitDouble w₁) - (1 - tubeVSlitDouble w₂) =
          -(tubeVSlitDouble w₁ - tubeVSlitDouble w₂) by ring, norm_neg]
    _ ≤ 2 * ‖w₁ - w₂‖ := tube_vslit_double_lipschitz w₁ w₂

/-- Left inverse: `vslitChartSeamInv (vslitChartSeam s) = s` on `closedBall ((1/2) * I) (1/4)`. -/
theorem vslit_chart_seam_left_inv {s : ℂ} (hs : s ∈ closedBall (((1 / 2 : ℝ) : ℂ) * I) (1 / 4)) :
    vslitChartSeamInv (vslitChartSeam s) = s := by
  obtain ⟨_, _, him⟩ := vslit_chart_seam_double_re_pos hs
  unfold vslitChartSeamInv vslitChartSeam
  rw [tube_vslit_double_half, sub_add_cancel_right]
  have hneg : -tubeVSlitDouble s = tubeVSlitDouble (-I * s) := by
    unfold tubeVSlitDouble
    rw [mul_pow, neg_sq, Complex.I_sq, norm_mul, norm_neg, Complex.norm_I, one_mul]
    ring
  have hre : 0 < (-I * s).re := by
    simp only [Complex.mul_re, Complex.neg_re, Complex.I_re, zero_mul, Complex.I_im,
      neg_mul, one_mul, zero_sub, neg_neg]
    linarith
  rw [hneg, vslit_chart_half_double_re_pos hre]
  calc I * (-I * s) = -(I * I) * s := by ring
    _ = s := by rw [Complex.I_mul_I]; ring

/-- Right inverse: `vslitChartSeam (vslitChartSeamInv w) = w` on `closedBall (1/2) (1/4)`. -/
theorem vslit_chart_seam_right_inv {w : ℂ} (hw : w ∈ closedBall ((1 / 2 : ℝ) : ℂ) (1 / 4)) :
    vslitChartSeam (vslitChartSeamInv w) = w := by
  have hd : ‖w - (1 / 2 : ℝ)‖ ≤ 1 / 4 := by rwa [mem_closedBall, dist_eq_norm] at hw
  have hre : 0 < w.re := by
    have h := Complex.abs_re_le_norm (w - (1 / 2 : ℝ))
    simp only [Complex.sub_re, Complex.ofReal_re] at h
    linarith [(abs_le.mp (h.trans hd)).1]
  unfold vslitChartSeam vslitChartSeamInv
  have hdbl : tubeVSlitDouble (I * tubeVSlitHalf (1 - tubeVSlitDouble w)) =
      -(1 - tubeVSlitDouble w) := by
    have h1 : tubeVSlitDouble (I * tubeVSlitHalf (1 - tubeVSlitDouble w)) =
        -tubeVSlitDouble (tubeVSlitHalf (1 - tubeVSlitDouble w)) := by
      unfold tubeVSlitDouble
      rw [mul_pow, Complex.I_sq, norm_mul, Complex.norm_I, one_mul]
      ring
    rw [h1, tube_vslit_double_half]
  rw [hdbl, show -(1 - tubeVSlitDouble w) + 1 = tubeVSlitDouble w by ring]
  exact vslit_chart_half_double_re_pos hre

end SeamChart

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.vslit_chart_lipschitzOn_of_closed_cover
#print axioms TwoAxisHelicoid.vslit_chart_complex_lipschitz_of_closed_cover
#print axioms TwoAxisHelicoid.vslit_chart_sector_left_inv
#print axioms TwoAxisHelicoid.vslit_chart_sector_right_inv
#print axioms TwoAxisHelicoid.vslit_chart_sector_lipschitz
#print axioms TwoAxisHelicoid.vslit_chart_sector_inv_lipschitz
#print axioms TwoAxisHelicoid.vslit_chart_halfGlue_lipschitz
#print axioms TwoAxisHelicoid.vslit_chart_halfGlue_area
#print axioms TwoAxisHelicoid.vslit_chart_local_bilipschitz
#print axioms TwoAxisHelicoid.vslit_chart_shrink
#print axioms TwoAxisHelicoid.vslit_chart_seam_eq_model
#print axioms TwoAxisHelicoid.vslit_chart_seam_lipschitz
#print axioms TwoAxisHelicoid.vslit_chart_seamInv_lipschitz
#print axioms TwoAxisHelicoid.vslit_chart_seam_left_inv
#print axioms TwoAxisHelicoid.vslit_chart_seam_right_inv
