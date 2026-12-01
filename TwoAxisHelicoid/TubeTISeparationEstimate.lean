import TwoAxisHelicoid.TubeTISheetGraph
import TwoAxisHelicoid.MinimalGraphSeparationEquation
import TwoAxisHelicoid.MeanCurvatureNumerator

/-!
# The separation estimate for the two sheets at a branch point

Branch-point-study §3, Lemma 3.3, steps 1–2, in the tangent-plane coordinate `τ = c₀ λ^{m+1}`.

* `separation_laplacian_bound`: for two minimal graphs `u`, `v` at a point, the difference
  `w = u − v` satisfies `|Δw| ≤ 4|∇u|² |D²w| + 4(|∇u| + |∇v|) |D²v| |∇w|`. This is the classical
  separation equation (`minimal_graph_separation_equation`) solved for the Laplacian.
* `holomorphic_comp_*`: first and second derivatives of `G ∘ V` for holomorphic `V`, and
  `Δ(G ∘ V) = |V'|² (ΔG) ∘ V`.
* `branch_sheet_laplacian_power_bound`: the sheets `u_i = G_i ∘ V` over the tangent plane are
  minimal graphs, the slopes of `G_i` are `O(R^{n−1})` with `n ≥ m + 2`, and the root inverse has
  `|V'| = 1/((m+1) c₀ R^m)` and `|V''| = m |V'|²/R`. Hence the difference `G = G₁ − G₂`, with
  radial order `N`, has `|ΔG(R e^{iΘ})| ≤ K R^N`. This is two orders better than the trivial bound.

**Clash-free copy (2026-11-29, batch 15).** This module is a verbatim copy of
TwoAxisHelicoid/TubeBranchSeparationEstimate.lean in the namespace `TwoAxisHelicoid.TI`. The original chain declares
`TwoAxisHelicoid.radialPartial`, which clashes with TwoAxisHelicoid/PolarLengthCalculus.lean, a dependency of
TwoAxisHelicoid/TubeStableDisk.lean and TwoAxisHelicoid/ConformalDomainRegularLocus.lean. So the original chain
cannot be imported together with the F6 Morrey-disk API. Use this `TwoAxisHelicoid.TI` chain instead.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.TI
open Complex Set Metric Filter Topology
open scoped Topology

theorem linear_unit_bound (L : ℂ →L[ℝ] ℝ) {x : ℂ} (hx : ‖x‖ = 1) : |L x| ≤ ‖L‖ := by
  have h := L.le_opNorm x
  rw [hx, mul_one, Real.norm_eq_abs] at h
  exact h

theorem bilinear_unit_bound (B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    |B x y| ≤ ‖B‖ := by
  have h := B.le_opNorm₂ x y
  rw [hx, hy, mul_one, mul_one, Real.norm_eq_abs] at h
  exact h

/-- The arithmetic core of the separation estimate. -/
theorem separation_real_bound {p q r s d11 d1I dII h11 h1I hII w1 wI a b δ η ε : ℝ}
    (hp : |p| ≤ a) (hq : |q| ≤ a) (hr : |r| ≤ b) (hs : |s| ≤ b)
    (hd11 : |d11| ≤ δ) (hd1I : |d1I| ≤ δ) (hdII : |dII| ≤ δ)
    (hh11 : |h11| ≤ η) (hh1I : |h1I| ≤ η) (hhII : |hII| ≤ η)
    (hw1 : |w1| ≤ ε) (hwI : |wI| ≤ ε)
    (eq : (1 + q ^ 2) * d11 - 2 * p * q * d1I + (1 + p ^ 2) * dII +
      ((p + r) * hII - (q + s) * h1I) * w1 + ((q + s) * h11 - (p + r) * h1I) * wI = 0) :
    |d11 + dII| ≤ 4 * a ^ 2 * δ + 4 * (a + b) * η * ε := by
  have a0 : 0 ≤ a := (abs_nonneg p).trans hp
  have b0 : 0 ≤ b := (abs_nonneg r).trans hr
  have δ0 : 0 ≤ δ := (abs_nonneg d11).trans hd11
  have η0 : 0 ≤ η := (abs_nonneg h11).trans hh11
  have ε0 : 0 ≤ ε := (abs_nonneg w1).trans hw1
  have sq : ∀ x : ℝ, |x| ≤ a → x ^ 2 ≤ a ^ 2 := fun x hx => by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg x) hx 2
  have t1 : |q ^ 2 * d11| ≤ a ^ 2 * δ := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg q)]
    exact mul_le_mul (sq q hq) hd11 (abs_nonneg _) (sq_nonneg a)
  have t2 : |2 * p * q * d1I| ≤ 2 * a ^ 2 * δ := by
    rw [abs_mul, abs_mul, abs_mul, abs_two]
    have hpq : |p| * |q| ≤ a * a := mul_le_mul hp hq (abs_nonneg _) a0
    calc 2 * |p| * |q| * |d1I| = 2 * (|p| * |q|) * |d1I| := by ring
      _ ≤ 2 * (a * a) * δ := by
          apply mul_le_mul _ hd1I (abs_nonneg _) (by positivity)
          linarith
      _ = 2 * a ^ 2 * δ := by ring
  have t3 : |p ^ 2 * dII| ≤ a ^ 2 * δ := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg p)]
    exact mul_le_mul (sq p hp) hdII (abs_nonneg _) (sq_nonneg a)
  have sum1 : |p + r| ≤ a + b := (abs_add_le p r).trans (add_le_add hp hr)
  have sum2 : |q + s| ≤ a + b := (abs_add_le q s).trans (add_le_add hq hs)
  have coeff : ∀ x y z w : ℝ, |x| ≤ a + b → |y| ≤ a + b → |z| ≤ η → |w| ≤ η →
      |x * z - y * w| ≤ 2 * (a + b) * η := by
    intro x y z w hx hy hz hw
    have hxz : |x * z| ≤ (a + b) * η := by
      rw [abs_mul]
      exact mul_le_mul hx hz (abs_nonneg _) (by positivity)
    have hyw : |y * w| ≤ (a + b) * η := by
      rw [abs_mul]
      exact mul_le_mul hy hw (abs_nonneg _) (by positivity)
    have e1 := abs_le.mp hxz
    have e2 := abs_le.mp hyw
    rw [abs_le]
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]
  have t4 : |((p + r) * hII - (q + s) * h1I) * w1| ≤ 2 * (a + b) * η * ε := by
    rw [abs_mul]
    exact mul_le_mul (coeff _ _ _ _ sum1 sum2 hhII hh1I) hw1 (abs_nonneg _) (by positivity)
  have t5 : |((q + s) * h11 - (p + r) * h1I) * wI| ≤ 2 * (a + b) * η * ε := by
    rw [abs_mul]
    exact mul_le_mul (coeff _ _ _ _ sum2 sum1 hh11 hh1I) hwI (abs_nonneg _) (by positivity)
  have key : d11 + dII = -(q ^ 2 * d11) + 2 * p * q * d1I - p ^ 2 * dII -
      ((p + r) * hII - (q + s) * h1I) * w1 - ((q + s) * h11 - (p + r) * h1I) * wI := by
    linear_combination eq
  have e1 := abs_le.mp t1
  have e2 := abs_le.mp t2
  have e3 := abs_le.mp t3
  have e4 := abs_le.mp t4
  have e5 := abs_le.mp t5
  rw [key, abs_le]
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, e4.1, e4.2, e5.1, e5.2]

/-- **The separation equation bounds the Laplacian of the difference of two minimal graphs.** -/
theorem separation_laplacian_bound {u v : ℂ → ℝ} {z : ℂ}
    (su : ContDiffAt ℝ 2 u z) (sv : ContDiffAt ℝ 2 v z)
    (mu : MinimalGraphEquation u z) (mv : MinimalGraphEquation v z) :
    |fderiv ℝ (fderiv ℝ (fun x => u x - v x)) z 1 1 +
        fderiv ℝ (fderiv ℝ (fun x => u x - v x)) z I I| ≤
      4 * ‖fderiv ℝ u z‖ ^ 2 * ‖fderiv ℝ (fderiv ℝ (fun x => u x - v x)) z‖ +
        4 * (‖fderiv ℝ u z‖ + ‖fderiv ℝ v z‖) * ‖fderiv ℝ (fderiv ℝ v) z‖ *
          ‖fderiv ℝ (fun x => u x - v x) z‖ := by
  set D := fderiv ℝ (fderiv ℝ (fun x => u x - v x)) z with hD
  set H := fderiv ℝ (fderiv ℝ v) z with hH
  set W := fderiv ℝ (fun x => u x - v x) z with hW
  have eq : (1 + (fderiv ℝ u z I) ^ 2) * D 1 1 - 2 * fderiv ℝ u z 1 * fderiv ℝ u z I * D 1 I +
      (1 + (fderiv ℝ u z 1) ^ 2) * D I I +
      ((fderiv ℝ u z 1 + fderiv ℝ v z 1) * H I I - (fderiv ℝ u z I + fderiv ℝ v z I) * H 1 I) * W 1 +
      ((fderiv ℝ u z I + fderiv ℝ v z I) * H 1 1 - (fderiv ℝ u z 1 + fderiv ℝ v z 1) * H 1 I) * W I
      = 0 := minimal_graph_separation_equation su sv mu mv
  have n1 : ‖(1:ℂ)‖ = 1 := norm_one
  have nI : ‖I‖ = 1 := Complex.norm_I
  exact separation_real_bound (linear_unit_bound (fderiv ℝ u z) n1)
    (linear_unit_bound (fderiv ℝ u z) nI) (linear_unit_bound (fderiv ℝ v z) n1)
    (linear_unit_bound (fderiv ℝ v z) nI) (bilinear_unit_bound D n1 n1)
    (bilinear_unit_bound D n1 nI) (bilinear_unit_bound D nI nI) (bilinear_unit_bound H n1 n1)
    (bilinear_unit_bound H n1 nI) (bilinear_unit_bound H nI nI) (linear_unit_bound W n1)
    (linear_unit_bound W nI) eq

/-! ### Composition with a holomorphic map -/

theorem holomorphic_comp_fderiv {G : ℂ → ℝ} {V : ℂ → ℂ} {z : ℂ}
    (hG : DifferentiableAt ℝ G (V z)) (hV : AnalyticAt ℂ V z) (v : ℂ) :
    fderiv ℝ (G ∘ V) z v = fderiv ℝ G (V z) (deriv V z * v) := by
  have dV : DifferentiableAt ℝ V z := hV.differentiableAt.restrictScalars ℝ
  rw [fderiv_comp z hG dV, ContinuousLinearMap.comp_apply,
    holomorphic_fderiv hV.differentiableAt.hasDerivAt v]

theorem holomorphic_comp_fderiv_norm {G : ℂ → ℝ} {V : ℂ → ℂ} {z : ℂ}
    (hG : DifferentiableAt ℝ G (V z)) (hV : AnalyticAt ℂ V z) :
    ‖fderiv ℝ (G ∘ V) z‖ ≤ ‖fderiv ℝ G (V z)‖ * ‖deriv V z‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [holomorphic_comp_fderiv hG hV v]
  calc ‖fderiv ℝ G (V z) (deriv V z * v)‖ ≤ ‖fderiv ℝ G (V z)‖ * ‖deriv V z * v‖ :=
        (fderiv ℝ G (V z)).le_opNorm _
    _ = ‖fderiv ℝ G (V z)‖ * ‖deriv V z‖ * ‖v‖ := by rw [norm_mul, mul_assoc]

theorem holomorphic_comp_second {G : ℂ → ℝ} {V : ℂ → ℂ} {z : ℂ}
    (hG : ContDiffAt ℝ 2 G (V z)) (hV : AnalyticAt ℂ V z) (v w : ℂ) :
    fderiv ℝ (fderiv ℝ (G ∘ V)) z v w =
      fderiv ℝ G (V z) (deriv (deriv V) z * v * w) +
        fderiv ℝ (fderiv ℝ G) (V z) (deriv V z * v) (deriv V z * w) := by
  have hV2 : ContDiffAt ℝ 2 V z := (hV.restrictScalars (𝕜 := ℝ)).contDiffAt
  rw [surface_composition_second_derivative hG hV2 v w, holomorphic_second_fderiv hV v w,
    holomorphic_fderiv hV.differentiableAt.hasDerivAt v,
    holomorphic_fderiv hV.differentiableAt.hasDerivAt w]

theorem holomorphic_comp_second_norm {G : ℂ → ℝ} {V : ℂ → ℂ} {z : ℂ}
    (hG : ContDiffAt ℝ 2 G (V z)) (hV : AnalyticAt ℂ V z) :
    ‖fderiv ℝ (fderiv ℝ (G ∘ V)) z‖ ≤ ‖fderiv ℝ G (V z)‖ * ‖deriv (deriv V) z‖ +
      ‖fderiv ℝ (fderiv ℝ G) (V z)‖ * ‖deriv V z‖ ^ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  rw [holomorphic_comp_second hG hV v w]
  calc ‖fderiv ℝ G (V z) (deriv (deriv V) z * v * w) +
        fderiv ℝ (fderiv ℝ G) (V z) (deriv V z * v) (deriv V z * w)‖
      ≤ ‖fderiv ℝ G (V z) (deriv (deriv V) z * v * w)‖ +
          ‖fderiv ℝ (fderiv ℝ G) (V z) (deriv V z * v) (deriv V z * w)‖ := norm_add_le _ _
    _ ≤ ‖fderiv ℝ G (V z)‖ * ‖deriv (deriv V) z * v * w‖ +
          ‖fderiv ℝ (fderiv ℝ G) (V z)‖ * ‖deriv V z * v‖ * ‖deriv V z * w‖ :=
        add_le_add ((fderiv ℝ G (V z)).le_opNorm _) ((fderiv ℝ (fderiv ℝ G) (V z)).le_opNorm₂ _ _)
    _ = (‖fderiv ℝ G (V z)‖ * ‖deriv (deriv V) z‖ +
          ‖fderiv ℝ (fderiv ℝ G) (V z)‖ * ‖deriv V z‖ ^ 2) * ‖v‖ * ‖w‖ := by
        simp only [norm_mul]
        ring

/-- **The Laplacian transforms conformally under a holomorphic map.** -/
theorem holomorphic_comp_laplacian {G : ℂ → ℝ} {V : ℂ → ℂ} {z : ℂ}
    (hG : ContDiffAt ℝ 2 G (V z)) (hV : AnalyticAt ℂ V z) :
    fderiv ℝ (fderiv ℝ (G ∘ V)) z 1 1 + fderiv ℝ (fderiv ℝ (G ∘ V)) z I I =
      ‖deriv V z‖ ^ 2 *
        (fderiv ℝ (fderiv ℝ G) (V z) 1 1 + fderiv ℝ (fderiv ℝ G) (V z) I I) := by
  rw [holomorphic_comp_second hG hV, holomorphic_comp_second hG hV]
  set B := fderiv ℝ (fderiv ℝ G) (V z) with hB
  set L := fderiv ℝ G (V z) with hL
  set e := deriv V z with he
  set f := deriv (deriv V) z with hf
  have hfI : f * I * I = -(f * 1 * 1) := by
    rw [mul_assoc, I_mul_I]
    ring
  have h1 : e * 1 = (e.re : ℝ) • (1 : ℂ) + (e.im : ℝ) • I := by
    apply Complex.ext <;> simp
  have hI : e * I = (-e.im : ℝ) • (1 : ℂ) + (e.re : ℝ) • I := by
    apply Complex.ext <;> simp
  rw [hfI, map_neg, h1, hI]
  simp only [map_add, map_smul, add_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul]
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

/-- **The pointwise separation estimate for two sheets over the tangent plane.** -/
theorem sheet_pair_laplacian_bound {G₁ G₂ : ℂ → ℝ} {V : ℂ → ℂ} {τ₀ : ℂ}
    (s₁ : ContDiffAt ℝ 2 G₁ (V τ₀)) (s₂ : ContDiffAt ℝ 2 G₂ (V τ₀)) (hV : AnalyticAt ℂ V τ₀)
    (m₁ : MinimalGraphEquation (G₁ ∘ V) τ₀) (m₂ : MinimalGraphEquation (G₂ ∘ V) τ₀) :
    ‖deriv V τ₀‖ ^ 2 * |fderiv ℝ (fderiv ℝ (fun l => G₁ l - G₂ l)) (V τ₀) 1 1 +
        fderiv ℝ (fderiv ℝ (fun l => G₁ l - G₂ l)) (V τ₀) I I| ≤
      4 * (‖fderiv ℝ G₁ (V τ₀)‖ * ‖deriv V τ₀‖) ^ 2 *
          (‖fderiv ℝ (fun l => G₁ l - G₂ l) (V τ₀)‖ * ‖deriv (deriv V) τ₀‖ +
            ‖fderiv ℝ (fderiv ℝ (fun l => G₁ l - G₂ l)) (V τ₀)‖ * ‖deriv V τ₀‖ ^ 2) +
        4 * (‖fderiv ℝ G₁ (V τ₀)‖ * ‖deriv V τ₀‖ + ‖fderiv ℝ G₂ (V τ₀)‖ * ‖deriv V τ₀‖) *
          (‖fderiv ℝ G₂ (V τ₀)‖ * ‖deriv (deriv V) τ₀‖ +
            ‖fderiv ℝ (fderiv ℝ G₂) (V τ₀)‖ * ‖deriv V τ₀‖ ^ 2) *
          (‖fderiv ℝ (fun l => G₁ l - G₂ l) (V τ₀)‖ * ‖deriv V τ₀‖) := by
  have hV2 : ContDiffAt ℝ 2 V τ₀ := (hV.restrictScalars (𝕜 := ℝ)).contDiffAt
  have su : ContDiffAt ℝ 2 (G₁ ∘ V) τ₀ := s₁.comp τ₀ hV2
  have sv : ContDiffAt ℝ 2 (G₂ ∘ V) τ₀ := s₂.comp τ₀ hV2
  have sD : ContDiffAt ℝ 2 (fun l => G₁ l - G₂ l) (V τ₀) := s₁.sub s₂
  have bound := separation_laplacian_bound su sv m₁ m₂
  have wD : (fun x => (G₁ ∘ V) x - (G₂ ∘ V) x) = (fun l => G₁ l - G₂ l) ∘ V := rfl
  rw [wD, holomorphic_comp_laplacian sD hV, abs_mul,
    abs_of_nonneg (by positivity : (0:ℝ) ≤ ‖deriv V τ₀‖ ^ 2)] at bound
  refine bound.trans ?_
  have n1 := holomorphic_comp_fderiv_norm (s₁.differentiableAt two_ne_zero) hV
  have n2 := holomorphic_comp_fderiv_norm (s₂.differentiableAt two_ne_zero) hV
  have nD := holomorphic_comp_fderiv_norm (sD.differentiableAt two_ne_zero) hV
  have n2' := holomorphic_comp_second_norm s₂ hV
  have nD' := holomorphic_comp_second_norm sD hV
  gcongr

/-! ### The power bound at a branch point -/

/-- The arithmetic of the separation estimate at radius `R`. -/
theorem sheet_power_arith {Δ v w x₁ x₂ y₂ xD yD C R α : ℝ} {m e f : ℕ}
    (Rpos : 0 < R) (R1 : R ≤ 1) (C0 : 0 ≤ C) (vpos : 0 < v)
    (hx₁ : x₁ ≤ C * R ^ (m + 1 + e)) (hx₂ : x₂ ≤ C * R ^ (m + 1 + e))
    (hy₂ : y₂ ≤ C * R ^ (m + e)) (hxD : xD ≤ C * R ^ (f + 1)) (hyD : yD ≤ C * R ^ f)
    (x₁0 : 0 ≤ x₁) (x₂0 : 0 ≤ x₂) (y₂0 : 0 ≤ y₂) (xD0 : 0 ≤ xD) (yD0 : 0 ≤ yD)
    (hv : v * R ^ m = α) (hw : w = m * v ^ 2 / R)
    (main : v ^ 2 * |Δ| ≤ 4 * (x₁ * v) ^ 2 * (xD * w + yD * v ^ 2) +
      4 * (x₁ * v + x₂ * v) * (x₂ * w + y₂ * v ^ 2) * (xD * v)) :
    |Δ| ≤ 12 * ((m:ℝ) + 1) * C ^ 3 * α ^ 2 * R ^ (f + 2) := by
  have w0 : 0 ≤ w := by rw [hw]; positivity
  have step : 4 * (x₁ * v) ^ 2 * (xD * w + yD * v ^ 2) +
      4 * (x₁ * v + x₂ * v) * (x₂ * w + y₂ * v ^ 2) * (xD * v) ≤
      4 * (C * R ^ (m + 1 + e) * v) ^ 2 * (C * R ^ (f + 1) * w + C * R ^ f * v ^ 2) +
      4 * (C * R ^ (m + 1 + e) * v + C * R ^ (m + 1 + e) * v) *
        (C * R ^ (m + 1 + e) * w + C * R ^ (m + e) * v ^ 2) * (C * R ^ (f + 1) * v) := by
    gcongr
  have R0 : R ≠ 0 := Rpos.ne'
  have eq : 4 * (C * R ^ (m + 1 + e) * v) ^ 2 * (C * R ^ (f + 1) * w + C * R ^ f * v ^ 2) +
      4 * (C * R ^ (m + 1 + e) * v + C * R ^ (m + 1 + e) * v) *
        (C * R ^ (m + 1 + e) * w + C * R ^ (m + e) * v ^ 2) * (C * R ^ (f + 1) * v) =
      v ^ 2 * (12 * ((m:ℝ) + 1) * C ^ 3 * R ^ (2 * e + f + 2) * (v * R ^ m) ^ 2) := by
    rw [hw]
    field_simp
    ring
  have h := main.trans (step.trans eq.le)
  have h' : |Δ| ≤ 12 * ((m:ℝ) + 1) * C ^ 3 * R ^ (2 * e + f + 2) * (v * R ^ m) ^ 2 :=
    le_of_mul_le_mul_left h (by positivity)
  rw [hv] at h'
  refine h'.trans ?_
  have hpow : R ^ (2 * e + f + 2) ≤ R ^ (f + 2) := pow_le_pow_of_le_one Rpos.le R1 (by omega)
  have hK : 0 ≤ 12 * ((m:ℝ) + 1) * C ^ 3 * α ^ 2 := by positivity
  calc 12 * ((m:ℝ) + 1) * C ^ 3 * R ^ (2 * e + f + 2) * α ^ 2 =
        (12 * ((m:ℝ) + 1) * C ^ 3 * α ^ 2) * R ^ (2 * e + f + 2) := by ring
    _ ≤ (12 * ((m:ℝ) + 1) * C ^ 3 * α ^ 2) * R ^ (f + 2) := mul_le_mul_of_nonneg_left hpow hK
    _ = 12 * ((m:ℝ) + 1) * C ^ 3 * α ^ 2 * R ^ (f + 2) := by ring

/-- The derivatives of the root inverse at `τ₀ = c₀ λ₀^{m+1}`. -/
theorem rootLocalInverse_norms {m : ℕ} {c₀ R : ℝ} (c₀pos : 0 < c₀) (Rpos : 0 < R) (Θ : ℝ) :
    ‖deriv (rootLocalInverse m (branchPolar R Θ) ((c₀ : ℂ) * branchPolar R Θ ^ (m + 1)))
        ((c₀ : ℂ) * branchPolar R Θ ^ (m + 1))‖ * R ^ m = ((m:ℝ) + 1)⁻¹ / c₀ ∧
      ‖deriv (deriv (rootLocalInverse m (branchPolar R Θ) ((c₀ : ℂ) * branchPolar R Θ ^ (m + 1))))
        ((c₀ : ℂ) * branchPolar R Θ ^ (m + 1))‖ =
      m * ‖deriv (rootLocalInverse m (branchPolar R Θ) ((c₀ : ℂ) * branchPolar R Θ ^ (m + 1)))
        ((c₀ : ℂ) * branchPolar R Θ ^ (m + 1))‖ ^ 2 / R := by
  set l₀ := branchPolar R Θ with hl₀
  set τ₀ := (c₀ : ℂ) * l₀ ^ (m + 1) with hτ₀
  have nl : ‖l₀‖ = R := branchPolar_norm Rpos.le Θ
  have nτ : ‖τ₀‖ = c₀ * R ^ (m + 1) := by
    rw [hτ₀, norm_mul, norm_pow, nl, Complex.norm_real, Real.norm_of_nonneg c₀pos.le]
  have l0 : l₀ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at nl
    exact Rpos.ne' nl.symm
  have τ0 : τ₀ ≠ 0 := mul_ne_zero (by exact_mod_cast c₀pos.ne') (pow_ne_zero _ l0)
  have dV := (rootLocalInverse_hasDerivAt (m := m) (l₀ := l₀) τ0).deriv
  have d2V := rootLocalInverse_second (m := m) (l₀ := l₀) τ0
  have castA : ((m:ℂ) + 1)⁻¹ = ((((m:ℝ) + 1)⁻¹ : ℝ) : ℂ) := by push_cast; ring
  have castB : ((m:ℂ) + 1)⁻¹ * (((m:ℂ) + 1)⁻¹ - 1) =
      ((((m:ℝ) + 1)⁻¹ * (((m:ℝ) + 1)⁻¹ - 1) : ℝ) : ℂ) := by push_cast; ring
  have m1 : (0:ℝ) < (m:ℝ) + 1 := by positivity
  have na : ‖((m:ℂ) + 1)⁻¹‖ = ((m:ℝ) + 1)⁻¹ := by
    rw [castA, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr m1.le)]
  have nb : ‖((m:ℂ) + 1)⁻¹ * (((m:ℂ) + 1)⁻¹ - 1)‖ = (m:ℝ) * ((m:ℝ) + 1)⁻¹ ^ 2 := by
    rw [castB, Complex.norm_real, Real.norm_eq_abs]
    have hle : ((m:ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)])
    have hneg : ((m:ℝ) + 1)⁻¹ * (((m:ℝ) + 1)⁻¹ - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr m1.le) (by linarith)
    rw [abs_of_nonpos hneg]
    field_simp
    ring
  have v : ‖deriv (rootLocalInverse m l₀ τ₀) τ₀‖ = R * (((m:ℝ) + 1)⁻¹ / (c₀ * R ^ (m + 1))) := by
    rw [dV, norm_mul, nl, norm_div, na, nτ]
  have w : ‖deriv (deriv (rootLocalInverse m l₀ τ₀)) τ₀‖ =
      R * ((m:ℝ) * ((m:ℝ) + 1)⁻¹ ^ 2) / (c₀ * R ^ (m + 1)) ^ 2 := by
    rw [d2V, norm_div, norm_mul, nl, nb, norm_pow, nτ]
  constructor
  · rw [v]
    field_simp
    ring
  · rw [w, v]
    field_simp

/-- **The Laplacian of the sheet difference is `O(R^N)`.** -/
theorem branch_sheet_laplacian_power_bound {G₁ G₂ : ℂ → ℝ} {m n N : ℕ} {c₀ r : ℝ}
    (c₀pos : 0 < c₀) (rpos : 0 < r) (mn : m + 2 ≤ n) (N2 : 2 ≤ N)
    (an₁ : ∀ l ∈ ball (0:ℂ) r, l ≠ 0 → AnalyticAt ℝ G₁ l)
    (an₂ : ∀ l ∈ ball (0:ℂ) r, l ≠ 0 → AnalyticAt ℝ G₂ l)
    (polar₁ : AnalyticOnNhd ℝ (fun p : ℝ × ℝ => G₁ (branchPolar p.1 p.2)) (polarStrip r))
    (polar₂ : AnalyticOnNhd ℝ (fun p : ℝ × ℝ => G₂ (branchPolar p.1 p.2)) (polarStrip r))
    (vanish₁ : ∀ d < n, ∀ Θ,
      (radialPartial^[d] (fun p : ℝ × ℝ => G₁ (branchPolar p.1 p.2))) (0, Θ) = 0)
    (vanish₂ : ∀ d < n, ∀ Θ,
      (radialPartial^[d] (fun p : ℝ × ℝ => G₂ (branchPolar p.1 p.2))) (0, Θ) = 0)
    (vanishD : ∀ d < N, ∀ Θ, (radialPartial^[d] (fun p : ℝ × ℝ =>
      G₁ (branchPolar p.1 p.2) - G₂ (branchPolar p.1 p.2))) (0, Θ) = 0)
    (minimal : ∀ l₀ ∈ ball (0:ℂ) r, l₀ ≠ 0 →
      MinimalGraphEquation (G₁ ∘ rootLocalInverse m l₀ ((c₀ : ℂ) * l₀ ^ (m + 1)))
          ((c₀ : ℂ) * l₀ ^ (m + 1)) ∧
        MinimalGraphEquation (G₂ ∘ rootLocalInverse m l₀ ((c₀ : ℂ) * l₀ ^ (m + 1)))
          ((c₀ : ℂ) * l₀ ^ (m + 1))) :
    ∃ K ≥ 0, ∃ R₂ > 0, ∀ R ∈ Ioo 0 R₂, ∀ Θ : ℝ,
      |fderiv ℝ (fderiv ℝ (fun l => G₁ l - G₂ l)) (branchPolar R Θ) 1 1 +
        fderiv ℝ (fderiv ℝ (fun l => G₁ l - G₂ l)) (branchPolar R Θ) I I| ≤ K * R ^ N := by
  obtain ⟨e, rfl⟩ : ∃ e, n = m + 2 + e := ⟨n - (m + 2), by omega⟩
  obtain ⟨f, rfl⟩ : ∃ f, N = f + 2 := ⟨N - 2, by omega⟩
  obtain ⟨C₁, C₁0, R₁, R₁pos, b₁⟩ :=
    polar_cartesian_power_bounds rpos an₁ polar₁ (by omega) vanish₁
  obtain ⟨C₂, C₂0, R₂', R₂'pos, b₂⟩ :=
    polar_cartesian_power_bounds rpos an₂ polar₂ (by omega) vanish₂
  have anD : ∀ l ∈ ball (0:ℂ) r, l ≠ 0 → AnalyticAt ℝ (fun l => G₁ l - G₂ l) l :=
    fun l hl h0 => (an₁ l hl h0).sub (an₂ l hl h0)
  have polarD : AnalyticOnNhd ℝ (fun p : ℝ × ℝ => G₁ (branchPolar p.1 p.2) -
      G₂ (branchPolar p.1 p.2)) (polarStrip r) := fun p hp => (polar₁ p hp).sub (polar₂ p hp)
  obtain ⟨C₃, C₃0, R₃, R₃pos, b₃⟩ := polar_cartesian_power_bounds rpos anD polarD N2 vanishD
  set C := C₁ + C₂ + C₃ with hC
  have C0 : 0 ≤ C := by positivity
  set α : ℝ := ((m:ℝ) + 1)⁻¹ / c₀ with hα
  refine ⟨12 * ((m:ℝ) + 1) * C ^ 3 * α ^ 2, by positivity,
    min (min 1 (r / 2)) (min R₁ (min R₂' R₃)), by positivity, fun R hR Θ => ?_⟩
  have hR1 : R < 1 := hR.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hRr : R < r / 2 := hR.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hRR₁ : R < R₁ := hR.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hRR₂ : R < R₂' :=
    hR.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hRR₃ : R < R₃ :=
    hR.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have Rpos : 0 < R := hR.1
  set l₀ := branchPolar R Θ with hl₀
  have nl : ‖l₀‖ = R := branchPolar_norm Rpos.le Θ
  have l₀ball : l₀ ∈ ball (0:ℂ) r := by
    rw [mem_ball, dist_zero_right, nl]
    linarith
  have l₀ne : l₀ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at nl
    exact Rpos.ne' nl.symm
  set τ₀ := (c₀ : ℂ) * l₀ ^ (m + 1) with hτ₀
  have τ0 : τ₀ ≠ 0 := mul_ne_zero (by exact_mod_cast c₀pos.ne') (pow_ne_zero _ l₀ne)
  set V := rootLocalInverse m l₀ τ₀ with hV
  have Vτ₀ : V τ₀ = l₀ := rootLocalInverse_center τ0
  have anV : AnalyticAt ℂ V τ₀ := rootLocalInverse_analyticAt τ0
  have s₁ : ContDiffAt ℝ 2 G₁ (V τ₀) := by rw [Vτ₀]; exact (an₁ l₀ l₀ball l₀ne).contDiffAt
  have s₂ : ContDiffAt ℝ 2 G₂ (V τ₀) := by rw [Vτ₀]; exact (an₂ l₀ l₀ball l₀ne).contDiffAt
  obtain ⟨mi₁, mi₂⟩ := minimal l₀ l₀ball l₀ne
  have main := sheet_pair_laplacian_bound s₁ s₂ anV mi₁ mi₂
  rw [Vτ₀] at main
  obtain ⟨hv, hw⟩ := rootLocalInverse_norms (m := m) c₀pos Rpos Θ
  have hv' : ‖deriv V τ₀‖ * R ^ m = α := hv
  have hw' : ‖deriv (deriv V) τ₀‖ = m * ‖deriv V τ₀‖ ^ 2 / R := hw
  have vpos : 0 < ‖deriv V τ₀‖ := by
    have hα0 : 0 < α := by positivity
    have hprod : 0 < ‖deriv V τ₀‖ * R ^ m := by rw [hv']; exact hα0
    exact pos_of_mul_pos_left hprod (pow_nonneg Rpos.le m)
  obtain ⟨b₁a, -⟩ := b₁ R ⟨Rpos, hRR₁.le⟩ Θ
  obtain ⟨b₂a, b₂b⟩ := b₂ R ⟨Rpos, hRR₂.le⟩ Θ
  obtain ⟨b₃a, b₃b⟩ := b₃ R ⟨Rpos, hRR₃.le⟩ Θ
  rw [show m + 2 + e - 1 = m + 1 + e by omega] at b₁a b₂a
  rw [show m + 2 + e - 2 = m + e by omega] at b₂b
  rw [show f + 2 - 1 = f + 1 by omega] at b₃a
  rw [show f + 2 - 2 = f by omega] at b₃b
  have up : ∀ (Ci : ℝ) (k : ℕ) (x : ℝ), x ≤ Ci * R ^ k → Ci ≤ C → x ≤ C * R ^ k :=
    fun Ci k x hx hCi => hx.trans (mul_le_mul_of_nonneg_right hCi (pow_nonneg Rpos.le k))
  have c1 : C₁ ≤ C := by linarith
  have c2 : C₂ ≤ C := by linarith
  have c3 : C₃ ≤ C := by linarith
  exact sheet_power_arith Rpos hR1.le C0 vpos (up _ _ _ b₁a c1) (up _ _ _ b₂a c2)
    (up _ _ _ b₂b c2) (up _ _ _ b₃a c3) (up _ _ _ b₃b c3) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) hv' hw' main

end TwoAxisHelicoid.TI

#print axioms TwoAxisHelicoid.TI.separation_laplacian_bound
#print axioms TwoAxisHelicoid.TI.holomorphic_comp_laplacian
#print axioms TwoAxisHelicoid.TI.sheet_pair_laplacian_bound
#print axioms TwoAxisHelicoid.TI.sheet_power_arith
#print axioms TwoAxisHelicoid.TI.rootLocalInverse_norms
#print axioms TwoAxisHelicoid.TI.branch_sheet_laplacian_power_bound
