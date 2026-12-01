import TwoAxisHelicoid.MinimalGraphHessianCurvature
import TwoAxisHelicoid.MinimalGraphSeparationEquation

/-!
# Algebra and calculus for the separation in a conformal chart

Helpers for `SublinearSepSheetGradientConformal`:

* the second-derivative chain rule and the Laplacian of `g ∘ U` for `C²` maps of
  the plane (`sublinear_sep_sheet_grad_laplacian_comp`; the analytic version is
  `analytic_plane_laplacian_comp`);
* the Hessian trace in coordinates and the three Hessian entries of a minimal
  graph from Heinz's bound (`sublinear_sep_sheet_grad_hessian_entries`);
* the repository identity `conformal_graph_hessian_trace` with named drift
  coefficients, the bound `|X| + |Y| ≤ 24 H τ³` on them, and the resulting
  pointwise inequality `|L| ≤ 96 (37/2)³ H N`
  (`sublinear_sep_sheet_grad_pointwise_algebra`).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped ContDiff Topology

/-- Second-derivative chain rule for `C²` maps of the plane. -/
theorem sublinear_sep_sheet_grad_fderiv_fderiv_comp {U : ℂ → ℂ} {g : ℂ → ℝ} {z : ℂ}
    (hU : ContDiffAt ℝ 2 U z) (hg : ContDiffAt ℝ 2 g (U z)) (v w : ℂ) :
    fderiv ℝ (fderiv ℝ (g ∘ U)) z v w =
      fderiv ℝ g (U z) (fderiv ℝ (fderiv ℝ U) z v w) +
        fderiv ℝ (fderiv ℝ g) (U z) (fderiv ℝ U z v) (fderiv ℝ U z w) := by
  have hdf := hU.differentiableAt (by norm_num)
  have hddf := (hU.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hddg := (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hnear : fderiv ℝ (g ∘ U) =ᶠ[𝓝 z]
      (fun q => (fderiv ℝ g (U q)).comp (fderiv ℝ U q)) := by
    filter_upwards [hU.eventually (by norm_num),
      hdf.continuousAt (hg.eventually (by norm_num))] with q hq hgq
    change ContDiffAt ℝ 2 g (U q) at hgq
    exact fderiv_comp q (hgq.differentiableAt (by norm_num)) (hq.differentiableAt (by norm_num))
  rw [hnear.fderiv_eq, fderiv_clm_comp (c := fun q => fderiv ℝ g (U q)) (d := fderiv ℝ U)
    (hddg.comp z hdf) hddf]
  rw [fderiv_fun_comp z hddg hdf]
  rfl

/-- The Laplacian of `g ∘ U` for `C²` maps of the plane. -/
theorem sublinear_sep_sheet_grad_laplacian_comp {U : ℂ → ℂ} {g : ℂ → ℝ} {z : ℂ}
    (hU : ContDiffAt ℝ 2 U z) (hg : ContDiffAt ℝ 2 g (U z)) :
    Laplacian.laplacian (g ∘ U) z = fderiv ℝ g (U z) (Laplacian.laplacian U z) +
      fderiv ℝ (fderiv ℝ g) (U z) (fderiv ℝ U z 1) (fderiv ℝ U z 1) +
      fderiv ℝ (fderiv ℝ g) (U z) (fderiv ℝ U z I) (fderiv ℝ U z I) := by
  have e1 := congrFun (laplacian_eq_iteratedFDeriv_complexPlane (g ∘ U)) z
  have e2 := congrFun (laplacian_eq_iteratedFDeriv_complexPlane U) z
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at e1 e2
  rw [e1, e2, sublinear_sep_sheet_grad_fderiv_fderiv_comp hU hg,
    sublinear_sep_sheet_grad_fderiv_fderiv_comp hU hg, map_add]
  ring

/-- `D²g(t, t)` in the coordinates of `t`. -/
theorem sublinear_sep_sheet_grad_hessian_eval {g : ℂ → ℝ} {w : ℂ} (hg : ContDiffAt ℝ 2 g w)
    (t : ℂ) :
    fderiv ℝ (fderiv ℝ g) w t t =
      fderiv ℝ (fderiv ℝ g) w 1 1 * t.re ^ 2 + 2 * fderiv ℝ (fderiv ℝ g) w 1 I * t.re * t.im +
        fderiv ℝ (fderiv ℝ g) w I I * t.im ^ 2 := by
  have sym : fderiv ℝ (fderiv ℝ g) w I 1 = fderiv ℝ (fderiv ℝ g) w 1 I :=
    (hg.isSymmSndFDerivAt (by simp)).eq I 1
  rw [real_linear_complex_expansion (fderiv ℝ (fderiv ℝ g) w) t]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  rw [real_linear_complex_expansion (fderiv ℝ (fderiv ℝ g) w 1) t,
    real_linear_complex_expansion (fderiv ℝ (fderiv ℝ g) w I) t]
  simp only [smul_eq_mul, sym]
  ring

/-- The trace of a Hessian on a pair of vectors. -/
theorem sublinear_sep_sheet_grad_hessian_trace {g : ℂ → ℝ} {w : ℂ} (hg : ContDiffAt ℝ 2 g w)
    (v u : ℂ) :
    fderiv ℝ (fderiv ℝ g) w v v + fderiv ℝ (fderiv ℝ g) w u u =
      fderiv ℝ (fderiv ℝ g) w 1 1 * (v.re ^ 2 + u.re ^ 2) +
        2 * fderiv ℝ (fderiv ℝ g) w 1 I * (v.re * v.im + u.re * u.im) +
        fderiv ℝ (fderiv ℝ g) w I I * (v.im ^ 2 + u.im ^ 2) := by
  rw [sublinear_sep_sheet_grad_hessian_eval hg v, sublinear_sep_sheet_grad_hessian_eval hg u]
  ring

/-- Directional second derivatives as the second derivative. -/
theorem sublinear_sep_sheet_grad_hessian_apply {u : ℂ → ℝ} {y : ℂ} (hu : ContDiffAt ℝ 2 u y)
    (d e : ℂ) : fderiv ℝ (fun x => fderiv ℝ u x d) y e = fderiv ℝ (fderiv ℝ u) y e d := by
  have hd := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h := (ContinuousLinearMap.apply ℝ ℝ d).hasFDerivAt.comp y hd.hasFDerivAt
  change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ d) ∘ fderiv ℝ u) y e = _
  rw [h.fderiv]
  rfl

/-- **The three Hessian entries from Heinz's bound.** A smooth minimal graph
over `D_ρ(y)` with slope at most `1/2` at `y` has
`|∂₁₁u|, |∂₁ᵢu|, |∂ᵢᵢu| ≤ 3 · 7 · 3072 / ρ` at `y`. -/
theorem sublinear_sep_sheet_grad_hessian_entries {u : ℂ → ℝ} {y : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (smooth : ∀ x ∈ ball y ρ, ContDiffAt ℝ ∞ u x)
    (minimal : ∀ x ∈ ball y ρ, MinimalGraphEquation u x)
    (small : fderiv ℝ u y 1 ^ 2 + fderiv ℝ u y I ^ 2 ≤ 1 / 4) :
    |fderiv ℝ (fderiv ℝ u) y 1 1| ≤ 3 * (7 * (3072 / ρ)) ∧
      |fderiv ℝ (fderiv ℝ u) y 1 I| ≤ 3 * (7 * (3072 / ρ)) ∧
      |fderiv ℝ (fderiv ℝ u) y I I| ≤ 3 * (7 * (3072 / ρ)) := by
  have hu : ContDiffAt ℝ 2 u y := (smooth y (mem_ball_self hρ)).of_le (by norm_num)
  have heinz (d : ℂ) (hd : ‖d‖ ≤ 1) : |fderiv ℝ (fderiv ℝ u) y d d| ≤ 7 * (3072 / ρ) := by
    have h := minimal_graph_second_derivative_heinz hρ smooth minimal small hd
    rwa [sublinear_sep_sheet_grad_hessian_apply hu] at h
  have hH : 0 ≤ 7 * (3072 / ρ) := by positivity
  have h11 := heinz 1 (by simp)
  have hII := heinz I (by simp)
  obtain ⟨t, ht⟩ : ∃ t : ℂ, t = (1 + I) / 2 := ⟨_, rfl⟩
  have tre : t.re = 1 / 2 := by rw [ht]; simp
  have tim : t.im = 1 / 2 := by rw [ht]; simp
  have tnorm : ‖t‖ ≤ 1 := by
    have h2 : ‖t‖ ^ 2 = 1 / 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, tre, tim]
      norm_num
    nlinarith [norm_nonneg t]
  have htt := heinz t tnorm
  rw [sublinear_sep_sheet_grad_hessian_eval hu t, tre, tim] at htt
  have mixed : fderiv ℝ (fderiv ℝ u) y 1 I =
      2 * (fderiv ℝ (fderiv ℝ u) y 1 1 * (1 / 2) ^ 2 +
        2 * fderiv ℝ (fderiv ℝ u) y 1 I * (1 / 2) * (1 / 2) +
        fderiv ℝ (fderiv ℝ u) y I I * (1 / 2) ^ 2) -
      (fderiv ℝ (fderiv ℝ u) y 1 1 + fderiv ℝ (fderiv ℝ u) y I I) / 2 := by ring
  refine ⟨by linarith, ?_, by linarith⟩
  rw [mixed]
  have hsub : ∀ x z : ℝ, |x - z| ≤ |x| + |z| := by
    intro x z
    have h := abs_add_le x (-z)
    rwa [← sub_eq_add_neg, abs_neg] at h
  have a1 := hsub (2 * (fderiv ℝ (fderiv ℝ u) y 1 1 * (1 / 2) ^ 2 +
        2 * fderiv ℝ (fderiv ℝ u) y 1 I * (1 / 2) * (1 / 2) +
        fderiv ℝ (fderiv ℝ u) y I I * (1 / 2) ^ 2))
    ((fderiv ℝ (fderiv ℝ u) y 1 1 + fderiv ℝ (fderiv ℝ u) y I I) / 2)
  have a2 : |2 * (fderiv ℝ (fderiv ℝ u) y 1 1 * (1 / 2) ^ 2 +
        2 * fderiv ℝ (fderiv ℝ u) y 1 I * (1 / 2) * (1 / 2) +
        fderiv ℝ (fderiv ℝ u) y I I * (1 / 2) ^ 2)| ≤ 2 * (7 * (3072 / ρ)) := by
    rw [abs_mul, abs_two]
    linarith
  have a3 : |(fderiv ℝ (fderiv ℝ u) y 1 1 + fderiv ℝ (fderiv ℝ u) y I I) / 2| ≤
      7 * (3072 / ρ) := by
    rw [abs_div, abs_two]
    have := abs_add_le (fderiv ℝ (fderiv ℝ u) y 1 1) (fderiv ℝ (fderiv ℝ u) y I I)
    linarith
  linarith

/-! ## The drift coefficients -/

/-- The first auxiliary coefficient of `conformal_graph_hessian_trace`. -/
def sublinearSepSheetGradDriftA (a b c d u v p xy yy : ℝ) : ℝ :=
  yy * ((c * v - d * u) - p * (a * d - b * c)) - 2 * xy * (u * b - a * v)

/-- The second auxiliary coefficient of `conformal_graph_hessian_trace`. -/
def sublinearSepSheetGradDriftB (a b c d u v p q xx xy : ℝ) : ℝ :=
  xx * ((u * b - a * v) - q * (a * d - b * c)) + 2 * xy * p * (a * d - b * c)

/-- The coefficient of `∂₁f`. -/
def sublinearSepSheetGradDriftX (a b c d u v p q xx xy yy : ℝ) : ℝ :=
  -d * sublinearSepSheetGradDriftA a b c d u v p xy yy +
    b * sublinearSepSheetGradDriftB a b c d u v p q xx xy

/-- The coefficient of `∂ᵢf`. -/
def sublinearSepSheetGradDriftY (a b c d u v p q xx xy yy : ℝ) : ℝ :=
  c * sublinearSepSheetGradDriftA a b c d u v p xy yy -
    a * sublinearSepSheetGradDriftB a b c d u v p q xx xy

/-- `conformal_graph_hessian_trace` with named drift coefficients. -/
theorem sublinear_sep_sheet_grad_trace_identity (a b c d u v p q xx xy yy : ℝ)
    (equal : a ^ 2 + c ^ 2 + u ^ 2 = b ^ 2 + d ^ 2 + v ^ 2)
    (orth : a * b + c * d + u * v = 0) :
    (a ^ 2 + c ^ 2 + u ^ 2) * (xx * (a ^ 2 + b ^ 2) + 2 * xy * (a * c + b * d) +
        yy * (c ^ 2 + d ^ 2)) =
      (a * d - b * c) ^ 2 * ((1 + q ^ 2) * xx - 2 * p * q * xy + (1 + p ^ 2) * yy) +
      sublinearSepSheetGradDriftX a b c d u v p q xx xy yy * (u - p * a - q * c) +
      sublinearSepSheetGradDriftY a b c d u v p q xx xy yy * (v - p * b - q * d) := by
  have t := conformal_graph_hessian_trace a b c d u v p q xx xy yy equal orth
  dsimp only at t
  unfold sublinearSepSheetGradDriftX sublinearSepSheetGradDriftY sublinearSepSheetGradDriftA
    sublinearSepSheetGradDriftB
  linear_combination t

/-- **Bound on the drift.** For frame entries at most `τ`, slopes at most
`1/2` and Hessian entries at most `H`, `|X| + |Y| ≤ 24 H τ³`. -/
theorem sublinear_sep_sheet_grad_drift_bound {a b c d u v p q xx xy yy τ H : ℝ}
    (ha : |a| ≤ τ) (hb : |b| ≤ τ) (hc : |c| ≤ τ) (hd : |d| ≤ τ) (hu : |u| ≤ τ) (hv : |v| ≤ τ)
    (hp : |p| ≤ 1 / 2) (hq : |q| ≤ 1 / 2) (hxx : |xx| ≤ H) (hxy : |xy| ≤ H) (hyy : |yy| ≤ H) :
    |sublinearSepSheetGradDriftX a b c d u v p q xx xy yy| +
      |sublinearSepSheetGradDriftY a b c d u v p q xx xy yy| ≤ 24 * H * τ ^ 3 := by
  have hτ : 0 ≤ τ := (abs_nonneg a).trans ha
  have pm : ∀ {x y X Y : ℝ}, |x| ≤ X → |y| ≤ Y → |x * y| ≤ X * Y := by
    intro x y X Y hx hy
    rw [abs_mul]
    exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  have hsub : ∀ x y : ℝ, |x - y| ≤ |x| + |y| := by
    intro x y
    have h := abs_add_le x (-y)
    rwa [← sub_eq_add_neg, abs_neg] at h
  have hj : |a * d - b * c| ≤ 2 * τ ^ 2 :=
    calc |a * d - b * c| ≤ |a * d| + |b * c| := hsub _ _
      _ ≤ τ * τ + τ * τ := add_le_add (pm ha hd) (pm hb hc)
      _ = 2 * τ ^ 2 := by ring
  have hs : |c * v - d * u| ≤ 2 * τ ^ 2 :=
    calc |c * v - d * u| ≤ |c * v| + |d * u| := hsub _ _
      _ ≤ τ * τ + τ * τ := add_le_add (pm hc hv) (pm hd hu)
      _ = 2 * τ ^ 2 := by ring
  have ht : |u * b - a * v| ≤ 2 * τ ^ 2 :=
    calc |u * b - a * v| ≤ |u * b| + |a * v| := hsub _ _
      _ ≤ τ * τ + τ * τ := add_le_add (pm hu hb) (pm ha hv)
      _ = 2 * τ ^ 2 := by ring
  have h2xy : |2 * xy| ≤ 2 * H := by
    rw [abs_mul, abs_two]
    linarith
  have hA : |sublinearSepSheetGradDriftA a b c d u v p xy yy| ≤ 7 * H * τ ^ 2 := by
    unfold sublinearSepSheetGradDriftA
    calc |yy * ((c * v - d * u) - p * (a * d - b * c)) - 2 * xy * (u * b - a * v)|
        ≤ |yy * ((c * v - d * u) - p * (a * d - b * c))| + |2 * xy * (u * b - a * v)| :=
          hsub _ _
      _ ≤ H * (2 * τ ^ 2 + 1 / 2 * (2 * τ ^ 2)) + 2 * H * (2 * τ ^ 2) :=
          add_le_add (pm hyy ((hsub _ _).trans (add_le_add hs (pm hp hj)))) (pm h2xy ht)
      _ = 7 * H * τ ^ 2 := by ring
  have hB : |sublinearSepSheetGradDriftB a b c d u v p q xx xy| ≤ 5 * H * τ ^ 2 := by
    unfold sublinearSepSheetGradDriftB
    calc |xx * ((u * b - a * v) - q * (a * d - b * c)) + 2 * xy * p * (a * d - b * c)|
        ≤ |xx * ((u * b - a * v) - q * (a * d - b * c))| + |2 * xy * p * (a * d - b * c)| :=
          abs_add_le _ _
      _ ≤ H * (2 * τ ^ 2 + 1 / 2 * (2 * τ ^ 2)) + 2 * H * (1 / 2) * (2 * τ ^ 2) :=
          add_le_add (pm hxx ((hsub _ _).trans (add_le_add ht (pm hq hj)))) (pm (pm h2xy hp) hj)
      _ = 5 * H * τ ^ 2 := by ring
  have hnd : |-d| ≤ τ := by rwa [abs_neg]
  have hX : |sublinearSepSheetGradDriftX a b c d u v p q xx xy yy| ≤ 12 * H * τ ^ 3 := by
    unfold sublinearSepSheetGradDriftX
    calc |-d * sublinearSepSheetGradDriftA a b c d u v p xy yy +
          b * sublinearSepSheetGradDriftB a b c d u v p q xx xy|
        ≤ |-d * sublinearSepSheetGradDriftA a b c d u v p xy yy| +
          |b * sublinearSepSheetGradDriftB a b c d u v p q xx xy| := abs_add_le _ _
      _ ≤ τ * (7 * H * τ ^ 2) + τ * (5 * H * τ ^ 2) := add_le_add (pm hnd hA) (pm hb hB)
      _ = 12 * H * τ ^ 3 := by ring
  have hY : |sublinearSepSheetGradDriftY a b c d u v p q xx xy yy| ≤ 12 * H * τ ^ 3 := by
    unfold sublinearSepSheetGradDriftY
    calc |c * sublinearSepSheetGradDriftA a b c d u v p xy yy -
          a * sublinearSepSheetGradDriftB a b c d u v p q xx xy|
        ≤ |c * sublinearSepSheetGradDriftA a b c d u v p xy yy| +
          |a * sublinearSepSheetGradDriftB a b c d u v p q xx xy| := hsub _ _
      _ ≤ τ * (7 * H * τ ^ 2) + τ * (5 * H * τ ^ 2) := add_le_add (pm hc hA) (pm ha hB)
      _ = 12 * H * τ ^ 3 := by ring
  linarith

/-- Components of a vector of squared length `(1 + n)²/4 ≤ (37/2)²`. -/
theorem sublinear_sep_sheet_grad_frame_bound {x y z ng : ℝ}
    (h : x ^ 2 + y ^ 2 + z ^ 2 = (1 + ng) ^ 2 / 4) (hng0 : 0 ≤ ng) (hng : ng ≤ 36) :
    |x| ≤ 37 / 2 ∧ |y| ≤ 37 / 2 ∧ |z| ≤ 37 / 2 := by
  have hS : (1 + ng) ^ 2 / 4 ≤ (37 / 2) ^ 2 := by nlinarith
  have hτ : (0 : ℝ) ≤ 37 / 2 := by norm_num
  refine ⟨abs_le_of_sq_le_sq ?_ hτ, abs_le_of_sq_le_sq ?_ hτ, abs_le_of_sq_le_sq ?_ hτ⟩ <;>
    nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]

/-- The algebra of the pointwise estimate. -/
theorem sublinear_sep_sheet_grad_pointwise_algebra
    {A0 A1 A2 B0 B1 B2 P Q xx xy yy L D1 DI N H ng : ℝ}
    (fA : A0 ^ 2 + A1 ^ 2 + A2 ^ 2 = (1 + ng) ^ 2 / 4)
    (fB : B0 ^ 2 + B1 ^ 2 + B2 ^ 2 = (1 + ng) ^ 2 / 4)
    (orth : A0 * B0 + A1 * B1 + A2 * B2 = 0) (hng0 : 0 ≤ ng) (hng : ng ≤ 36)
    (slope : P ^ 2 + Q ^ 2 ≤ 1 / 4)
    (minimal : (1 + Q ^ 2) * xx - 2 * P * Q * xy + (1 + P ^ 2) * yy = 0)
    (h11 : |xx| ≤ H) (h1I : |xy| ≤ H) (hII : |yy| ≤ H)
    (lap : L = -(xx * (A0 ^ 2 + B0 ^ 2) + 2 * xy * (A0 * A1 + B0 * B1) +
      yy * (A1 ^ 2 + B1 ^ 2)))
    (g1 : D1 = A2 - P * A0 - Q * A1) (gI : DI = B2 - P * B0 - Q * B1)
    (n1 : |D1| ≤ N) (nI : |DI| ≤ N) :
    |L| ≤ 96 * (37 / 2) ^ 3 * H * N := by
  have bA := sublinear_sep_sheet_grad_frame_bound fA hng0 hng
  have bB := sublinear_sep_sheet_grad_frame_bound fB hng0 hng
  have bP : |P| ≤ 1 / 2 := abs_le_of_sq_le_sq (by nlinarith only [slope, sq_nonneg Q]) (by norm_num)
  have bQ : |Q| ≤ 1 / 2 := abs_le_of_sq_le_sq (by nlinarith only [slope, sq_nonneg P]) (by norm_num)
  have drift := sublinear_sep_sheet_grad_drift_bound (a := A0) (b := B0) (c := A1) (d := B1)
    (u := A2) (v := B2) (p := P) (q := Q) bA.1 bB.1 bA.2.1 bB.2.1 bA.2.2 bB.2.2 bP bQ
    h11 h1I hII
  have identity := sublinear_sep_sheet_grad_trace_identity A0 B0 A1 B1 A2 B2 P Q xx xy yy
    (by linarith) (by linarith)
  rw [minimal, mul_zero, zero_add] at identity
  have key : (A0 ^ 2 + A1 ^ 2 + A2 ^ 2) * (-L) =
      sublinearSepSheetGradDriftX A0 B0 A1 B1 A2 B2 P Q xx xy yy * D1 +
        sublinearSepSheetGradDriftY A0 B0 A1 B1 A2 B2 P Q xx xy yy * DI := by
    rw [lap, neg_neg, g1, gI]
    exact identity
  have hN : 0 ≤ N := (abs_nonneg _).trans n1
  have hS : 1 / 4 ≤ A0 ^ 2 + A1 ^ 2 + A2 ^ 2 := by
    rw [fA]
    have h1 : (1 : ℝ) ≤ (1 + ng) ^ 2 := by nlinarith only [hng0]
    linarith only [h1]
  have hSpos : (0 : ℝ) ≤ A0 ^ 2 + A1 ^ 2 + A2 ^ 2 := by positivity
  have habs : (A0 ^ 2 + A1 ^ 2 + A2 ^ 2) * |L| ≤ 24 * H * (37 / 2) ^ 3 * N := by
    have e := congrArg abs key
    rw [abs_mul, abs_neg, abs_of_nonneg hSpos] at e
    rw [e]
    calc |sublinearSepSheetGradDriftX A0 B0 A1 B1 A2 B2 P Q xx xy yy * D1 +
          sublinearSepSheetGradDriftY A0 B0 A1 B1 A2 B2 P Q xx xy yy * DI|
        ≤ |sublinearSepSheetGradDriftX A0 B0 A1 B1 A2 B2 P Q xx xy yy| * |D1| +
          |sublinearSepSheetGradDriftY A0 B0 A1 B1 A2 B2 P Q xx xy yy| * |DI| := by
          rw [← abs_mul, ← abs_mul]
          exact abs_add_le _ _
      _ ≤ |sublinearSepSheetGradDriftX A0 B0 A1 B1 A2 B2 P Q xx xy yy| * N +
          |sublinearSepSheetGradDriftY A0 B0 A1 B1 A2 B2 P Q xx xy yy| * N :=
          add_le_add (mul_le_mul_of_nonneg_left n1 (abs_nonneg _))
            (mul_le_mul_of_nonneg_left nI (abs_nonneg _))
      _ = (|sublinearSepSheetGradDriftX A0 B0 A1 B1 A2 B2 P Q xx xy yy| +
          |sublinearSepSheetGradDriftY A0 B0 A1 B1 A2 B2 P Q xx xy yy|) * N := by ring
      _ ≤ 24 * H * (37 / 2) ^ 3 * N := mul_le_mul_of_nonneg_right drift hN
  have h4 : 1 / 4 * |L| ≤ (A0 ^ 2 + A1 ^ 2 + A2 ^ 2) * |L| :=
    mul_le_mul_of_nonneg_right hS (abs_nonneg L)
  linarith only [h4, habs]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.sublinear_sep_sheet_grad_fderiv_fderiv_comp
#print axioms TwoAxisHelicoid.sublinear_sep_sheet_grad_laplacian_comp
#print axioms TwoAxisHelicoid.sublinear_sep_sheet_grad_hessian_eval
#print axioms TwoAxisHelicoid.sublinear_sep_sheet_grad_hessian_trace
#print axioms TwoAxisHelicoid.sublinear_sep_sheet_grad_hessian_apply
#print axioms TwoAxisHelicoid.sublinear_sep_sheet_grad_hessian_entries
#print axioms TwoAxisHelicoid.sublinear_sep_sheet_grad_trace_identity
#print axioms TwoAxisHelicoid.sublinear_sep_sheet_grad_drift_bound
#print axioms TwoAxisHelicoid.sublinear_sep_sheet_grad_frame_bound
#print axioms TwoAxisHelicoid.sublinear_sep_sheet_grad_pointwise_algebra
