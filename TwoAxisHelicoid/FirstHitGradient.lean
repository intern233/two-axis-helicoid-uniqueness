import TwoAxisHelicoid.NormalGraphGauge
import TwoAxisHelicoid.HarmonicChartGreenIdentities
import TwoAxisHelicoid.NormalGraphMinimalEquation

/-!
# CM II Lemma 2.15: smallness of the first-hit function

For the normal graph `X z + u(z) n(z) = Y(w(z))` of a hit sheet `Y` with unit normal `N` at the
hit point, differentiating along `N` gives (`normal_graph_derivative_identity`)

  `⟨DX v, N⟩ + Du(v) ⟨n, N⟩ + u ⟨Dn v, N⟩ = 0`.

Since `DX v ⊥ n`, `⟨DX v, N⟩ = ⟨DX v, N - σ n⟩` is controlled by the angle `d = |N - σ n|`
between the normals at the base and hit points (the tilt (2.12) of CM II Lemma 2.11), and
`⟨Dn v, N⟩` by `|A|`. In a conformal chart this gives the smallness hypothesis of CM II
Lemma 2.6 (`normal_graph_small_of_tilt`):

  `|u||A| + |∇u| ≤ 4d + 4e ≤ 1/100`   whenever `|u||A| ≤ e` and `4d + 4e ≤ 1/100`.

No interpolation inequality is needed: the gradient of the first-hit function is controlled
pointwise by the tilt between the two sheets.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Filter Topology Complex
open scoped ContDiff

/-- Cauchy–Schwarz for the dot product on `Fin 3 → ℝ`. -/
theorem dotProduct_sq_le_fin3 (x y : Fin 3 → ℝ) : (x ⬝ᵥ y) ^ 2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
  simp only [dotProduct, Fin.sum_univ_three]
  nlinarith [sq_nonneg (x 0 * y 1 - x 1 * y 0), sq_nonneg (x 0 * y 2 - x 2 * y 0),
    sq_nonneg (x 1 * y 2 - x 2 * y 1)]

/-- **The differentiated normal-graph identity.** -/
theorem normal_graph_derivative_identity {X n Y : ℂ → Fin 3 → ℝ} {u : ℂ → ℝ} {w : ℂ → ℂ}
    {z₀ : ℂ} {N : Fin 3 → ℝ}
    (hX : DifferentiableAt ℝ X z₀) (hn : DifferentiableAt ℝ n z₀) (hu : DifferentiableAt ℝ u z₀)
    (hw : DifferentiableAt ℝ w z₀) (hY : DifferentiableAt ℝ Y (w z₀))
    (rel : ∀ᶠ z in 𝓝 z₀, X z + u z • n z = Y (w z))
    (normalY : ∀ v, fderiv ℝ Y (w z₀) v ⬝ᵥ N = 0) (v : ℂ) :
    fderiv ℝ X z₀ v ⬝ᵥ N + fderiv ℝ u z₀ v * (n z₀ ⬝ᵥ N) + u z₀ * (fderiv ℝ n z₀ v ⬝ᵥ N) = 0 := by
  have hL : HasFDerivAt (fun z => X z + u z • n z)
      (fderiv ℝ X z₀ + (u z₀ • fderiv ℝ n z₀ + (fderiv ℝ u z₀).smulRight (n z₀))) z₀ :=
    hX.hasFDerivAt.add (hu.hasFDerivAt.smul hn.hasFDerivAt)
  have hR : HasFDerivAt (fun z => Y (w z)) ((fderiv ℝ Y (w z₀)).comp (fderiv ℝ w z₀)) z₀ :=
    hY.hasFDerivAt.comp z₀ hw.hasFDerivAt
  have relEq : (fun z => X z + u z • n z) =ᶠ[𝓝 z₀] (fun z => Y (w z)) := rel
  have eq := (hL.fderiv.symm.trans relEq.fderiv_eq).trans hR.fderiv
  have ev := congrArg (fun L : ℂ →L[ℝ] (Fin 3 → ℝ) => L v ⬝ᵥ N) eq
  change (fderiv ℝ X z₀ v + (u z₀ • fderiv ℝ n z₀ v + fderiv ℝ u z₀ v • n z₀)) ⬝ᵥ N =
    fderiv ℝ Y (w z₀) (fderiv ℝ w z₀ v) ⬝ᵥ N at ev
  rw [normalY, add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul,
    smul_eq_mul] at ev
  linarith

theorem dotProduct_self_nonneg_fin3 (x : Fin 3 → ℝ) : 0 ≤ x ⬝ᵥ x := by
  simp only [dotProduct, Fin.sum_univ_three]
  nlinarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1), mul_self_nonneg (x 2)]

/-- **CM II Lemma 2.6's smallness from the tilt.** In a conformal chart (`A = DX 1`,
`B = DX I`, `|A|² = |B|² = λ²`), with unit normals `n` (base, `n ⊥ A, B`) and `N` (hit sheet),
`|N - σ n|² ≤ d²`, `u² P ≤ e² λ²` (`|u||A| ≤ e`) and the differentiated normal-graph identity
in the directions `1`, `I`, the normal graph satisfies `|u||A| + |∇u| ≤ 4d + 4e`. -/
theorem normal_graph_small_of_tilt {A B n N dn1 dnI : Fin 3 → ℝ} {u du1 duI σ d e lam2 : ℝ}
    (hlam : 0 < lam2) (hA : A ⬝ᵥ A = lam2) (hB : B ⬝ᵥ B = lam2)
    (hAn : A ⬝ᵥ n = 0) (hBn : B ⬝ᵥ n = 0) (hn : n ⬝ᵥ n = 1) (hN : N ⬝ᵥ N = 1)
    (hσ : σ ^ 2 = 1) (tilt : (N - σ • n) ⬝ᵥ (N - σ • n) ≤ d ^ 2) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (he : 0 ≤ e) (hue : u ^ 2 * (dn1 ⬝ᵥ dn1 + dnI ⬝ᵥ dnI) ≤ e ^ 2 * lam2)
    (id1 : A ⬝ᵥ N + du1 * (n ⬝ᵥ N) + u * (dn1 ⬝ᵥ N) = 0)
    (idI : B ⬝ᵥ N + duI * (n ⬝ᵥ N) + u * (dnI ⬝ᵥ N) = 0) :
    |u| * Real.sqrt ((dn1 ⬝ᵥ dn1 + dnI ⬝ᵥ dnI) / lam2) +
      Real.sqrt ((du1 ^ 2 + duI ^ 2) / lam2) ≤ 4 * d + 4 * e := by
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = dn1 ⬝ᵥ dn1 + dnI ⬝ᵥ dnI := ⟨_, rfl⟩
  rw [← hP] at hue ⊢
  have P0 : 0 ≤ P := by
    rw [hP]
    exact add_nonneg (dotProduct_self_nonneg_fin3 dn1) (dotProduct_self_nonneg_fin3 dnI)
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = n ⬝ᵥ N := ⟨_, rfl⟩
  rw [← ha] at id1 idI
  -- the angle `a = ⟨n, N⟩`
  have Dexp : (N - σ • n) ⬝ᵥ (N - σ • n) = 2 - 2 * σ * a := by
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, smul_dotProduct,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      hN, hn, dotProduct_comm N n, ← ha]
    have : σ * (σ * 1) = 1 := by rw [mul_one, ← sq, hσ]
    linarith
  have hDnn := dotProduct_self_nonneg_fin3 (N - σ • n)
  have a2 : 1 / 4 ≤ a ^ 2 := by
    have hσa : 1 / 2 ≤ σ * a := by
      have hD : (N - σ • n) ⬝ᵥ (N - σ • n) ≤ 1 := tilt.trans (by nlinarith)
      linarith
    have sq_eq : (σ * a) ^ 2 = a ^ 2 := by rw [mul_pow, hσ, one_mul]
    have : (1 / 2) ^ 2 ≤ (σ * a) ^ 2 := pow_le_pow_left₀ (by norm_num) hσa 2
    rw [sq_eq] at this
    linarith
  -- `⟨A, N⟩ = ⟨A, N - σ n⟩`
  have AN : A ⬝ᵥ N = A ⬝ᵥ (N - σ • n) := by
    rw [dotProduct_sub, dotProduct_smul, hAn, smul_zero, sub_zero]
  have BN : B ⬝ᵥ N = B ⬝ᵥ (N - σ • n) := by
    rw [dotProduct_sub, dotProduct_smul, hBn, smul_zero, sub_zero]
  have cA := dotProduct_sq_le_fin3 A (N - σ • n)
  have cB := dotProduct_sq_le_fin3 B (N - σ • n)
  have c1 := dotProduct_sq_le_fin3 dn1 N
  have cI := dotProduct_sq_le_fin3 dnI N
  rw [hA] at cA
  rw [hB] at cB
  rw [hN, mul_one] at c1 cI
  have t1 : (A ⬝ᵥ N) ^ 2 ≤ lam2 * d ^ 2 := by
    rw [AN]; exact cA.trans (mul_le_mul_of_nonneg_left tilt hlam.le)
  have t2 : (B ⬝ᵥ N) ^ 2 ≤ lam2 * d ^ 2 := by
    rw [BN]; exact cB.trans (mul_le_mul_of_nonneg_left tilt hlam.le)
  have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
  have t3 := mul_le_mul_of_nonneg_left c1 hu2
  have t4 := mul_le_mul_of_nonneg_left cI hu2
  -- `(Du v)² a² ≤ 2⟨DX v,N⟩² + 2u²⟨Dn v,N⟩²`
  have young (x y : ℝ) : (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := by
    nlinarith [sq_nonneg (x - y)]
  have e1 : (du1 * a) ^ 2 ≤ 2 * (A ⬝ᵥ N) ^ 2 + 2 * (u ^ 2 * (dn1 ⬝ᵥ N) ^ 2) := by
    have : du1 * a = -(A ⬝ᵥ N + u * (dn1 ⬝ᵥ N)) := by linarith
    rw [this, neg_sq]
    have := young (A ⬝ᵥ N) (u * (dn1 ⬝ᵥ N))
    rw [mul_pow] at this
    exact this
  have eI : (duI * a) ^ 2 ≤ 2 * (B ⬝ᵥ N) ^ 2 + 2 * (u ^ 2 * (dnI ⬝ᵥ N) ^ 2) := by
    have : duI * a = -(B ⬝ᵥ N + u * (dnI ⬝ᵥ N)) := by linarith
    rw [this, neg_sq]
    have := young (B ⬝ᵥ N) (u * (dnI ⬝ᵥ N))
    rw [mul_pow] at this
    exact this
  have sumBound : (du1 ^ 2 + duI ^ 2) * a ^ 2 ≤ 4 * lam2 * d ^ 2 + 2 * (u ^ 2 * P) := by
    have expand : (du1 ^ 2 + duI ^ 2) * a ^ 2 = (du1 * a) ^ 2 + (duI * a) ^ 2 := by ring
    have hPu : u ^ 2 * P = u ^ 2 * (dn1 ⬝ᵥ dn1) + u ^ 2 * (dnI ⬝ᵥ dnI) := by rw [hP]; ring
    rw [expand, hPu]
    linarith only [e1, eI, t1, t2, t3, t4]
  -- the two terms of the smallness expression
  have term1 : |u| * Real.sqrt (P / lam2) ≤ e := by
    have hsq : |u| * Real.sqrt (P / lam2) = Real.sqrt (u ^ 2 * (P / lam2)) := by
      rw [Real.sqrt_mul hu2, Real.sqrt_sq_eq_abs]
    rw [hsq]
    calc Real.sqrt (u ^ 2 * (P / lam2)) ≤ Real.sqrt (e ^ 2) := by
          apply Real.sqrt_le_sqrt
          rw [← mul_div_assoc, div_le_iff₀ hlam]
          exact hue
      _ = e := Real.sqrt_sq he
  have term2 : Real.sqrt ((du1 ^ 2 + duI ^ 2) / lam2) ≤ 4 * d + 3 * e := by
    have step : du1 ^ 2 + duI ^ 2 ≤ 4 * (4 * lam2 * d ^ 2 + 2 * (u ^ 2 * P)) := by
      have hsum : 0 ≤ du1 ^ 2 + duI ^ 2 := by positivity
      have h1 : (du1 ^ 2 + duI ^ 2) * (1 / 4) ≤ (du1 ^ 2 + duI ^ 2) * a ^ 2 :=
        mul_le_mul_of_nonneg_left a2 hsum
      linarith only [h1, sumBound]
    have expand : (4 * d + 3 * e) ^ 2 * lam2 =
        16 * (lam2 * d ^ 2) + 24 * (d * e * lam2) + 9 * (e ^ 2 * lam2) := by ring
    have hde : 0 ≤ d * e * lam2 := mul_nonneg (mul_nonneg hd he) hlam.le
    have he2 : 0 ≤ e ^ 2 * lam2 := mul_nonneg (sq_nonneg e) hlam.le
    have hq : (du1 ^ 2 + duI ^ 2) / lam2 ≤ (4 * d + 3 * e) ^ 2 := by
      rw [div_le_iff₀ hlam, expand]
      linarith only [step, hue, hde, he2]
    calc Real.sqrt ((du1 ^ 2 + duI ^ 2) / lam2) ≤ Real.sqrt ((4 * d + 3 * e) ^ 2) :=
          Real.sqrt_le_sqrt hq
      _ = 4 * d + 3 * e := Real.sqrt_sq (by positivity)
  linarith

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.normal_graph_derivative_identity
#print axioms TwoAxisHelicoid.normal_graph_small_of_tilt
