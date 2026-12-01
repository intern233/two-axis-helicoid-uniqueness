import TwoAxisHelicoid.TubeBranchArcGeneral

/-!
# Polar analyticity at a branch point, I: the holomorphic splitting

Branch-point-study §3, Lemma 3.1, steps 1–2 (B1, first half).

* `analyticAt_of_local_left_inverse`: a continuous local left inverse of an analytic map with
  injective derivative is analytic (`OpenPartialHomeomorph.analyticAt_symm'`).
* `harmonic_holomorphic_primitive`: a harmonic `f : ℂ → ℝ` is `Re 𝓕 + f z₀` with `𝓕` holomorphic,
  `𝓕 z₀ = 0` and `𝓕' = f_x − i f_y`.
* `analytic_vanishing_primitive`: if `f(z₀) = 0` and `f' = (z−z₀)ⁿ g`, then `f = (z−z₀)^{n+1} F` with
  `(n+1) F(z₀) = g(z₀)`.
* `branch_holomorphic_split`: at a branch point of order `m`, the scaled tangent projection is
  `F = (z−z₀)^{m+1} Ah + conj((z−z₀)^{m+2} Bh)` with `Ah`, `Bh` holomorphic and `Ah(z₀) = 1`.
* `branchPolarRatio`: hence `F(z₀ + r e^{iθ}) = (r e^{iθ})^{m+1} G(r, θ)` with
  `G = Ah(z₀ + r e^{iθ}) + r e^{−(2m+3)iθ} conj(Bh(z₀ + r e^{iθ}))`. This `G` is real-analytic in
  `(r, θ)` across `r = 0`, for both signs of `r`, and `G(0, θ) = 1`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Metric Filter Topology InnerProductSpace
open scoped Topology NNReal ComplexConjugate

/-! ### Analytic local inverses -/

/-- A continuous local left inverse of an analytic map with injective derivative is analytic. -/
theorem analyticAt_of_local_left_inverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] {ζ ψ : E → E} {l : E}
    (analytic : AnalyticAt ℝ ζ (ψ l)) (injective : Function.Injective (fderiv ℝ ζ (ψ l)))
    (continuousψ : ContinuousAt ψ l) (inverse : ∀ᶠ y in 𝓝 l, ζ (ψ y) = y) :
    AnalyticAt ℝ ψ l := by
  let A : E ≃L[ℝ] E :=
    ((fderiv ℝ ζ (ψ l)).toLinearMap.linearEquivOfInjective injective rfl).toContinuousLinearEquiv
  have coe : (A : E →L[ℝ] E) = fderiv ℝ ζ (ψ l) := ContinuousLinearMap.ext fun v => rfl
  have strict : HasStrictFDerivAt ζ (A : E →L[ℝ] E) (ψ l) := by
    rw [coe]
    exact analytic.hasStrictFDerivAt
  have symm := (strict.toOpenPartialHomeomorph ζ).analyticAt_symm'
    strict.mem_toOpenPartialHomeomorph_source analytic coe.symm
  have point : ζ (ψ l) = l := inverse.self_of_nhds
  have left : ∀ᶠ p in 𝓝 (ψ l), (strict.toOpenPartialHomeomorph ζ).symm (ζ p) = p :=
    strict.eventually_left_inverse
  have agree : (strict.toOpenPartialHomeomorph ζ).symm =ᶠ[𝓝 l] ψ := by
    filter_upwards [continuousψ.eventually left, inverse] with y hy hinv
    rw [hinv] at hy
    exact hy
  change AnalyticAt ℝ (strict.toOpenPartialHomeomorph ζ).symm (ζ (ψ l)) at symm
  rw [point] at symm
  exact symm.congr agree

/-! ### Holomorphic primitives -/

/-- A harmonic function is the real part of a holomorphic function, normalized at `z₀`, whose
derivative is the complex coefficient `f_x − i f_y`. -/
theorem harmonic_holomorphic_primitive {f : ℂ → ℝ} {z₀ : ℂ}
    (harmonic : ∀ᶠ z in 𝓝 z₀, HarmonicAt f z) :
    ∃ ρ > 0, ∃ 𝓕 : ℂ → ℂ, AnalyticOnNhd ℂ 𝓕 (ball z₀ ρ) ∧ 𝓕 z₀ = 0 ∧
      (∀ z ∈ ball z₀ ρ, (𝓕 z).re = f z - f z₀) ∧
      ∀ z ∈ ball z₀ ρ, deriv 𝓕 z = scalarComplexCoefficient f z := by
  obtain ⟨ρ, ρpos, hρ⟩ := Metric.eventually_nhds_iff.mp harmonic
  have onBall : HarmonicOnNhd f (ball z₀ ρ) := fun z hz => hρ hz
  obtain ⟨F, anF, reF⟩ := onBall.exists_analyticOnNhd_ball_re_eq
  refine ⟨ρ, ρpos, fun z => F z - F z₀, fun z hz => (anF z hz).sub analyticAt_const,
    sub_self _, ?_, ?_⟩
  · intro z hz
    have e1 : (F z).re = f z := reF hz
    have e0 : (F z₀).re = f z₀ := reF (mem_ball_self ρpos)
    rw [Complex.sub_re, e1, e0]
  · intro z hz
    have dF : HasDerivAt F (deriv F z) z := (anF z hz).differentiableAt.hasDerivAt
    rw [(dF.sub_const (F z₀)).deriv]
    have hf : HasFDerivAt f
        (reCLM.comp (((1 : ℂ →L[ℂ] ℂ).smulRight (deriv F z)).restrictScalars ℝ)) z := by
      have comp := reCLM.hasFDerivAt.comp z (dF.hasFDerivAt.restrictScalars ℝ)
      refine comp.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      exact (reF hw).symm
    have e1 : fderiv ℝ f z 1 = (deriv F z).re := by
      rw [hf.fderiv]
      simp
    have eI : fderiv ℝ f z I = -(deriv F z).im := by
      rw [hf.fderiv]
      simp
    unfold scalarComplexCoefficient
    rw [e1, eI]
    apply Complex.ext <;> simp

/-- **Order of a vanishing primitive.** If `f(z₀) = 0` and `f' = (z−z₀)ⁿ g` near `z₀`, then
`f = (z−z₀)^{n+1} F` near `z₀`, with `F` analytic and `(n+1) F(z₀) = g(z₀)`. -/
theorem analytic_vanishing_primitive {f g : ℂ → ℂ} {z₀ : ℂ} {n : ℕ}
    (hf : AnalyticAt ℂ f z₀) (f0 : f z₀ = 0) (hg : AnalyticAt ℂ g z₀)
    (hderiv : ∀ᶠ z in 𝓝 z₀, deriv f z = (z - z₀) ^ n * g z) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F z₀ ∧ ((n : ℂ) + 1) * F z₀ = g z₀ ∧
      ∀ᶠ z in 𝓝 z₀, f z = (z - z₀) ^ (n + 1) * F z := by
  have orderDeriv : (n : ℕ∞) ≤ analyticOrderAt (deriv f) z₀ :=
    (natCast_le_analyticOrderAt hf.deriv).mpr ⟨g, hg, by
      filter_upwards [hderiv] with z hz
      rw [hz, smul_eq_mul]⟩
  have shift : analyticOrderAt (deriv f) z₀ + 1 = analyticOrderAt f z₀ := by
    simpa [f0] using hf.analyticOrderAt_deriv_add_one
  have orderF : ((n + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt f z₀ := by
    rw [← shift]
    push_cast
    exact add_le_add orderDeriv le_rfl
  obtain ⟨F, anF, hF⟩ := (natCast_le_analyticOrderAt hf).mp orderF
  have hF' : ∀ᶠ z in 𝓝 z₀, f z = (z - z₀) ^ (n + 1) * F z := by
    filter_upwards [hF] with z hz
    rw [hz, smul_eq_mul]
  refine ⟨F, anF, ?_, hF'⟩
  have localDeriv : ∀ᶠ z in 𝓝 z₀,
      deriv f z = ((n : ℂ) + 1) * (z - z₀) ^ n * F z + (z - z₀) ^ (n + 1) * deriv F z := by
    filter_upwards [hF'.eventually_nhds, anF.eventually_analyticAt] with z hz hFz
    rw [Filter.EventuallyEq.deriv_eq hz]
    have d1 : HasDerivAt (fun w => (w - z₀) ^ (n + 1)) (((n + 1 : ℕ) : ℂ) * (z - z₀) ^ n) z := by
      have base := ((hasDerivAt_id z).sub_const z₀).fun_pow (n + 1)
      simpa using base
    have d2 := hFz.differentiableAt.hasDerivAt
    rw [(d1.fun_mul d2).deriv]
    push_cast
    ring
  have punctured : ∀ᶠ z in 𝓝[≠] z₀,
      g z - ((n : ℂ) + 1) * F z - (z - z₀) * deriv F z = 0 := by
    filter_upwards [nhdsWithin_le_nhds localDeriv, nhdsWithin_le_nhds hderiv, self_mem_nhdsWithin]
      with z h1 h2 hz
    have ne : (z - z₀) ^ n ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hz)
    rw [h2] at h1
    apply mul_left_cancel₀ ne
    linear_combination h1
  have cont : ContinuousAt (fun z => g z - ((n : ℂ) + 1) * F z - (z - z₀) * deriv F z) z₀ :=
    (hg.continuousAt.sub (continuousAt_const.mul anF.continuousAt)).sub
      ((continuousAt_id.sub continuousAt_const).mul anF.deriv.continuousAt)
  have limit := tendsto_nhds_unique (cont.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (punctured.mono fun z hz => hz.symm))
  simp only [sub_self, zero_mul, sub_zero] at limit
  linear_combination -limit

/-! ### The holomorphic splitting of the tangent projection -/

theorem nullFrameProjection_re_split (p W : Fin 3 → ℂ) (spos : 0 < ∑ j, (p j).re ^ 2) :
    (2 * ((∑ j, (p j).re ^ 2 : ℝ) : ℂ)) * nullFrameProjection p (fun j => (W j).re) =
      (∑ j, W j * conj (p j)) + conj (∑ j, W j * p j) := by
  have s0 : ((∑ j, (p j).re ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast spos.ne'
  rw [nullFrameProjection_apply]
  field_simp
  simp only [Fin.sum_univ_three, map_add, map_mul]
  apply Complex.ext <;> simp <;> ring

/-- **The holomorphic splitting.** At a branch point of order `m`, the scaled tangent projection is
`(z−z₀)^{m+1} Ah + conj((z−z₀)^{m+2} Bh)` with `Ah`, `Bh` holomorphic and `Ah(z₀) = 1`. -/
theorem branch_holomorphic_split {X : ℂ → Fin 3 → ℝ} {z₀ : ℂ}
    (harmonic : ∀ᶠ z in 𝓝 z₀, ∀ j, HarmonicAt (fun w => X w j) z)
    {m : ℕ} {Ψ : ℂ → Fin 3 → ℂ} (anΨ : AnalyticAt ℂ Ψ z₀) (Ψ0 : Ψ z₀ ≠ 0)
    (nullΨ : ComplexNull (Ψ z₀))
    (fac : ∀ᶠ z in 𝓝 z₀, immersionComplexCoefficient X z = (z - z₀) ^ m • Ψ z) :
    ∃ Ah Bh : ℂ → ℂ, AnalyticAt ℂ Ah z₀ ∧ AnalyticAt ℂ Bh z₀ ∧ Ah z₀ = 1 ∧
      ∀ᶠ z in 𝓝 z₀, ((m:ℝ)+1) • nullFrameProjection (Ψ z₀) (X z - X z₀) =
        (z - z₀) ^ (m + 1) * Ah z + conj ((z - z₀) ^ (m + 2) * Bh z) := by
  have prim : ∀ j : Fin 3, ∃ ρ > 0, ∃ 𝓕 : ℂ → ℂ, AnalyticOnNhd ℂ 𝓕 (ball z₀ ρ) ∧ 𝓕 z₀ = 0 ∧
      (∀ z ∈ ball z₀ ρ, (𝓕 z).re = X z j - X z₀ j) ∧
      ∀ z ∈ ball z₀ ρ, deriv 𝓕 z = scalarComplexCoefficient (fun w => X w j) z :=
    fun j => harmonic_holomorphic_primitive (harmonic.mono fun z hz => hz j)
  choose ρ ρpos 𝓧 an𝓧 zero𝓧 re𝓧 der𝓧 using prim
  set ρ₀ := min (ρ 0) (min (ρ 1) (ρ 2)) with hρ₀
  have ρ₀pos : 0 < ρ₀ := lt_min (ρpos 0) (lt_min (ρpos 1) (ρpos 2))
  have sub : ∀ j, ball z₀ ρ₀ ⊆ ball z₀ (ρ j) := by
    intro j
    apply ball_subset_ball
    fin_cases j
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have ballNhds : ball z₀ ρ₀ ∈ 𝓝 z₀ := isOpen_ball.mem_nhds (mem_ball_self ρ₀pos)
  set p := Ψ z₀ with hp
  set s : ℝ := ∑ j, (p j).re ^ 2 with hs
  have spos : 0 < s := complexNull_real_pos nullΨ Ψ0
  set κ : ℂ := ((((m:ℝ) + 1) / (2 * s) : ℝ) : ℂ) with hκ
  set A : ℂ → ℂ := fun z => κ * ∑ j, 𝓧 j z * conj (p j) with hA
  set B : ℂ → ℂ := fun z => κ * ∑ j, 𝓧 j z * p j with hB
  -- the splitting on the common ball
  have split : ∀ z ∈ ball z₀ ρ₀,
      ((m:ℝ)+1) • nullFrameProjection p (X z - X z₀) = A z + conj (B z) := by
    intro z hz
    have coords : X z - X z₀ = fun j => (𝓧 j z).re :=
      funext fun j => (re𝓧 j z (sub j hz)).symm
    rw [coords]
    have key := nullFrameProjection_re_split p (fun j => 𝓧 j z) spos
    rw [← hs] at key
    have conjκ : conj κ = κ := Complex.conj_ofReal _
    have s0 : (s : ℂ) ≠ 0 := by exact_mod_cast spos.ne'
    change _ = κ * (∑ j, 𝓧 j z * conj (p j)) + conj (κ * ∑ j, 𝓧 j z * p j)
    rw [map_mul, conjκ, ← mul_add, ← key, Complex.real_smul, hκ]
    push_cast
    field_simp
  -- analyticity of the components
  have an𝓧₀ : ∀ j, AnalyticAt ℂ (𝓧 j) z₀ := fun j => an𝓧 j z₀ (mem_ball_self (ρpos j))
  have anΨj : ∀ j, AnalyticAt ℂ (fun z => Ψ z j) z₀ := fun j =>
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) j).analyticAt _).comp anΨ
  have anA : AnalyticAt ℂ A z₀ :=
    analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun j _ => (an𝓧₀ j).mul analyticAt_const)
  have anB : AnalyticAt ℂ B z₀ :=
    analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun j _ => (an𝓧₀ j).mul analyticAt_const)
  have A0 : A z₀ = 0 := by
    change κ * ∑ j, 𝓧 j z₀ * conj (p j) = 0
    simp [zero𝓧]
  have B0 : B z₀ = 0 := by
    change κ * ∑ j, 𝓧 j z₀ * p j = 0
    simp [zero𝓧]
  -- the derivatives
  have derivCoord : ∀ᶠ z in 𝓝 z₀, ∀ j, HasDerivAt (𝓧 j) ((z - z₀) ^ m * Ψ z j) z := by
    filter_upwards [ballNhds, fac] with z hz hfac j
    have hd := (an𝓧 j z (sub j hz)).differentiableAt.hasDerivAt
    rw [der𝓧 j z (sub j hz)] at hd
    have value : scalarComplexCoefficient (fun w => X w j) z = (z - z₀) ^ m * Ψ z j := by
      have := congrFun hfac j
      change scalarComplexCoefficient (fun w => X w j) z = _ at this
      rw [this, Pi.smul_apply, smul_eq_mul]
    rwa [value] at hd
  set α : ℂ → ℂ := fun z => κ * ∑ j, Ψ z j * conj (p j) with hα
  set β : ℂ → ℂ := fun z => κ * ∑ j, Ψ z j * p j with hβ
  have derivA : ∀ᶠ z in 𝓝 z₀, deriv A z = (z - z₀) ^ m * α z := by
    filter_upwards [derivCoord] with z hz
    have hsum : HasDerivAt (fun w => ∑ j, 𝓧 j w * conj (p j))
        (∑ j, (z - z₀) ^ m * Ψ z j * conj (p j)) z :=
      HasDerivAt.fun_sum fun j _ => (hz j).mul_const _
    rw [(hsum.const_mul κ).deriv]
    change κ * ∑ j, (z - z₀) ^ m * Ψ z j * conj (p j) = (z - z₀) ^ m * (κ * ∑ j, Ψ z j * conj (p j))
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have derivB : ∀ᶠ z in 𝓝 z₀, deriv B z = (z - z₀) ^ m * β z := by
    filter_upwards [derivCoord] with z hz
    have hsum : HasDerivAt (fun w => ∑ j, 𝓧 j w * p j) (∑ j, (z - z₀) ^ m * Ψ z j * p j) z :=
      HasDerivAt.fun_sum fun j _ => (hz j).mul_const _
    rw [(hsum.const_mul κ).deriv]
    change κ * ∑ j, (z - z₀) ^ m * Ψ z j * p j = (z - z₀) ^ m * (κ * ∑ j, Ψ z j * p j)
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have anα : AnalyticAt ℂ α z₀ :=
    analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun j _ => (anΨj j).mul analyticAt_const)
  have anβ : AnalyticAt ℂ β z₀ :=
    analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun j _ => (anΨj j).mul analyticAt_const)
  -- the leading coefficients
  have α0 : α z₀ = (m : ℂ) + 1 := by
    obtain ⟨-, sq⟩ := complexNull_real_imag nullΨ
    have sums : ∑ j, p j * conj (p j) = ((2 * s : ℝ) : ℂ) := by
      have each : ∀ j, p j * conj (p j) = (((p j).re ^ 2 + (p j).im ^ 2 : ℝ) : ℂ) := by
        intro j
        rw [Complex.mul_conj, Complex.normSq_apply]
        push_cast
        ring
      rw [Finset.sum_congr rfl fun j _ => each j, ← Complex.ofReal_sum, Finset.sum_add_distrib,
        ← hs, ← sq, ← hs]
      push_cast
      ring
    have s0 : (s : ℂ) ≠ 0 := by exact_mod_cast spos.ne'
    change κ * ∑ j, Ψ z₀ j * conj (p j) = _
    rw [← hp, sums, hκ]
    push_cast
    field_simp
  have β0 : β z₀ = 0 := by
    change κ * ∑ j, Ψ z₀ j * p j = 0
    have nullSum : ∑ j, p j * p j = 0 := by
      have := nullΨ
      unfold ComplexNull at this
      rw [Fin.sum_univ_three]
      linear_combination this
    rw [← hp, nullSum, mul_zero]
  obtain ⟨Ah, anAh, hAh0, hAh⟩ := analytic_vanishing_primitive anA A0 anα derivA
  have orderβ : ((1 : ℕ) : ℕ∞) ≤ analyticOrderAt β z₀ := by
    have ne := analyticOrderAt_ne_zero.mpr ⟨anβ, β0⟩
    exact_mod_cast Order.one_le_iff_ne_zero.mpr ne
  obtain ⟨β₁, anβ₁, hβ₁⟩ := (natCast_le_analyticOrderAt anβ).mp orderβ
  have derivB' : ∀ᶠ z in 𝓝 z₀, deriv B z = (z - z₀) ^ (m + 1) * β₁ z := by
    filter_upwards [derivB, hβ₁] with z h1 h2
    rw [h1, h2, pow_one, smul_eq_mul]
    ring
  obtain ⟨Bh, anBh, -, hBh⟩ := analytic_vanishing_primitive anB B0 anβ₁ derivB'
  refine ⟨Ah, Bh, anAh, anBh, ?_, ?_⟩
  · have mC : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    rw [α0] at hAh0
    exact (mul_eq_left₀ mC).mp hAh0
  · filter_upwards [ballNhds, hAh, hBh] with z hz h1 h2
    rw [split z hz, h1, h2]

/-! ### The polar ratio -/

theorem branchPolar_norm_abs (r θ : ℝ) : ‖branchPolar r θ‖ = |r| := by
  rw [branchPolar, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs]

theorem branchPolar_analyticAt (q : ℝ × ℝ) :
    AnalyticAt ℝ (fun p : ℝ × ℝ => branchPolar p.1 p.2) q := by
  have first : AnalyticAt ℝ (fun p : ℝ × ℝ => (p.1 : ℂ)) q :=
    (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).analyticAt q
  have second : AnalyticAt ℝ (fun p : ℝ × ℝ => (p.2 : ℂ) * I) q :=
    ((Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)).analyticAt q).mul analyticAt_const
  exact first.mul ((analyticAt_cexp.restrictScalars (𝕜 := ℝ)).comp second)

/-- The polar ratio `F(z₀ + r e^{iθ}) / (r e^{iθ})^{m+1}`, in a form that is analytic across
`r = 0`. -/
def branchPolarRatio (Ah Bh : ℂ → ℂ) (z₀ : ℂ) (m : ℕ) (p : ℝ × ℝ) : ℂ :=
  Ah (z₀ + branchPolar p.1 p.2) +
    (p.1 : ℂ) * exp (-((p.2 : ℂ) * I)) ^ (2 * m + 3) * conj (Bh (z₀ + branchPolar p.1 p.2))

theorem branchPolarRatio_zero (Ah Bh : ℂ → ℂ) (z₀ : ℂ) (m : ℕ) (θ : ℝ) :
    branchPolarRatio Ah Bh z₀ m (0, θ) = Ah z₀ := by
  simp [branchPolarRatio, branchPolar]

theorem branchPolarRatio_analyticAt {Ah Bh : ℂ → ℂ} {z₀ : ℂ} (m : ℕ) (anAh : AnalyticAt ℂ Ah z₀)
    (anBh : AnalyticAt ℂ Bh z₀) (θ₀ : ℝ) :
    AnalyticAt ℝ (branchPolarRatio Ah Bh z₀ m) (0, θ₀) := by
  have center : z₀ + branchPolar (0, θ₀).1 (0, θ₀).2 = z₀ := by simp [branchPolar]
  have point : AnalyticAt ℝ (fun p : ℝ × ℝ => z₀ + branchPolar p.1 p.2) (0, θ₀) :=
    analyticAt_const.add (branchPolar_analyticAt _)
  have hAh : AnalyticAt ℝ (fun p : ℝ × ℝ => Ah (z₀ + branchPolar p.1 p.2)) (0, θ₀) :=
    (anAh.restrictScalars (𝕜 := ℝ)).comp_of_eq point center
  have hBh : AnalyticAt ℝ (fun p : ℝ × ℝ => conj (Bh (z₀ + branchPolar p.1 p.2))) (0, θ₀) :=
    ((Complex.conjCLE : ℂ →L[ℝ] ℂ).analyticAt _).comp
      ((anBh.restrictScalars (𝕜 := ℝ)).comp_of_eq point center)
  have first : AnalyticAt ℝ (fun p : ℝ × ℝ => (p.1 : ℂ)) (0, θ₀) :=
    (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).analyticAt _
  have angle : AnalyticAt ℝ (fun p : ℝ × ℝ => exp (-((p.2 : ℂ) * I)) ^ (2 * m + 3)) (0, θ₀) := by
    have inner : AnalyticAt ℝ (fun p : ℝ × ℝ => -((p.2 : ℂ) * I)) (0, θ₀) :=
      (((Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)).analyticAt _).mul
        analyticAt_const).neg
    exact ((analyticAt_cexp.restrictScalars (𝕜 := ℝ)).comp inner).pow _
  exact hAh.add ((first.mul angle).mul hBh)

/-- `F(z₀ + r e^{iθ}) = (r e^{iθ})^{m+1} G(r, θ)`, for both signs of `r`. -/
theorem branchPolarRatio_eq (Ah Bh : ℂ → ℂ) (z₀ : ℂ) (m : ℕ) (r θ : ℝ) :
    branchPolar r θ ^ (m + 1) * Ah (z₀ + branchPolar r θ) +
        conj (branchPolar r θ ^ (m + 2) * Bh (z₀ + branchPolar r θ)) =
      branchPolar r θ ^ (m + 1) * branchPolarRatio Ah Bh z₀ m (r, θ) := by
  set e := exp ((θ : ℂ) * I) with he
  set u := exp (-((θ : ℂ) * I)) with hu
  have eu : e * u = 1 := by rw [he, hu, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have conj_e : conj e = u := by
    rw [he, hu, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring_nf
  have power : e ^ (m + 1) * u ^ (m + 1) = 1 := by rw [← mul_pow, eu, one_pow]
  simp only [branchPolarRatio, branchPolar, map_mul, map_pow, Complex.conj_ofReal, ← he, ← hu,
    conj_e]
  linear_combination (-(r : ℂ) ^ (m + 2) * u ^ (m + 2) * conj (Bh (z₀ + (r : ℂ) * e))) * power

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.analyticAt_of_local_left_inverse
#print axioms TwoAxisHelicoid.harmonic_holomorphic_primitive
#print axioms TwoAxisHelicoid.analytic_vanishing_primitive
#print axioms TwoAxisHelicoid.branch_holomorphic_split
#print axioms TwoAxisHelicoid.branchPolarRatio_analyticAt
#print axioms TwoAxisHelicoid.branchPolarRatio_eq
