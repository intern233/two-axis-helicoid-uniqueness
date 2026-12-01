import TwoAxisHelicoid.TubeBranchArcData
import TwoAxisHelicoid.TubeSheetTransverse

/-!
# Smooth Osserman double arcs and their straightening charts

Everything in this file is derived from `true_branch_arc_data` (TwoAxisHelicoid/TubeBranchArcData.lean), so
the heavy construction at a true branch point is elaborated only once.

* `true_branch_double_arc_smooth`: the angle function `θ` of the zero arc `s ↦ s e^{iθ(s)}` is C^∞
  on `(0, t₁)`. Proof: apply the implicit function theorem (`implicit_zero_curve_contDiffAt`) to
  `(t, φ) ↦ D (t e^{iφ})`. Here `D = h ∘ ψ − h ∘ ψ ∘ (ω·)` is C^∞ away from `0` and has positive
  angular derivative along the arc.
* `polarChart θ z = branchPolar (Re z) (θ (Re z) + Im z)` straightens the arc:
  * on the real axis it is the arc;
  * on the strip `0 < Re z < t₁` it is C^∞ with injective derivative;
  * it is injective where `|Im z| < π`.
* `OssermanArcDatum` is the interface for the Osserman glue, and `osserman_arc_datum_of_zero_arc`
  produces it from inverse-root-coordinate data and any zero arc of the height difference.
  `true_branch_double_arc_charts` is the non-exceptional instance. The datum contains:
  * the double arcs `γ = ψ ∘ λ` and `γ' = ψ ∘ (ω·) ∘ λ`, with every property of
    `true_branch_double_arc`;
  * their smoothness;
  * transversality of the two sheets along them (as in `true_branch_double_arc_transverse`);
  * the straightening charts `τ₁ = ψ ∘ polarChart θ` and `τ₂ = ψ ∘ (ω·) ∘ polarChart θ`, with
    matching arc parameters: `τ₁ x = γ x` and `τ₂ x = γ' x` for real `x`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Metric Filter Topology InnerProductSpace
open scoped Topology

/-! ### Smoothness of the polar coordinates -/

theorem contDiff_complex_ofReal : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => (x : ℂ)) := by
  have e : (fun x : ℝ => (x : ℂ)) = ⇑Complex.ofRealCLM :=
    funext fun x => (Complex.ofRealCLM_apply x).symm
  rw [e]
  exact Complex.ofRealCLM.contDiff

theorem contDiff_complex_re : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ => z.re) := by
  have e : (fun z : ℂ => z.re) = ⇑Complex.reCLM := funext fun z => (Complex.reCLM_apply z).symm
  rw [e]
  exact Complex.reCLM.contDiff

theorem contDiff_complex_im : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ => z.im) := by
  have e : (fun z : ℂ => z.im) = ⇑Complex.imCLM := funext fun z => (Complex.imCLM_apply z).symm
  rw [e]
  exact Complex.imCLM.contDiff

theorem branchPolar_contDiff :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => branchPolar p.1 p.2) := by
  have first : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => (p.1 : ℂ)) :=
    contDiff_complex_ofReal.comp contDiff_fst
  have angle : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => (p.2 : ℂ) * I) :=
    (contDiff_complex_ofReal.comp contDiff_snd).mul contDiff_const
  have second : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => exp ((p.2 : ℂ) * I)) :=
    (Complex.contDiff_exp (𝕜 := ℝ)).comp angle
  exact first.mul second

/-- The straightening chart of the polar arc `s ↦ branchPolar s (θ s)`. -/
def polarChart (θ : ℝ → ℝ) (z : ℂ) : ℂ := branchPolar z.re (θ z.re + z.im)

theorem polarChart_ofReal (θ : ℝ → ℝ) (x : ℝ) : polarChart θ x = branchPolar x (θ x) := by
  simp [polarChart]

theorem polarChart_norm (θ : ℝ → ℝ) {z : ℂ} (hz : 0 ≤ z.re) : ‖polarChart θ z‖ = z.re :=
  branchPolar_norm hz _

theorem polarChart_contDiffAt {θ : ℝ → ℝ} {z : ℂ} (hθ : ContDiffAt ℝ (⊤ : ℕ∞) θ z.re) :
    ContDiffAt ℝ (⊤ : ℕ∞) (polarChart θ) z := by
  have angle : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℂ => θ w.re + w.im) z :=
    (ContDiffAt.comp (g := θ) (f := fun w : ℂ => w.re) z hθ contDiff_complex_re.contDiffAt).add
      contDiff_complex_im.contDiffAt
  have shear : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℂ => (w.re, θ w.re + w.im)) z :=
    contDiff_complex_re.contDiffAt.prodMk angle
  exact ContDiffAt.comp (g := fun p : ℝ × ℝ => branchPolar p.1 p.2)
    (f := fun w : ℂ => (w.re, θ w.re + w.im)) z branchPolar_contDiff.contDiffAt shear

/-- **The straightening chart is a local diffeomorphism on the right half-plane.** -/
theorem polarChart_fderiv_injective {θ : ℝ → ℝ} {z : ℂ} (positive : 0 < z.re)
    (hθ : ContDiffAt ℝ (⊤ : ℕ∞) θ z.re) :
    Function.Injective (fderiv ℝ (polarChart θ) z) := by
  have hn : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨A, hΛ⟩ : ∃ A : ℂ →L[ℝ] ℂ, HasFDerivAt (polarChart θ) A z :=
    ⟨_, ((polarChart_contDiffAt hθ).differentiableAt hn).hasFDerivAt⟩
  obtain ⟨θ', hθ'⟩ : ∃ θ', HasDerivAt θ θ' z.re :=
    ⟨deriv θ z.re, (hθ.differentiableAt hn).hasDerivAt⟩
  -- the derivative along the real direction
  have ofRealDeriv : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 z.re :=
    (hasDerivAt_id z.re).ofReal_comp.congr_deriv Complex.ofReal_one
  have realCurve : HasDerivAt (fun x : ℝ => (x : ℂ) + (z.im : ℂ) * I) 1 z.re :=
    ofRealDeriv.add_const _
  have realChart : HasDerivAt (fun x : ℝ => polarChart θ ((x : ℂ) + (z.im : ℂ) * I)) (A 1) z.re :=
    hΛ.comp_hasDerivAt_of_eq z.re realCurve (Complex.re_add_im z).symm
  have realForm : (fun x : ℝ => polarChart θ ((x : ℂ) + (z.im : ℂ) * I)) =
      fun x : ℝ => (x : ℂ) * exp (((θ x + z.im : ℝ) : ℂ) * I) := by
    funext x
    simp [polarChart, branchPolar]
  have angleDeriv : HasDerivAt (fun x : ℝ => exp (((θ x + z.im : ℝ) : ℂ) * I))
      (exp (((θ z.re + z.im : ℝ) : ℂ) * I) * ((θ' : ℂ) * I)) z.re :=
    (((hθ'.add_const z.im).ofReal_comp).mul_const I).cexp
  have realDirect : HasDerivAt (fun x : ℝ => polarChart θ ((x : ℂ) + (z.im : ℂ) * I))
      (exp (((θ z.re + z.im : ℝ) : ℂ) * I) * (1 + (z.re : ℂ) * ((θ' : ℂ) * I))) z.re := by
    rw [realForm]
    refine (ofRealDeriv.mul angleDeriv).congr_deriv ?_
    ring
  have A1 : A 1 = exp (((θ z.re + z.im : ℝ) : ℂ) * I) * (1 + (z.re : ℂ) * ((θ' : ℂ) * I)) :=
    realChart.unique realDirect
  -- the derivative along the imaginary direction
  have imagCurve : HasDerivAt (fun y : ℝ => z + (y : ℂ) * I) I 0 := by
    have base : HasDerivAt (fun w : ℂ => z + w * I) (1 * I) ((0 : ℝ) : ℂ) :=
      ((hasDerivAt_id _).mul_const I).const_add z
    exact base.comp_ofReal.congr_deriv (one_mul I)
  have imagChart : HasDerivAt (fun y : ℝ => polarChart θ (z + (y : ℂ) * I)) (A I) 0 :=
    hΛ.comp_hasDerivAt_of_eq 0 imagCurve (by simp)
  have imagForm : (fun y : ℝ => polarChart θ (z + (y : ℂ) * I)) =
      fun y : ℝ => branchPolar z.re (y + (θ z.re + z.im)) := by
    funext y
    simp only [polarChart, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero,
      add_zero, mul_one]
    congr 1
    ring
  have imagDirect : HasDerivAt (fun y : ℝ => polarChart θ (z + (y : ℂ) * I))
      (polarChart θ z * I) 0 := by
    rw [imagForm]
    have inner : HasDerivAt (fun y : ℝ => y + (θ z.re + z.im)) 1 0 :=
      (hasDerivAt_id 0).add_const _
    have outer := branchPolar_hasDerivAt z.re (0 + (θ z.re + z.im))
    have chain : HasDerivAt (fun y : ℝ => branchPolar z.re (y + (θ z.re + z.im)))
        ((1 : ℝ) • (branchPolar z.re (0 + (θ z.re + z.im)) * I)) 0 :=
      HasDerivAt.scomp (h := fun y : ℝ => y + (θ z.re + z.im)) 0 outer inner
    refine chain.congr_deriv ?_
    rw [one_smul, zero_add, polarChart]
  have AI : A I = polarChart θ z * I := imagChart.unique imagDirect
  -- injectivity from the two directional derivatives
  have chartValue : polarChart θ z = (z.re : ℂ) * exp (((θ z.re + z.im : ℝ) : ℂ) * I) := rfl
  have injectiveA : Function.Injective A := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have decomp : w = (w.re : ℝ) • (1 : ℂ) + (w.im : ℝ) • I := by
      rw [Complex.real_smul, Complex.real_smul, mul_one]
      exact (Complex.re_add_im w).symm
    have Aw : A w = (w.re : ℝ) • A 1 + (w.im : ℝ) • A I := by
      calc A w = A ((w.re : ℝ) • (1 : ℂ) + (w.im : ℝ) • I) := by rw [← decomp]
        _ = (w.re : ℝ) • A 1 + (w.im : ℝ) • A I := by rw [map_add, map_smul, map_smul]
    rw [Aw, A1, AI, chartValue] at hw
    have factored : exp (((θ z.re + z.im : ℝ) : ℂ) * I) *
        ((w.re : ℂ) + ((w.re * z.re * θ' + w.im * z.re : ℝ) : ℂ) * I) = 0 := by
      rw [← hw, Complex.real_smul, Complex.real_smul]
      push_cast
      ring
    have q0 := (mul_eq_zero.mp factored).resolve_left (Complex.exp_ne_zero _)
    have hre : w.re = 0 := by
      have := congrArg Complex.re q0
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
        neg_zero, add_zero, Complex.zero_re] at this
      exact this
    have him : w.re * z.re * θ' + w.im * z.re = 0 := by
      have := congrArg Complex.im q0
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re,
        zero_add, Complex.zero_im] at this
      exact this
    have him' : w.im * z.re = 0 := by linear_combination him - z.re * θ' * hre
    have imzero : w.im = 0 := (mul_eq_zero.mp him').resolve_right positive.ne'
    exact Complex.ext (by simpa using hre) (by simpa using imzero)
  rw [hΛ.fderiv]
  exact injectiveA

/-- **The straightening chart is injective on `{Re > 0, |Im| < π}`.** -/
theorem polarChart_injOn (θ : ℝ → ℝ) :
    InjOn (polarChart θ) {z : ℂ | 0 < z.re ∧ |z.im| < Real.pi} := by
  intro z hz z' hz' equal
  have hre : z.re = z'.re := by
    have := congrArg norm equal
    rwa [polarChart_norm θ hz.1.le, polarChart_norm θ hz'.1.le] at this
  have values : (z.re : ℂ) * exp (((θ z.re + z.im : ℝ) : ℂ) * I) =
      (z.re : ℂ) * exp (((θ z.re + z'.im : ℝ) : ℂ) * I) := by
    have step : (z.re : ℂ) * exp (((θ z.re + z.im : ℝ) : ℂ) * I) =
        (z'.re : ℂ) * exp (((θ z'.re + z'.im : ℝ) : ℂ) * I) := equal
    rw [← hre] at step
    exact step
  have nz : (z.re : ℂ) ≠ 0 := by exact_mod_cast hz.1.ne'
  have expEq := mul_left_cancel₀ nz values
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp expEq
  have hn' : ((θ z.re + z.im : ℝ) : ℂ) * I =
      ((θ z.re + z'.im + 2 * Real.pi * n : ℝ) : ℂ) * I := by
    rw [hn]
    push_cast
    ring
  have real : θ z.re + z.im = θ z.re + z'.im + 2 * Real.pi * n := by
    have := mul_right_cancel₀ Complex.I_ne_zero hn'
    exact_mod_cast this
  have bound₁ := abs_lt.mp hz.2
  have bound₂ := abs_lt.mp hz'.2
  have upper : (n : ℝ) < 1 := by
    by_contra hge
    have hge' := not_lt.mp hge
    have : 2 * Real.pi * 1 ≤ 2 * Real.pi * n := mul_le_mul_of_nonneg_left hge' (by positivity)
    linarith [bound₁.1, bound₁.2, bound₂.1, bound₂.2]
  have lower : -1 < (n : ℝ) := by
    by_contra hle
    have hle' := not_lt.mp hle
    have : 2 * Real.pi * n ≤ 2 * Real.pi * (-1) := mul_le_mul_of_nonneg_left hle' (by positivity)
    linarith [bound₁.1, bound₁.2, bound₂.1, bound₂.2]
  have n0 : n = 0 := by
    have a : n < 1 := by exact_mod_cast upper
    have b : -1 < n := by exact_mod_cast lower
    omega
  have him : z.im = z'.im := by
    rw [n0, Int.cast_zero, mul_zero, add_zero] at real
    linarith
  exact Complex.ext hre him

/-! ### Smoothness of the height difference and of the zero arc -/

theorem branchHeight_contDiffAt {X : ℂ → Fin 3 → ℝ} {z₀ z : ℂ} (ν : Fin 3 → ℝ)
    (smooth : ContDiffAt ℝ (⊤ : ℕ∞) X z) :
    ContDiffAt ℝ (⊤ : ℕ∞) (branchHeight X z₀ ν) z := by
  have form : branchHeight X z₀ ν = fun w => ∑ j, ν j * (X w j - X z₀ j) := rfl
  rw [form]
  exact ContDiffAt.sum fun j _ =>
    contDiffAt_const.mul (((contDiffAt_pi.mp smooth) j).sub contDiffAt_const)

theorem heightDifference_contDiffAt {X : ℂ → Fin 3 → ℝ} {z₀ : ℂ} {ν : Fin 3 → ℝ}
    {ψ : ℂ → ℂ} {ω l : ℂ}
    (ψ₁ : ContDiffAt ℝ (⊤ : ℕ∞) ψ l) (ψ₂ : ContDiffAt ℝ (⊤ : ℕ∞) ψ (ω * l))
    (X₁ : ContDiffAt ℝ (⊤ : ℕ∞) X (ψ l)) (X₂ : ContDiffAt ℝ (⊤ : ℕ∞) X (ψ (ω * l))) :
    ContDiffAt ℝ (⊤ : ℕ∞)
      (fun y => branchHeight X z₀ ν (ψ y) - branchHeight X z₀ ν (ψ (ω * y))) l := by
  have h₁ : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => branchHeight X z₀ ν (ψ y)) l :=
    ContDiffAt.comp (g := branchHeight X z₀ ν) (f := ψ) l
      (branchHeight_contDiffAt (z₀ := z₀) ν X₁) ψ₁
  have mulω : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : ℂ => ω * y) l := contDiffAt_const.mul contDiffAt_id
  have ψω : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => ψ (ω * y)) l :=
    ContDiffAt.comp (g := ψ) (f := fun y : ℂ => ω * y) l ψ₂ mulω
  have h₂ : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => branchHeight X z₀ ν (ψ (ω * y))) l :=
    ContDiffAt.comp (g := branchHeight X z₀ ν) (f := fun y => ψ (ω * y)) l
      (branchHeight_contDiffAt (z₀ := z₀) ν X₂) ψω
  exact h₁.sub h₂

/-- **A continuous zero arc of a C^∞ function with nonzero angular derivative is C^∞.** -/
theorem zero_arc_contDiffAt {D : ℂ → ℝ} {θ : ℝ → ℝ} {s₀ t₁ : ℝ}
    (inside : s₀ ∈ Ioo 0 t₁) (continuousθ : ContinuousOn θ (Ioc 0 t₁))
    (smoothD : ContDiffAt ℝ (⊤ : ℕ∞) D (branchPolar s₀ (θ s₀)))
    {DD : ℂ →L[ℝ] ℝ} (hDD : HasFDerivAt D DD (branchPolar s₀ (θ s₀)))
    (positive : 0 < DD (branchPolar s₀ (θ s₀) * I))
    (zero : ∀ s ∈ Ioc 0 t₁, D (branchPolar s (θ s)) = 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) θ s₀ := by
  have hn : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  have smoothf : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => D (branchPolar p.1 p.2)) (s₀, θ s₀) :=
    ContDiffAt.comp (g := D) (f := fun p : ℝ × ℝ => branchPolar p.1 p.2) (s₀, θ s₀) smoothD
      branchPolar_contDiff.contDiffAt
  obtain ⟨L, derivf⟩ : ∃ L : ℝ × ℝ →L[ℝ] ℝ,
      HasFDerivAt (fun p : ℝ × ℝ => D (branchPolar p.1 p.2)) L (s₀, θ s₀) :=
    ⟨_, (smoothf.differentiableAt hn).hasFDerivAt⟩
  have nhds : Ioc 0 t₁ ∈ 𝓝 s₀ := Ioc_mem_nhds inside.1 inside.2
  refine implicit_zero_curve_contDiffAt smoothf derivf ?_ (continuousθ.continuousAt nhds) ?_
  · have line : HasDerivAt (fun φ : ℝ => ((s₀, φ) : ℝ × ℝ)) ((0, 1) : ℝ × ℝ) (θ s₀) :=
      (hasDerivAt_const (θ s₀) s₀).prodMk (hasDerivAt_id (θ s₀))
    have viaF : HasDerivAt (fun φ : ℝ => D (branchPolar s₀ φ)) (L (0, 1)) (θ s₀) :=
      derivf.comp_hasDerivAt (θ s₀) line
    have viaD : HasDerivAt (fun φ : ℝ => D (branchPolar s₀ φ)) (DD (branchPolar s₀ (θ s₀) * I))
        (θ s₀) :=
      hDD.comp_hasDerivAt (θ s₀) (branchPolar_hasDerivAt s₀ (θ s₀))
    rw [viaF.unique viaD]
    exact positive.ne'
  · filter_upwards [nhds] with t ht
    exact zero t ht

/-! ### The Osserman arc datum -/

/-- **The Osserman arc datum at a branch point `z₀`.** This is the interface between the producers
of double arcs and the Osserman glue:
* producers: `true_branch_double_arc_charts` here (non-exceptional points), and the planned
  exceptional producer of branch-point-study §6 (B3), through `osserman_arc_datum_of_zero_arc`;
* consumers: the V-slit exchange (§4.16 (a), (a′)), the fold rounding (§4.16 (b′)) and the glue.

The fields are:
* `γ`, `γ'`: the two double arcs, starting at `z₀`, with the same image under `X`;
* their smoothness and the transversality of the two sheets along them;
* straightening charts `τ₁`, `τ₂` with matching arc parameters: `τ₁ x = γ x`, `τ₂ x = γ' x`. They
  are C^∞ with injective derivative on the strip `0 < Re z < t₁`, injective where moreover
  `|Im z| < π`, and stay within `2 Re z` of `z₀`. -/
structure OssermanArcDatum (X : ℂ → Fin 3 → ℝ) (z₀ : ℂ) (t₁ : ℝ) (γ γ' : ℝ → ℂ)
    (τ₁ τ₂ : ℂ → ℂ) : Prop where
  positive : 0 < t₁
  continuous : ContinuousOn γ (Icc 0 t₁)
  continuous' : ContinuousOn γ' (Icc 0 t₁)
  start : γ 0 = z₀
  start' : γ' 0 = z₀
  injective : InjOn γ (Icc 0 t₁)
  injective' : InjOn γ' (Icc 0 t₁)
  apart : ∀ s ∈ Icc 0 t₁, ∀ s' ∈ Icc 0 t₁, γ s = γ' s' → s = 0 ∧ s' = 0
  double : ∀ s ∈ Icc 0 t₁, X (γ s) = X (γ' s)
  shrink : ∀ ε > 0, ∃ t ∈ Ioc 0 t₁, ∀ s ∈ Icc 0 t, dist (γ s) z₀ < ε ∧ dist (γ' s) z₀ < ε
  smooth : ∀ s ∈ Ioo 0 t₁, ContDiffAt ℝ (⊤ : ℕ∞) γ s ∧ ContDiffAt ℝ (⊤ : ℕ∞) γ' s
  transverse : ∀ s ∈ Ioc 0 t₁, DifferentiableAt ℝ X (γ s) ∧ DifferentiableAt ℝ X (γ' s) ∧
    Function.Injective (fderiv ℝ X (γ s)) ∧ Function.Injective (fderiv ℝ X (γ' s)) ∧
    LinearMap.range (fderiv ℝ X (γ s) : ℂ →ₗ[ℝ] (Fin 3 → ℝ)) ≠
      LinearMap.range (fderiv ℝ X (γ' s) : ℂ →ₗ[ℝ] (Fin 3 → ℝ))
  chart_real : ∀ x : ℝ, τ₁ x = γ x ∧ τ₂ x = γ' x
  chart_smooth : ∀ z : ℂ, 0 < z.re → z.re < t₁ →
    ContDiffAt ℝ (⊤ : ℕ∞) τ₁ z ∧ ContDiffAt ℝ (⊤ : ℕ∞) τ₂ z ∧
    Function.Injective (fderiv ℝ τ₁ z) ∧ Function.Injective (fderiv ℝ τ₂ z)
  chart_injOn : InjOn τ₁ {z : ℂ | 0 < z.re ∧ z.re < t₁ ∧ |z.im| < Real.pi}
  chart_injOn' : InjOn τ₂ {z : ℂ | 0 < z.re ∧ z.re < t₁ ∧ |z.im| < Real.pi}
  chart_near : ∀ z : ℂ, 0 < z.re → z.re < t₁ →
    dist (τ₁ z) z₀ ≤ 2 * z.re ∧ dist (τ₂ z) z₀ ≤ 2 * z.re

/-- **The zero arc is C^∞** whenever the inverse root coordinate and the sheets are C^∞ away
from `0`. -/
theorem zero_arc_smooth_of_root_data {X : ℂ → Fin 3 → ℝ} {z₀ : ℂ} {ν : Fin 3 → ℝ}
    {r : ℝ} {ψ : ℂ → ℂ} {ω : ℂ} (ωnorm : ‖ω‖ = 1)
    (ψsmooth : ∀ l ∈ ball (0:ℂ) r, l ≠ 0 → ContDiffAt ℝ (⊤ : ℕ∞) ψ l)
    (Xsmooth : ∀ l ∈ closedBall (0:ℂ) r, ContDiffAt ℝ (⊤ : ℕ∞) X (ψ l))
    {t₁ : ℝ} {θ : ℝ → ℝ} (t₁r : t₁ ≤ r / 2) (θcont : ContinuousOn θ (Ioc 0 t₁))
    (θprop : ∀ s ∈ Ioc 0 t₁,
      branchHeight X z₀ ν (ψ (branchPolar s (θ s))) -
          branchHeight X z₀ ν (ψ (ω * branchPolar s (θ s))) = 0 ∧
        ∃ DD : ℂ →L[ℝ] ℝ,
          HasFDerivAt (fun y => branchHeight X z₀ ν (ψ y) - branchHeight X z₀ ν (ψ (ω * y))) DD
            (branchPolar s (θ s)) ∧
          0 < DD (branchPolar s (θ s) * I)) :
    ∀ s ∈ Ioo 0 t₁, ContDiffAt ℝ (⊤ : ℕ∞) θ s := by
  have ω0 : ω ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at ωnorm
    exact zero_ne_one ωnorm
  intro s hs
  have hsIoc : s ∈ Ioc (0:ℝ) t₁ := Ioo_subset_Ioc_self hs
  obtain ⟨-, DD, hDD, positiveDD⟩ := θprop s hsIoc
  have norm := branchPolar_norm hs.1.le (θ s)
  have l₀ball : branchPolar s (θ s) ∈ ball (0:ℂ) r := by
    rw [mem_ball, dist_zero_right, norm]
    linarith [hs.1, hs.2]
  have l₀ne : branchPolar s (θ s) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at norm
    linarith [hs.1]
  have ωl₀ball : ω * branchPolar s (θ s) ∈ ball (0:ℂ) r := by
    rw [mem_ball, dist_zero_right, norm_mul, ωnorm, one_mul, norm]
    linarith [hs.1, hs.2]
  have smoothD := heightDifference_contDiffAt (z₀ := z₀) (ν := ν)
    (ψsmooth _ l₀ball l₀ne) (ψsmooth _ ωl₀ball (mul_ne_zero ω0 l₀ne))
    (Xsmooth _ (ball_subset_closedBall l₀ball)) (Xsmooth _ (ball_subset_closedBall ωl₀ball))
  exact zero_arc_contDiffAt hs θcont smoothD hDD positiveDD (fun t ht => (θprop t ht).1)

set_option maxHeartbeats 400000 in
/-- **The Osserman double-arc data, with a C^∞ angle function.** -/
theorem true_branch_double_arc_smooth {X : ℂ → Fin 3 → ℝ} {z₀ : ℂ}
    (harmonic : ∀ᶠ z in 𝓝 z₀, ∀ j, HarmonicAt (fun w => X w j) z)
    {m : ℕ} {Ψ : ℂ → Fin 3 → ℂ} (anΨ : AnalyticAt ℂ Ψ z₀) (Ψ0 : Ψ z₀ ≠ 0)
    (nullΨ : ComplexNull (Ψ z₀))
    (fac : ∀ᶠ z in 𝓝 z₀, immersionComplexCoefficient X z = (z - z₀) ^ m • Ψ z)
    {k : ℕ} {g : ℂ → ℂ} (ang : AnalyticAt ℂ g z₀) (g0 : g z₀ ≠ 0)
    (facν : ∀ᶠ z in 𝓝 z₀, ∑ j, (nullFrameNormal (Ψ z₀) j : ℂ) * Ψ z j = (z - z₀) ^ k * g z)
    (htrue : ¬ (m + 1) ∣ (m + k + 1)) :
    ∃ (r : ℝ) (ψ : ℂ → ℂ) (Lψ : ℂ → ℂ →L[ℝ] ℂ) (ω : ℂ) (t₁ : ℝ) (θ : ℝ → ℝ),
      0 < r ∧ 0 < t₁ ∧ t₁ ≤ r / 2 ∧ ω ^ (m + 1) = 1 ∧ ω ≠ 1 ∧ ‖ω‖ = 1 ∧
      ψ 0 = z₀ ∧ ContinuousOn ψ (closedBall 0 r) ∧ InjOn ψ (closedBall 0 r) ∧
      (∀ l ∈ closedBall (0:ℂ) r, ‖ψ l - z₀‖ ≤ 2 * ‖l‖) ∧
      (∀ l ∈ ball (0:ℂ) r, l ≠ 0 → HasFDerivAt ψ (Lψ l) l ∧ ∀ w, ‖Lψ l w - w‖ ≤ ‖w‖ / 2) ∧
      (∀ l ∈ ball (0:ℂ) r, l ≠ 0 → ContDiffAt ℝ (⊤ : ℕ∞) ψ l) ∧
      (∀ l ∈ closedBall (0:ℂ) r, ContDiffAt ℝ (⊤ : ℕ∞) X (ψ l)) ∧
      (∀ l ∈ closedBall (0:ℂ) r,
        ((m:ℝ)+1) • nullFrameProjection (Ψ z₀) (X (ψ l) - X z₀) = l ^ (m+1)) ∧
      ContinuousOn θ (Ioc 0 t₁) ∧
      (∀ s ∈ Ioc 0 t₁,
        branchHeight X z₀ (nullFrameNormal (Ψ z₀)) (ψ (branchPolar s (θ s))) -
          branchHeight X z₀ (nullFrameNormal (Ψ z₀)) (ψ (ω * branchPolar s (θ s))) = 0 ∧
        ∃ DD : ℂ →L[ℝ] ℝ,
          HasFDerivAt (fun y => branchHeight X z₀ (nullFrameNormal (Ψ z₀)) (ψ y) -
            branchHeight X z₀ (nullFrameNormal (Ψ z₀)) (ψ (ω * y))) DD (branchPolar s (θ s)) ∧
          0 < DD (branchPolar s (θ s) * I)) ∧
      ∀ s ∈ Ioo 0 t₁, ContDiffAt ℝ (⊤ : ℕ∞) θ s := by
  obtain ⟨r, ψ, Lψ, ω, t₁, θ, rpos, t₁pos, t₁r, ωpow, ω1, ωnorm, ψ0, ψcont, ψinj, ψnear, ψderiv,
    ψsmooth, Xsmooth, projection, θcont, θprop⟩ :=
    true_branch_arc_data harmonic anΨ Ψ0 nullΨ fac ang g0 facν htrue
  refine ⟨r, ψ, Lψ, ω, t₁, θ, rpos, t₁pos, t₁r, ωpow, ω1, ωnorm, ψ0, ψcont, ψinj, ψnear, ψderiv,
    ψsmooth, Xsmooth, projection, θcont, θprop, ?_⟩
  exact zero_arc_smooth_of_root_data ωnorm ψsmooth Xsmooth t₁r θcont θprop

set_option maxHeartbeats 1600000 in
/-- **The Osserman arc datum from a zero arc.** Abstract producer: it takes
* inverse-root-coordinate data `ψ`, `Lψ`, `ω`, as produced by `true_branch_root_data`, or at any
  branch point by its general analogue;
* a zero arc `s ↦ s e^{iθ(s)}` of the height difference `D = h∘ψ − h∘ψ∘(ω·)` with positive angular
  derivative, as produced by `homogeneous_zero_arc` (non-exceptional points) or from a polar
  expansion `D = R^N (P(Θ) + R Q)` (exceptional points).

The output is the full datum, with explicit arcs `γ = ψ ∘ λ`, `γ' = ψ ∘ (ω·) ∘ λ` and charts
`τ₁ = ψ ∘ polarChart θ`, `τ₂ = ψ ∘ (ω·) ∘ polarChart θ`. -/
theorem osserman_arc_datum_of_zero_arc {X : ℂ → Fin 3 → ℝ} {z₀ : ℂ} {m : ℕ}
    {Ψ : ℂ → Fin 3 → ℂ} (Ψ0 : Ψ z₀ ≠ 0) (nullΨ : ComplexNull (Ψ z₀))
    {r : ℝ} {ψ : ℂ → ℂ} {Lψ : ℂ → ℂ →L[ℝ] ℂ} {ω : ℂ}
    (ωpow : ω ^ (m + 1) = 1) (ω1 : ω ≠ 1) (ωnorm : ‖ω‖ = 1)
    (ψ0 : ψ 0 = z₀) (ψcont : ContinuousOn ψ (closedBall 0 r)) (ψinj : InjOn ψ (closedBall 0 r))
    (ψnear : ∀ l ∈ closedBall (0:ℂ) r, ‖ψ l - z₀‖ ≤ 2 * ‖l‖)
    (ψderiv : ∀ l ∈ ball (0:ℂ) r, l ≠ 0 → HasFDerivAt ψ (Lψ l) l ∧ ∀ w, ‖Lψ l w - w‖ ≤ ‖w‖ / 2)
    (ψsmooth : ∀ l ∈ ball (0:ℂ) r, l ≠ 0 → ContDiffAt ℝ (⊤ : ℕ∞) ψ l)
    (Xsmooth : ∀ l ∈ closedBall (0:ℂ) r, ContDiffAt ℝ (⊤ : ℕ∞) X (ψ l))
    (projection : ∀ l ∈ closedBall (0:ℂ) r,
      ((m:ℝ)+1) • nullFrameProjection (Ψ z₀) (X (ψ l) - X z₀) = l ^ (m+1))
    {t₁ : ℝ} {θ : ℝ → ℝ} (t₁pos : 0 < t₁) (t₁r : t₁ ≤ r / 2) (θcont : ContinuousOn θ (Ioc 0 t₁))
    (θprop : ∀ s ∈ Ioc 0 t₁,
      branchHeight X z₀ (nullFrameNormal (Ψ z₀)) (ψ (branchPolar s (θ s))) -
          branchHeight X z₀ (nullFrameNormal (Ψ z₀)) (ψ (ω * branchPolar s (θ s))) = 0 ∧
        ∃ DD : ℂ →L[ℝ] ℝ,
          HasFDerivAt (fun y => branchHeight X z₀ (nullFrameNormal (Ψ z₀)) (ψ y) -
            branchHeight X z₀ (nullFrameNormal (Ψ z₀)) (ψ (ω * y))) DD (branchPolar s (θ s)) ∧
          0 < DD (branchPolar s (θ s) * I)) :
    OssermanArcDatum X z₀ t₁ (fun s => ψ (branchPolar s (θ s)))
      (fun s => ψ (ω * branchPolar s (θ s))) (fun z => ψ (polarChart θ z))
      (fun z => ψ (ω * polarChart θ z)) := by
  have θsmooth := zero_arc_smooth_of_root_data ωnorm ψsmooth Xsmooth t₁r θcont θprop
  have hn : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  have ω0 : ω ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at ωnorm
    exact zero_ne_one ωnorm
  have ωmem : ∀ l ∈ closedBall (0:ℂ) r, ω * l ∈ closedBall (0:ℂ) r := by
    intro l hl
    rw [mem_closedBall, dist_zero_right, norm_mul, ωnorm, one_mul]
    rw [mem_closedBall, dist_zero_right] at hl
    exact hl
  have ωmemOpen : ∀ l ∈ ball (0:ℂ) r, ω * l ∈ ball (0:ℂ) r := by
    intro l hl
    rw [mem_ball, dist_zero_right, norm_mul, ωnorm, one_mul]
    rw [mem_ball, dist_zero_right] at hl
    exact hl
  have injectiveOf : ∀ L : ℂ →L[ℝ] ℂ, (∀ w, ‖L w - w‖ ≤ ‖w‖ / 2) → Function.Injective L := by
    intro L close
    rw [injective_iff_map_eq_zero]
    intro v zero
    have bound := close v
    rw [zero, zero_sub, norm_neg] at bound
    exact norm_le_zero_iff.mp (by linarith [norm_nonneg v])
  -- the arcs
  set lam : ℝ → ℂ := fun s => branchPolar s (θ s) with hlam
  have lamNorm : ∀ s : ℝ, 0 ≤ s → ‖lam s‖ = s := fun s hs => branchPolar_norm hs _
  have lamZero : lam 0 = 0 := by
    change branchPolar 0 (θ 0) = 0
    simp [branchPolar]
  have lamBall : ∀ s ∈ Icc (0 : ℝ) t₁, lam s ∈ closedBall (0 : ℂ) r := by
    intro s hs
    rw [mem_closedBall, dist_zero_right, lamNorm s hs.1]
    linarith [hs.2]
  have ωlamBall : ∀ s ∈ Icc (0 : ℝ) t₁, ω * lam s ∈ closedBall (0 : ℂ) r :=
    fun s hs => ωmem _ (lamBall s hs)
  have lamCont : ContinuousOn lam (Icc 0 t₁) := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with equal | positive
    · rw [← equal]
      rw [Metric.continuousWithinAt_iff]
      intro e he
      refine ⟨e, he, fun x hx distance => ?_⟩
      rw [lamZero, dist_zero_right, lamNorm x hx.1]
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1] at distance
      exact distance
    · have within : ContinuousWithinAt θ (Ioc 0 t₁) s := θcont s ⟨positive, hs.2⟩
      have nhds : Ioc 0 t₁ ∈ 𝓝[Icc 0 t₁] s := by
        apply mem_nhdsWithin.mpr
        exact ⟨Ioi 0, isOpen_Ioi, positive, fun x hx => ⟨hx.1, hx.2.2⟩⟩
      have θwithin : ContinuousWithinAt θ (Icc 0 t₁) s := within.mono_of_mem_nhdsWithin nhds
      have pair : ContinuousWithinAt (fun x => (x, θ x)) (Icc 0 t₁) s :=
        continuousWithinAt_id.prodMk θwithin
      exact ContinuousAt.comp_continuousWithinAt (f := fun x => (x, θ x)) (x := s)
        branchPolar_contDiff.continuous.continuousAt pair
  set γ : ℝ → ℂ := fun s => ψ (lam s) with hγ
  set γ' : ℝ → ℂ := fun s => ψ (ω * lam s) with hγ'
  have γcont : ContinuousOn γ (Icc 0 t₁) := ψcont.comp lamCont (fun s hs => lamBall s hs)
  have γ'cont : ContinuousOn γ' (Icc 0 t₁) :=
    ψcont.comp (continuousOn_const.mul lamCont) (fun s hs => ωlamBall s hs)
  have γstart : γ 0 = z₀ := by
    change ψ (lam 0) = z₀
    rw [lamZero, ψ0]
  have γ'start : γ' 0 = z₀ := by
    change ψ (ω * lam 0) = z₀
    rw [lamZero, mul_zero, ψ0]
  have injγ : InjOn γ (Icc 0 t₁) := by
    intro s hs s' hs' equal
    have h1 : lam s = lam s' := ψinj (lamBall s hs) (lamBall s' hs') equal
    have h2 := congrArg norm h1
    rw [lamNorm s hs.1, lamNorm s' hs'.1] at h2
    exact h2
  have injγ' : InjOn γ' (Icc 0 t₁) := by
    intro s hs s' hs' equal
    have h1 : ω * lam s = ω * lam s' := ψinj (ωlamBall s hs) (ωlamBall s' hs') equal
    have h2 := congrArg norm h1
    rw [norm_mul, norm_mul, ωnorm, one_mul, one_mul, lamNorm s hs.1, lamNorm s' hs'.1] at h2
    exact h2
  have apart : ∀ s ∈ Icc (0 : ℝ) t₁, ∀ s' ∈ Icc (0 : ℝ) t₁, γ s = γ' s' → s = 0 ∧ s' = 0 := by
    intro s hs s' hs' equal
    have h1 : lam s = ω * lam s' := ψinj (lamBall s hs) (ωlamBall s' hs') equal
    have h2 := congrArg norm h1
    rw [norm_mul, ωnorm, one_mul, lamNorm s hs.1, lamNorm s' hs'.1] at h2
    rw [← h2] at h1
    by_cases zero : s = 0
    · exact ⟨zero, by rw [← h2]; exact zero⟩
    · exfalso
      have positive : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm zero)
      have nonzero : lam s ≠ 0 := by
        intro h0
        have := lamNorm s hs.1
        rw [h0, norm_zero] at this
        exact positive.ne this
      have h3 : (1 - ω) * lam s = 0 := by linear_combination h1
      rcases mul_eq_zero.mp h3 with h4 | h4
      · exact ω1 (sub_eq_zero.mp h4).symm
      · exact nonzero h4
  have heightForm : ∀ y : ℂ, branchHeight X z₀ (nullFrameNormal (Ψ z₀)) (ψ y) -
      branchHeight X z₀ (nullFrameNormal (Ψ z₀)) (ψ (ω * y)) =
      ∑ j, nullFrameNormal (Ψ z₀) j * (X (ψ y) - X (ψ (ω * y))) j := by
    intro y
    simp only [branchHeight, Pi.sub_apply]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have double : ∀ s ∈ Icc (0 : ℝ) t₁, X (γ s) = X (γ' s) := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with equal | positive
    · rw [← equal, γstart, γ'start]
    · have hsIoc : s ∈ Ioc (0 : ℝ) t₁ := ⟨positive, hs.2⟩
      have heightZero := (θprop s hsIoc).1
      have h1 : ((m:ℝ)+1) • nullFrameProjection (Ψ z₀) (X (ψ (lam s)) - X z₀) =
          ((m:ℝ)+1) • nullFrameProjection (Ψ z₀) (X (ψ (ω * lam s)) - X z₀) := by
        rw [projection _ (lamBall s hs), projection _ (ωlamBall s hs), mul_pow ω (lam s) (m+1),
          ωpow, one_mul]
      have hπ : nullFrameProjection (Ψ z₀) (X (ψ (lam s)) - X (ψ (ω * lam s))) = 0 := by
        have hm' : ((m:ℝ)+1) ≠ 0 := by positivity
        have h2 := (smul_right_inj hm').mp h1
        rw [show X (ψ (lam s)) - X (ψ (ω * lam s)) =
          (X (ψ (lam s)) - X z₀) - (X (ψ (ω * lam s)) - X z₀) by abel, map_sub, h2, sub_self]
      have hνeq : ∑ j, nullFrameNormal (Ψ z₀) j * (X (ψ (lam s)) - X (ψ (ω * lam s))) j = 0 := by
        rw [← heightForm]
        exact heightZero
      exact sub_eq_zero.mp (nullFrame_injective nullΨ Ψ0 hπ hνeq)
  have shrink : ∀ ε > 0, ∃ t ∈ Ioc 0 t₁, ∀ s ∈ Icc 0 t,
      dist (γ s) z₀ < ε ∧ dist (γ' s) z₀ < ε := by
    intro e he
    refine ⟨min t₁ (e / 3), ⟨lt_min t₁pos (by linarith), min_le_left _ _⟩, ?_⟩
    intro s hs
    have hsI : s ∈ Icc (0 : ℝ) t₁ := ⟨hs.1, hs.2.trans (min_le_left _ _)⟩
    have small : s ≤ e / 3 := hs.2.trans (min_le_right _ _)
    have d1 := ψnear (lam s) (lamBall s hsI)
    have d2 := ψnear (ω * lam s) (ωlamBall s hsI)
    rw [lamNorm s hs.1] at d1
    rw [norm_mul, ωnorm, one_mul, lamNorm s hs.1] at d2
    constructor
    · change dist (ψ (lam s)) z₀ < e
      rw [dist_eq_norm]
      linarith
    · change dist (ψ (ω * lam s)) z₀ < e
      rw [dist_eq_norm]
      linarith
  -- transversality of the two sheets
  let ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    ∑ j : Fin 3, (nullFrameNormal (Ψ z₀) j) • ContinuousLinearMap.proj j
  have ℓapply : ∀ x : Fin 3 → ℝ, ℓ x = ∑ j, nullFrameNormal (Ψ z₀) j * x j := by
    intro x
    simp [ℓ]
  have transverse : ∀ s ∈ Ioc (0 : ℝ) t₁, DifferentiableAt ℝ X (γ s) ∧
      DifferentiableAt ℝ X (γ' s) ∧ Function.Injective (fderiv ℝ X (γ s)) ∧
      Function.Injective (fderiv ℝ X (γ' s)) ∧
      LinearMap.range (fderiv ℝ X (γ s) : ℂ →ₗ[ℝ] (Fin 3 → ℝ)) ≠
        LinearMap.range (fderiv ℝ X (γ' s) : ℂ →ₗ[ℝ] (Fin 3 → ℝ)) := by
    intro s hs
    have l₀norm : ‖lam s‖ = s := lamNorm s hs.1.le
    have l₀ne : lam s ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at l₀norm
      exact hs.1.ne l₀norm
    have l₀ball : lam s ∈ ball (0 : ℂ) r := by
      rw [mem_ball, dist_zero_right, l₀norm]
      linarith [hs.2]
    have ωl₀ball := ωmemOpen (lam s) l₀ball
    have ωl₀ne : ω * lam s ≠ 0 := mul_ne_zero ω0 l₀ne
    have dX₁ : DifferentiableAt ℝ X (γ s) :=
      (Xsmooth (lam s) (ball_subset_closedBall l₀ball)).differentiableAt hn
    have dX₂ : DifferentiableAt ℝ X (γ' s) :=
      (Xsmooth (ω * lam s) (ball_subset_closedBall ωl₀ball)).differentiableAt hn
    obtain ⟨hψ₁, closeψ₁⟩ := ψderiv (lam s) l₀ball l₀ne
    obtain ⟨hψ₂, closeψ₂⟩ := ψderiv (ω * lam s) ωl₀ball ωl₀ne
    set M₁ := Lψ (lam s) with hM₁
    set M₂ := (Lψ (ω * lam s)).comp (ω • ContinuousLinearMap.id ℝ ℂ) with hM₂
    have mulω : HasFDerivAt (fun y : ℂ => ω * y) (ω • ContinuousLinearMap.id ℝ ℂ) (lam s) :=
      (hasFDerivAt_id (𝕜 := ℝ) (lam s)).const_mul ω
    have G₁ : HasFDerivAt (fun y => X (ψ y)) ((fderiv ℝ X (γ s)).comp M₁) (lam s) :=
      dX₁.hasFDerivAt.comp (lam s) hψ₁
    have G₂ : HasFDerivAt (fun y => X (ψ (ω * y))) ((fderiv ℝ X (γ' s)).comp M₂) (lam s) :=
      dX₂.hasFDerivAt.comp (lam s) (hψ₂.comp (lam s) mulω)
    have injectiveM₁ : Function.Injective M₁ := injectiveOf M₁ closeψ₁
    have injectiveM₂ : Function.Injective M₂ := by
      intro v v' equal
      have inner := injectiveOf (Lψ (ω * lam s)) closeψ₂ equal
      change ω • v = ω • v' at inner
      rw [smul_eq_mul, smul_eq_mul] at inner
      exact mul_left_cancel₀ ω0 inner
    have surjectiveM₁ : Function.Surjective M₁ :=
      (LinearMap.injective_iff_surjective (f := (M₁ : ℂ →ₗ[ℝ] ℂ))).mp injectiveM₁
    have surjectiveM₂ : Function.Surjective M₂ :=
      (LinearMap.injective_iff_surjective (f := (M₂ : ℂ →ₗ[ℝ] ℂ))).mp injectiveM₂
    -- both sheets project onto `λ ↦ λ^(m+1)`
    have projEq : ∀ y ∈ ball (0 : ℂ) r,
        ((m:ℝ)+1) • nullFrameProjection (Ψ z₀) (X (ψ y) - X z₀) = y ^ (m+1) ∧
        ((m:ℝ)+1) • nullFrameProjection (Ψ z₀) (X (ψ (ω * y)) - X z₀) = y ^ (m+1) := by
      intro y hy
      constructor
      · exact projection y (ball_subset_closedBall hy)
      · rw [projection _ (ωmem y (ball_subset_closedBall hy)), mul_pow, ωpow, one_mul]
    have power : HasFDerivAt (fun y : ℂ => y ^ (m+1))
        ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
          (((m+1 : ℕ) : ℂ) * lam s ^ (m + 1 - 1))).restrictScalars ℝ) (lam s) :=
      (hasDerivAt_pow (m+1) (lam s)).hasFDerivAt.restrictScalars ℝ
    have proj₁ : HasFDerivAt (fun y => ((m:ℝ)+1) • nullFrameProjection (Ψ z₀) (X (ψ y) - X z₀))
        (((m:ℝ)+1) • (nullFrameProjection (Ψ z₀)).comp ((fderiv ℝ X (γ s)).comp M₁)) (lam s) :=
      ((nullFrameProjection (Ψ z₀)).hasFDerivAt.comp (lam s) (G₁.sub_const (X z₀))).const_smul
        ((m:ℝ)+1)
    have proj₂ : HasFDerivAt
        (fun y => ((m:ℝ)+1) • nullFrameProjection (Ψ z₀) (X (ψ (ω * y)) - X z₀))
        (((m:ℝ)+1) • (nullFrameProjection (Ψ z₀)).comp ((fderiv ℝ X (γ' s)).comp M₂)) (lam s) :=
      ((nullFrameProjection (Ψ z₀)).hasFDerivAt.comp (lam s) (G₂.sub_const (X z₀))).const_smul
        ((m:ℝ)+1)
    have near₁ : (fun y => ((m:ℝ)+1) • nullFrameProjection (Ψ z₀) (X (ψ y) - X z₀))
        =ᶠ[𝓝 (lam s)] (fun y : ℂ => y ^ (m+1)) := by
      filter_upwards [isOpen_ball.mem_nhds l₀ball] with y hy
      exact (projEq y hy).1
    have near₂ : (fun y => ((m:ℝ)+1) • nullFrameProjection (Ψ z₀) (X (ψ (ω * y)) - X z₀))
        =ᶠ[𝓝 (lam s)] (fun y : ℂ => y ^ (m+1)) := by
      filter_upwards [isOpen_ball.mem_nhds l₀ball] with y hy
      exact (projEq y hy).2
    have eq₁ := proj₁.unique (power.congr_of_eventuallyEq near₁)
    have eq₂ := proj₂.unique (power.congr_of_eventuallyEq near₂)
    have mR : ((m:ℝ)+1) ≠ 0 := by positivity
    have valueOf : ∀ (L : ℂ →L[ℝ] (Fin 3 → ℝ)),
        ((m:ℝ)+1) • (nullFrameProjection (Ψ z₀)).comp L =
          (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
            (((m+1 : ℕ) : ℂ) * lam s ^ (m + 1 - 1))).restrictScalars ℝ →
        ∀ w, nullFrameProjection (Ψ z₀) (L w) = w * lam s ^ m := by
      intro L equal w
      have applied := congrArg (fun A : ℂ →L[ℝ] ℂ => A w) equal
      change ((m:ℝ)+1) • nullFrameProjection (Ψ z₀) (L w) =
        w • (((m+1 : ℕ) : ℂ) * lam s ^ (m + 1 - 1)) at applied
      rw [smul_eq_mul (a := w)] at applied
      have exponent : m + 1 - 1 = m := by omega
      rw [exponent] at applied
      have scaled : ((m:ℝ)+1) • nullFrameProjection (Ψ z₀) (L w) =
          ((m:ℝ)+1) • (w * lam s ^ m) := by
        rw [applied, Complex.real_smul]
        push_cast
        ring
      exact smul_right_injective ℂ mR scaled
    have value₁ := valueOf _ eq₁
    have value₂ := valueOf _ eq₂
    have pow0 : lam s ^ m ≠ 0 := pow_ne_zero m l₀ne
    have value₁' : ∀ w, nullFrameProjection (Ψ z₀) (fderiv ℝ X (γ s) (M₁ w)) = w * lam s ^ m :=
      fun w => value₁ w
    have value₂' : ∀ w, nullFrameProjection (Ψ z₀) (fderiv ℝ X (γ' s) (M₂ w)) = w * lam s ^ m :=
      fun w => value₂ w
    have injectiveB : Function.Injective (fun w : ℂ => w * lam s ^ m) :=
      fun w w' equal => mul_right_cancel₀ pow0 equal
    -- the height difference has a positive angular derivative at `lam s`
    have Dform : (fun y => branchHeight X z₀ (nullFrameNormal (Ψ z₀)) (ψ y) -
        branchHeight X z₀ (nullFrameNormal (Ψ z₀)) (ψ (ω * y))) =
        fun y => ℓ (X (ψ y)) - ℓ (X (ψ (ω * y))) := by
      funext y
      simp only [branchHeight, ℓapply]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hDℓ : HasFDerivAt (fun y => branchHeight X z₀ (nullFrameNormal (Ψ z₀)) (ψ y) -
        branchHeight X z₀ (nullFrameNormal (Ψ z₀)) (ψ (ω * y)))
        (ℓ.comp ((fderiv ℝ X (γ s)).comp M₁) - ℓ.comp ((fderiv ℝ X (γ' s)).comp M₂)) (lam s) := by
      rw [Dform]
      exact (ℓ.hasFDerivAt.comp (lam s) G₁).sub (ℓ.hasFDerivAt.comp (lam s) G₂)
    obtain ⟨-, DD, hDD, positiveDD⟩ := θprop s hs
    have DDeq := hDD.unique hDℓ
    have differ : ℓ (fderiv ℝ X (γ s) (M₁ (lam s * I))) ≠
        ℓ (fderiv ℝ X (γ' s) (M₂ (lam s * I))) := by
      intro equal
      have zero : DD (lam s * I) = 0 := by
        rw [DDeq]
        change ℓ (fderiv ℝ X (γ s) (M₁ (lam s * I))) -
          ℓ (fderiv ℝ X (γ' s) (M₂ (lam s * I))) = 0
        rw [equal, sub_self]
      have pos : 0 < DD (lam s * I) := positiveDD
      linarith
    obtain ⟨inj₁, inj₂, ranges⟩ := sheets_transverse_of_height (X := X) (z₁ := γ s)
      (z₂ := γ' s) (M₁ := M₁) (M₂ := M₂) surjectiveM₁ surjectiveM₂ injectiveB value₁' value₂'
      differ
    exact ⟨dX₁, dX₂, inj₁, inj₂, ranges⟩
  -- the straightening charts
  set τ₁ : ℂ → ℂ := fun z => ψ (polarChart θ z) with hτ₁
  set τ₂ : ℂ → ℂ := fun z => ψ (ω * polarChart θ z) with hτ₂
  have onReal : ∀ x : ℝ, τ₁ x = γ x ∧ τ₂ x = γ' x := by
    intro x
    constructor
    · change ψ (polarChart θ x) = ψ (branchPolar x (θ x))
      rw [polarChart_ofReal]
    · change ψ (ω * polarChart θ x) = ψ (ω * branchPolar x (θ x))
      rw [polarChart_ofReal]
  have stripFacts : ∀ z : ℂ, 0 < z.re → z.re < t₁ →
      polarChart θ z ∈ ball (0:ℂ) r ∧ polarChart θ z ≠ 0 ∧ ‖polarChart θ z‖ = z.re ∧
      ContDiffAt ℝ (⊤ : ℕ∞) (polarChart θ) z := by
    intro z pos lt
    have norm := polarChart_norm θ pos.le
    refine ⟨?_, ?_, norm, polarChart_contDiffAt (θsmooth z.re ⟨pos, lt⟩)⟩
    · rw [mem_ball, dist_zero_right, norm]
      linarith
    · intro h0
      rw [h0, norm_zero] at norm
      linarith
  have charts : ∀ z : ℂ, 0 < z.re → z.re < t₁ →
      ContDiffAt ℝ (⊤ : ℕ∞) τ₁ z ∧ ContDiffAt ℝ (⊤ : ℕ∞) τ₂ z ∧
      Function.Injective (fderiv ℝ τ₁ z) ∧ Function.Injective (fderiv ℝ τ₂ z) := by
    intro z pos lt
    obtain ⟨Λball, Λne, -, Λsmooth⟩ := stripFacts z pos lt
    have ωΛball := ωmemOpen _ Λball
    have ωΛne : ω * polarChart θ z ≠ 0 := mul_ne_zero ω0 Λne
    have mulSmooth : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => ω * polarChart θ y) z :=
      contDiffAt_const.mul Λsmooth
    have smooth₁ : ContDiffAt ℝ (⊤ : ℕ∞) τ₁ z :=
      ContDiffAt.comp (g := ψ) (f := polarChart θ) z (ψsmooth _ Λball Λne) Λsmooth
    have smooth₂ : ContDiffAt ℝ (⊤ : ℕ∞) τ₂ z :=
      ContDiffAt.comp (g := ψ) (f := fun y => ω * polarChart θ y) z (ψsmooth _ ωΛball ωΛne)
        mulSmooth
    have hΛ : HasFDerivAt (polarChart θ) (fderiv ℝ (polarChart θ) z) z :=
      (Λsmooth.differentiableAt hn).hasFDerivAt
    have injΛ := polarChart_fderiv_injective pos (θsmooth z.re ⟨pos, lt⟩)
    obtain ⟨hψ₁, closeψ₁⟩ := ψderiv _ Λball Λne
    obtain ⟨hψ₂, closeψ₂⟩ := ψderiv _ ωΛball ωΛne
    have mulω : HasFDerivAt (fun y : ℂ => ω * y) (ω • ContinuousLinearMap.id ℝ ℂ)
        (polarChart θ z) :=
      (hasFDerivAt_id (𝕜 := ℝ) (polarChart θ z)).const_mul ω
    have d₁ : HasFDerivAt τ₁ ((Lψ (polarChart θ z)).comp (fderiv ℝ (polarChart θ) z)) z :=
      hψ₁.comp z hΛ
    have d₂ : HasFDerivAt τ₂ ((Lψ (ω * polarChart θ z)).comp
        ((ω • ContinuousLinearMap.id ℝ ℂ).comp (fderiv ℝ (polarChart θ) z))) z :=
      hψ₂.comp z (mulω.comp z hΛ)
    refine ⟨smooth₁, smooth₂, ?_, ?_⟩
    · rw [d₁.fderiv]
      intro v v' equal
      change Lψ (polarChart θ z) (fderiv ℝ (polarChart θ) z v) =
        Lψ (polarChart θ z) (fderiv ℝ (polarChart θ) z v') at equal
      exact injΛ (injectiveOf _ closeψ₁ equal)
    · rw [d₂.fderiv]
      intro v v' equal
      change Lψ (ω * polarChart θ z) (ω • fderiv ℝ (polarChart θ) z v) =
        Lψ (ω * polarChart θ z) (ω • fderiv ℝ (polarChart θ) z v') at equal
      have step := injectiveOf _ closeψ₂ equal
      rw [smul_eq_mul, smul_eq_mul] at step
      exact injΛ (mul_left_cancel₀ ω0 step)
  have stripSub : ∀ z ∈ {z : ℂ | 0 < z.re ∧ z.re < t₁ ∧ |z.im| < Real.pi},
      polarChart θ z ∈ closedBall (0:ℂ) r :=
    fun z hz => ball_subset_closedBall (stripFacts z hz.1 hz.2.1).1
  have inj₁ : InjOn τ₁ {z : ℂ | 0 < z.re ∧ z.re < t₁ ∧ |z.im| < Real.pi} := by
    intro z hz z' hz' equal
    have e1 : polarChart θ z = polarChart θ z' := ψinj (stripSub z hz) (stripSub z' hz') equal
    exact polarChart_injOn θ ⟨hz.1, hz.2.2⟩ ⟨hz'.1, hz'.2.2⟩ e1
  have inj₂ : InjOn τ₂ {z : ℂ | 0 < z.re ∧ z.re < t₁ ∧ |z.im| < Real.pi} := by
    intro z hz z' hz' equal
    have e1 : ω * polarChart θ z = ω * polarChart θ z' :=
      ψinj (ωmem _ (stripSub z hz)) (ωmem _ (stripSub z' hz')) equal
    exact polarChart_injOn θ ⟨hz.1, hz.2.2⟩ ⟨hz'.1, hz'.2.2⟩ (mul_left_cancel₀ ω0 e1)
  have distBound : ∀ z : ℂ, 0 < z.re → z.re < t₁ →
      dist (τ₁ z) z₀ ≤ 2 * z.re ∧ dist (τ₂ z) z₀ ≤ 2 * z.re := by
    intro z pos lt
    obtain ⟨Λball, -, Λnorm, -⟩ := stripFacts z pos lt
    have b1 := ψnear _ (ball_subset_closedBall Λball)
    have b2 := ψnear _ (ωmem _ (ball_subset_closedBall Λball))
    rw [Λnorm] at b1
    rw [norm_mul, ωnorm, one_mul, Λnorm] at b2
    constructor
    · rw [dist_eq_norm]
      exact b1
    · rw [dist_eq_norm]
      exact b2
  have arcSmooth : ∀ s ∈ Ioo (0:ℝ) t₁,
      ContDiffAt ℝ (⊤ : ℕ∞) γ s ∧ ContDiffAt ℝ (⊤ : ℕ∞) γ' s := by
    intro s hs
    obtain ⟨c₁, c₂, -, -⟩ := charts s (by simpa using hs.1) (by simpa using hs.2)
    have e₁ : γ = fun x : ℝ => τ₁ x := funext fun x => (onReal x).1.symm
    have e₂ : γ' = fun x : ℝ => τ₂ x := funext fun x => (onReal x).2.symm
    rw [e₁, e₂]
    exact ⟨ContDiffAt.comp (g := τ₁) (f := fun x : ℝ => (x : ℂ)) s c₁
        contDiff_complex_ofReal.contDiffAt,
      ContDiffAt.comp (g := τ₂) (f := fun x : ℝ => (x : ℂ)) s c₂
        contDiff_complex_ofReal.contDiffAt⟩
  exact ⟨t₁pos, γcont, γ'cont, γstart, γ'start, injγ, injγ', apart, double, shrink, arcSmooth,
    transverse, onReal, charts, inj₁, inj₂, distBound⟩

/-- **Smooth double arcs, transversality, and straightening charts at a true branch point.** -/
theorem true_branch_double_arc_charts {X : ℂ → Fin 3 → ℝ} {z₀ : ℂ}
    (harmonic : ∀ᶠ z in 𝓝 z₀, ∀ j, HarmonicAt (fun w => X w j) z)
    {m : ℕ} {Ψ : ℂ → Fin 3 → ℂ} (anΨ : AnalyticAt ℂ Ψ z₀) (Ψ0 : Ψ z₀ ≠ 0)
    (nullΨ : ComplexNull (Ψ z₀))
    (fac : ∀ᶠ z in 𝓝 z₀, immersionComplexCoefficient X z = (z - z₀) ^ m • Ψ z)
    {k : ℕ} {g : ℂ → ℂ} (ang : AnalyticAt ℂ g z₀) (g0 : g z₀ ≠ 0)
    (facν : ∀ᶠ z in 𝓝 z₀, ∑ j, (nullFrameNormal (Ψ z₀) j : ℂ) * Ψ z j = (z - z₀) ^ k * g z)
    (htrue : ¬ (m + 1) ∣ (m + k + 1)) :
    ∃ (t₁ : ℝ) (γ γ' : ℝ → ℂ) (τ₁ τ₂ : ℂ → ℂ), OssermanArcDatum X z₀ t₁ γ γ' τ₁ τ₂ := by
  obtain ⟨r, ψ, Lψ, ω, t₁, θ, -, t₁pos, t₁r, ωpow, ω1, ωnorm, ψ0, ψcont, ψinj, ψnear, ψderiv,
    ψsmooth, Xsmooth, projection, θcont, θprop⟩ :=
    true_branch_arc_data harmonic anΨ Ψ0 nullΨ fac ang g0 facν htrue
  exact ⟨t₁, _, _, _, _, osserman_arc_datum_of_zero_arc Ψ0 nullΨ ωpow ω1 ωnorm ψ0 ψcont ψinj
    ψnear ψderiv ψsmooth Xsmooth projection t₁pos t₁r θcont θprop⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.polarChart_fderiv_injective
#print axioms TwoAxisHelicoid.polarChart_injOn
#print axioms TwoAxisHelicoid.zero_arc_contDiffAt
#print axioms TwoAxisHelicoid.zero_arc_smooth_of_root_data
#print axioms TwoAxisHelicoid.true_branch_double_arc_smooth
#print axioms TwoAxisHelicoid.osserman_arc_datum_of_zero_arc
#print axioms TwoAxisHelicoid.true_branch_double_arc_charts
