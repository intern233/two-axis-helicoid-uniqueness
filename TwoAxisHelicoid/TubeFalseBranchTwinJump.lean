import TwoAxisHelicoid.PlaneOrientationJacobian

/-!
# False branch points, part 1: a projected boundary loop that winds once

This is the corrected *jump lemma* of branch-point-study §4.4. The study's version
("for an immersed closed curve choose `e` off the convex-hull edge directions") is false:
for the doubly covered circle `θ ↦ e^{2iθ}` every direction has two maximizers and every
winding number is `0` or `2`. Following the skeptic's repair, the direction `e` is chosen
*in space first*, so that `⟨γ, e⟩` has a unique maximizer, and only then is the plane of
projection chosen.

* `tube_twin_crossing_degree`: a nonvanishing loop in `ℂ` that meets the positive real axis
  exactly once (mod `1`), crossing it from below to above, has degree `1`.
* `tube_twin_jump_degree` (**corrected planar jump lemma**): let `c` be a continuous loop
  whose real part has a *unique* maximizer `x₁` (mod `1`) and with `c'(x₁) = b i`, `b > 0`.
  Then every point of a small ball around `c(x₁) - ε` lies off `c` and has winding number `1`.
  Only the derivative at the maximizer is used; no global immersion of `c` is needed.
* `tube_twin_space_projection` (**corrected choice of directions**): for an embedded loop `γ`
  in `ℝ³` with nonvanishing derivative, put `e = p - a`, where `p = γ(x₁)` is a point of `γ`
  farthest from `a = γ(0)`. Then `⟨γ, e⟩` is maximized exactly at `x₁`, and `f = γ'(x₁)` is
  orthogonal to `e`. The projection `Π x = ⟨x, e⟩ + i ⟨x, f⟩` (along `v = e × f`) gives a loop
  `Π ∘ γ` with a unique maximizer of the real part and `(Π∘γ)'(x₁) = |f|² i`. So a whole ball
  of points has winding number `1` about `Π ∘ γ`.

Unlike the skeptic's sketch (almost every `e`, plus a finite exclusion of great circles
contained in the tangent indicatrix), no measure theory is needed: the farthest-point direction
always works, and `v` only has to avoid the single tangent `γ'(x₁)`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Metric Filter Topology
open scoped Topology

/-! ### Directions on the unit circle -/

theorem tube_twin_orientationRay_coe (t : ℝ) :
    orientationRay (t : OrientationCircle) = Complex.exp ((2 * Real.pi * t : ℝ) * I) := by
  simp [orientationRay, orientationCircleHomeomorph, AddCircle.homeomorphCircle_apply,
    AddCircle.toCircle_apply_mk, Circle.coe_exp]

theorem tube_twin_orientationRay_zero : orientationRay 0 = 1 := by
  simp [orientationRay, orientationCircleHomeomorph, AddCircle.homeomorphCircle_apply]

theorem tube_twin_coe_add_int (x : ℝ) (k : ℤ) :
    (((x + k : ℝ)) : OrientationCircle) = (x : OrientationCircle) := by
  rw [AddCircle.coe_add, orientationCircle_int_zero, add_zero]

/-- A nonzero complex number has direction `0` exactly on the positive real axis. -/
theorem tube_twin_direction_eq_zero_iff {z : ℂ} (hz : z ≠ 0) :
    planeOrientationDirection z = 0 ↔ z.im = 0 ∧ 0 < z.re := by
  constructor
  · intro h
    have e := orientationRay_direction hz
    rw [h, tube_twin_orientationRay_zero] at e
    have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hz' : z = ((‖z‖ : ℝ) : ℂ) := by
      have := congrArg (fun w : ℂ => (‖z‖ : ℝ) • w) e
      simp only [smul_smul, mul_inv_cancel₀ hn.ne', one_smul] at this
      rw [Complex.real_smul, mul_one] at this
      exact this.symm
    refine ⟨?_, ?_⟩
    · rw [hz']; simp
    · rw [hz']; simpa using hn
  · rintro ⟨him, hre⟩
    have hz' : z = z.re • orientationRay 0 := by
      rw [tube_twin_orientationRay_zero, Complex.real_smul, mul_one]
      exact Complex.ext (by simp) (by simp [him])
    rw [hz', planeOrientationDirection_scaled_ray hre]

/-- The imaginary part of a nonzero number in terms of a real lift of its direction. -/
theorem tube_twin_direction_im {z : ℂ} (hz : z ≠ 0) {t : ℝ}
    (ht : (t : OrientationCircle) = planeOrientationDirection z) :
    z.im = ‖z‖ * Real.sin (2 * Real.pi * t) := by
  have e := orientationRay_direction hz
  rw [← ht, tube_twin_orientationRay_coe] at e
  have him := congrArg Complex.im e
  rw [Complex.exp_ofReal_mul_I_im] at him
  simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero] at him
  rw [him, ← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz), one_mul]

/-- A real lift of a direction is an integer exactly over the positive real axis. -/
theorem tube_twin_lift_int_iff {z : ℂ} (hz : z ≠ 0) {t : ℝ}
    (ht : (t : OrientationCircle) = planeOrientationDirection z) :
    (∃ k : ℤ, t = k) ↔ z.im = 0 ∧ 0 < z.re := by
  rw [← tube_twin_direction_eq_zero_iff hz, ← ht, AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨k, rfl⟩; exact ⟨k, by simp⟩
  · rintro ⟨k, hk⟩; exact ⟨k, by simpa using hk.symm⟩

/-- Sign of `sin (2π s)` near an integer. -/
theorem tube_twin_sin_pos_near_int {s : ℝ} {k : ℤ} (hs : |s - k| < 1 / 2)
    (pos : 0 < Real.sin (2 * Real.pi * s)) : (k : ℝ) < s := by
  by_contra hle
  push Not at hle
  have hsin : Real.sin (2 * Real.pi * s) = Real.sin (2 * Real.pi * (s - k)) := by
    have := Real.sin_add_int_mul_two_pi (2 * Real.pi * (s - k)) k
    rw [← this]
    congr 1
    ring
  rcases hle.lt_or_eq with hlt | heq
  · have hneg : Real.sin (2 * Real.pi * (s - k)) < 0 := by
      apply Real.sin_neg_of_neg_of_neg_pi_lt
      · have : s - k < 0 := by linarith
        nlinarith [Real.pi_pos]
      · have : -(1 / 2) < s - k := (abs_lt.mp hs).1
        nlinarith [Real.pi_pos]
    linarith
  · rw [hsin, heq, sub_self, mul_zero, Real.sin_zero] at pos
    exact lt_irrefl _ pos

theorem tube_twin_sin_neg_near_int {s : ℝ} {k : ℤ} (hs : |s - k| < 1 / 2)
    (neg : Real.sin (2 * Real.pi * s) < 0) : s < k := by
  by_contra hle
  push Not at hle
  have hsin : Real.sin (2 * Real.pi * s) = Real.sin (2 * Real.pi * (s - k)) := by
    have := Real.sin_add_int_mul_two_pi (2 * Real.pi * (s - k)) k
    rw [← this]
    congr 1
    ring
  rcases hle.lt_or_eq with hlt | heq
  · have hpos : 0 < Real.sin (2 * Real.pi * (s - k)) := by
      apply Real.sin_pos_of_pos_of_lt_pi
      · have : 0 < s - k := by linarith
        positivity
      · have : s - k < 1 / 2 := (abs_lt.mp hs).2
        nlinarith [Real.pi_pos]
    linarith
  · rw [hsin, ← heq, sub_self, mul_zero, Real.sin_zero] at neg
    exact lt_irrefl _ neg

/-! ### One crossing of the positive real axis -/

/-- **Single crossing.** A nonvanishing loop which meets the positive real axis only at
`x₀ + ℤ`, passing there from the lower to the upper half-plane, has degree `1`. -/
theorem tube_twin_crossing_degree {g : OrientationCircle → ℂ} (cont : Continuous g)
    (nz : ∀ a, g a ≠ 0) {x₀ δ : ℝ} (δpos : 0 < δ) (δle : δ ≤ 1 / 2)
    (start : (g x₀).im = 0 ∧ 0 < (g x₀).re)
    (cross : ∀ x : ℝ, (g x).im = 0 → 0 < (g x).re → ∃ k : ℤ, x = x₀ + k)
    (up : ∀ x ∈ Ioo x₀ (x₀ + δ), 0 < (g x).im)
    (down : ∀ x ∈ Ioo (x₀ - δ) x₀, (g x).im < 0) :
    HasOrientationCircleDegree (fun a => planeOrientationDirection (g a)) 1 := by
  have hc : Continuous (fun a => planeOrientationDirection (g a)) :=
    continuous_iff_continuousAt.mpr fun a =>
      (planeOrientationDirection_continuousAt (nz a)).comp cont.continuousAt
  obtain ⟨n, F, Fc, Fl, Fn⟩ := orientationCircle_degree_exists hc
  suffices hn : n = 1 by
    subst hn
    exact ⟨F, Fc, Fl, Fn⟩
  have lift (x : ℝ) : (F x : OrientationCircle) = planeOrientationDirection (g x) := Fl x
  have intIff (x : ℝ) : (∃ k : ℤ, F x = k) ↔ (g x).im = 0 ∧ 0 < (g x).re :=
    tube_twin_lift_int_iff (nz _) (lift x)
  have imEq (x : ℝ) : (g x).im = ‖g x‖ * Real.sin (2 * Real.pi * F x) :=
    tube_twin_direction_im (nz _) (lift x)
  have normPos (x : ℝ) : 0 < ‖g x‖ := norm_pos_iff.mpr (nz _)
  obtain ⟨k₀, hk₀⟩ := (intIff x₀).mpr start
  -- no integer values strictly between `x₀` and `x₀ + 1`
  have noInt : ∀ x : ℝ, x₀ < x → x < x₀ + 1 → ∀ k : ℤ, F x ≠ k := by
    intro x h1 h2 k hk
    obtain ⟨j, hj⟩ := cross x ((intIff x).mp ⟨k, hk⟩).1 ((intIff x).mp ⟨k, hk⟩).2
    have hj1 : (0 : ℝ) < j := by linarith
    have hj2 : (j : ℝ) < 1 := by linarith
    have : (0 : ℤ) < j := by exact_mod_cast hj1
    have : j < (1 : ℤ) := by exact_mod_cast hj2
    omega
  -- continuity at `x₀` and `x₀ + 1`
  obtain ⟨η₁, η₁pos, hη₁⟩ := Metric.continuousAt_iff.mp (Fc.continuousAt (x := x₀)) (1 / 2)
    (by norm_num)
  obtain ⟨η₂, η₂pos, hη₂⟩ := Metric.continuousAt_iff.mp (Fc.continuousAt (x := x₀ + 1)) (1 / 2)
    (by norm_num)
  set ε₁ := min η₁ δ with hε₁
  set ε₂ := min η₂ δ with hε₂
  have ε₁pos : 0 < ε₁ := lt_min η₁pos δpos
  have ε₂pos : 0 < ε₂ := lt_min η₂pos δpos
  set a := x₀ + ε₁ / 2 with ha
  set b := x₀ + 1 - ε₂ / 2 with hb
  have ε₁δ : ε₁ ≤ δ := min_le_right _ _
  have ε₂δ : ε₂ ≤ δ := min_le_right _ _
  have hab : a ≤ b := by rw [ha, hb]; linarith
  -- the lift just after `x₀`
  have Fa : (k₀ : ℝ) < F a ∧ F a < k₀ + 1 / 2 := by
    have hd : dist a x₀ < η₁ := by
      rw [Real.dist_eq, ha, add_sub_cancel_left, abs_of_pos (by positivity)]
      have := min_le_left η₁ δ
      linarith
    have hclose := hη₁ hd
    rw [Real.dist_eq, hk₀] at hclose
    have him : 0 < (g a).im := up a ⟨by rw [ha]; linarith, by rw [ha]; linarith⟩
    rw [imEq] at him
    have hsin : 0 < Real.sin (2 * Real.pi * F a) := pos_of_mul_pos_right him (normPos a).le
    exact ⟨tube_twin_sin_pos_near_int hclose hsin, by linarith [(abs_lt.mp hclose).2]⟩
  -- the lift just before `x₀ + 1`
  have Fb : (k₀ : ℝ) + n - 1 / 2 < F b ∧ F b < k₀ + n := by
    have hd : dist b (x₀ + 1) < η₂ := by
      rw [Real.dist_eq, hb, show x₀ + 1 - ε₂ / 2 - (x₀ + 1) = -(ε₂ / 2) by ring, abs_neg,
        abs_of_pos (by positivity)]
      have := min_le_left η₂ δ
      linarith
    have hclose := hη₂ hd
    have hF1 : F (x₀ + 1) = (k₀ + n : ℤ) := by rw [Fn, hk₀]; push_cast; ring
    rw [Real.dist_eq, hF1] at hclose
    have hgb : g (b : OrientationCircle) = g ((b - 1 : ℝ) : OrientationCircle) := by
      congr 1
      have := tube_twin_coe_add_int (b - 1) 1
      rw [← this]
      congr 1
      push_cast
      ring
    have him : (g b).im < 0 := by
      rw [hgb]
      exact down (b - 1) ⟨by rw [hb]; linarith, by rw [hb]; linarith⟩
    rw [imEq] at him
    have hsin : Real.sin (2 * Real.pi * F b) < 0 := by
      by_contra hge
      push Not at hge
      have := mul_nonneg (normPos b).le hge
      linarith
    have h1 := tube_twin_sin_neg_near_int hclose hsin
    have h2 := (abs_lt.mp hclose).1
    push_cast at h1 h2
    constructor <;> linarith
  have Fcont : ContinuousOn F (Icc a b) := Fc.continuousOn
  have inside : ∀ x ∈ Icc a b, x₀ < x ∧ x < x₀ + 1 := fun x hx =>
    ⟨by have := hx.1; rw [ha] at this; linarith, by have := hx.2; rw [hb] at this; linarith⟩
  have notTwo : ¬ (2 ≤ n) := by
    intro h2
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast h2
    have hmem : ((k₀ + 1 : ℤ) : ℝ) ∈ Icc (F a) (F b) := by
      push_cast
      constructor <;> linarith [Fa.2, Fb.1]
    obtain ⟨x, hx, hFx⟩ := intermediate_value_Icc hab Fcont hmem
    exact noInt x (inside x hx).1 (inside x hx).2 (k₀ + 1) hFx
  have notZero : ¬ (n ≤ 0) := by
    intro h0
    have hn0 : (n : ℝ) ≤ 0 := by exact_mod_cast h0
    have hmem : ((k₀ : ℤ) : ℝ) ∈ Icc (F b) (F a) := by
      constructor <;> linarith [Fa.1, Fb.2]
    obtain ⟨x, hx, hFx⟩ := intermediate_value_Icc' hab Fcont hmem
    exact noInt x (inside x hx).1 (inside x hx).2 k₀ hFx
  omega

/-! ### The corrected planar jump lemma -/

/-- **Corrected jump lemma (planar).** Let `c` be a continuous loop whose real part has a
unique maximizer `x₁` modulo `1`, with `c'(x₁) = b i` for some `b > 0`. Then some ball of
points lies off `c` and has winding number `1` about `c`. -/
theorem tube_twin_jump_degree {c : OrientationCircle → ℂ} (cont : Continuous c) {x₁ : ℝ}
    (top : ∀ x : ℝ, (c x).re ≤ (c x₁).re)
    (unique : ∀ x : ℝ, (c x).re = (c x₁).re → ∃ k : ℤ, x = x₁ + k)
    {b : ℝ} (hb : 0 < b) (deriv : HasDerivAt (fun x : ℝ => c x) ((b : ℂ) * I) x₁) :
    ∃ q : ℂ, ∃ ρ > 0, ∀ w ∈ ball q ρ, (∀ a, c a ≠ w) ∧
      HasOrientationCircleDegree (fun a => planeOrientationDirection (c a - w)) 1 := by
  -- the linear approximation at `x₁`
  obtain ⟨δ₀, δ₀pos, hδ₀⟩ := Metric.eventually_nhds_iff.mp
    (deriv.isLittleO.def (show (0:ℝ) < b / 2 by positivity))
  set δ := min δ₀ (1 / 4) with hδ
  have δpos : 0 < δ := lt_min δ₀pos (by norm_num)
  have δle : δ ≤ 1 / 4 := min_le_right _ _
  have imSign : ∀ x : ℝ, |x - x₁| < δ →
      (b / 2) * (x - x₁) ≤ (c x - c x₁).im ∧ (c x - c x₁).im ≤ (3 * b / 2) * (x - x₁) ∨
      (3 * b / 2) * (x - x₁) ≤ (c x - c x₁).im ∧ (c x - c x₁).im ≤ (b / 2) * (x - x₁) := by
    intro x hx
    have hd : dist x x₁ < δ₀ := by
      rw [Real.dist_eq]; exact hx.trans_le (min_le_left _ _)
    have hbound := hδ₀ hd
    have him : |(c x - c x₁).im - (x - x₁) * b| ≤ (b / 2) * |x - x₁| := by
      have h1 : (c (x : OrientationCircle) - c (x₁ : OrientationCircle) -
          (x - x₁) • ((b : ℂ) * I)).im = (c x - c x₁).im - (x - x₁) * b := by
        rw [Complex.sub_im, Complex.real_smul]
        simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im]
        ring
      rw [← h1]
      refine (Complex.abs_im_le_norm _).trans ?_
      simpa [Real.norm_eq_abs] using hbound
    rcases le_total 0 (x - x₁) with h | h
    · left
      rw [abs_of_nonneg h] at him
      constructor <;> nlinarith [abs_le.mp him]
    · right
      rw [abs_of_nonpos h] at him
      constructor <;> nlinarith [abs_le.mp him]
  -- the far part of the loop stays strictly to the left
  have Kcompact : IsCompact (Icc (x₁ + δ / 2) (x₁ + 1 - δ / 2)) := isCompact_Icc
  have Knonempty : (Icc (x₁ + δ / 2) (x₁ + 1 - δ / 2)).Nonempty :=
    nonempty_Icc.mpr (by linarith)
  have recont : Continuous (fun x : ℝ => (c x).re) :=
    Complex.continuous_re.comp (cont.comp (AddCircle.continuous_mk' 1))
  obtain ⟨xs, xsK, xsmax⟩ := Kcompact.exists_isMaxOn Knonempty recont.continuousOn
  have κpos : (c xs).re < (c x₁).re := by
    rcases (top xs).lt_or_eq with h | h
    · exact h
    · obtain ⟨k, hk⟩ := unique xs h
      have h1 : (0 : ℝ) < k := by have := xsK.1; rw [hk] at this; linarith
      have h2 : (k : ℝ) < 1 := by have := xsK.2; rw [hk] at this; linarith
      have : (0 : ℤ) < k := by exact_mod_cast h1
      have : k < (1 : ℤ) := by exact_mod_cast h2
      omega
  set κ := (c x₁).re - (c xs).re with hκ
  have κpos' : 0 < κ := by rw [hκ]; linarith
  set ε := κ / 2 with hε
  have εpos : 0 < ε := by positivity
  set q := c x₁ - (ε : ℂ) with hq
  set g := fun a => c a - q with hg
  have gx (x : ℝ) : g x = c x - c x₁ + ε := by simp only [hg, hq]; ring
  -- reduction of a real parameter to a fundamental window
  have window : ∀ x : ℝ, ∃ x' : ℝ, (x' : OrientationCircle) = (x : OrientationCircle) ∧
      x₁ - δ / 2 ≤ x' ∧ x' < x₁ + 1 - δ / 2 ∧ ∃ k : ℤ, x = x' + k := by
    intro x
    refine ⟨x - ⌊x - (x₁ - δ / 2)⌋, ?_, ?_, ?_, ⌊x - (x₁ - δ / 2)⌋, by ring⟩
    · have := tube_twin_coe_add_int (x - ⌊x - (x₁ - δ / 2)⌋) ⌊x - (x₁ - δ / 2)⌋
      rw [sub_add_cancel] at this
      exact this.symm
    · linarith [Int.floor_le (x - (x₁ - δ / 2))]
    · linarith [Int.lt_floor_add_one (x - (x₁ - δ / 2))]
  -- classification of the window
  have classify : ∀ x' : ℝ, x₁ - δ / 2 ≤ x' → x' < x₁ + 1 - δ / 2 →
      (g x').re < 0 ∨ 0 < (g x').im ∨ (g x').im < 0 ∨ x' = x₁ := by
    intro x' h1 h2
    by_cases far : x₁ + δ / 2 ≤ x'
    · left
      have hle : (c x').re ≤ (c xs).re := xsmax ⟨far, h2.le⟩
      rw [gx]
      simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re]
      rw [hε, hκ] at *
      linarith
    · push Not at far
      have hx : |x' - x₁| < δ := by rw [abs_lt]; constructor <;> linarith
      rcases lt_trichotomy x' x₁ with hlt | heq | hgt
      · right; right; left
        rw [gx]
        simp only [Complex.add_im, Complex.ofReal_im, add_zero]
        rcases imSign x' hx with ⟨_, h⟩ | ⟨_, h⟩ <;> nlinarith
      · right; right; right; exact heq
      · right; left
        rw [gx]
        simp only [Complex.add_im, Complex.ofReal_im, add_zero]
        rcases imSign x' hx with ⟨h, _⟩ | ⟨h, _⟩ <;> nlinarith
  have gx₁ : g x₁ = ε := by rw [gx]; ring
  have nz : ∀ a, g a ≠ 0 := by
    intro a
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective a
    obtain ⟨x', hx', h1, h2, -⟩ := window x
    rw [← hx']
    intro h0
    rcases classify x' h1 h2 with h | h | h | h
    · rw [h0] at h; simp at h
    · rw [h0] at h; simp at h
    · rw [h0] at h; simp at h
    · rw [h, gx₁] at h0
      exact εpos.ne' (by exact_mod_cast h0)
  have crossing : HasOrientationCircleDegree (fun a => planeOrientationDirection (g a)) 1 := by
    refine tube_twin_crossing_degree (x₀ := x₁) (δ := δ / 2) (continuous_sub_right q |>.comp cont)
      nz (by positivity) (by linarith) ?_ ?_ ?_ ?_
    · rw [gx₁]; exact ⟨by simp, by simpa using εpos⟩
    · intro x him hre
      obtain ⟨x', hx', h1, h2, k, hk⟩ := window x
      rw [← hx'] at him hre
      rcases classify x' h1 h2 with h | h | h | h
      · linarith
      · rw [him] at h; exact absurd h (lt_irrefl _)
      · rw [him] at h; exact absurd h (lt_irrefl _)
      · exact ⟨k, by rw [hk, h]⟩
    · intro x hx
      have hx' : |x - x₁| < δ := by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2]
      rw [gx]
      simp only [Complex.add_im, Complex.ofReal_im, add_zero]
      rcases imSign x hx' with ⟨h, _⟩ | ⟨h, _⟩ <;> nlinarith [hx.1]
    · intro x hx
      have hx' : |x - x₁| < δ := by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2]
      rw [gx]
      simp only [Complex.add_im, Complex.ofReal_im, add_zero]
      rcases imSign x hx' with ⟨_, h⟩ | ⟨_, h⟩ <;> nlinarith [hx.2]
  -- the distance from `q` to the loop
  have gcont : Continuous fun a => ‖g a‖ := (continuous_sub_right q |>.comp cont).norm
  obtain ⟨a₀, -, hmin⟩ := isCompact_univ.exists_isMinOn univ_nonempty gcont.continuousOn
  refine ⟨q, ‖g a₀‖, norm_pos_iff.mpr (nz a₀), fun w hw => ?_⟩
  have hw' : ‖q - w‖ < ‖g a₀‖ := by rw [← dist_eq_norm, dist_comm]; exact hw
  have close : ∀ a, ‖(c a - w) - g a‖ < ‖g a‖ := by
    intro a
    have : (c a - w) - g a = q - w := by simp only [hg]; ring
    rw [this]
    exact hw'.trans_le (hmin (mem_univ a))
  refine ⟨fun a ha => ?_, circle_degree_small_perturbation
    ((continuous_sub_right w).comp cont) (continuous_sub_right q |>.comp cont) crossing close⟩
  have := close a
  rw [ha, sub_self, zero_sub, norm_neg] at this
  have h2 : ‖g a‖ = ‖w - q‖ := by simp only [hg, ha]
  rw [h2, ← norm_neg, neg_sub] at this
  exact lt_irrefl _ this

/-! ### The corrected choice of directions in space -/

/-- The linear projection `x ↦ ⟨x, e⟩ + i ⟨x, f⟩` of `ℝ³` onto `ℂ`. -/
def tube_twin_projection (e f : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => ((x ⬝ᵥ e : ℝ) : ℂ) + ((x ⬝ᵥ f : ℝ) : ℂ) * I
      map_add' := by
        intro x y
        simp only [add_dotProduct]
        push_cast
        ring
      map_smul' := by
        intro r x
        simp only [smul_dotProduct, smul_eq_mul, RingHom.id_apply, Complex.real_smul]
        push_cast
        ring }

theorem tube_twin_projection_re (e f x : Fin 3 → ℝ) : (tube_twin_projection e f x).re = x ⬝ᵥ e := by
  simp [tube_twin_projection]

theorem tube_twin_projection_im (e f x : Fin 3 → ℝ) : (tube_twin_projection e f x).im = x ⬝ᵥ f := by
  simp [tube_twin_projection]

/-- **Farthest point.** For a point `p` of a set at maximal squared distance from `a`, the
linear function `⟨·, p - a⟩` is maximized on the set exactly at `p`. -/
theorem tube_twin_farthest_point {a p y : Fin 3 → ℝ}
    (far : (y - a) ⬝ᵥ (y - a) ≤ (p - a) ⬝ᵥ (p - a)) :
    y ⬝ᵥ (p - a) ≤ p ⬝ᵥ (p - a) ∧ (y ⬝ᵥ (p - a) = p ⬝ᵥ (p - a) → y = p) := by
  have expand : (y - p) ⬝ᵥ (y - p) = (y - a) ⬝ᵥ (y - a) - 2 * ((y - a) ⬝ᵥ (p - a)) +
      (p - a) ⬝ᵥ (p - a) := by
    simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm a y, dotProduct_comm p y,
      dotProduct_comm a p]
    ring
  have nonneg : 0 ≤ (y - p) ⬝ᵥ (y - p) :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg ((y - p) i)
  have linear : (y - a) ⬝ᵥ (p - a) = y ⬝ᵥ (p - a) - a ⬝ᵥ (p - a) := sub_dotProduct _ _ _
  have linear' : (p - a) ⬝ᵥ (p - a) = p ⬝ᵥ (p - a) - a ⬝ᵥ (p - a) := sub_dotProduct _ _ _
  refine ⟨by nlinarith, fun heq => ?_⟩
  have zero : (y - p) ⬝ᵥ (y - p) = 0 := le_antisymm (by nlinarith) nonneg
  exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp zero)

/-- **Corrected choice of directions.** For an embedded loop `γ` in `ℝ³` with nonvanishing
derivative there is a linear projection `P : ℝ³ → ℂ` and a ball of points that lie off
`P ∘ γ` and have winding number `1` about it. -/
theorem tube_twin_space_projection {γ : OrientationCircle → Fin 3 → ℝ} (cont : Continuous γ)
    (inj : Function.Injective γ) {γ' : ℝ → Fin 3 → ℝ}
    (deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => γ s) (γ' t) t) (imm : ∀ t : ℝ, γ' t ≠ 0) :
    ∃ (P : (Fin 3 → ℝ) →L[ℝ] ℂ) (q : ℂ) (ρ : ℝ), 0 < ρ ∧ ∀ w ∈ ball q ρ,
      (∀ a, P (γ a) ≠ w) ∧
      HasOrientationCircleDegree (fun a => planeOrientationDirection (P (γ a) - w)) 1 := by
  set a₀ := γ 0 with ha₀
  have qcont : Continuous fun a => (γ a - a₀) ⬝ᵥ (γ a - a₀) := by
    have hs : Continuous fun a => γ a - a₀ := cont.sub continuous_const
    simp only [dotProduct]
    fun_prop
  obtain ⟨as, -, hmax⟩ := isCompact_univ.exists_isMaxOn univ_nonempty qcont.continuousOn
  obtain ⟨x₁, rfl⟩ := QuotientAddGroup.mk_surjective as
  set p := γ (x₁ : OrientationCircle) with hp
  set e := p - a₀ with he
  have farthest : ∀ y, γ y ⬝ᵥ e ≤ p ⬝ᵥ e ∧ (γ y ⬝ᵥ e = p ⬝ᵥ e → γ y = p) :=
    fun y => tube_twin_farthest_point (hmax (mem_univ y))
  set f := γ' x₁ with hf
  set P := tube_twin_projection e f with hP
  -- the tangent at the maximizer is orthogonal to `e`
  have orth : f ⬝ᵥ e = 0 := by
    have hd := (Complex.reCLM.comp P).hasFDerivAt.comp_hasDerivAt x₁ (deriv x₁)
    have hfun : ((Complex.reCLM.comp P) ∘ fun s : ℝ => γ s) = fun s : ℝ => γ s ⬝ᵥ e := by
      funext s
      simp [hP, tube_twin_projection_re]
    have hval : (Complex.reCLM.comp P) (γ' x₁) = f ⬝ᵥ e := by
      simp [hP, tube_twin_projection_re, hf]
    rw [hfun, hval] at hd
    refine IsLocalMax.hasDerivAt_eq_zero (Filter.Eventually.of_forall fun s => ?_) hd
    exact (farthest s).1
  have cP : Continuous fun a => P (γ a) := P.continuous.comp cont
  have hb : 0 < f ⬝ᵥ f := by
    rcases (show 0 ≤ f ⬝ᵥ f from Finset.sum_nonneg fun i _ => mul_self_nonneg (f i)).lt_or_eq
      with h | h
    · exact h
    · exact absurd (dotProduct_self_eq_zero.mp h.symm) (imm x₁)
  obtain ⟨q, ρ, ρpos, hq⟩ := tube_twin_jump_degree (c := fun a => P (γ a)) cP (x₁ := x₁)
    (fun x => by rw [tube_twin_projection_re, tube_twin_projection_re]; exact (farthest x).1)
    (fun x hx => by
      rw [tube_twin_projection_re, tube_twin_projection_re] at hx
      have h1 := inj ((farthest x).2 hx)
      have h2 : ((x - x₁ : ℝ) : OrientationCircle) = 0 := by
        rw [AddCircle.coe_sub, h1, sub_self]
      obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp h2
      exact ⟨k, by simp at hk; linarith⟩)
    hb (by
      have h := P.hasFDerivAt.comp_hasDerivAt x₁ (deriv x₁)
      have hval : P f = ((f ⬝ᵥ f : ℝ) : ℂ) * I := by
        apply Complex.ext
        · simp [hP, tube_twin_projection_re, orth]
        · simp [hP, tube_twin_projection_im]
      rw [← hf, hval] at h
      exact h)
  exact ⟨P, q, ρ, ρpos, hq⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.tube_twin_crossing_degree
#print axioms TwoAxisHelicoid.tube_twin_jump_degree
#print axioms TwoAxisHelicoid.tube_twin_space_projection
