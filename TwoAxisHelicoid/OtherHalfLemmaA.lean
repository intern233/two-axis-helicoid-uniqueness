import TwoAxisHelicoid.HorizontalPlaneComplexGraph
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Band coordinates, ordered sheets, sub-bands, and Lemma A (inner-radius reduction)

Formalizes §1.2 and the band-coordinate framework of §1.3 in `cm3-case-i-and-ii13b.md`:

* `OtherHalfBand`: the open band `B = {r_in < ρ < r_out, φ_a < φ < φ_b, u(ρ, φ + 2π) < t < u(ρ, φ)}`
  associated to a multivalued graph `u` with negative separation `w = u(ρ, φ + 2π) - u(ρ, φ) < 0`.
* `otherHalfBandMap_injOn`, `otherHalfBandSpace_isOpen`, `otherHalfBand_homeomorph`:
  the polar-height map `(ρ, φ, t) ↦ (ρ cos φ, ρ sin φ, t)` is a homeomorphism from the open band
  `B` onto `E₁ \ Σ₁` (`otherHalfBandSpace`).
* `otherHalf_ordered_disjoint_graphs`, `otherHalfSubBand`, `otherHalfSubBand_disjoint`,
  `otherHalfSubBand_cover`: disjoint continuous graphs over the strip are strictly ordered and
  partition `E₁ \ Σ` into open connected pairwise disjoint sub-bands `R₀, …, Rₘ`.
* `otherHalf_lemmaA_inner_radius_reduction` (**Lemma A**): given (a) at `r_in`, if
  `E₁(r_in') ∩ Σ \ Σ₁` is a single component (`r_in ≤ r_in' < r_out`), then so is
  `E₁(r_in) ∩ Σ \ Σ₁` (and opposite orientation transfers across the connected graph).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Function Topology Metric
open scoped Topology

/-! ### 1. Band specification and polar coordinates -/

/-- The polar-height immersion `(ρ, φ, t) ↦ (ρ cos φ, ρ sin φ, t)` into `Fin 3 → ℝ`. -/
def otherHalfBandMap (p : ℝ × ℝ × ℝ) : Fin 3 → ℝ :=
  ![p.1 * Real.cos p.2.1, p.1 * Real.sin p.2.1, p.2.2]

/-- The open parameter strip `(r_in, r_out) × (φ_a, φ_b)` in polar `(ρ, φ)` coordinates. -/
def otherHalfBandStrip (r_in r_out φ_a φ_b : ℝ) : Set (ℝ × ℝ) :=
  Ioo r_in r_out ×ˢ Ioo φ_a φ_b

/-- The open band region in `(ρ, φ, t)` coordinates between consecutive sheets `u(ρ, φ + 2π)` and
`u(ρ, φ)`. -/
def otherHalfBandCoordSet (r_in r_out φ_a φ_b : ℝ) (u : ℝ × ℝ → ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | p.1 ∈ Ioo r_in r_out ∧ p.2.1 ∈ Ioo φ_a φ_b ∧
    u (p.1, p.2.1 + 2 * Real.pi) < p.2.2 ∧ p.2.2 < u (p.1, p.2.1)}

/-- The spatial band `E₁ \ Σ₁` as the image of `otherHalfBandCoordSet` under `otherHalfBandMap`. -/
def otherHalfBandSpace (r_in r_out φ_a φ_b : ℝ) (u : ℝ × ℝ → ℝ) : Set (Fin 3 → ℝ) :=
  otherHalfBandMap '' otherHalfBandCoordSet r_in r_out φ_a φ_b u

/-- The spatial graph of a polar function `g` over the strip `(r_in, r_out) × (φ_a, φ_b)`. -/
def otherHalfStripGraph (r_in r_out φ_a φ_b : ℝ) (g : ℝ × ℝ → ℝ) : Set (Fin 3 → ℝ) :=
  (fun x : ℝ × ℝ => otherHalfBandMap (x.1, x.2, g x)) '' otherHalfBandStrip r_in r_out φ_a φ_b

/-- Standing hypotheses for a multivalued-graph band with strictly negative separation `w < 0`. -/
structure OtherHalfBand (r_in r_out φ_a φ_b : ℝ) (u : ℝ × ℝ → ℝ) : Prop where
  r_in_pos : 0 < r_in
  radii : r_in < r_out
  angles : φ_a < φ_b
  continuousU : ContinuousOn u (Icc r_in r_out ×ˢ Icc φ_a (φ_b + 2 * Real.pi))
  strictSep : ∀ ρ ∈ Icc r_in r_out, ∀ φ ∈ Icc φ_a φ_b, u (ρ, φ + 2 * Real.pi) < u (ρ, φ)

theorem otherHalfBandMap_continuous : Continuous otherHalfBandMap := by
  unfold otherHalfBandMap
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_fst.mul (Real.continuous_cos.comp (continuous_fst.comp continuous_snd))
  · exact continuous_fst.mul (Real.continuous_sin.comp (continuous_fst.comp continuous_snd))
  · exact continuous_snd.comp continuous_snd

theorem spatialGraphProjection_otherHalfBandMap (p : ℝ × ℝ × ℝ) :
    spatialGraphProjection 0 1 (otherHalfBandMap p) =
      (p.1 : ℂ) * Complex.exp ((p.2.1 : ℂ) * Complex.I) := by
  apply Complex.ext
  · simp [spatialGraphProjection, otherHalfBandMap, Complex.mul_re,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  · simp [spatialGraphProjection, otherHalfBandMap, Complex.mul_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

theorem norm_spatialGraphProjection_otherHalfBandMap {p : ℝ × ℝ × ℝ} (hρ : 0 ≤ p.1) :
    ‖spatialGraphProjection 0 1 (otherHalfBandMap p)‖ = p.1 := by
  rw [spatialGraphProjection_otherHalfBandMap, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hρ, Complex.norm_exp_ofReal_mul_I, mul_one]

theorem otherHalfBandMap_height (p : ℝ × ℝ × ℝ) : otherHalfBandMap p 2 = p.2.2 := rfl

theorem otherHalfBandStrip_isOpen (r_in r_out φ_a φ_b : ℝ) :
    IsOpen (otherHalfBandStrip r_in r_out φ_a φ_b) :=
  isOpen_Ioo.prod isOpen_Ioo

theorem otherHalfBandStrip_isConnected {r_in r_out φ_a φ_b : ℝ}
    (hr : r_in < r_out) (hφ : φ_a < φ_b) :
    IsConnected (otherHalfBandStrip r_in r_out φ_a φ_b) :=
  (isConnected_Ioo hr).prod (isConnected_Ioo hφ)

/-- Iterated strict decrease of `u(ρ, φ + 2π k)` in `k : ℕ` (from `w < 0`). -/
theorem OtherHalfBand.u_strictAnti_turns {r_in r_out φ_a φ_b : ℝ} {u : ℝ × ℝ → ℝ}
    (hB : OtherHalfBand r_in r_out φ_a φ_b u) {ρ : ℝ} (hρ : ρ ∈ Icc r_in r_out)
    {φ : ℝ} (hφa : φ_a ≤ φ) {k : ℕ} (hk : 1 ≤ k)
    (hφb : φ + 2 * ((k - 1 : ℕ) : ℝ) * Real.pi ≤ φ_b) :
    u (ρ, φ + 2 * (k : ℝ) * Real.pi) < u (ρ, φ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero =>
    simp only [Nat.cast_one, mul_one, zero_add, Nat.sub_self, Nat.cast_zero, mul_zero,
      zero_mul, add_zero] at hφb ⊢
    exact hB.strictSep ρ hρ φ ⟨hφa, hφb⟩
  | succ m ih =>
    have hprev : φ + 2 * ((m : ℕ) : ℝ) * Real.pi ≤ φ_b := by
      have hcast : ((m + 1 + 1 - 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by
        have : m + 1 + 1 - 1 = m + 1 := by omega
        rw [this]
        push_cast
        ring
      rw [hcast] at hφb
      nlinarith [Real.pi_pos]
    have h1 : u (ρ, φ + 2 * ((m + 1 : ℕ) : ℝ) * Real.pi) < u (ρ, φ) :=
      ih (by omega) (by simpa using hprev)
    have hmid_in : φ + 2 * ((m + 1 : ℕ) : ℝ) * Real.pi ∈ Icc φ_a φ_b := by
      constructor
      · have : (0 : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) * Real.pi := by positivity
        linarith
      · have hcast : ((m + 1 + 1 - 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) := by
          congr 1
        rwa [hcast] at hφb
    have h2 := hB.strictSep ρ hρ (φ + 2 * ((m + 1 : ℕ) : ℝ) * Real.pi) hmid_in
    have heq : φ + 2 * ((m + 1 : ℕ) : ℝ) * Real.pi + 2 * Real.pi =
        φ + 2 * ((m + 1 + 1 : ℕ) : ℝ) * Real.pi := by
      push_cast; ring
    rw [heq] at h2
    exact h2.trans h1

/-- Weak iterated decrease of `u(ρ, φ + 2π k)` for `k : ℕ` (including `k = 0`). -/
theorem OtherHalfBand.u_antitone_turns {r_in r_out φ_a φ_b : ℝ} {u : ℝ × ℝ → ℝ}
    (hB : OtherHalfBand r_in r_out φ_a φ_b u) {ρ : ℝ} (hρ : ρ ∈ Icc r_in r_out)
    {φ : ℝ} (hφa : φ_a ≤ φ) {k : ℕ}
    (hφb : ∀ j < k, φ + 2 * (j : ℝ) * Real.pi ≤ φ_b) :
    u (ρ, φ + 2 * (k : ℝ) * Real.pi) ≤ u (ρ, φ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · exact (hB.u_strictAnti_turns hρ hφa hk (hφb (k - 1) (by omega))).le

/-- Two equal points of `otherHalfBandMap` with positive radius have equal radius, equal height,
and angles differing by an integer multiple of `2π`. -/
theorem otherHalfBandMap_eq_iff {p q : ℝ × ℝ × ℝ} (hp : 0 < p.1) (hq : 0 < q.1) :
    otherHalfBandMap p = otherHalfBandMap q ↔
      p.1 = q.1 ∧ p.2.2 = q.2.2 ∧ ∃ k : ℤ, q.2.1 = p.2.1 + k * (2 * Real.pi) := by
  constructor
  · intro heq
    have hproj := congrArg (spatialGraphProjection 0 1) heq
    have hr : p.1 = q.1 := by
      have := congrArg norm hproj
      rwa [norm_spatialGraphProjection_otherHalfBandMap hp.le,
        norm_spatialGraphProjection_otherHalfBandMap hq.le] at this
    have ht : p.2.2 = q.2.2 := congrFun heq 2
    rw [spatialGraphProjection_otherHalfBandMap, spatialGraphProjection_otherHalfBandMap, hr] at hproj
    have hqne : (q.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
    have hexp : Complex.exp ((p.2.1 : ℂ) * Complex.I) = Complex.exp ((q.2.1 : ℂ) * Complex.I) :=
      mul_left_cancel₀ hqne hproj
    rw [Complex.exp_eq_exp_iff_exists_int] at hexp
    obtain ⟨n, hn⟩ := hexp
    refine ⟨hr, ht, -n, ?_⟩
    have hI : ((p.2.1 : ℂ) - (q.2.1 : ℂ)) * Complex.I = (n : ℂ) * (2 * Real.pi * Complex.I) := by
      linear_combination hn
    have hcancel : (p.2.1 : ℂ) - (q.2.1 : ℂ) = (n : ℂ) * (2 * Real.pi) := by
      apply mul_right_cancel₀ Complex.I_ne_zero
      simpa [mul_assoc] using hI
    have hre := congrArg Complex.re hcancel
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.intCast_re,
      Complex.ofReal_im, Complex.intCast_im, mul_zero, sub_zero, Complex.re_ofNat] at hre
    push_cast
    linarith
  · rintro ⟨hr, ht, k, hφ⟩
    ext i
    fin_cases i
    · change p.1 * Real.cos p.2.1 = q.1 * Real.cos q.2.1
      rw [hr, hφ, Real.cos_add_int_mul_two_pi]
    · change p.1 * Real.sin p.2.1 = q.1 * Real.sin q.2.1
      rw [hr, hφ, Real.sin_add_int_mul_two_pi]
    · exact ht

/-- `otherHalfBandMap` is injective on the open band `otherHalfBandCoordSet`. -/
theorem OtherHalfBand.map_injOn {r_in r_out φ_a φ_b : ℝ} {u : ℝ × ℝ → ℝ}
    (hB : OtherHalfBand r_in r_out φ_a φ_b u) :
    InjOn otherHalfBandMap (otherHalfBandCoordSet r_in r_out φ_a φ_b u) := by
  intro p hp q hq heq
  have hp_pos : 0 < p.1 := hB.r_in_pos.trans hp.1.1
  have hq_pos : 0 < q.1 := hB.r_in_pos.trans hq.1.1
  obtain ⟨hr, ht, k, hφ⟩ := (otherHalfBandMap_eq_iff hp_pos hq_pos).mp heq
  have hk0 : k = 0 := by
    by_contra hkne
    rcases lt_or_gt_of_ne hkne with hlt | hgt
    · -- `k < 0`, so `p.2.1 = q.2.1 + m * 2π` with `m = -k ≥ 1`.
      let m : ℕ := (-k).toNat
      have hm1 : 1 ≤ m := by omega
      have hkm : (m : ℝ) = -(k : ℝ) := by
        have : (m : ℤ) = -k := Int.toNat_of_nonneg (by omega)
        exact_mod_cast this
      have hp_eq : p.2.1 = q.2.1 + 2 * (m : ℝ) * Real.pi := by
        rw [hφ, hkm]; ring
      have hlow : q.2.1 + 2 * Real.pi ≤ p.2.1 := by
        rw [hp_eq]
        have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        nlinarith [Real.pi_pos]
      have hdec : u (q.1, p.2.1) ≤ u (q.1, q.2.1 + 2 * Real.pi) := by
        have hstep : p.2.1 = (q.2.1 + 2 * Real.pi) + 2 * ((m - 1 : ℕ) : ℝ) * Real.pi := by
          rw [hp_eq, Nat.cast_sub hm1, Nat.cast_one]; ring
        rw [hstep]
        refine hB.u_antitone_turns ⟨hq.1.1.le, hq.1.2.le⟩ (by linarith [hq.2.1.1, Real.pi_pos]) ?_
        intro j hj
        have hj' : (j : ℝ) + 1 ≤ (m : ℝ) - 1 := by
          have : j + 1 ≤ m - 1 := by omega
          exact_mod_cast this
        have hlt_b : p.2.1 < φ_b := hp.2.1.2
        rw [hp_eq] at hlt_b
        nlinarith [Real.pi_pos]
      have h1 : q.2.2 > u (q.1, q.2.1 + 2 * Real.pi) := hq.2.2.1
      have h2 : p.2.2 < u (p.1, p.2.1) := hp.2.2.2
      rw [hr] at h2
      linarith
    · -- `k > 0`, so `q.2.1 = p.2.1 + m * 2π` with `m = k ≥ 1`.
      let m : ℕ := k.toNat
      have hm1 : 1 ≤ m := by omega
      have hkm : (m : ℝ) = (k : ℝ) := by
        have : (m : ℤ) = k := Int.toNat_of_nonneg (by omega)
        exact_mod_cast this
      have hq_eq : q.2.1 = p.2.1 + 2 * (m : ℝ) * Real.pi := by
        rw [hφ, hkm]; ring
      have hdec : u (p.1, q.2.1) ≤ u (p.1, p.2.1 + 2 * Real.pi) := by
        have hstep : q.2.1 = (p.2.1 + 2 * Real.pi) + 2 * ((m - 1 : ℕ) : ℝ) * Real.pi := by
          rw [hq_eq, Nat.cast_sub hm1, Nat.cast_one]; ring
        rw [hstep]
        refine hB.u_antitone_turns ⟨hp.1.1.le, hp.1.2.le⟩ (by linarith [hp.2.1.1, Real.pi_pos]) ?_
        intro j hj
        have hj' : (j : ℝ) + 1 ≤ (m : ℝ) - 1 := by
          have : j + 1 ≤ m - 1 := by omega
          exact_mod_cast this
        have hlt_b : q.2.1 < φ_b := hq.2.1.2
        rw [hq_eq] at hlt_b
        nlinarith [Real.pi_pos]
      have h1 : p.2.2 > u (p.1, p.2.1 + 2 * Real.pi) := hp.2.2.1
      have h2 : q.2.2 < u (q.1, q.2.1) := hq.2.2.2
      rw [← hr] at h2
      linarith
  have hφeq : p.2.1 = q.2.1 := by rw [hφ, hk0]; simp
  exact Prod.ext hr (Prod.ext hφeq ht)

/-- Local explicit continuous inverse of `otherHalfBandMap` near angle `φ₀`. -/
def otherHalfLocalPolarInv (φ₀ : ℝ) (P : Fin 3 → ℝ) : ℝ × ℝ × ℝ :=
  let z := spatialGraphProjection 0 1 P
  (‖z‖, φ₀ + Complex.arg (z * Complex.exp (-(φ₀ : ℂ) * Complex.I)), P 2)

theorem otherHalfLocalPolarInv_left_inv {φ₀ : ℝ} {p : ℝ × ℝ × ℝ} (hρ : 0 < p.1)
    (hφ : |p.2.1 - φ₀| < Real.pi) :
    otherHalfLocalPolarInv φ₀ (otherHalfBandMap p) = p := by
  unfold otherHalfLocalPolarInv
  have hz : spatialGraphProjection 0 1 (otherHalfBandMap p) =
      (p.1 : ℂ) * Complex.exp ((p.2.1 : ℂ) * Complex.I) :=
    spatialGraphProjection_otherHalfBandMap p
  have hnorm : ‖spatialGraphProjection 0 1 (otherHalfBandMap p)‖ = p.1 :=
    norm_spatialGraphProjection_otherHalfBandMap hρ.le
  have hrot : spatialGraphProjection 0 1 (otherHalfBandMap p) *
      Complex.exp (-(φ₀ : ℂ) * Complex.I) =
      (p.1 : ℂ) * Complex.exp (((p.2.1 - φ₀ : ℝ) : ℂ) * Complex.I) := by
    rw [hz, mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have harg : Complex.arg ((p.1 : ℂ) * Complex.exp (((p.2.1 - φ₀ : ℝ) : ℂ) * Complex.I)) =
      p.2.1 - φ₀ := by
    rw [Complex.arg_real_mul _ hρ]
    set θ : ℝ := p.2.1 - φ₀
    set y : ℝ := Complex.arg (Complex.exp ((θ : ℂ) * Complex.I))
    have hy_gt : -Real.pi < y := Complex.neg_pi_lt_arg _
    have hy_le : y ≤ Real.pi := Complex.arg_le_pi _
    have hexp : Complex.exp ((y : ℂ) * Complex.I) = Complex.exp ((θ : ℂ) * Complex.I) := by
      have h := Complex.norm_mul_exp_arg_mul_I (Complex.exp ((θ : ℂ) * Complex.I))
      rw [Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, one_mul] at h
      exact h
    rw [Complex.exp_eq_exp_iff_exists_int] at hexp
    obtain ⟨n, hn⟩ := hexp
    have hI : ((y : ℂ) - (θ : ℂ)) * Complex.I = (n : ℂ) * (2 * Real.pi * Complex.I) := by
      linear_combination hn
    have hcancel : (y : ℂ) - (θ : ℂ) = (n : ℂ) * (2 * Real.pi) := by
      apply mul_right_cancel₀ Complex.I_ne_zero
      simpa [mul_assoc] using hI
    have hre := congrArg Complex.re hcancel
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.intCast_re,
      Complex.ofReal_im, Complex.intCast_im, mul_zero, sub_zero, Complex.re_ofNat] at hre
    have hθ_lt := abs_lt.mp hφ
    have hn0 : n = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
        nlinarith [Real.pi_pos]
      · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
        nlinarith [Real.pi_pos]
    rw [hn0, Int.cast_zero, zero_mul] at hre
    linarith
  refine Prod.ext hnorm (Prod.ext ?_ rfl)
  dsimp only
  rw [hrot, harg]
  ring

theorem otherHalfLocalPolarInv_right_inv {φ₀ : ℝ} {P : Fin 3 → ℝ} :
    otherHalfBandMap (otherHalfLocalPolarInv φ₀ P) = P := by
  set z := spatialGraphProjection 0 1 P
  set w := z * Complex.exp (-(φ₀ : ℂ) * Complex.I)
  have hw_norm : ‖w‖ = ‖z‖ := by
    have hneg : -(φ₀ : ℂ) * Complex.I = ((-φ₀ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    simp only [w, hneg, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hz_eq : (‖z‖ : ℂ) * Complex.exp (((φ₀ + Complex.arg w : ℝ) : ℂ) * Complex.I) = z := by
    have hmul : ((φ₀ + Complex.arg w : ℝ) : ℂ) * Complex.I =
        (φ₀ : ℂ) * Complex.I + (Complex.arg w : ℂ) * Complex.I := by
      push_cast; ring
    rw [hmul, Complex.exp_add, mul_left_comm, ← hw_norm, Complex.norm_mul_exp_arg_mul_I]
    simp only [w]
    rw [mul_left_comm, ← Complex.exp_add]
    have hzero : (φ₀ : ℂ) * Complex.I + -(φ₀ : ℂ) * Complex.I = 0 := by ring
    rw [hzero, Complex.exp_zero, mul_one]
  have hproj : spatialGraphProjection 0 1 (otherHalfBandMap (otherHalfLocalPolarInv φ₀ P)) = z := by
    rw [spatialGraphProjection_otherHalfBandMap]
    exact hz_eq
  ext i
  fin_cases i
  · exact congrArg Complex.re hproj
  · exact congrArg Complex.im hproj
  · rfl

theorem otherHalfLocalPolarInv_continuousAt {φ₀ : ℝ} {p : ℝ × ℝ × ℝ} (hρ : 0 < p.1)
    (hφ : |p.2.1 - φ₀| < Real.pi) :
    ContinuousAt (otherHalfLocalPolarInv φ₀) (otherHalfBandMap p) := by
  unfold otherHalfLocalPolarInv
  have hproj_cont : Continuous (spatialGraphProjection 0 1) := (spatialGraphProjection 0 1).continuous
  have hrot_cont : Continuous (fun P : Fin 3 → ℝ =>
      spatialGraphProjection 0 1 P * Complex.exp (-(φ₀ : ℂ) * Complex.I)) :=
    hproj_cont.mul continuous_const
  have hslit : spatialGraphProjection 0 1 (otherHalfBandMap p) *
      Complex.exp (-(φ₀ : ℂ) * Complex.I) ∈ Complex.slitPlane := by
    rw [spatialGraphProjection_otherHalfBandMap, mul_assoc, ← Complex.exp_add]
    have hmul : (p.2.1 : ℂ) * Complex.I + -(φ₀ : ℂ) * Complex.I =
        ((p.2.1 - φ₀ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hmul, Complex.mem_slitPlane_iff]
    by_cases hcos : 0 < Real.cos (p.2.1 - φ₀)
    · left
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero]
      exact mul_pos hρ hcos
    · right
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, zero_mul, add_zero]
      have hsin_ne : Real.sin (p.2.1 - φ₀) ≠ 0 := by
        intro h0
        have hlt := abs_lt.mp hφ
        rw [Real.sin_eq_zero_iff_of_lt_of_lt hlt.1 hlt.2] at h0
        rw [h0, Real.cos_zero] at hcos
        linarith
      exact mul_ne_zero hρ.ne' hsin_ne
  have harg_cont : ContinuousAt (fun P : Fin 3 → ℝ =>
      Complex.arg (spatialGraphProjection 0 1 P * Complex.exp (-(φ₀ : ℂ) * Complex.I)))
      (otherHalfBandMap p) :=
    ContinuousAt.comp (g := Complex.arg)
      (f := fun P : Fin 3 → ℝ => spatialGraphProjection 0 1 P * Complex.exp (-(φ₀ : ℂ) * Complex.I))
      (Complex.continuousAt_arg hslit) hrot_cont.continuousAt
  exact (hproj_cont.norm.continuousAt).prodMk
    ((continuousAt_const.add harg_cont).prodMk (continuous_apply 2).continuousAt)

/-- The coordinate band `otherHalfBandCoordSet` is open in `ℝ × ℝ × ℝ`. -/
theorem OtherHalfBand.coordSet_isOpen {r_in r_out φ_a φ_b : ℝ} {u : ℝ × ℝ → ℝ}
    (hB : OtherHalfBand r_in r_out φ_a φ_b u) :
    IsOpen (otherHalfBandCoordSet r_in r_out φ_a φ_b u) := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  have hrect : Ioo r_in r_out ×ˢ Ioo φ_a φ_b ∈ 𝓝 (p.1, p.2.1) :=
    (isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hp.1, hp.2.1⟩
  have hsub_u : Ioo r_in r_out ×ˢ Ioo φ_a φ_b ⊆ Icc r_in r_out ×ˢ Icc φ_a (φ_b + 2 * Real.pi) :=
    prod_mono Ioo_subset_Icc_self (fun φ hφ => ⟨hφ.1.le, by linarith [hφ.2, Real.pi_pos]⟩)
  have hcu_top : ContinuousAt (fun q : ℝ × ℝ × ℝ => u (q.1, q.2.1)) p := by
    have huAt : ContinuousAt u (p.1, p.2.1) :=
      hB.continuousU.continuousAt (Filter.mem_of_superset hrect hsub_u)
    have hmap : Continuous (fun q : ℝ × ℝ × ℝ => (q.1, q.2.1)) :=
      continuous_fst.prodMk (continuous_fst.comp continuous_snd)
    exact ContinuousAt.comp (g := u) (f := fun q : ℝ × ℝ × ℝ => (q.1, q.2.1)) huAt hmap.continuousAt
  have hshift_in : (p.1, p.2.1 + 2 * Real.pi) ∈
      Ioo r_in r_out ×ˢ Ioo (φ_a + 2 * Real.pi) (φ_b + 2 * Real.pi) :=
    ⟨hp.1, by linarith [hp.2.1.1], by linarith [hp.2.1.2]⟩
  have hsub_bot : Ioo r_in r_out ×ˢ Ioo (φ_a + 2 * Real.pi) (φ_b + 2 * Real.pi) ⊆
      Icc r_in r_out ×ˢ Icc φ_a (φ_b + 2 * Real.pi) :=
    prod_mono Ioo_subset_Icc_self (fun φ hφ => ⟨by linarith [hφ.1, Real.pi_pos], hφ.2.le⟩)
  have hcu_bot : ContinuousAt (fun q : ℝ × ℝ × ℝ => u (q.1, q.2.1 + 2 * Real.pi)) p := by
    have huAt : ContinuousAt u (p.1, p.2.1 + 2 * Real.pi) :=
      hB.continuousU.continuousAt
        (Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hshift_in) hsub_bot)
    have hmap : Continuous (fun q : ℝ × ℝ × ℝ => (q.1, q.2.1 + 2 * Real.pi)) :=
      continuous_fst.prodMk ((continuous_fst.comp continuous_snd).add continuous_const)
    exact ContinuousAt.comp (g := u) (f := fun q : ℝ × ℝ × ℝ => (q.1, q.2.1 + 2 * Real.pi))
      huAt hmap.continuousAt
  have ht_cont : ContinuousAt (fun q : ℝ × ℝ × ℝ => q.2.2) p :=
    (continuous_snd.comp continuous_snd).continuousAt
  filter_upwards [(isOpen_Ioo.preimage continuous_fst).mem_nhds hp.1,
    (isOpen_Ioo.preimage (continuous_fst.comp continuous_snd)).mem_nhds hp.2.1,
    hcu_bot.eventually_lt ht_cont hp.2.2.1,
    ht_cont.eventually_lt hcu_top hp.2.2.2] with q h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

/-- `otherHalfBandMap` maps open subsets of `otherHalfBandCoordSet` to open subsets of `ℝ³`. -/
theorem OtherHalfBand.map_isOpen_image {r_in r_out φ_a φ_b : ℝ} {u : ℝ × ℝ → ℝ}
    (hB : OtherHalfBand r_in r_out φ_a φ_b u) {U : Set (ℝ × ℝ × ℝ)} (hUopen : IsOpen U)
    (hUsub : U ⊆ otherHalfBandCoordSet r_in r_out φ_a φ_b u) :
    IsOpen (otherHalfBandMap '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro P ⟨p, hpU, rfl⟩
  have hpB := hUsub hpU
  have hp_pos : 0 < p.1 := hB.r_in_pos.trans hpB.1.1
  let W : Set (ℝ × ℝ × ℝ) := U ∩ {q | 0 < q.1 ∧ |q.2.1 - p.2.1| < Real.pi}
  have hWopen : IsOpen W := hUopen.inter ((isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt ((continuous_fst.comp continuous_snd).sub continuous_const).abs continuous_const))
  have hpW : p ∈ W := ⟨hpU, hp_pos, by simpa using Real.pi_pos⟩
  have hinv_cont := otherHalfLocalPolarInv_continuousAt (φ₀ := p.2.1) hp_pos (by simpa using Real.pi_pos)
  have hinv_eq : otherHalfLocalPolarInv p.2.1 (otherHalfBandMap p) = p :=
    otherHalfLocalPolarInv_left_inv hp_pos (by simpa using Real.pi_pos)
  have hWnhds : W ∈ 𝓝 (otherHalfLocalPolarInv p.2.1 (otherHalfBandMap p)) := by
    rw [hinv_eq]
    exact hWopen.mem_nhds hpW
  have hpre : otherHalfLocalPolarInv p.2.1 ⁻¹' W ∈ 𝓝 (otherHalfBandMap p) :=
    hinv_cont.preimage_mem_nhds hWnhds
  filter_upwards [hpre] with Q hQW
  refine ⟨otherHalfLocalPolarInv p.2.1 Q, hQW.1, ?_⟩
  exact otherHalfLocalPolarInv_right_inv

/-- The spatial band `E₁ \ Σ₁` is open in `ℝ³`. -/
theorem OtherHalfBand.space_isOpen {r_in r_out φ_a φ_b : ℝ} {u : ℝ × ℝ → ℝ}
    (hB : OtherHalfBand r_in r_out φ_a φ_b u) :
    IsOpen (otherHalfBandSpace r_in r_out φ_a φ_b u) :=
  hB.map_isOpen_image hB.coordSet_isOpen Subset.rfl

/-- `otherHalfBandMap` restricts to a homeomorphism from the coordinate band `B` onto the spatial
band `E₁ \ Σ₁`. -/
def OtherHalfBand.homeomorph {r_in r_out φ_a φ_b : ℝ} {u : ℝ × ℝ → ℝ}
    (hB : OtherHalfBand r_in r_out φ_a φ_b u) :
    otherHalfBandCoordSet r_in r_out φ_a φ_b u ≃ₜ otherHalfBandSpace r_in r_out φ_a φ_b u := by
  let f : otherHalfBandCoordSet r_in r_out φ_a φ_b u → otherHalfBandSpace r_in r_out φ_a φ_b u :=
    fun p => ⟨otherHalfBandMap p.1, ⟨p.1, p.2, rfl⟩⟩
  have hf_cont : Continuous f :=
    (otherHalfBandMap_continuous.comp continuous_subtype_val).subtype_mk _
  have hf_bij : Bijective f := by
    refine ⟨fun p q h => Subtype.ext (hB.map_injOn p.2 q.2 (congrArg Subtype.val h)), ?_⟩
    rintro ⟨P, p, hp, rfl⟩
    exact ⟨⟨p, hp⟩, rfl⟩
  have hf_open : IsOpenMap f := by
    intro V hV
    rw [isOpen_induced_iff] at hV ⊢
    obtain ⟨U, hUopen, rfl⟩ := hV
    let U' := U ∩ otherHalfBandCoordSet r_in r_out φ_a φ_b u
    refine ⟨otherHalfBandMap '' U',
      hB.map_isOpen_image (hUopen.inter hB.coordSet_isOpen) inter_subset_right, ?_⟩
    ext ⟨P, p, hp, rfl⟩
    constructor
    · rintro ⟨q, ⟨hqU, hqB⟩, hEq⟩
      have hqp : q = p := hB.map_injOn hqB hp hEq
      exact ⟨⟨p, hp⟩, hqp ▸ hqU, rfl⟩
    · rintro ⟨⟨q, hqB⟩, hqU, hEq⟩
      exact ⟨q, ⟨hqU, hqB⟩, congrArg Subtype.val hEq⟩
  exact
    { toEquiv := Equiv.ofBijective f hf_bij
      continuous_toFun := hf_cont
      continuous_invFun := by
        rw [continuous_def]
        intro s hs
        have heq : (Equiv.ofBijective f hf_bij).symm ⁻¹' s = f '' s := by
          ext y
          constructor
          · intro hy
            exact ⟨(Equiv.ofBijective f hf_bij).symm y, hy,
              (Equiv.ofBijective f hf_bij).apply_symm_apply y⟩
          · rintro ⟨x, hx, rfl⟩
            change (Equiv.ofBijective f hf_bij).symm (Equiv.ofBijective f hf_bij x) ∈ s
            rwa [Equiv.symm_apply_apply]
        change IsOpen ((Equiv.ofBijective f hf_bij).symm ⁻¹' s)
        rw [heq]
        exact hf_open s hs }

/-! ### 2. Ordered graphs and sub-bands -/

/-- Any two disjoint continuous graphs over the connected strip `otherHalfBandStrip` are strictly
ordered everywhere on the strip. -/
theorem otherHalf_ordered_disjoint_graphs {r_in r_out φ_a φ_b : ℝ}
    (hr : r_in < r_out) (hφ : φ_a < φ_b) {g₁ g₂ : ℝ × ℝ → ℝ}
    (hc₁ : ContinuousOn g₁ (otherHalfBandStrip r_in r_out φ_a φ_b))
    (hc₂ : ContinuousOn g₂ (otherHalfBandStrip r_in r_out φ_a φ_b))
    (hdisj : ∀ x ∈ otherHalfBandStrip r_in r_out φ_a φ_b, g₁ x ≠ g₂ x) :
    (∀ x ∈ otherHalfBandStrip r_in r_out φ_a φ_b, g₁ x < g₂ x) ∨
      (∀ x ∈ otherHalfBandStrip r_in r_out φ_a φ_b, g₂ x < g₁ x) := by
  let S := otherHalfBandStrip r_in r_out φ_a φ_b
  have hSconn : IsConnected S := otherHalfBandStrip_isConnected hr hφ
  obtain ⟨x₀, hx₀⟩ := hSconn.nonempty
  have hcdiff : ContinuousOn (fun x => g₂ x - g₁ x) S := hc₂.sub hc₁
  have him : IsPreconnected ((fun x => g₂ x - g₁ x) '' S) :=
    hSconn.isPreconnected.image _ hcdiff
  rcases lt_or_gt_of_ne (hdisj x₀ hx₀) with hlt | hgt
  · left
    intro x hx
    by_contra hnot
    push Not at hnot
    have hle : g₂ x - g₁ x ≤ 0 := sub_nonpos.mpr hnot
    have hpos : 0 < g₂ x₀ - g₁ x₀ := sub_pos.mpr hlt
    have h0mem : (0 : ℝ) ∈ Icc (g₂ x - g₁ x) (g₂ x₀ - g₁ x₀) := ⟨hle, hpos.le⟩
    obtain ⟨y, hyS, hy0⟩ := him.Icc_subset ⟨x, hx, rfl⟩ ⟨x₀, hx₀, rfl⟩ h0mem
    exact hdisj y hyS (sub_eq_zero.mp hy0).symm
  · right
    intro x hx
    by_contra hnot
    push Not at hnot
    have hge : 0 ≤ g₂ x - g₁ x := sub_nonneg.mpr hnot
    have hneg : g₂ x₀ - g₁ x₀ < 0 := sub_neg.mpr hgt
    have h0mem : (0 : ℝ) ∈ Icc (g₂ x₀ - g₁ x₀) (g₂ x - g₁ x) := ⟨hneg.le, hge⟩
    obtain ⟨y, hyS, hy0⟩ := him.Icc_subset ⟨x₀, hx₀, rfl⟩ ⟨x, hx, rfl⟩ h0mem
    exact hdisj y hyS (sub_eq_zero.mp hy0).symm

/-- Upper wall of sub-band `k : Fin (m + 1)` among `m` strictly decreasing sheets
`g 0 > g 1 > … > g (m - 1)` inside the band of `u`. -/
def otherHalfSubBandUpper {m : ℕ} (u : ℝ × ℝ → ℝ) (g : Fin m → ℝ × ℝ → ℝ)
    (k : Fin (m + 1)) (x : ℝ × ℝ) : ℝ :=
  if h : k.1 = 0 then u x else g ⟨k.1 - 1, by omega⟩ x

/-- Lower wall of sub-band `k : Fin (m + 1)` among `m` strictly decreasing sheets
`g 0 > g 1 > … > g (m - 1)` inside the band of `u`. -/
def otherHalfSubBandLower {m : ℕ} (u : ℝ × ℝ → ℝ) (g : Fin m → ℝ × ℝ → ℝ)
    (k : Fin (m + 1)) (x : ℝ × ℝ) : ℝ :=
  if h : k.1 < m then g ⟨k.1, h⟩ x else u (x.1, x.2 + 2 * Real.pi)

/-- Coordinate set of sub-band `k : Fin (m + 1)`. -/
def otherHalfSubBandCoord {m : ℕ} (r_in r_out φ_a φ_b : ℝ) (u : ℝ × ℝ → ℝ)
    (g : Fin m → ℝ × ℝ → ℝ) (k : Fin (m + 1)) : Set (ℝ × ℝ × ℝ) :=
  {p | p.1 ∈ Ioo r_in r_out ∧ p.2.1 ∈ Ioo φ_a φ_b ∧
    otherHalfSubBandLower u g k (p.1, p.2.1) < p.2.2 ∧
    p.2.2 < otherHalfSubBandUpper u g k (p.1, p.2.1)}

/-- Spatial sub-band `R_k ⊆ E₁ \ Σ`. -/
def otherHalfSubBand {m : ℕ} (r_in r_out φ_a φ_b : ℝ) (u : ℝ × ℝ → ℝ)
    (g : Fin m → ℝ × ℝ → ℝ) (k : Fin (m + 1)) : Set (Fin 3 → ℝ) :=
  otherHalfBandMap '' otherHalfSubBandCoord r_in r_out φ_a φ_b u g k

/-- Bundled hypothesis for `m` strictly ordered continuous sheets `g 0 > g 1 > … > g (m - 1)`
inside the band `E₁`. -/
structure OtherHalfOrderedSheets (r_in r_out φ_a φ_b : ℝ) (u : ℝ × ℝ → ℝ)
    {m : ℕ} (g : Fin m → ℝ × ℝ → ℝ) : Prop where
  band : OtherHalfBand r_in r_out φ_a φ_b u
  continuousG : ∀ i : Fin m, ContinuousOn (g i) (otherHalfBandStrip r_in r_out φ_a φ_b)
  between : ∀ i : Fin m, ∀ x ∈ otherHalfBandStrip r_in r_out φ_a φ_b,
    u (x.1, x.2 + 2 * Real.pi) < g i x ∧ g i x < u x
  ordered : ∀ i j : Fin m, i < j → ∀ x ∈ otherHalfBandStrip r_in r_out φ_a φ_b,
    g j x < g i x

theorem OtherHalfOrderedSheets.lower_lt_upper {r_in r_out φ_a φ_b : ℝ} {u : ℝ × ℝ → ℝ}
    {m : ℕ} {g : Fin m → ℝ × ℝ → ℝ} (hS : OtherHalfOrderedSheets r_in r_out φ_a φ_b u g)
    (k : Fin (m + 1)) {x : ℝ × ℝ} (hx : x ∈ otherHalfBandStrip r_in r_out φ_a φ_b) :
    otherHalfSubBandLower u g k x < otherHalfSubBandUpper u g k x := by
  unfold otherHalfSubBandLower otherHalfSubBandUpper
  split_ifs with h1 h2 h2
  · exact (hS.between ⟨k.1, h1⟩ x hx).2
  · exact hS.ordered ⟨k.1 - 1, by omega⟩ ⟨k.1, h1⟩ (show k.1 - 1 < k.1 by omega) x hx
  · exact hS.band.strictSep x.1 ⟨hx.1.1.le, hx.1.2.le⟩ x.2 ⟨hx.2.1.le, hx.2.2.le⟩
  · exact (hS.between ⟨k.1 - 1, by omega⟩ x hx).1

theorem OtherHalfOrderedSheets.coord_subset {r_in r_out φ_a φ_b : ℝ} {u : ℝ × ℝ → ℝ}
    {m : ℕ} {g : Fin m → ℝ × ℝ → ℝ} (hS : OtherHalfOrderedSheets r_in r_out φ_a φ_b u g)
    (k : Fin (m + 1)) :
    otherHalfSubBandCoord r_in r_out φ_a φ_b u g k ⊆
      otherHalfBandCoordSet r_in r_out φ_a φ_b u := by
  intro p hp
  have hx : (p.1, p.2.1) ∈ otherHalfBandStrip r_in r_out φ_a φ_b := ⟨hp.1, hp.2.1⟩
  refine ⟨hp.1, hp.2.1, ?_, ?_⟩
  · have hlow : u (p.1, p.2.1 + 2 * Real.pi) ≤ otherHalfSubBandLower u g k (p.1, p.2.1) := by
      unfold otherHalfSubBandLower
      split_ifs with h1
      · exact (hS.between ⟨k.1, h1⟩ (p.1, p.2.1) hx).1.le
      · exact le_rfl
    exact hlow.trans_lt hp.2.2.1
  · have hhi : otherHalfSubBandUpper u g k (p.1, p.2.1) ≤ u (p.1, p.2.1) := by
      unfold otherHalfSubBandUpper
      split_ifs with h1
      · exact le_rfl
      · exact (hS.between ⟨k.1 - 1, by omega⟩ (p.1, p.2.1) hx).2.le
    exact hp.2.2.2.trans_le hhi

theorem OtherHalfOrderedSheets.subBand_isOpen {r_in r_out φ_a φ_b : ℝ} {u : ℝ × ℝ → ℝ}
    {m : ℕ} {g : Fin m → ℝ × ℝ → ℝ} (hS : OtherHalfOrderedSheets r_in r_out φ_a φ_b u g)
    (k : Fin (m + 1)) :
    IsOpen (otherHalfSubBand r_in r_out φ_a φ_b u g k) := by
  refine hS.band.map_isOpen_image ?_ (hS.coord_subset k)
  rw [isOpen_iff_mem_nhds]
  intro p hp
  have hSopen := otherHalfBandStrip_isOpen r_in r_out φ_a φ_b
  have hrect : otherHalfBandStrip r_in r_out φ_a φ_b ∈ 𝓝 (p.1, p.2.1) :=
    hSopen.mem_nhds ⟨hp.1, hp.2.1⟩
  have hcontLow : ContinuousAt (fun q : ℝ × ℝ × ℝ => otherHalfSubBandLower u g k (q.1, q.2.1)) p := by
    unfold otherHalfSubBandLower
    split_ifs with h1
    · exact ContinuousAt.comp (g := g ⟨k.1, h1⟩) (f := fun q : ℝ × ℝ × ℝ => (q.1, q.2.1))
        ((hS.continuousG ⟨k.1, h1⟩).continuousAt hrect)
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousAt
    · have hshift : (p.1, p.2.1 + 2 * Real.pi) ∈
          Ioo r_in r_out ×ˢ Ioo (φ_a + 2 * Real.pi) (φ_b + 2 * Real.pi) :=
        ⟨hp.1, by linarith [hp.2.1.1], by linarith [hp.2.1.2]⟩
      have hsub : Ioo r_in r_out ×ˢ Ioo (φ_a + 2 * Real.pi) (φ_b + 2 * Real.pi) ⊆
          Icc r_in r_out ×ˢ Icc φ_a (φ_b + 2 * Real.pi) :=
        prod_mono Ioo_subset_Icc_self (fun φ hφ => ⟨by linarith [hφ.1, Real.pi_pos], hφ.2.le⟩)
      have huAt := hS.band.continuousU.continuousAt
        (Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hshift) hsub)
      exact ContinuousAt.comp (g := u) (f := fun q : ℝ × ℝ × ℝ => (q.1, q.2.1 + 2 * Real.pi))
        huAt
        (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).add continuous_const)).continuousAt
  have hcontHi : ContinuousAt (fun q : ℝ × ℝ × ℝ => otherHalfSubBandUpper u g k (q.1, q.2.1)) p := by
    unfold otherHalfSubBandUpper
    split_ifs with h1
    · have hsub : otherHalfBandStrip r_in r_out φ_a φ_b ⊆
          Icc r_in r_out ×ˢ Icc φ_a (φ_b + 2 * Real.pi) :=
        prod_mono Ioo_subset_Icc_self (fun φ hφ => ⟨hφ.1.le, by linarith [hφ.2, Real.pi_pos]⟩)
      exact ContinuousAt.comp (g := u) (f := fun q : ℝ × ℝ × ℝ => (q.1, q.2.1))
        (hS.band.continuousU.continuousAt (Filter.mem_of_superset hrect hsub))
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousAt
    · exact ContinuousAt.comp (g := g ⟨k.1 - 1, by omega⟩) (f := fun q : ℝ × ℝ × ℝ => (q.1, q.2.1))
        ((hS.continuousG ⟨k.1 - 1, by omega⟩).continuousAt hrect)
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousAt
  have ht_cont : ContinuousAt (fun q : ℝ × ℝ × ℝ => q.2.2) p :=
    (continuous_snd.comp continuous_snd).continuousAt
  filter_upwards [(isOpen_Ioo.preimage continuous_fst).mem_nhds hp.1,
    (isOpen_Ioo.preimage (continuous_fst.comp continuous_snd)).mem_nhds hp.2.1,
    hcontLow.eventually_lt ht_cont hp.2.2.1,
    ht_cont.eventually_lt hcontHi hp.2.2.2] with q h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

/-- Distinct sub-bands are pairwise disjoint. -/
theorem OtherHalfOrderedSheets.subBand_disjoint {r_in r_out φ_a φ_b : ℝ} {u : ℝ × ℝ → ℝ}
    {m : ℕ} {g : Fin m → ℝ × ℝ → ℝ} (hS : OtherHalfOrderedSheets r_in r_out φ_a φ_b u g)
    {i j : Fin (m + 1)} (hij : i ≠ j) :
    Disjoint (otherHalfSubBand r_in r_out φ_a φ_b u g i)
      (otherHalfSubBand r_in r_out φ_a φ_b u g j) := by
  rw [Set.disjoint_left]
  rintro P ⟨p, hpi, rfl⟩ ⟨q, hqj, hEq⟩
  have hpq : p = q :=
    hS.band.map_injOn (hS.coord_subset i hpi) (hS.coord_subset j hqj) hEq.symm
  subst hpq
  have hx : (p.1, p.2.1) ∈ otherHalfBandStrip r_in r_out φ_a φ_b := ⟨hpi.1, hpi.2.1⟩
  have hlt_ord : ∀ a b : Fin (m + 1), a < b →
      otherHalfSubBandUpper u g b (p.1, p.2.1) ≤ otherHalfSubBandLower u g a (p.1, p.2.1) := by
    intro a b hab
    have ha : a.1 < m := by omega
    have hb0 : b.1 ≠ 0 := by omega
    simp only [otherHalfSubBandUpper, hb0, ↓reduceDIte, otherHalfSubBandLower, ha]
    by_cases heq : a.1 = b.1 - 1
    · have hfin : (⟨b.1 - 1, by omega⟩ : Fin m) = ⟨a.1, ha⟩ := Fin.ext heq.symm
      rw [hfin]
    · exact (hS.ordered ⟨a.1, ha⟩ ⟨b.1 - 1, by omega⟩
        (show a.1 < b.1 - 1 by omega) (p.1, p.2.1) hx).le
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have := hlt_ord i j hlt
    linarith [hpi.2.2.1, hqj.2.2.2]
  · have := hlt_ord j i hgt
    linarith [hqj.2.2.1, hpi.2.2.2]

/-- The sub-bands cover the complement of the `m` sheets inside the band `E₁`. -/
theorem OtherHalfOrderedSheets.subBand_cover {r_in r_out φ_a φ_b : ℝ} {u : ℝ × ℝ → ℝ}
    {m : ℕ} {g : Fin m → ℝ × ℝ → ℝ} (hS : OtherHalfOrderedSheets r_in r_out φ_a φ_b u g) :
    otherHalfBandSpace r_in r_out φ_a φ_b u \
        (⋃ i : Fin m, otherHalfStripGraph r_in r_out φ_a φ_b (g i)) =
      ⋃ k : Fin (m + 1), otherHalfSubBand r_in r_out φ_a φ_b u g k := by
  ext P
  constructor
  · rintro ⟨⟨p, hpB, rfl⟩, hnot⟩
    have hne : ∀ i : Fin m, p.2.2 ≠ g i (p.1, p.2.1) := by
      intro i hEq
      apply hnot
      refine mem_iUnion.mpr ⟨i, (p.1, p.2.1), ⟨hpB.1, hpB.2.1⟩, ?_⟩
      change otherHalfBandMap (p.1, p.2.1, g i (p.1, p.2.1)) = otherHalfBandMap p
      rw [← hEq]
    -- Find the first index `k` (if any) where `g k < p.2.2`, otherwise `k = m`.
    by_cases hex : ∃ i : Fin m, g i (p.1, p.2.1) < p.2.2
    · classical
      let k₀ : ℕ := Nat.find (show ∃ n : ℕ, ∃ h : n < m, g ⟨n, h⟩ (p.1, p.2.1) < p.2.2 from
        let ⟨i, hi⟩ := hex; ⟨i.1, i.2, hi⟩)
      obtain ⟨hk₀m, hk₀lt⟩ := Nat.find_spec (show ∃ n : ℕ, ∃ h : n < m, g ⟨n, h⟩ (p.1, p.2.1) < p.2.2 from
        let ⟨i, hi⟩ := hex; ⟨i.1, i.2, hi⟩)
      refine mem_iUnion.mpr ⟨⟨k₀, by omega⟩, p, ⟨hpB.1, hpB.2.1, ?_, ?_⟩, rfl⟩
      · change (if h : k₀ < m then g ⟨k₀, h⟩ (p.1, p.2.1) else u (p.1, p.2.1 + 2 * Real.pi)) < p.2.2
        split_ifs with hlt
        · exact hk₀lt
        · exact absurd hk₀m hlt
      · unfold otherHalfSubBandUpper
        split_ifs with h0
        · exact hpB.2.2.2
        · change k₀ ≠ 0 at h0
          have hnotlt : ¬ g ⟨k₀ - 1, by omega⟩ (p.1, p.2.1) < p.2.2 := by
            intro hlt
            have hmin := Nat.find_min
              (show ∃ n : ℕ, ∃ h : n < m, g ⟨n, h⟩ (p.1, p.2.1) < p.2.2 from
                let ⟨i, hi⟩ := hex; ⟨i.1, i.2, hi⟩) (show k₀ - 1 < k₀ by omega)
            exact hmin ⟨by omega, hlt⟩
          exact lt_of_le_of_ne (not_lt.mp hnotlt) (hne ⟨k₀ - 1, by omega⟩)
    · push Not at hex
      refine mem_iUnion.mpr ⟨⟨m, Nat.lt_succ_self m⟩, p, ⟨hpB.1, hpB.2.1, ?_, ?_⟩, rfl⟩
      · simp only [otherHalfSubBandLower, lt_irrefl, ↓reduceDIte]
        exact hpB.2.2.1
      · unfold otherHalfSubBandUpper
        split_ifs with h0
        · exact hpB.2.2.2
        · exact lt_of_le_of_ne (hex ⟨m - 1, by omega⟩) (hne ⟨m - 1, by omega⟩)
  · intro hmem
    obtain ⟨k, p, hpk, rfl⟩ := mem_iUnion.mp hmem
    refine ⟨⟨p, hS.coord_subset k hpk, rfl⟩, ?_⟩
    intro hU
    obtain ⟨i, x, hxS, hEq⟩ := mem_iUnion.mp hU
    have hxB : (x.1, x.2, g i x) ∈ otherHalfBandCoordSet r_in r_out φ_a φ_b u :=
      ⟨hxS.1, hxS.2, (hS.between i x hxS).1, (hS.between i x hxS).2⟩
    have hpx : (x.1, x.2, g i x) = p :=
      hS.band.map_injOn hxB (hS.coord_subset k hpk) hEq
    have ht : p.2.2 = g i (p.1, p.2.1) := by
      have h1 := congrArg Prod.fst hpx
      have h2 := congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) hpx
      have h3 := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) hpx
      dsimp at h1 h2 h3
      have hx_eq : x = (p.1, p.2.1) := Prod.ext h1 h2
      rw [← h3, hx_eq]
    have hx' : (p.1, p.2.1) ∈ otherHalfBandStrip r_in r_out φ_a φ_b := ⟨hpk.1, hpk.2.1⟩
    by_cases hik : i.1 < k.1
    · have hk0 : k.1 ≠ 0 := by omega
      have hhi := hpk.2.2.2
      simp only [otherHalfSubBandUpper, hk0, ↓reduceDIte] at hhi
      by_cases heq : i.1 = k.1 - 1
      · have hfin : (⟨k.1 - 1, by omega⟩ : Fin m) = i := Fin.ext heq.symm
        rw [hfin] at hhi
        linarith
      · have hord := hS.ordered i ⟨k.1 - 1, by omega⟩ (show i.1 < k.1 - 1 by omega) (p.1, p.2.1) hx'
        linarith
    · have hkm : k.1 < m := by omega
      have hlo := hpk.2.2.1
      simp only [otherHalfSubBandLower, hkm, ↓reduceDIte] at hlo
      by_cases heq : i.1 = k.1
      · have hfin : (⟨k.1, hkm⟩ : Fin m) = i := Fin.ext heq.symm
        rw [hfin] at hlo
        linarith
      · have hord := hS.ordered ⟨k.1, hkm⟩ i (show k.1 < i.1 by omega) (p.1, p.2.1) hx'
        linarith

/-- Any preconnected subset of `E₁ \ Σ` meeting sub-band `R_k` stays entirely inside `R_k`. -/
theorem OtherHalfOrderedSheets.preconnected_subset_subBand {r_in r_out φ_a φ_b : ℝ}
    {u : ℝ × ℝ → ℝ} {m : ℕ} {g : Fin m → ℝ × ℝ → ℝ}
    (hS : OtherHalfOrderedSheets r_in r_out φ_a φ_b u g)
    {C : Set (Fin 3 → ℝ)} (hCconn : IsPreconnected C)
    (hCsub : C ⊆ otherHalfBandSpace r_in r_out φ_a φ_b u \
      (⋃ i : Fin m, otherHalfStripGraph r_in r_out φ_a φ_b (g i)))
    {k : Fin (m + 1)} (hmeet : (C ∩ otherHalfSubBand r_in r_out φ_a φ_b u g k).Nonempty) :
    C ⊆ otherHalfSubBand r_in r_out φ_a φ_b u g k := by
  let U := otherHalfSubBand r_in r_out φ_a φ_b u g k
  let V := ⋃ (j : Fin (m + 1)) (_ : j ≠ k), otherHalfSubBand r_in r_out φ_a φ_b u g j
  have hUopen : IsOpen U := hS.subBand_isOpen k
  have hVopen : IsOpen V := isOpen_biUnion fun j _ => hS.subBand_isOpen j
  have hdisj : Disjoint U V := by
    rw [Set.disjoint_left]
    intro P hPU hPV
    obtain ⟨j, hj, hPj⟩ := mem_iUnion₂.mp hPV
    exact Set.disjoint_left.mp (hS.subBand_disjoint hj.symm) hPU hPj
  have hcov : C ⊆ U ∪ V := by
    intro P hP
    have hmem := hS.subBand_cover ▸ hCsub hP
    obtain ⟨j, hPj⟩ := mem_iUnion.mp hmem
    by_cases hjk : j = k
    · exact Or.inl (by dsimp [U]; rwa [← hjk])
    · exact Or.inr (mem_iUnion₂.mpr ⟨j, hjk, hPj⟩)
  exact hCconn.subset_left_of_subset_union hUopen hVopen hdisj hcov hmeet

/-! ### 3. Lemma A: Inner-radius reduction (`cm3-case-i-and-ii13b.md` §1.2) -/

/-- **Lemma A (inner-radius reduction).**
Let `r_in ≤ r_in' < r_out` in the same band `u`. Assume Hypothesis (a) at `r_in`: every connected
component of `E₁(r_in) ∩ S` is a continuous graph over `(r_in, r_out) × (φ_a, φ_b)`.
If `E₁(r_in') ∩ S` is nonempty and preconnected (in particular, a single `N`-valued graph), then
`E₁(r_in) ∩ S` is nonempty, connected, and equals a single continuous graph over
`(r_in, r_out) × (φ_a, φ_b)`. -/
theorem otherHalf_lemmaA_inner_radius_reduction
    {r_in r_in' r_out φ_a φ_b : ℝ} {u : ℝ × ℝ → ℝ}
    (hB : OtherHalfBand r_in r_out φ_a φ_b u)
    (hle : r_in ≤ r_in') (hlt : r_in' < r_out) {S : Set (Fin 3 → ℝ)}
    (partA : ∀ p ∈ otherHalfBandSpace r_in r_out φ_a φ_b u ∩ S,
      ∃ g : ℝ × ℝ → ℝ, ContinuousOn g (otherHalfBandStrip r_in r_out φ_a φ_b) ∧
        (∀ x ∈ otherHalfBandStrip r_in r_out φ_a φ_b,
          u (x.1, x.2 + 2 * Real.pi) < g x ∧ g x < u x) ∧
        connectedComponentIn (otherHalfBandSpace r_in r_out φ_a φ_b u ∩ S) p =
          otherHalfStripGraph r_in r_out φ_a φ_b g)
    (hNonempty' : (otherHalfBandSpace r_in' r_out φ_a φ_b u ∩ S).Nonempty)
    (hConn' : IsPreconnected (otherHalfBandSpace r_in' r_out φ_a φ_b u ∩ S)) :
    IsConnected (otherHalfBandSpace r_in r_out φ_a φ_b u ∩ S) ∧
      ∃ g : ℝ × ℝ → ℝ, ContinuousOn g (otherHalfBandStrip r_in r_out φ_a φ_b) ∧
        (∀ x ∈ otherHalfBandStrip r_in r_out φ_a φ_b,
          u (x.1, x.2 + 2 * Real.pi) < g x ∧ g x < u x) ∧
        otherHalfBandSpace r_in r_out φ_a φ_b u ∩ S =
          otherHalfStripGraph r_in r_out φ_a φ_b g := by
  have hsubE : otherHalfBandSpace r_in' r_out φ_a φ_b u ⊆
      otherHalfBandSpace r_in r_out φ_a φ_b u := by
    rintro _ ⟨p, ⟨⟨h1, h2⟩, h3, h4, h5⟩, rfl⟩
    exact ⟨p, ⟨⟨hle.trans_lt h1, h2⟩, h3, h4, h5⟩, rfl⟩
  have hsub : otherHalfBandSpace r_in' r_out φ_a φ_b u ∩ S ⊆
      otherHalfBandSpace r_in r_out φ_a φ_b u ∩ S :=
    inter_subset_inter_left S hsubE
  obtain ⟨p₀, hp₀'⟩ := hNonempty'
  have hp₀ : p₀ ∈ otherHalfBandSpace r_in r_out φ_a φ_b u ∩ S := hsub hp₀'
  have hcore : otherHalfBandSpace r_in' r_out φ_a φ_b u ∩ S ⊆
      connectedComponentIn (otherHalfBandSpace r_in r_out φ_a φ_b u ∩ S) p₀ :=
    hConn'.subset_connectedComponentIn hp₀' hsub
  obtain ⟨g₀, hcg₀, hbg₀, hcomp₀⟩ := partA p₀ hp₀
  have hall : otherHalfBandSpace r_in r_out φ_a φ_b u ∩ S =
      connectedComponentIn (otherHalfBandSpace r_in r_out φ_a φ_b u ∩ S) p₀ := by
    refine Subset.antisymm (fun q hq => ?_) (connectedComponentIn_subset _ _)
    obtain ⟨gq, -, hbgq, hcompq⟩ := partA q hq
    let ρ₀ : ℝ := (r_in' + r_out) / 2
    let φ₀ : ℝ := (φ_a + φ_b) / 2
    have hρ₀ : ρ₀ ∈ Ioo r_in' r_out := ⟨by dsimp [ρ₀]; linarith, by dsimp [ρ₀]; linarith⟩
    have hφ₀ : φ₀ ∈ Ioo φ_a φ_b := ⟨by dsimp [φ₀]; linarith [hB.angles], by dsimp [φ₀]; linarith [hB.angles]⟩
    have hxS : (ρ₀, φ₀) ∈ otherHalfBandStrip r_in r_out φ_a φ_b :=
      ⟨⟨hle.trans_lt hρ₀.1, hρ₀.2⟩, hφ₀⟩
    let q₀ : Fin 3 → ℝ := otherHalfBandMap (ρ₀, φ₀, gq (ρ₀, φ₀))
    have hq₀_in_compq : q₀ ∈ connectedComponentIn (otherHalfBandSpace r_in r_out φ_a φ_b u ∩ S) q := by
      rw [hcompq]
      exact ⟨(ρ₀, φ₀), hxS, rfl⟩
    have hq₀_in_S : q₀ ∈ S := (connectedComponentIn_subset _ _ hq₀_in_compq).2
    have hq₀_in_E' : q₀ ∈ otherHalfBandSpace r_in' r_out φ_a φ_b u :=
      ⟨(ρ₀, φ₀, gq (ρ₀, φ₀)), ⟨hρ₀, hφ₀, (hbgq (ρ₀, φ₀) hxS).1, (hbgq (ρ₀, φ₀) hxS).2⟩, rfl⟩
    have hq₀_in_comp0 : q₀ ∈ connectedComponentIn (otherHalfBandSpace r_in r_out φ_a φ_b u ∩ S) p₀ :=
      hcore ⟨hq₀_in_E', hq₀_in_S⟩
    have heq : connectedComponentIn (otherHalfBandSpace r_in r_out φ_a φ_b u ∩ S) q =
        connectedComponentIn (otherHalfBandSpace r_in r_out φ_a φ_b u ∩ S) p₀ :=
      (connectedComponentIn_eq hq₀_in_compq).trans (connectedComponentIn_eq hq₀_in_comp0).symm
    exact heq ▸ mem_connectedComponentIn hq
  refine ⟨⟨⟨p₀, hp₀⟩, ?_⟩, g₀, hcg₀, hbg₀, hall.trans hcomp₀⟩
  rw [hall]
  exact isPreconnected_connectedComponentIn

/-- Opposite orientation transfers from `E₁(r_in') ∩ S` to all of `E₁(r_in) ∩ S` once `E₁(r_in) ∩ S`
is connected. -/
theorem otherHalf_lemmaA_orientation_transfer
    {r_in r_in' r_out φ_a φ_b : ℝ} {u : ℝ × ℝ → ℝ}
    (hle : r_in ≤ r_in') {S : Set (Fin 3 → ℝ)}
    (hConn : IsPreconnected (otherHalfBandSpace r_in r_out φ_a φ_b u ∩ S))
    (hNonempty' : (otherHalfBandSpace r_in' r_out φ_a φ_b u ∩ S).Nonempty)
    {ν : (Fin 3 → ℝ) → ℝ}
    (hcont : ContinuousOn ν (otherHalfBandSpace r_in r_out φ_a φ_b u ∩ S))
    (hne : ∀ P ∈ otherHalfBandSpace r_in r_out φ_a φ_b u ∩ S, ν P ≠ 0)
    (hneg' : ∀ P ∈ otherHalfBandSpace r_in' r_out φ_a φ_b u ∩ S, ν P < 0) :
    ∀ P ∈ otherHalfBandSpace r_in r_out φ_a φ_b u ∩ S, ν P < 0 := by
  obtain ⟨P₀, hP₀'⟩ := hNonempty'
  have hP₀ : P₀ ∈ otherHalfBandSpace r_in r_out φ_a φ_b u ∩ S := by
    refine ⟨?_, hP₀'.2⟩
    obtain ⟨p, ⟨⟨h1, h2⟩, h3, h4, h5⟩, rfl⟩ := hP₀'.1
    exact ⟨p, ⟨⟨hle.trans_lt h1, h2⟩, h3, h4, h5⟩, rfl⟩
  have hP₀neg : ν P₀ < 0 := hneg' P₀ hP₀'
  have him : IsPreconnected (ν '' (otherHalfBandSpace r_in r_out φ_a φ_b u ∩ S)) :=
    hConn.image ν hcont
  intro P hP
  by_contra hnot
  push Not at hnot
  obtain ⟨Q, hQ, hQ0⟩ := him.Icc_subset ⟨P₀, hP₀, rfl⟩ ⟨P, hP, rfl⟩ ⟨hP₀neg.le, hnot⟩
  exact hne Q hQ hQ0

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.OtherHalfBand.map_injOn
#print axioms TwoAxisHelicoid.OtherHalfBand.space_isOpen
#print axioms TwoAxisHelicoid.OtherHalfBand.homeomorph
#print axioms TwoAxisHelicoid.otherHalf_ordered_disjoint_graphs
#print axioms TwoAxisHelicoid.OtherHalfOrderedSheets.subBand_isOpen
#print axioms TwoAxisHelicoid.OtherHalfOrderedSheets.subBand_disjoint
#print axioms TwoAxisHelicoid.OtherHalfOrderedSheets.subBand_cover
#print axioms TwoAxisHelicoid.OtherHalfOrderedSheets.preconnected_subset_subBand
#print axioms TwoAxisHelicoid.otherHalf_lemmaA_inner_radius_reduction
#print axioms TwoAxisHelicoid.otherHalf_lemmaA_orientation_transfer
