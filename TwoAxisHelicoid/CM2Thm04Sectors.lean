import TwoAxisHelicoid.ExponentialPolarLength
import TwoAxisHelicoid.ExponentialPolarArea
import TwoAxisHelicoid.NormalIntrinsicBallInjective
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Metric.ChartDistance.FirstExit

/-!
# CM II Theorem 0.4, Steps 5–8: intrinsic sectors, curvature mass splitting, Riccati comparison,
sector Gauss–Bonnet, and intrinsic ball containment

This module develops the intrinsic sector geometry used in CM II Theorem 0.4 (pp. 10–12):

* **Definitions**: `polarSector`, `intrinsicSector`, `sectorArcLength`, `sectorPotentialMass`.
* **Step 5 (4.5)–(4.6)**: `cm2_exists_equal_arc_partition` partitions `∂B_R` into `m` disjoint
  angular intervals of exact length `L_arc` whenever `m * L_arc ≤ L(R)`; `cm2_intrinsicSector_disjoint`
  gives disjointness of the corresponding intrinsic sectors.
* **Step 6 (4.7)–(4.8)**: `cm2_sectorPotentialMass_sum_le_polarDiskPotential` splits the curvature
  potential mass additively across disjoint sectors; `cm2_pigeonhole_two_masses` extracts at least
  `n` sectors out of `2n` simultaneously satisfying both mass bounds.
* **Step 7 (4.9)**: `cm2_signedPolarDensity_convex_monotone` and `cm2_sectorArcLength_ratio_monotone`
  prove the Riccati/Rauch comparison under `K ≤ 0` (`∂_r J ≥ 1`, `J(r, θ) ≥ r`, `r ↦ J(r, θ)/r`
  nondecreasing); `cm2_polar_angle_lift`, `cm2_intrinsic_ball_subset_sector`, and
  `cm2_intrinsic_ball_subset_sector_of_ref_radius` prove intrinsic ball containment `B_δ(y) ⊆ S̃`.
* **Step 8 (4.10)**: `cm2_sector_arcLength_radial_derivative_gauss_bonnet` proves Gauss–Bonnet
  restricted to a sector: `∫_a^c ∂_r J(R, θ) dθ = (c - a) + ½ ∫_{S(R, a, c)} V`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
section CM2Thm04Sectors

open Set Function Bundle Manifold Complex Filter Metric MeasureTheory Topology InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Analysis
open scoped Manifold ContDiff Topology ENNReal NNReal TwoAxisHelicoid.PlateauOperators RealInnerProductSpace

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-! ### Sector definitions -/

/-- Polar parameter sector `{r e^{iθ} : 0 < r ≤ R, a < θ < c}` in `ℂ`. -/
def polarSector (R a c : ℝ) : Set ℂ :=
  {z : ℂ | ∃ r ∈ Ioc (0 : ℝ) R, ∃ θ ∈ Ioo a c, z = polarCartesian (polarParameterCLM (r, θ))}

/-- Intrinsic sector `exp_p(polarSector R a c)` on a surface `(M, g)`. -/
def intrinsicSector {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M) (R a c : ℝ) : Set M :=
  framedExpMap g p '' polarSector R a c

/-- Arc length of the angular segment `θ ∈ [a, c]` on the metric circle of radius `r`. -/
def sectorArcLength (b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (r a c : ℝ) : ℝ :=
  ∫ θ in a..c, signedPolarDensity b (polarParameterCLM (r, θ))

/-- Curvature potential mass integrated over the polar sector `(r, θ) ∈ [0, R] × [a, c]`. -/
def sectorPotentialMass (b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (V : ℂ → ℝ) (R a c : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..R, ∫ θ in a..c,
    V (polarCartesian (polarParameterCLM (r, θ))) * signedPolarDensity b (polarParameterCLM (r, θ))

/-! ### Step 5: Equal arc-length partition and sector disjointness -/

theorem cm2_sectorArcLength_nonneg (b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ)
    {r a c : ℝ} (hr : 0 ≤ r) (hac : a ≤ c) :
    0 ≤ sectorArcLength b r a c :=
  intervalIntegral.integral_nonneg hac fun θ _ => signedPolarDensity_parameter_nonneg b hr θ

theorem cm2_sectorArcLength_add_adjacent {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ}
    (smoothB : ContDiff ℝ ∞ b) (positive : ∀ z v, v ≠ 0 → 0 < b z v v)
    (r a u c : ℝ) :
    sectorArcLength b r a u + sectorArcLength b r u c = sectorArcLength b r a c := by
  have hcont : Continuous (fun θ : ℝ => signedPolarDensity b (polarParameterCLM (r, θ))) :=
    (signedPolarDensity_smooth smoothB positive).continuous.comp
      (polarParameterCLM.continuous.comp (continuous_const.prodMk continuous_id))
  exact intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable a u) (hcont.intervalIntegrable u c)

/-- **Step 5 (CM II (4.5))**: if `m * L_arc ≤ L(R)` with `R > 0`, `L_arc > 0`, there exist
strictly increasing angles `0 = θ₀ < θ₁ < ... < θ_m ≤ 2π` such that each arc `[θ_i, θ_{i+1}]`
has exact length `L_arc`. -/
theorem cm2_exists_equal_arc_partition {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ}
    (smoothB : ContDiff ℝ ∞ b) (positive : ∀ z v, v ≠ 0 → 0 < b z v v)
    {R L_arc : ℝ} (hL : 0 < L_arc) :
    ∀ m : ℕ, (m : ℝ) * L_arc ≤ polarLength (signedPolarDensity b) R →
      ∃ θ : Fin (m + 1) → ℝ,
        θ 0 = 0 ∧ θ (Fin.last m) ≤ 2 * Real.pi ∧ StrictMono θ ∧
        ∀ i : Fin m, sectorArcLength b R (θ i.castSucc) (θ i.succ) = L_arc := by
  have hcont : Continuous (fun φ : ℝ => signedPolarDensity b (polarParameterCLM (R, φ))) :=
    (signedPolarDensity_smooth smoothB positive).continuous.comp
      (polarParameterCLM.continuous.comp (continuous_const.prodMk continuous_id))
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨fun _ => 0, rfl, by linarith [Real.pi_pos], fun i j hij => ?_, fun i => Fin.elim0 i⟩
    omega
  | succ m ih =>
    intro hm
    have hm' : (m : ℝ) * L_arc ≤ polarLength (signedPolarDensity b) R := by
      have : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := Nat.cast_succ m
      rw [this] at hm
      linarith
    obtain ⟨θ, hθ0, hθlast, hθmono, hθlen⟩ := ih hm'
    -- Sum of the first `m` arc lengths equals `sectorArcLength b R 0 (θ (Fin.last m))`
    have hsum : ∀ k : Fin (m + 1), sectorArcLength b R 0 (θ k) = (k.1 : ℝ) * L_arc := by
      intro ⟨k, hk⟩
      induction k with
      | zero =>
        change sectorArcLength b R 0 (θ 0) = (0 : ℕ) * L_arc
        rw [hθ0]; simp [sectorArcLength]
      | succ k ihk =>
        have hklt : k < m := Nat.lt_of_succ_lt_succ hk
        have h1 := ihk (Nat.lt_trans hklt (Nat.lt_succ_self m))
        have hstep := hθlen ⟨k, hklt⟩
        have hcast : (⟨k, hklt⟩ : Fin m).castSucc = ⟨k, Nat.lt_trans hklt (Nat.lt_succ_self m)⟩ := rfl
        have hsucc : (⟨k, hklt⟩ : Fin m).succ = ⟨k + 1, hk⟩ := rfl
        rw [hcast, hsucc] at hstep
        have hadd := cm2_sectorArcLength_add_adjacent smoothB positive R 0
          (θ ⟨k, Nat.lt_trans hklt (Nat.lt_succ_self m)⟩) (θ ⟨k + 1, hk⟩)
        rw [h1, hstep] at hadd
        rw [← hadd, Nat.cast_succ]
        ring
    let a := θ (Fin.last m)
    have hrem : L_arc ≤ sectorArcLength b R a (2 * Real.pi) := by
      have htot := cm2_sectorArcLength_add_adjacent smoothB positive R 0 a (2 * Real.pi)
      have h0a : sectorArcLength b R 0 a = (m : ℝ) * L_arc := hsum (Fin.last m)
      have hfull : sectorArcLength b R 0 (2 * Real.pi) = polarLength (signedPolarDensity b) R := rfl
      have hm1 : ((m + 1 : ℕ) : ℝ) * L_arc = (m : ℝ) * L_arc + L_arc := by
        rw [Nat.cast_succ]; ring
      linarith
    let f : ℝ → ℝ := fun t => sectorArcLength b R a t
    have hfcont : ContinuousOn f (Icc a (2 * Real.pi)) :=
      (intervalIntegral.continuous_primitive (fun u v => hcont.intervalIntegrable u v) a).continuousOn
    have hfa : f a = 0 := by simp [f, sectorArcLength]
    have hmem : L_arc ∈ Icc (f a) (f (2 * Real.pi)) := ⟨by linarith, hrem⟩
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc hθlast hfcont hmem
    have hat : a < t := by
      rcases eq_or_lt_of_le ht.1 with rfl | hlt
      · linarith [hfa, hft]
      · exact hlt
    let θ' : Fin (m + 2) → ℝ := Fin.snoc θ t
    have hθ'0 : θ' 0 = 0 := by
      have h0 : (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc := rfl
      rw [h0]; simp [θ', hθ0]
    have hθ'last : θ' (Fin.last (m + 1)) ≤ 2 * Real.pi := by
      simp [θ', ht.2]
    have hθ'mono : StrictMono θ' := by
      intro i j
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · intro hij
        exact absurd hij (not_lt.mpr (Fin.le_last j))
      · refine Fin.lastCases ?_ (fun j' => ?_) j
        · intro _
          simp only [θ', Fin.snoc_castSucc, Fin.snoc_last]
          exact lt_of_le_of_lt (hθmono.monotone (Fin.le_last i')) hat
        · intro hij
          simp only [θ', Fin.snoc_castSucc]
          exact hθmono (Fin.castSucc_lt_castSucc_iff.mp hij)
    refine ⟨θ', hθ'0, hθ'last, hθ'mono, ?_⟩
    intro i
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · have h2 : (Fin.last m : Fin (m + 1)).succ = Fin.last (m + 1) := rfl
      rw [h2]
      simp only [θ', Fin.snoc_castSucc, Fin.snoc_last]
      exact hft
    · have h2 : i'.castSucc.succ = i'.succ.castSucc := rfl
      rw [h2]
      simp only [θ', Fin.snoc_castSucc]
      exact hθlen i'

theorem cm2_polarCartesian_eq_iff_mod_two_pi {r₁ r₂ θ₁ θ₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hθ : |θ₁ - θ₂| < 2 * Real.pi)
    (heq : polarCartesian (polarParameterCLM (r₁, θ₁)) =
      polarCartesian (polarParameterCLM (r₂, θ₂))) :
    r₁ = r₂ ∧ θ₁ = θ₂ := by
  have hnorm : r₁ = r₂ := by
    have h1 := congrArg norm heq
    rw [polarCartesian_parameter_norm hr₁.le, polarCartesian_parameter_norm hr₂.le] at h1
    exact h1
  subst hnorm
  have hexp : Complex.exp ((θ₁ : ℂ) * I) = Complex.exp ((θ₂ : ℂ) * I) := by
    have h1 : (r₁ : ℂ) * Complex.exp ((θ₁ : ℂ) * I) = (r₁ : ℂ) * Complex.exp ((θ₂ : ℂ) * I) := by
      simpa [polarCartesian, polarParameterCLM_apply, polarUnitDirection, Complex.real_smul] using heq
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr₁.ne') h1
  rw [Complex.exp_eq_exp_iff_exists_int] at hexp
  obtain ⟨k, hk⟩ := hexp
  have him : θ₁ = θ₂ + k * (2 * Real.pi) := by
    have h := congrArg Complex.im hk
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.add_im, Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat,
      Complex.im_ofNat, mul_one, mul_zero, add_zero, zero_mul, sub_zero] at h
    linarith
  have hk0 : k = 0 := by
    by_contra hkne
    have habs : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hkne
    have hdiff : |θ₁ - θ₂| = |(k : ℝ)| * (2 * Real.pi) := by
      rw [show θ₁ - θ₂ = (k : ℝ) * (2 * Real.pi) by linarith, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    nlinarith [Real.pi_pos]
  rw [hk0] at him
  exact ⟨rfl, by simpa using him⟩

/-- Disjoint angular subintervals of `[0, 2π]` yield disjoint polar sectors. -/
theorem cm2_polarSector_disjoint {R a₁ c₁ a₂ c₂ : ℝ}
    (h1 : 0 ≤ a₁) (h2 : c₁ ≤ a₂) (h3 : c₂ ≤ 2 * Real.pi) :
    Disjoint (polarSector R a₁ c₁) (polarSector R a₂ c₂) := by
  rw [Set.disjoint_left]
  rintro z ⟨r₁, hr₁, θ₁, hθ₁, hz₁⟩ ⟨r₂, hr₂, θ₂, hθ₂, hz₂⟩
  have habs : |θ₁ - θ₂| < 2 * Real.pi := by
    rw [abs_lt]
    constructor <;> linarith [hθ₁.1, hθ₁.2, hθ₂.1, hθ₂.2]
  have ⟨_, hθeq⟩ := cm2_polarCartesian_eq_iff_mod_two_pi hr₁.1 hr₂.1 habs (hz₁.symm.trans hz₂)
  linarith [hθ₁.2, hθ₂.1]

/-- Disjoint angular subintervals of `[0, 2π]` yield disjoint intrinsic sectors whenever
`framedExpMap g p` is injective on `ball 0 R_ext` (`R < R_ext`). -/
theorem cm2_intrinsicSector_disjoint {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M) {R R_ext a₁ c₁ a₂ c₂ : ℝ}
    (hR : R < R_ext) (hinj : InjOn (framedExpMap g p) (ball (0 : ℂ) R_ext))
    (h1 : 0 ≤ a₁) (h2 : c₁ ≤ a₂) (h3 : c₂ ≤ 2 * Real.pi) :
    Disjoint (intrinsicSector g p R a₁ c₁) (intrinsicSector g p R a₂ c₂) := by
  have hsub : ∀ a c, polarSector R a c ⊆ ball (0 : ℂ) R_ext := by
    rintro a c z ⟨r, hr, θ, _, rfl⟩
    rw [mem_ball_zero_iff, polarCartesian_parameter_norm hr.1.le]
    exact lt_of_le_of_lt hr.2 hR
  rw [Set.disjoint_left]
  rintro q ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hq⟩
  have hz : z₁ = z₂ := hinj (hsub a₁ c₁ hz₁) (hsub a₂ c₂ hz₂) hq.symm
  exact Set.disjoint_left.mp (cm2_polarSector_disjoint h1 h2 h3) hz₁ (hz ▸ hz₂)

/-! ### Step 6: Curvature mass splitting and two-mass pigeonhole (CM II (4.7)–(4.8)) -/

/-- The curvature mass of a monotone angular partition of `[0, 2π]` is bounded by the total
disk curvature potential `polarDiskPotential b V R`. -/
theorem cm2_sectorPotentialMass_sum_le_polarDiskPotential {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ}
    (smoothB : ContDiff ℝ ∞ b)
    (symmetric : ∀ z u v, b z u v = b z v u)
    (positive : ∀ z v, v ≠ 0 → 0 < b z v v)
    (gauss : ∀ z v, b z z v = inner ℝ z v)
    (origin : ∀ u v, b 0 u v = inner ℝ u v)
    {V : ℂ → ℝ} (continuousV : Continuous V) (nonnegV : ∀ z, 0 ≤ V z)
    {R : ℝ} (hR : 0 ≤ R) {m : ℕ} {θ : Fin (m + 1) → ℝ}
    (hθ0 : 0 ≤ θ 0) (hθlast : θ (Fin.last m) ≤ 2 * Real.pi) :
    (∑ i : Fin m, sectorPotentialMass b V R (θ i.castSucc) (θ i.succ)) ≤
      polarDiskPotential b V R := by
  let f : ℝ → ℝ → ℝ := fun r φ =>
    V (polarCartesian (polarParameterCLM (r, φ))) * signedPolarDensity b (polarParameterCLM (r, φ))
  have hfcont : Continuous (fun p : ℝ × ℝ => f p.1 p.2) :=
    (continuousV.comp (polarCartesian_smooth.continuous.comp polarParameterCLM.continuous)).mul
      ((signedPolarDensity_smooth smoothB positive).continuous.comp polarParameterCLM.continuous)
  have hint_r : ∀ a c : ℝ, IntervalIntegrable (fun r => ∫ φ in a..c, f r φ) volume 0 R :=
    fun a c => (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hfcont a c).intervalIntegrable 0 R
  have hsum_eq : (∑ i : Fin m, sectorPotentialMass b V R (θ i.castSucc) (θ i.succ)) =
      sectorPotentialMass b V R (θ 0) (θ (Fin.last m)) := by
    change (∑ i : Fin m, ∫ r in (0 : ℝ)..R, ∫ φ in (θ i.castSucc)..(θ i.succ), f r φ) =
      ∫ r in (0 : ℝ)..R, ∫ φ in (θ 0)..(θ (Fin.last m)), f r φ
    rw [← intervalIntegral.integral_finsetSum fun i _ => hint_r (θ i.castSucc) (θ i.succ)]
    apply intervalIntegral.integral_congr
    intro r _
    have hcont_r : Continuous (f r) := hfcont.comp (continuous_const.prodMk continuous_id)
    have htel : ∀ (k : ℕ) (α : Fin (k + 1) → ℝ),
        (∑ i : Fin k, ∫ φ in (α i.castSucc)..(α i.succ), f r φ) =
          ∫ φ in (α 0)..(α (Fin.last k)), f r φ := by
      intro k
      induction k with
      | zero => intro α; simp
      | succ k ih =>
        intro α
        rw [Fin.sum_univ_castSucc]
        have hprev := ih (fun j => α j.castSucc)
        have hcs : ∀ i : Fin k, i.castSucc.succ = i.succ.castSucc := fun _ => rfl
        have h0 : (0 : Fin (k + 1)).castSucc = (0 : Fin (k + 2)) := rfl
        have hsucc : (Fin.last k : Fin (k + 1)).succ = Fin.last (k + 1) := rfl
        simp_rw [hcs]
        rw [hprev, h0, hsucc]
        exact intervalIntegral.integral_add_adjacent_intervals
          (hcont_r.intervalIntegrable _ _) (hcont_r.intervalIntegrable _ _)
    exact htel m θ
  rw [hsum_eq, polarDiskPotential_eq_integral smoothB.continuous symmetric gauss origin
    continuousV hR]
  have hper : ∀ r : ℝ, Function.Periodic (f r) (2 * Real.pi) := fun r φ => by
    dsimp only [f]
    have h1 : polarCartesian (polarParameterCLM (r, φ + 2 * Real.pi)) =
        polarCartesian (polarParameterCLM (r, φ)) := by
      simp [polarCartesian, polarParameterCLM_apply, polarUnitDirection_periodic φ]
    have h2 : signedPolarDensity b (polarParameterCLM (r, φ + 2 * Real.pi)) =
        signedPolarDensity b (polarParameterCLM (r, φ)) :=
      signedPolarDensity_angular_periodic b r φ
    rw [h1, h2]
  refine intervalIntegral.integral_mono_on hR (hint_r (θ 0) (θ (Fin.last m)))
    ((polarPotentialIntegral_continuous smoothB positive continuousV).intervalIntegrable 0 R) ?_
  intro r hr
  have hshift : polarPotentialIntegral b V r = ∫ φ in (0 : ℝ)..(2 * Real.pi), f r φ := by
    change (∫ φ in (-Real.pi)..Real.pi, f r φ) = ∫ φ in (0 : ℝ)..(2 * Real.pi), f r φ
    have h := (hper r).intervalIntegral_add_eq (-Real.pi) 0
    simpa only [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] using h
  rw [hshift]
  have hcont_r : Continuous (f r) := hfcont.comp (continuous_const.prodMk continuous_id)
  have hnn : ∀ φ, 0 ≤ f r φ := fun φ =>
    mul_nonneg (nonnegV _) (signedPolarDensity_parameter_nonneg b hr.1 φ)
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    (hcont_r.intervalIntegrable (μ := volume) 0 (θ 0))
    (hcont_r.intervalIntegrable (μ := volume) (θ 0) (θ (Fin.last m)))
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (hcont_r.intervalIntegrable (μ := volume) 0 (θ (Fin.last m)))
    (hcont_r.intervalIntegrable (μ := volume) (θ (Fin.last m)) (2 * Real.pi))
  have hleft : 0 ≤ ∫ φ in (0 : ℝ)..(θ 0), f r φ :=
    intervalIntegral.integral_nonneg hθ0 fun φ _ => hnn φ
  have hright : 0 ≤ ∫ φ in (θ (Fin.last m))..(2 * Real.pi), f r φ :=
    intervalIntegral.integral_nonneg hθlast fun φ _ => hnn φ
  change (∫ φ in (θ 0)..(θ (Fin.last m)), f r φ) ≤ ∫ φ in (0 : ℝ)..(2 * Real.pi), f r φ
  linarith

/-- **Step 6 (CM II (4.7)–(4.8))**: two-mass pigeonhole. Given `2n` indices (`n ≥ 1`) with two
nonnegative weight functions `W₁, W₂` whose sums are at most `M₁, M₂`, at least `n` indices
simultaneously satisfy `W₁ i ≤ 2 M₁ / n` and `W₂ i ≤ 2 M₂ / n`. -/
theorem cm2_pigeonhole_two_masses {ι : Type*} [DecidableEq ι] (s : Finset ι) {n : ℕ}
    (hn : 1 ≤ n) (hcard : s.card = 2 * n)
    (W₁ W₂ : ι → ℝ) {M₁ M₂ : ℝ}
    (hW₁nn : ∀ i ∈ s, 0 ≤ W₁ i) (hW₂nn : ∀ i ∈ s, 0 ≤ W₂ i)
    (hW₁sum : ∑ i ∈ s, W₁ i ≤ M₁) (hW₂sum : ∑ i ∈ s, W₂ i ≤ M₂) :
    ∃ G ⊆ s, n ≤ G.card ∧ ∀ i ∈ G, W₁ i ≤ 2 * M₁ / n ∧ W₂ i ≤ 2 * M₂ / n := by
  classical
  have hnPos : (0 : ℝ) < n := by exact_mod_cast hn
  let bad₁ := s.filter fun i => 2 * M₁ / n < W₁ i
  let bad₂ := s.filter fun i => 2 * M₂ / n < W₂ i
  have hbad_bound : ∀ (W : ι → ℝ) (M : ℝ), (∀ i ∈ s, 0 ≤ W i) → (∑ i ∈ s, W i ≤ M) →
      2 * (s.filter fun i => 2 * M / n < W i).card < n := by
    intro W M hnn hsum
    set B := s.filter fun i => 2 * M / n < W i
    by_contra hge
    have hge' : n ≤ 2 * B.card := not_lt.mp hge
    have hBpos : 0 < B.card := by omega
    have hBne : B.Nonempty := Finset.card_pos.mp hBpos
    have hstrict : (B.card : ℝ) * (2 * M / n) < ∑ i ∈ B, W i := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_lt_sum_of_nonempty hBne fun i hi => (Finset.mem_filter.mp hi).2
    have hleM : ∑ i ∈ B, W i ≤ M :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ s)
        fun i hi _ => hnn i hi).trans hsum
    have hMnn : 0 ≤ M := (Finset.sum_nonneg hnn).trans hsum
    have hgeR : (n : ℝ) ≤ 2 * (B.card : ℝ) := by exact_mod_cast hge'
    have hmul : M ≤ (B.card : ℝ) * (2 * M / n) := by
      have h1 : M * (n : ℝ) ≤ M * (2 * (B.card : ℝ)) :=
        mul_le_mul_of_nonneg_left hgeR hMnn
      have h2 : M * (2 * (B.card : ℝ)) = (B.card : ℝ) * (2 * M) := by ring
      rw [mul_div_assoc', le_div_iff₀ hnPos]
      linarith
    linarith
  have h1 : 2 * bad₁.card < n := hbad_bound W₁ M₁ hW₁nn hW₁sum
  have h2 : 2 * bad₂.card < n := hbad_bound W₂ M₂ hW₂nn hW₂sum
  let G := s \ (bad₁ ∪ bad₂)
  refine ⟨G, Finset.sdiff_subset, ?_, ?_⟩
  · have hunion : (bad₁ ∪ bad₂).card ≤ bad₁.card + bad₂.card := Finset.card_union_le _ _
    have hsub : s.card - (bad₁ ∪ bad₂).card ≤ G.card := Finset.le_card_sdiff _ _
    omega
  · intro i hi
    rw [Finset.mem_sdiff, Finset.mem_union] at hi
    push Not at hi
    refine ⟨not_lt.mp fun hlt => hi.2.1 (Finset.mem_filter.mpr ⟨hi.1, hlt⟩),
      not_lt.mp fun hlt => hi.2.2 (Finset.mem_filter.mpr ⟨hi.1, hlt⟩)⟩

/-! ### Step 7 & 8: Riccati/Rauch comparison and sector Gauss–Bonnet (CM II (4.9)–(4.10)) -/

/-- Radial derivative of `r ↦ j (polarParameterCLM (r, θ))` equals `radialPartial j`. -/
private theorem cm2_radial_hasDerivAt {j : ℂ → ℝ} (smoothJ : ContDiff ℝ ∞ j) (r θ : ℝ) :
    HasDerivAt (fun t : ℝ => j (polarParameterCLM (t, θ)))
      (radialPartial j (polarParameterCLM (r, θ))) r := by
  have hline : HasDerivAt (fun t : ℝ => polarParameterCLM (t, θ)) 1 r := by
    have h1 : (fun t : ℝ => polarParameterCLM (t, θ)) = fun t : ℝ => (t : ℂ) + (θ : ℂ) * I := by
      funext t; exact polarParameterCLM_apply t θ
    rw [h1]
    simpa using (Complex.ofRealCLM.hasFDerivAt (x := r)).hasDerivAt.add_const ((θ : ℂ) * I)
  have hcomp := ((smoothJ.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt r hline
  exact hcomp

/-- **Step 7 (Riccati/Rauch comparison under `K ≤ 0`)**: for a smooth planar Gauss metric with
nonpositive curvature on `ball 0 R`:
1. `1 ≤ ∂_r J(r, θ)` for `r ∈ [0, R]`;
2. `r ≤ J(r, θ)` for `r ∈ [0, R]`;
3. `r ↦ J(r, θ)` is monotone nondecreasing on `[0, R]`;
4. `0 < r₁ ≤ r₂ ≤ R` implies `(r₂ / r₁) * J(r₁, θ) ≤ J(r₂, θ)`. -/
theorem cm2_signedPolarDensity_convex_monotone {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ}
    (smoothB : ContDiff ℝ ∞ b)
    (symmetric : ∀ z u v, b z u v = b z v u)
    (positive : ∀ z v, v ≠ 0 → 0 < b z v v)
    (gauss : ∀ z v, b z z v = inner ℝ z v)
    (origin : ∀ u v, b 0 u v = inner ℝ u v)
    {R : ℝ} (hR : 0 ≤ R)
    (nonposK : ∀ z ∈ ball (0 : ℂ) R, 0 ≤ -2 * coefficientSectional b z 1 I)
    (θ : ℝ) :
    (∀ r ∈ Icc (0 : ℝ) R, 1 ≤ radialPartial (signedPolarDensity b) (polarParameterCLM (r, θ))) ∧
    (∀ r ∈ Icc (0 : ℝ) R, r ≤ signedPolarDensity b (polarParameterCLM (r, θ))) ∧
    MonotoneOn (fun r => signedPolarDensity b (polarParameterCLM (r, θ))) (Icc 0 R) ∧
    ∀ ⦃r₁ r₂ : ℝ⦄, 0 < r₁ → r₁ ≤ r₂ → r₂ ≤ R →
      (r₂ / r₁) * signedPolarDensity b (polarParameterCLM (r₁, θ)) ≤
        signedPolarDensity b (polarParameterCLM (r₂, θ)) := by
  let J : ℝ → ℝ := fun r => signedPolarDensity b (polarParameterCLM (r, θ))
  let J' : ℝ → ℝ := fun r => radialPartial (signedPolarDensity b) (polarParameterCLM (r, θ))
  let J'' : ℝ → ℝ := fun r =>
    radialPartial (radialPartial (signedPolarDensity b)) (polarParameterCLM (r, θ))
  have hsmJ : ContDiff ℝ ∞ (signedPolarDensity b) := signedPolarDensity_smooth smoothB positive
  have hsmJ' : ContDiff ℝ ∞ (radialPartial (signedPolarDensity b)) := radialPartial_smooth hsmJ
  have hsmJ'' : ContDiff ℝ ∞ (radialPartial (radialPartial (signedPolarDensity b))) :=
    radialPartial_smooth hsmJ'
  have hdJ : ∀ r, HasDerivAt J (J' r) r := fun r => cm2_radial_hasDerivAt hsmJ r θ
  have hdJ' : ∀ r, HasDerivAt J' (J'' r) r := fun r => cm2_radial_hasDerivAt hsmJ' r θ
  have hJ0 : J 0 = 0 := by
    simp only [J, polarParameterCLM_apply, Complex.ofReal_zero, zero_add, signedPolarDensity_axis]
  have hJ'0 : J' 0 = 1 := by
    simp only [J', radialPartial, polarParameterCLM_apply, Complex.ofReal_zero, zero_add]
    exact signedPolarDensity_radial_derivative_at_origin smoothB positive origin θ
  have hJ''nn : ∀ r ∈ Ioo (0 : ℝ) R, 0 ≤ J'' r := by
    intro r hr
    have hre : 0 < (polarParameterCLM (r, θ)).re := by simp [hr.1]
    have hjac := gauss_metric_jacobi smoothB symmetric positive gauss origin
      (polarParameterCLM (r, θ)) hre
    have hball : polarCartesian (polarParameterCLM (r, θ)) ∈ ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff, polarCartesian_parameter_norm hr.1.le]
      exact hr.2
    have hK := nonposK _ hball
    have hJnn := signedPolarDensity_parameter_nonneg b hr.1.le θ
    have hprod : 0 ≤ -2 * coefficientSectional b (polarCartesian (polarParameterCLM (r, θ))) 1 I *
        signedPolarDensity b (polarParameterCLM (r, θ)) := mul_nonneg hK hJnn
    change 0 ≤ radialPartial (radialPartial (signedPolarDensity b)) (polarParameterCLM (r, θ))
    linarith
  have hJ'mono : MonotoneOn J' (Icc 0 R) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 R)
      (fun r _ => (hdJ' r).continuousAt.continuousWithinAt)
      (fun r _ => (hdJ' r).differentiableAt.differentiableWithinAt)
      (fun r hr => by
        rw [interior_Icc] at hr
        rw [(hdJ' r).deriv]
        exact hJ''nn r hr)
  have hJ'ge1 : ∀ r ∈ Icc (0 : ℝ) R, 1 ≤ J' r := fun r hr => by
    rw [← hJ'0]; exact hJ'mono (left_mem_Icc.mpr hR) hr hr.1
  have hJge : ∀ r ∈ Icc (0 : ℝ) R, r ≤ J r := by
    intro r hr
    have hd : ∀ t, HasDerivAt (fun s => J s - s) (J' t - 1) t :=
      fun t => (hdJ t).sub (hasDerivAt_id t)
    have hmono : MonotoneOn (fun s => J s - s) (Icc 0 R) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 R)
        (fun t _ => (hd t).continuousAt.continuousWithinAt)
        (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [interior_Icc] at ht
          rw [(hd t).deriv]
          linarith [hJ'ge1 t (Ioo_subset_Icc_self ht)])
    have h0 : J 0 - 0 ≤ J r - r := hmono (left_mem_Icc.mpr hR) hr hr.1
    linarith [hJ0]
  have hJmono : MonotoneOn J (Icc 0 R) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 R)
      (fun r _ => (hdJ r).continuousAt.continuousWithinAt)
      (fun r _ => (hdJ r).differentiableAt.differentiableWithinAt)
      (fun r hr => by
        rw [interior_Icc] at hr
        rw [(hdJ r).deriv]
        linarith [hJ'ge1 r (Ioo_subset_Icc_self hr)])
  -- `g(r) := r * J'(r) - J(r)` has `g(0) = 0` and `g'(r) = r * J''(r) ≥ 0` on `(0, R)`
  have hg_nn : ∀ r ∈ Icc (0 : ℝ) R, 0 ≤ r * J' r - J r := by
    let g : ℝ → ℝ := fun r => r * J' r - J r
    have hdg : ∀ r, HasDerivAt g (r * J'' r) r := fun r => by
      have h1 : HasDerivAt (fun s => s * J' s) (1 * J' r + r * J'' r) r :=
        (hasDerivAt_id r).mul (hdJ' r)
      have h2 : HasDerivAt (fun s => s * J' s - J s) (1 * J' r + r * J'' r - J' r) r :=
        h1.sub (hdJ r)
      simpa only [one_mul, add_sub_cancel_left] using h2
    have hgmono : MonotoneOn g (Icc 0 R) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 R)
        (fun r _ => (hdg r).continuousAt.continuousWithinAt)
        (fun r _ => (hdg r).differentiableAt.differentiableWithinAt)
        (fun r hr => by
          rw [interior_Icc] at hr
          rw [(hdg r).deriv]
          exact mul_nonneg hr.1.le (hJ''nn r hr))
    intro r hr
    have h0 : g 0 ≤ g r := hgmono (left_mem_Icc.mpr hR) hr hr.1
    have hg0 : g 0 = 0 := by simp [g, hJ0]
    linarith
  refine ⟨hJ'ge1, hJge, hJmono, ?_⟩
  intro r₁ r₂ hr₁ h12 hr₂
  have hq_mono : MonotoneOn (fun r => J r / r) (Icc r₁ R) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc r₁ R) ?_ ?_ ?_
    · intro r hr
      have hrpos : 0 < r := lt_of_lt_of_le hr₁ hr.1
      exact ((hdJ r).continuousAt.div continuousAt_id hrpos.ne').continuousWithinAt
    · intro r hr
      rw [interior_Icc] at hr
      have hrpos : 0 < r := lt_trans hr₁ hr.1
      exact ((hdJ r).div (hasDerivAt_id r) hrpos.ne').differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Icc] at hr
      have hrpos : 0 < r := lt_trans hr₁ hr.1
      have hd : HasDerivAt (fun s => J s / s) ((J' r * r - J r * 1) / r ^ 2) r :=
        (hdJ r).div (hasDerivAt_id r) hrpos.ne'
      rw [hd.deriv]
      have hnum : 0 ≤ J' r * r - J r * 1 := by
        have h := hg_nn r ⟨hrpos.le, hr.2.le⟩
        linarith
      exact div_nonneg hnum (sq_nonneg r)
  have hle : J r₁ / r₁ ≤ J r₂ / r₂ :=
    hq_mono (left_mem_Icc.mpr (h12.trans hr₂)) ⟨h12, hr₂⟩ h12
  have hr₂pos : 0 < r₂ := lt_of_lt_of_le hr₁ h12
  have hmul := mul_le_mul_of_nonneg_left hle hr₂pos.le
  rw [mul_div_cancel₀ _ hr₂pos.ne'] at hmul
  simpa only [mul_div_assoc', div_mul_eq_mul_div] using hmul

/-- Integrating Riccati comparison in `θ`: `r ↦ sectorArcLength b r a c / r` is nondecreasing. -/
theorem cm2_sectorArcLength_ratio_monotone {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ}
    (smoothB : ContDiff ℝ ∞ b)
    (symmetric : ∀ z u v, b z u v = b z v u)
    (positive : ∀ z v, v ≠ 0 → 0 < b z v v)
    (gauss : ∀ z v, b z z v = inner ℝ z v)
    (origin : ∀ u v, b 0 u v = inner ℝ u v)
    {R r₁ r₂ a c : ℝ} (hr₁ : 0 < r₁) (h12 : r₁ ≤ r₂) (hr₂ : r₂ ≤ R) (hac : a ≤ c)
    (nonposK : ∀ z ∈ ball (0 : ℂ) R, 0 ≤ -2 * coefficientSectional b z 1 I) :
    (r₂ / r₁) * sectorArcLength b r₁ a c ≤ sectorArcLength b r₂ a c := by
  have hcont : ∀ r, Continuous (fun θ : ℝ => signedPolarDensity b (polarParameterCLM (r, θ))) :=
    fun r => (signedPolarDensity_smooth smoothB positive).continuous.comp
      (polarParameterCLM.continuous.comp (continuous_const.prodMk continuous_id))
  unfold sectorArcLength
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on hac
    ((hcont r₁).intervalIntegrable a c |>.const_mul _) ((hcont r₂).intervalIntegrable a c)
    fun θ _ => (cm2_signedPolarDensity_convex_monotone smoothB symmetric positive gauss origin
      (by linarith) nonposK θ).2.2.2 hr₁ h12 hr₂

/-- **Step 8 (CM II (4.10))**: Gauss–Bonnet restricted to an angular sector `[a, c]`:
`∫_a^c ∂_r J(R, θ) dθ = (c - a) + ½ sectorPotentialMass b V R a c`. -/
theorem cm2_sector_arcLength_radial_derivative_gauss_bonnet
    {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ} (smoothB : ContDiff ℝ ∞ b)
    (positive : ∀ z v, v ≠ 0 → 0 < b z v v)
    (origin : ∀ u v, b 0 u v = inner ℝ u v)
    {V : ℂ → ℝ}
    (jacobi : ∀ z : ℂ, 0 < z.re → V (polarCartesian z) * signedPolarDensity b z =
      2 * radialPartial (radialPartial (signedPolarDensity b)) z)
    {R : ℝ} (hR : 0 ≤ R) (a c : ℝ) :
    (∫ θ in a..c, radialPartial (signedPolarDensity b) (polarParameterCLM (R, θ))) =
      (c - a) + sectorPotentialMass b V R a c / 2 := by
  let j := signedPolarDensity b
  have hsmJ : ContDiff ℝ ∞ j := signedPolarDensity_smooth smoothB positive
  have hsmJ' : ContDiff ℝ ∞ (radialPartial j) := radialPartial_smooth hsmJ
  have hsmJ'' : ContDiff ℝ ∞ (radialPartial (radialPartial j)) := radialPartial_smooth hsmJ'
  let F : ℝ → ℝ := fun r => ∫ θ in a..c, radialPartial j (polarParameterCLM (r, θ))
  let F' : ℝ → ℝ := fun r => ∫ θ in a..c, radialPartial (radialPartial j) (polarParameterCLM (r, θ))
  have hFderiv : ∀ r, HasDerivAt F (F' r) r := by
    intro r
    let G : ℝ × ℝ → ℝ := radialPartial j ∘ polarParameterCLM
    have hsmG : ContDiff ℝ ∞ G := hsmJ'.comp polarParameterCLM.contDiff
    let D := fun θ : ℝ => (fderiv ℝ G (r, θ)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ)
    have hcontD : Continuous D :=
      (((contDiff_infty_iff_fderiv.mp hsmG).2).continuous.comp
        (continuous_const.prodMk continuous_id)).clm_comp continuous_const
    have hder := (compact_interval_integral_hasFDerivAt (hsmG.of_le (by simp)) a c r).hasDerivAt
    have hval : (∫ θ in a..c, D θ) 1 = F' r := by
      rw [ContinuousLinearMap.intervalIntegral_apply (hcontD.intervalIntegrable a c)]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      have hchain : fderiv ℝ G (r, θ) =
          (fderiv ℝ (radialPartial j) (polarParameterCLM (r, θ))).comp polarParameterCLM :=
        (((hsmJ'.differentiable (by simp)) _).hasFDerivAt.comp (r, θ)
          polarParameterCLM.hasFDerivAt).fderiv
      change (fderiv ℝ G (r, θ)) ((ContinuousLinearMap.inl ℝ ℝ ℝ) 1) = _
      rw [hchain]
      simp [radialPartial, ContinuousLinearMap.comp_apply]
    rwa [hval] at hder
  have hcontF' : Continuous F' :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun r θ => radialPartial (radialPartial j) (polarParameterCLM (r, θ)))
      (hsmJ''.continuous.comp polarParameterCLM.continuous) a c
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := R)
    (fun r _ => hFderiv r) (hcontF'.intervalIntegrable 0 R)
  have hF0 : F 0 = c - a := by
    have h1 : ∀ θ, radialPartial j (polarParameterCLM (0, θ)) = 1 := fun θ => by
      simp only [radialPartial, polarParameterCLM_apply, Complex.ofReal_zero, zero_add]
      exact signedPolarDensity_radial_derivative_at_origin smoothB positive origin θ
    simp only [F, h1, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  have hhalves : (∫ r in (0 : ℝ)..R, F' r) = sectorPotentialMass b V R a c / 2 := by
    unfold sectorPotentialMass
    rw [← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun r hr => ?_)
    rw [uIoc_of_le hR] at hr
    dsimp only [F']
    rw [← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hjac := jacobi (polarParameterCLM (r, θ)) (by simp [hr.1])
    linarith
  change F R = (c - a) + sectorPotentialMass b V R a c / 2
  linarith

/-! ### Step 7: Polar angle lift and intrinsic ball containment in a sector (CM II (4.9)) -/

/-- **Polar angle lift along a `C¹` curve in `ℂ \ {0}`**: via the complex logarithm integral
`φ(t) = ∫₀ᵗ (z'(s)/z(s)) ds`, any `C¹` curve `z : [0, 1] → ℂ \ {0}` starting at `r₀ e^{i θ₀}`
lifts to `C¹` functions `(ρ, θ)` on `[0, 1]` with `ρ t = ‖z t‖`, `θ 0 = θ₀`, and
`z t = polarCartesian (polarParameterCLM (ρ t, θ t))`. -/
theorem cm2_polar_angle_lift {z : ℝ → ℂ} {r₀ θ₀ : ℝ} (hr₀ : 0 < r₀)
    (hzC1 : ContDiffOn ℝ 1 z (Icc 0 1))
    (hznz : ∀ t ∈ Icc (0 : ℝ) 1, z t ≠ 0)
    (hz0 : z 0 = polarCartesian (polarParameterCLM (r₀, θ₀))) :
    ∃ (ρ θ : ℝ → ℝ),
      ContinuousOn ρ (Icc 0 1) ∧ ContinuousOn θ (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ρ t = ‖z t‖) ∧
      θ 0 = θ₀ ∧
      (∀ t ∈ Icc (0 : ℝ) 1, z t = polarCartesian (polarParameterCLM (ρ t, θ t))) ∧
      ∃ (ρ' θ' : ℝ → ℝ),
        ContinuousOn ρ' (Icc 0 1) ∧ ContinuousOn θ' (Icc 0 1) ∧
        (∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt ρ (ρ' t) t ∧ HasDerivAt θ (θ' t) t ∧
          deriv z t = fderiv ℝ polarCartesian (polarParameterCLM (ρ t, θ t))
            (polarParameterCLM (ρ' t, θ' t))) := by
  let z' : ℝ → ℂ := fun t => derivWithin z (Icc 0 1) t
  have hz'cont : ContinuousOn z' (Icc 0 1) := by
    have hf := hzC1.continuousOn_fderivWithin (uniqueDiffOn_Icc zero_lt_one) (by simp)
    exact (hf.clm_apply continuousOn_const).congr fun t _ => rfl
  have hzDerivOpen : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt z (z' t) t := fun t ht => by
    have hmem : Icc (0 : ℝ) 1 ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have hdiff : DifferentiableAt ℝ z t :=
      (hzC1.differentiableOn (by simp)).differentiableAt hmem
    have hdw : derivWithin z (Icc 0 1) t = deriv z t := derivWithin_of_mem_nhds hmem
    simpa only [z', hdw] using hdiff.hasDerivAt
  let q : ℝ → ℂ := fun t => z' t / z t
  have hqcont : ContinuousOn q (Icc 0 1) := hz'cont.div hzC1.continuousOn hznz
  let φ : ℝ → ℂ := fun t => ∫ s in (0 : ℝ)..t, q s
  have hφcont : ContinuousOn φ (Icc 0 1) := by
    have h2 := intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := q)
      (by rw [uIcc_of_le zero_le_one]; exact hqcont.integrableOn_Icc)
    simpa only [uIcc_of_le zero_le_one] using h2
  have hφderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt φ (q t) t := fun t ht => by
    have hsub : uIcc (0 : ℝ) t ⊆ Icc 0 1 := by
      rw [uIcc_of_le ht.1.le]; exact Icc_subset_Icc_right ht.2.le
    have hint : IntervalIntegrable q volume 0 t := (hqcont.mono hsub).intervalIntegrable
    have hmeas : StronglyMeasurableAtFilter q (𝓝 t) volume :=
      ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo
        (fun s hs => hqcont.continuousAt (Icc_mem_nhds hs.1 hs.2)) t ht
    exact intervalIntegral.integral_hasDerivAt_right hint hmeas
      (hqcont.continuousAt (Icc_mem_nhds ht.1 ht.2))
  -- Show `G(t) = z(t) * exp(-φ(t))` is constant on `[0, 1]`
  let G : ℝ → ℂ := fun t => z t * Complex.exp (-φ t)
  have hGcont : ContinuousOn G (Icc 0 1) :=
    hzC1.continuousOn.mul (Complex.continuous_exp.comp_continuousOn hφcont.neg)
  have hGderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt G 0 t := fun t ht => by
    have hd1 := hzDerivOpen t ht
    have hd2 := (hφderiv t ht).neg.cexp
    have hprod := hd1.mul hd2
    have hne := hznz t (Ioo_subset_Icc_self ht)
    convert hprod using 1
    dsimp only [q]
    field_simp [hne]
    ring
  have hGconst : ∀ t ∈ Icc (0 : ℝ) 1, G t = z 0 := by
    intro t ht
    have hsub : Icc (0 : ℝ) t ⊆ Icc 0 1 := Icc_subset_Icc_right ht.2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (hGcont.mono hsub) (fun s hs => hGderiv s ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩)
      intervalIntegrable_const
    have hG0 : G 0 = z 0 := by simp [G, φ]
    simp only [intervalIntegral.integral_zero] at hftc
    exact (sub_eq_zero.mp hftc.symm).trans hG0
  let ρ : ℝ → ℝ := fun t => r₀ * Real.exp (φ t).re
  let θ : ℝ → ℝ := fun t => θ₀ + (φ t).im
  have hρcont : ContinuousOn ρ (Icc 0 1) :=
    continuousOn_const.mul (Real.continuous_exp.comp_continuousOn (Complex.continuous_re.comp_continuousOn hφcont))
  have hθcont : ContinuousOn θ (Icc 0 1) :=
    continuousOn_const.add (Complex.continuous_im.comp_continuousOn hφcont)
  have hzeq : ∀ t ∈ Icc (0 : ℝ) 1, z t = polarCartesian (polarParameterCLM (ρ t, θ t)) := by
    intro t ht
    have h1 := congrArg (fun w : ℂ => w * Complex.exp (φ t)) (hGconst t ht)
    dsimp only [G] at h1
    rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one] at h1
    rw [h1, hz0]
    simp only [polarCartesian, polarParameterCLM_apply, polarUnitDirection, Complex.real_smul, ρ, θ,
      Complex.ofReal_mul, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, mul_one]
    have hexp_split : Complex.exp (φ t) =
        (Real.exp (φ t).re : ℂ) * Complex.exp ((φ t).im * I) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
    rw [hexp_split]
    ring
  have hρnorm : ∀ t ∈ Icc (0 : ℝ) 1, ρ t = ‖z t‖ := fun t ht => by
    rw [hzeq t ht, polarCartesian_parameter_norm (by positivity : 0 ≤ ρ t)]
  have hθ0eq : θ 0 = θ₀ := by simp [θ, φ]
  let ρ' : ℝ → ℝ := fun t => ρ t * (q t).re
  let θ' : ℝ → ℝ := fun t => (q t).im
  have hρ'cont : ContinuousOn ρ' (Icc 0 1) :=
    hρcont.mul (Complex.continuous_re.comp_continuousOn hqcont)
  have hθ'cont : ContinuousOn θ' (Icc 0 1) :=
    Complex.continuous_im.comp_continuousOn hqcont
  refine ⟨ρ, θ, hρcont, hθcont, hρnorm, hθ0eq, hzeq, ρ', θ', hρ'cont, hθ'cont, ?_⟩
  intro t ht
  have hdφ := hφderiv t ht
  have hdre : HasDerivAt (fun s => (φ s).re) (q t).re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hdφ
  have hdim : HasDerivAt (fun s => (φ s).im) (q t).im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hdφ
  have hdρ : HasDerivAt ρ (ρ' t) t := by
    have h := (hdre.exp).const_mul r₀
    simpa only [ρ, ρ', mul_assoc] using h
  have hdθ : HasDerivAt θ (θ' t) t := by
    simpa only [θ, θ'] using hdim.const_add θ₀
  refine ⟨hdρ, hdθ, ?_⟩
  have hpair : HasDerivAt (fun s => polarParameterCLM (ρ s, θ s))
      (polarParameterCLM (ρ' t, θ' t)) t :=
    polarParameterCLM.hasFDerivAt.comp_hasDerivAt t (hdρ.prodMk hdθ)
  have hcomp := (polarCartesian_smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hpair
  have hev : z =ᶠ[𝓝 t] polarCartesian ∘ fun s => polarParameterCLM (ρ s, θ s) :=
    Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) fun s hs => hzeq s hs
  rw [hev.deriv_eq, hcomp.deriv]

private theorem cm2_curve_stay_in_annulus {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p y : M) {r₀ R δ : ℝ}
    (hdy : riemannianEDistOf g p y = ENNReal.ofReal r₀)
    (hδr₀ : δ < r₀) (hr₀δ : r₀ + δ ≤ R)
    {γ : ℝ → M} (hγ0 : γ 0 = y) (hγC1 : ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) 1 γ (Icc 0 1))
    (hlen : riemannianCurveELength g γ 0 1 < ENNReal.ofReal δ) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      ENNReal.ofReal (r₀ - δ) < riemannianEDistOf g p (γ t) ∧
      riemannianEDistOf g p (γ t) < ENNReal.ofReal R := by
  intro t ht
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 1 := Icc_subset_Icc_right ht.2
  have hseg : riemannianEDistOf g y (γ t) < ENNReal.ofReal δ := by
    let cm2SecRiem : RiemannianBundle (TangentSpace 𝓘(ℝ,ℂ) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    have hd := riemannianEDist_le_pathELength (hγC1.mono hsub) hγ0 rfl ht.1
    rw [← riemannianCurveELength_eq_pathELength] at hd
    have hmono : riemannianCurveELength g γ 0 t ≤ riemannianCurveELength g γ 0 1 :=
      lintegral_mono_set hsub
    exact lt_of_le_of_lt (hd.trans hmono) hlen
  have hδnn : 0 ≤ δ := by
    by_contra hlt
    have h0 : ENNReal.ofReal δ = 0 := ENNReal.ofReal_eq_zero.mpr (le_of_not_ge hlt)
    rw [h0] at hlen
    exact not_lt_zero hlen
  refine ⟨?_, ?_⟩
  · by_contra hle
    have hle' : riemannianEDistOf g p (γ t) ≤ ENNReal.ofReal (r₀ - δ) := not_lt.mp hle
    have htri := riemannianEDistOf_triangle g p (γ t) y
    rw [hdy, riemannianEDistOf_comm g (γ t) y] at htri
    have hadd : riemannianEDistOf g p (γ t) + riemannianEDistOf g y (γ t) <
        ENNReal.ofReal (r₀ - δ) + ENNReal.ofReal δ :=
      ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle') hle' hseg
    rw [← ENNReal.ofReal_add (by linarith) hδnn, sub_add_cancel] at hadd
    exact lt_irrefl _ (lt_of_le_of_lt htri hadd)
  · have htri := riemannianEDistOf_triangle g p y (γ t)
    rw [hdy] at htri
    have hadd : ENNReal.ofReal r₀ + riemannianEDistOf g y (γ t) <
        ENNReal.ofReal r₀ + ENNReal.ofReal δ :=
      ENNReal.add_lt_add_left ENNReal.ofReal_ne_top hseg
    rw [← ENNReal.ofReal_add (by linarith) hδnn] at hadd
    exact lt_of_lt_of_le (htri.trans_lt hadd) (ENNReal.ofReal_le_ofReal hr₀δ)

/-- **Step 7 (CM II (4.9)): Intrinsic ball containment in an intrinsic sector.**
If `(M, g)` is nonpositively curved with a normal ball `B_{R_ext}(p)`, and `y = exp_p(r₀ e^{iθ₀})`
has radial margin `δ < r₀`, `r₀ + δ ≤ R < R_ext` and angular margins
`δ ≤ sectorArcLength b (r₀ - δ) a θ₀` and `δ ≤ sectorArcLength b (r₀ - δ) θ₀ c`, then the entire
intrinsic ball `B_δ(y)` is contained in `intrinsicSector g p R a c`. -/
theorem cm2_intrinsic_ball_subset_sector {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M)
    {R_ext R r₀ θ₀ a c δ : ℝ}
    (hRext : 0 < R_ext) (hRlt : R < R_ext)
    (hr₀ : 0 < r₀) (hδ : 0 < δ) (hδr₀ : δ < r₀) (hr₀δ : r₀ + δ ≤ R)
    (domain : ∀ z ∈ ball (0 : ℂ) (3 * R_ext), normalFrame g p z ∈ expDomain g p)
    (nonpositive : ∀ (q : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) q),
      g.inner q (riemannOp (LeviCivita g) q v Z Z) v ≤ 0)
    (normal : IsNormalIntrinsicBall g p R_ext)
    (hMarginLeft : δ ≤ sectorArcLength (hadamardMetricCoefficients g p) (r₀ - δ) a θ₀)
    (hMarginRight : δ ≤ sectorArcLength (hadamardMetricCoefficients g p) (r₀ - δ) θ₀ c) :
    let y := framedExpMap g p (polarCartesian (polarParameterCLM (r₀, θ₀)))
    ∀ q : M, riemannianEDistOf g y q < ENNReal.ofReal δ → q ∈ intrinsicSector g p R a c := by
  intro y q hq
  let b := radialMetricExtension (hadamardMetricCoefficients g p) R_ext
  obtain ⟨smoothB, symmB, posB, gaussB, originB⟩ :=
    exponential_radial_extension_data g p hRext domain nonpositive
  have hnonposK : ∀ z ∈ ball (0 : ℂ) R_ext, 0 ≤ -2 * coefficientSectional b z 1 I := by
    intro z hz
    have germ := exponential_radial_extension_germ g p hRext hz
    rw [coefficientSectional_germ germ 1 I]
    have hK := finite_exponential_gaussian_nonpositive g p isOpen_ball domain nonpositive
      (ball_subset_ball (by linarith) hz)
    linarith
  have hR_inner_pos : 0 < r₀ - δ := by linarith
  have hR_inner_le : r₀ - δ ≤ R_ext := by linarith
  have hSameArc : ∀ u v : ℝ,
      sectorArcLength b (r₀ - δ) u v =
        sectorArcLength (hadamardMetricCoefficients g p) (r₀ - δ) u v := fun u v => by
    apply intervalIntegral.integral_congr
    intro φ _
    have hre : |(polarParameterCLM (r₀ - δ, φ)).re| < R_ext := by
      simp [abs_of_pos hR_inner_pos]; linarith
    exact (radialMetricExtension_density_germ _ hRext hre).eq_of_nhds
  let cm2BallRiem : RiemannianBundle (TangentSpace 𝓘(ℝ,ℂ) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨γ, hγ0, hγ1, hγC1, hpathLen⟩ := exists_lt_of_riemannianEDist_lt hq
  have hlen : riemannianCurveELength g γ 0 1 < ENNReal.ofReal δ := by
    rwa [riemannianCurveELength_eq_pathELength]
  have hdy : riemannianEDistOf g p y = ENNReal.ofReal r₀ := by
    have hzball : polarCartesian (polarParameterCLM (r₀, θ₀)) ∈ ball (0 : ℂ) R_ext := by
      rw [mem_ball_zero_iff, polarCartesian_parameter_norm hr₀.le]; linarith
    rw [normal.distance _ hzball, polarCartesian_parameter_norm hr₀.le]
  have hann := cm2_curve_stay_in_annulus g p y hdy hδr₀ hr₀δ hγ0 hγC1 hlen
  -- Lift `γ` via the normal chart `Φ = injectiveLocalPartialChart (ball 0 R_ext)`
  let U : TopologicalSpace.Opens ℂ := ⟨ball (0 : ℂ) R_ext, isOpen_ball⟩
  have localF : IsLocalDiffeomorphOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (framedExpMap g p) U :=
    (finite_exponential_metric_data g p isOpen_ball
      (fun z hz => domain z (ball_subset_ball (by linarith) hz)) nonpositive).2.2.2.2
  let Φ := injectiveLocalPartialChart U localF normal.injective
  have hΦtgt : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Φ.target := fun t ht => by
    have hlt : riemannianEDistOf g p (γ t) < ENNReal.ofReal R_ext :=
      lt_of_lt_of_le (hann t ht).2 (ENNReal.ofReal_le_ofReal hRlt.le)
    obtain ⟨w, hw, hwq⟩ := normal.surjective (γ t) hlt
    rw [← hwq]
    have hwsrc : w ∈ Φ.source := by rw [injectiveLocalPartialChart_source]; exact hw
    have hcoe : Φ w = framedExpMap g p w := rfl
    rw [← hcoe]
    exact Φ.map_source hwsrc
  let z : ℝ → ℂ := fun t => Φ.symm (γ t)
  have hzExp : ∀ t ∈ Icc (0 : ℝ) 1, framedExpMap g p (z t) = γ t := fun t ht =>
    Φ.toPartialEquiv.right_inv (hΦtgt t ht)
  have hzNorm : ∀ t ∈ Icc (0 : ℝ) 1, r₀ - δ < ‖z t‖ ∧ ‖z t‖ < R := fun t ht => by
    have hzsrc : z t ∈ ball (0 : ℂ) R_ext := by
      have := Φ.map_target (hΦtgt t ht)
      rwa [injectiveLocalPartialChart_source] at this
    have hd := normal.distance (z t) hzsrc
    rw [hzExp t ht] at hd
    have ⟨hlo, hhi⟩ := hann t ht
    rw [hd] at hlo hhi
    exact ⟨(ENNReal.ofReal_lt_ofReal_iff_of_nonneg hR_inner_pos.le).mp hlo,
      (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp hhi⟩
  have hznz : ∀ t ∈ Icc (0 : ℝ) 1, z t ≠ 0 := fun t ht => by
    have hpos : 0 < ‖z t‖ := lt_trans hR_inner_pos (hzNorm t ht).1
    exact norm_pos_iff.mp hpos
  have hz0 : z 0 = polarCartesian (polarParameterCLM (r₀, θ₀)) := by
    have hzsrc0 : polarCartesian (polarParameterCLM (r₀, θ₀)) ∈ Φ.source := by
      rw [injectiveLocalPartialChart_source]
      change polarCartesian (polarParameterCLM (r₀, θ₀)) ∈ ball (0 : ℂ) R_ext
      rw [mem_ball_zero_iff, polarCartesian_parameter_norm hr₀.le]
      linarith
    have h1 : Φ.symm (Φ (polarCartesian (polarParameterCLM (r₀, θ₀)))) =
        polarCartesian (polarParameterCLM (r₀, θ₀)) := Φ.toPartialEquiv.left_inv hzsrc0
    have h2 : Φ (polarCartesian (polarParameterCLM (r₀, θ₀))) = y := rfl
    rw [h2] at h1
    simpa only [z, hγ0] using h1
  have hzC1 : ContDiffOn ℝ 1 z (Icc 0 1) := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact (Φ.contMDiffOn_invFun.of_le (by simp)).comp hγC1 (fun t ht => hΦtgt t ht)
  obtain ⟨ρ, θ, hρcont, hθcont, hρnorm, hθ0, hzeq, ρ', θ', hρ'cont, hθ'cont, hderiv⟩ :=
    cm2_polar_angle_lift hr₀ hzC1 hznz hz0
  -- Compare curve speed against `J(r₀ - δ, θ(t)) * |θ'(t)|` on `(0, 1)`
  have hspeed : ∀ t ∈ Ioo (0 : ℝ) 1,
      signedPolarDensity b (polarParameterCLM (r₀ - δ, θ t)) * |θ' t| ≤
        riemannianCurveSpeed g γ t := by
    intro t ht
    have htIcc : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
    have hztball : z t ∈ ball (0 : ℂ) R_ext := by
      rw [mem_ball_zero_iff]; exact lt_trans (hzNorm t htIcc).2 hRlt
    have hdomZ : normalFrame g p (z t) ∈ expDomain g p :=
      domain _ (ball_subset_ball (by linarith) hztball)
    have hmdExp : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (framedExpMap g p) (z t) :=
      (contMDiffAt_framedExpMap g p hdomZ).mdifferentiableAt (by simp)
    have hdiffZ : DifferentiableAt ℝ z t :=
      (hzC1.differentiableOn (by simp)).differentiableAt (Icc_mem_nhds ht.1 ht.2)
    have hevγ : γ =ᶠ[𝓝 t] framedExpMap g p ∘ z :=
      Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) fun s hs => (hzExp s hs).symm
    have hspEq : riemannianCurveSpeed g γ t =
        Real.sqrt (b (z t) (deriv z t) (deriv z t)) := by
      have hsp1 : riemannianCurveSpeed g γ t = riemannianCurveSpeed g (framedExpMap g p ∘ z) t := by
        unfold riemannianCurveSpeed
        rw [hevγ.mfderiv_eq, hevγ.eq_of_nhds]
        have hcast :
            (tangentSpaceCast 𝓘(ℝ,ℂ) ((framedExpMap g p ∘ z) t) ((framedExpMap g p ∘ z) t) :
              TangentSpace 𝓘(ℝ,ℂ) ((framedExpMap g p ∘ z) t) →L[ℝ]
                TangentSpace 𝓘(ℝ,ℂ) ((framedExpMap g p ∘ z) t)) =
            ContinuousLinearMap.id ℝ _ := by ext w; rfl
        rw [hcast, ContinuousLinearMap.id_comp]
      rw [hsp1, riemannianCurveSpeed_comp g hmdExp hdiffZ]
      have hbz : b (z t) = hadamardMetricCoefficients g p (z t) :=
        radialMetricExtension_eq_on_inner _ hRext (mem_ball_zero_iff.mp hztball).le
      rw [hbz]
      rfl
    rw [hspEq, hzeq t htIcc, (hderiv t ht).2.2]
    have hdiag := polarMetricPullback_eq_diagonal symmB posB gaussB originB
      (polarParameterCLM (ρ t, θ t))
    have hquad : b (polarCartesian (polarParameterCLM (ρ t, θ t)))
        (fderiv ℝ polarCartesian (polarParameterCLM (ρ t, θ t)) (polarParameterCLM (ρ' t, θ' t)))
        (fderiv ℝ polarCartesian (polarParameterCLM (ρ t, θ t)) (polarParameterCLM (ρ' t, θ' t))) =
        (ρ' t) ^ 2 + (signedPolarDensity b (polarParameterCLM (ρ t, θ t)) * θ' t) ^ 2 := by
      change polarMetricPullback b (polarParameterCLM (ρ t, θ t))
        (polarParameterCLM (ρ' t, θ' t)) (polarParameterCLM (ρ' t, θ' t)) = _
      rw [hdiag, polarDiagonalBilinear_apply]
      simp only [polarParameterCLM_apply, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        mul_zero, sub_zero, add_zero, mul_one]
      ring
    rw [hquad]
    have hJge : signedPolarDensity b (polarParameterCLM (r₀ - δ, θ t)) ≤
        signedPolarDensity b (polarParameterCLM (ρ t, θ t)) := by
      have hmono := (cm2_signedPolarDensity_convex_monotone smoothB symmB posB gaussB originB
        hRext.le hnonposK (θ t)).2.2.1
      have hρlo : r₀ - δ ≤ ρ t := by rw [hρnorm t htIcc]; exact (hzNorm t htIcc).1.le
      have hρhi : ρ t ≤ R_ext := by
        rw [hρnorm t htIcc]; exact (lt_trans (hzNorm t htIcc).2 hRlt).le
      exact hmono ⟨hR_inner_pos.le, hR_inner_le⟩ ⟨by linarith, hρhi⟩ hρlo
    have hJnn : 0 ≤ signedPolarDensity b (polarParameterCLM (r₀ - δ, θ t)) :=
      signedPolarDensity_parameter_nonneg b hR_inner_pos.le (θ t)
    have h1 : signedPolarDensity b (polarParameterCLM (r₀ - δ, θ t)) * |θ' t| ≤
        signedPolarDensity b (polarParameterCLM (ρ t, θ t)) * |θ' t| :=
      mul_le_mul_of_nonneg_right hJge (abs_nonneg _)
    have h2 : (signedPolarDensity b (polarParameterCLM (ρ t, θ t)) * |θ' t|) ^ 2 ≤
        (ρ' t) ^ 2 + (signedPolarDensity b (polarParameterCLM (ρ t, θ t)) * θ' t) ^ 2 := by
      rw [mul_pow, sq_abs, mul_pow]
      linarith [sq_nonneg (ρ' t)]
    exact h1.trans (Real.le_sqrt_of_sq_le h2)
  -- Integrate `|J(r₀ - δ, θ(t)) * θ'(t)|` over `[0, 1]` and bound by `< δ`
  let jIn : ℝ → ℝ := fun φ => signedPolarDensity b (polarParameterCLM (r₀ - δ, φ))
  have hjInCont : Continuous jIn :=
    (signedPolarDensity_smooth smoothB posB).continuous.comp
      (polarParameterCLM.continuous.comp (continuous_const.prodMk continuous_id))
  have hjInNN : ∀ φ, 0 ≤ jIn φ := fun φ => signedPolarDensity_parameter_nonneg b hR_inner_pos.le φ
  have hIntBound : (∫ t in (0 : ℝ)..1, jIn (θ t) * |θ' t|) < δ := by
    have hcontLHS : ContinuousOn (fun t => jIn (θ t) * |θ' t|) (Icc 0 1) :=
      (hjInCont.comp_continuousOn hθcont).mul hθ'cont.abs
    have hIntLHS : IntegrableOn (fun t => jIn (θ t) * |θ' t|) (Icc 0 1) volume :=
      hcontLHS.integrableOn_Icc
    have hNN : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ jIn (θ t) * |θ' t| :=
      fun t _ => mul_nonneg (hjInNN (θ t)) (abs_nonneg _)
    have hOF : ENNReal.ofReal (∫ t in (0 : ℝ)..1, jIn (θ t) * |θ' t|) ≤
        riemannianCurveELength g γ 0 1 := by
      rw [intervalIntegral.integral_of_le zero_le_one,
        ← integral_Icc_eq_integral_Ioc,
        ofReal_integral_eq_lintegral_ofReal hIntLHS
          (ae_restrict_of_forall_mem measurableSet_Icc hNN)]
      unfold riemannianCurveELength
      have hmeas : MeasurableSet (Ioo (0 : ℝ) 1) := measurableSet_Ioo
      have hae : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)), t ∈ Ioo (0 : ℝ) 1 := by
        rw [ae_restrict_iff' measurableSet_Icc]
        have hdiff : (Icc (0 : ℝ) 1 \ Ioo 0 1) = {0, 1} := by
          ext t; simp only [Set.mem_sdiff, mem_Icc, mem_Ioo, mem_insert_iff, mem_singleton_iff]
          constructor
          · rintro ⟨⟨h0, h1⟩, hnot⟩
            rcases eq_or_lt_of_le h0 with rfl | h0'
            · exact Or.inl rfl
            · rcases eq_or_lt_of_le h1 with rfl | h1'
              · exact Or.inr rfl
              · exact absurd ⟨h0', h1'⟩ hnot
          · rintro (rfl | rfl) <;> simp [zero_le_one]
        have hnull : volume (Icc (0 : ℝ) 1 \ Ioo 0 1) = 0 := by
          rw [hdiff]
          exact (Set.toFinite ({0, 1} : Set ℝ)).measure_zero volume
        filter_upwards [compl_mem_ae_iff.mpr hnull] with t ht htIcc
        by_contra hnot
        exact ht ⟨htIcc, hnot⟩
      refine lintegral_mono_ae ?_
      filter_upwards [hae] with t ht
      exact ENNReal.ofReal_le_ofReal (hspeed t ht)
    exact (ENNReal.ofReal_lt_ofReal_iff hδ).mp (lt_of_le_of_lt hOF hlen)
  -- FTC on `F(φ) = ∫ u in θ₀..φ, jIn u` gives `|F(θ 1)| < δ`
  let F : ℝ → ℝ := fun φ => ∫ u in θ₀..φ, jIn u
  have hFderiv : ∀ φ, HasDerivAt F (jIn φ) φ := fun φ =>
    intervalIntegral.integral_hasDerivAt_right (hjInCont.intervalIntegrable θ₀ φ)
      (hjInCont.stronglyMeasurableAtFilter volume (𝓝 φ)) hjInCont.continuousAt
  have hFθcont : ContinuousOn (fun t => F (θ t)) (Icc 0 1) :=
    (intervalIntegral.continuous_primitive (fun u v => hjInCont.intervalIntegrable u v) θ₀).comp_continuousOn hθcont
  have hFθderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun s => F (θ s)) (jIn (θ t) * θ' t) t :=
    fun t ht => (hFderiv (θ t)).comp t (hderiv t ht).2.1
  have hFθInt : IntervalIntegrable (fun t => jIn (θ t) * θ' t) volume 0 1 :=
    ((hjInCont.comp_continuousOn hθcont).mul hθ'cont).intervalIntegrable_of_Icc zero_le_one
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hFθcont hFθderiv hFθInt
  have hF0 : F (θ 0) = 0 := by simp [F, hθ0]
  have hAbsF : |F (θ 1)| < δ := by
    have h1 : F (θ 1) = ∫ t in (0 : ℝ)..1, jIn (θ t) * θ' t := by linarith
    rw [h1]
    have h2 : |∫ t in (0 : ℝ)..1, jIn (θ t) * θ' t| ≤
        ∫ t in (0 : ℝ)..1, |jIn (θ t) * θ' t| :=
      intervalIntegral.abs_integral_le_integral_abs zero_le_one
    have h3 : (∫ t in (0 : ℝ)..1, |jIn (θ t) * θ' t|) = ∫ t in (0 : ℝ)..1, jIn (θ t) * |θ' t| := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [abs_mul, abs_of_nonneg (hjInNN (θ t))]
    linarith
  have hθ1mem : θ 1 ∈ Ioo a c := by
    have hFmono : Monotone F := monotone_of_deriv_nonneg
      (fun φ => (hFderiv φ).differentiableAt) (fun φ => by rw [(hFderiv φ).deriv]; exact hjInNN φ)
    constructor
    · by_contra hle
      have h1 : F (θ 1) ≤ F a := hFmono (not_lt.mp hle)
      have hFa : F a = -sectorArcLength b (r₀ - δ) a θ₀ := by
        dsimp only [F, sectorArcLength, jIn]
        exact intervalIntegral.integral_symm a θ₀
      rw [hSameArc a θ₀] at hFa
      have hneg : -F (θ 1) ≤ |F (θ 1)| := neg_le_abs _
      linarith
    · by_contra hle
      have h1 : F c ≤ F (θ 1) := hFmono (not_lt.mp hle)
      have hFc : F c = sectorArcLength b (r₀ - δ) θ₀ c := rfl
      rw [hSameArc θ₀ c] at hFc
      have hpos : F (θ 1) ≤ |F (θ 1)| := le_abs_self _
      linarith
  refine ⟨z 1, ⟨ρ 1, ⟨lt_trans hR_inner_pos (by rw [hρnorm 1 (right_mem_Icc.mpr zero_le_one)]; exact (hzNorm 1 (right_mem_Icc.mpr zero_le_one)).1),
    by rw [hρnorm 1 (right_mem_Icc.mpr zero_le_one)]; exact (hzNorm 1 (right_mem_Icc.mpr zero_le_one)).2.le⟩,
    θ 1, hθ1mem, hzeq 1 (right_mem_Icc.mpr zero_le_one)⟩, ?_⟩
  rw [hzExp 1 (right_mem_Icc.mpr zero_le_one), hγ1]

/-- **Step 7 corollary (CM II (4.9))**: intrinsic ball containment deduced from angular arc
length margins at a reference radius `R₃ ≤ r₀ - δ` via Riccati comparison. -/
theorem cm2_intrinsic_ball_subset_sector_of_ref_radius {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M)
    {R_ext R R₃ r₀ θ₀ a c δ : ℝ}
    (hRext : 0 < R_ext) (hRlt : R < R_ext)
    (hR₃ : 0 < R₃) (hr₀ : 0 < r₀) (hδ : 0 < δ) (hR₃le : R₃ ≤ r₀ - δ) (hr₀δ : r₀ + δ ≤ R)
    (hθa : a < θ₀) (hθc : θ₀ < c)
    (domain : ∀ z ∈ ball (0 : ℂ) (3 * R_ext), normalFrame g p z ∈ expDomain g p)
    (nonpositive : ∀ (q : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) q),
      g.inner q (riemannOp (LeviCivita g) q v Z Z) v ≤ 0)
    (normal : IsNormalIntrinsicBall g p R_ext)
    (hRefLeft : δ ≤ ((r₀ - δ) / R₃) * sectorArcLength (hadamardMetricCoefficients g p) R₃ a θ₀)
    (hRefRight : δ ≤ ((r₀ - δ) / R₃) * sectorArcLength (hadamardMetricCoefficients g p) R₃ θ₀ c) :
    let y := framedExpMap g p (polarCartesian (polarParameterCLM (r₀, θ₀)))
    ∀ q : M, riemannianEDistOf g y q < ENNReal.ofReal δ → q ∈ intrinsicSector g p R a c := by
  let b := radialMetricExtension (hadamardMetricCoefficients g p) R_ext
  obtain ⟨smoothB, symmB, posB, gaussB, originB⟩ :=
    exponential_radial_extension_data g p hRext domain nonpositive
  have hnonposK : ∀ z ∈ ball (0 : ℂ) R_ext, 0 ≤ -2 * coefficientSectional b z 1 I := by
    intro z hz
    have germ := exponential_radial_extension_germ g p hRext hz
    rw [coefficientSectional_germ germ 1 I]
    have hK := finite_exponential_gaussian_nonpositive g p isOpen_ball domain nonpositive
      (ball_subset_ball (by linarith) hz)
    linarith
  have hSame : ∀ r, 0 < r → r < R_ext → ∀ u v,
      sectorArcLength b r u v = sectorArcLength (hadamardMetricCoefficients g p) r u v := by
    intro r hr0 hrlt u v
    apply intervalIntegral.integral_congr
    intro φ _
    have hre : |(polarParameterCLM (r, φ)).re| < R_ext := by simp [abs_of_pos hr0, hrlt]
    exact (radialMetricExtension_density_germ _ hRext hre).eq_of_nhds
  have hLeft : δ ≤ sectorArcLength (hadamardMetricCoefficients g p) (r₀ - δ) a θ₀ := by
    rw [← hSame (r₀ - δ) (by linarith) (by linarith) a θ₀]
    rw [← hSame R₃ hR₃ (by linarith) a θ₀] at hRefLeft
    exact hRefLeft.trans (cm2_sectorArcLength_ratio_monotone smoothB symmB posB gaussB originB
      hR₃ hR₃le (by linarith) hθa.le hnonposK)
  have hRight : δ ≤ sectorArcLength (hadamardMetricCoefficients g p) (r₀ - δ) θ₀ c := by
    rw [← hSame (r₀ - δ) (by linarith) (by linarith) θ₀ c]
    rw [← hSame R₃ hR₃ (by linarith) θ₀ c] at hRefRight
    exact hRefRight.trans (cm2_sectorArcLength_ratio_monotone smoothB symmB posB gaussB originB
      hR₃ hR₃le (by linarith) hθc.le hnonposK)
  exact cm2_intrinsic_ball_subset_sector g p hRext hRlt hr₀ hδ (by linarith) hr₀δ
    domain nonpositive normal hLeft hRight

end CM2Thm04Sectors
end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm2_exists_equal_arc_partition
#print axioms TwoAxisHelicoid.cm2_intrinsicSector_disjoint
#print axioms TwoAxisHelicoid.cm2_sectorPotentialMass_sum_le_polarDiskPotential
#print axioms TwoAxisHelicoid.cm2_pigeonhole_two_masses
#print axioms TwoAxisHelicoid.cm2_signedPolarDensity_convex_monotone
#print axioms TwoAxisHelicoid.cm2_sectorArcLength_ratio_monotone
#print axioms TwoAxisHelicoid.cm2_sector_arcLength_radial_derivative_gauss_bonnet
#print axioms TwoAxisHelicoid.cm2_polar_angle_lift
#print axioms TwoAxisHelicoid.cm2_intrinsic_ball_subset_sector
#print axioms TwoAxisHelicoid.cm2_intrinsic_ball_subset_sector_of_ref_radius
