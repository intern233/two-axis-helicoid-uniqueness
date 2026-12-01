import TwoAxisHelicoid.OtherHalfThinGraph
import TwoAxisHelicoid.OtherHalfLemmaA
import TwoAxisHelicoid.OtherHalfStep2Trap

/-!
# Lemma B Grid, Band-Exit, and Local Graph Scaffolding

Foundational modular helpers for Lemma B Steps 4–5 (`cm3-case-i-and-ii13b.md` §1.3):
* Elementary angular/band/sub-band/slab lemmas:
  `otherHalf_norm_exp_sub_one_le`, `otherHalf_band_strictSep_iter`,
  `otherHalfSubBand_walls_continuousOn`, `otherHalf_lemmaB_arc_stays_in_subBand`,
  `otherHalf_lemmaB_vertical_gap_le`.
* Bundled standing context `OtherHalfLemmaBHyp` and discrete `2π`-commensurable angular grid:
  `otherHalfLemmaBKTurn`, `otherHalfLemmaBDPhi`, `otherHalfLemmaBPhiGrid`,
  `otherHalfLemmaBZArc`, `otherHalfLemmaBZGrid`, `OtherHalfLemmaBLocalGraph`,
  `OtherHalfLemmaBArcGood`, `OtherHalfLemmaBPrefix`, `otherHalf_lemmaB_mk_local_graph`.
* First band-end exit outside `E₁`: `otherHalf_lemmaB_exit_outside_band`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Function Manifold Bundle Topology InnerProductSpace Metric
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Elementary angular, band-separation, sub-band, and slab helpers -/

/-- `‖exp(θ * I) - 1‖ ≤ |θ|` for every `θ : ℝ`. -/
theorem otherHalf_norm_exp_sub_one_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * I) - 1‖ ≤ |θ| := by
  let g : ℝ → ℂ := fun t => Complex.exp ((t : ℂ) * I)
  have hgd : ∀ t : ℝ, HasDerivAt g (Complex.exp ((t : ℂ) * I) * I) t := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * I) (1 * I) t :=
      (Complex.ofRealCLM.hasDerivAt).mul_const I
    have h2 := (Complex.hasDerivAt_exp ((t : ℂ) * I)).hasFDerivAt.restrictScalars ℝ |>.comp_hasDerivAt t h1
    simpa only [Function.comp_def, g, one_mul, mul_one, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm] using h2
  have hnorm : ∀ t : ℝ, ‖Complex.exp ((t : ℂ) * I) * I‖ ≤ 1 := fun t => by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one]
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := g) (f' := fun t => Complex.exp ((t : ℂ) * I) * I)
    (s := Icc (min 0 θ) (max 0 θ)) (C := 1)
    (fun t _ => (hgd t).hasDerivWithinAt) (fun t _ => hnorm t)
    (convex_Icc _ _) ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
  have hg0 : g 0 = 1 := by simp [g]
  rw [hg0, one_mul, sub_zero, Real.norm_eq_abs] at hmvt
  exact hmvt

/-- Iterated strict separation of the band sheet `u` over `n ≥ 1` full turns of `2π`. -/
theorem otherHalf_band_strictSep_iter {r_in r_out φ_a φ_b : ℝ} {u : ℝ × ℝ → ℝ}
    (hB : OtherHalfBand r_in r_out φ_a φ_b u) {ρ : ℝ} (hρ : ρ ∈ Icc r_in r_out) :
    ∀ (n : ℕ) {φ : ℝ}, φ_a ≤ φ → φ + 2 * Real.pi * (n : ℝ) ≤ φ_b + 2 * Real.pi →
      (u (ρ, φ + 2 * Real.pi * (n : ℝ)) ≤ u (ρ, φ)) ∧
      (1 ≤ n → u (ρ, φ + 2 * Real.pi * (n : ℝ)) < u (ρ, φ)) := by
  intro n
  induction n with
  | zero =>
    intro φ _ _
    simp only [Nat.cast_zero, mul_zero, add_zero]
    exact ⟨le_rfl, fun h => by omega⟩
  | succ m ih =>
    intro φ hlo hhi
    have hhi_m : φ + 2 * Real.pi * (m : ℝ) ≤ φ_b := by
      push_cast at hhi
      linarith [Real.pi_pos]
    have hlo_m : φ_a ≤ φ + 2 * Real.pi * (m : ℝ) := by
      have hnn : 0 ≤ 2 * Real.pi * (m : ℝ) := by positivity
      linarith
    have hstep := hB.strictSep ρ hρ (φ + 2 * Real.pi * (m : ℝ)) ⟨hlo_m, hhi_m⟩
    have hrew : φ + 2 * Real.pi * ((m + 1 : ℕ) : ℝ) = φ + 2 * Real.pi * (m : ℝ) + 2 * Real.pi := by
      push_cast; ring
    have hprev := (ih hlo (by linarith [Real.pi_pos])).1
    rw [hrew]
    have hlt : u (ρ, φ + 2 * Real.pi * (m : ℝ) + 2 * Real.pi) < u (ρ, φ) :=
      lt_of_lt_of_le hstep hprev
    exact ⟨hlt.le, fun _ => hlt⟩

/-- `otherHalfSubBandLower` and `otherHalfSubBandUpper` are continuous on `otherHalfBandStrip`. -/
theorem otherHalfSubBand_walls_continuousOn {m : ℕ} {r_in r_out φ_a φ_b : ℝ} {u : ℝ × ℝ → ℝ}
    {g : Fin m → ℝ × ℝ → ℝ} (hS : OtherHalfOrderedSheets r_in r_out φ_a φ_b u g)
    (k : Fin (m + 1)) :
    ContinuousOn (otherHalfSubBandLower u g k) (otherHalfBandStrip r_in r_out φ_a φ_b) ∧
    ContinuousOn (otherHalfSubBandUpper u g k) (otherHalfBandStrip r_in r_out φ_a φ_b) := by
  constructor
  · unfold otherHalfSubBandLower
    split_ifs with hkm
    · exact hS.continuousG ⟨k.1, hkm⟩
    · exact hS.band.continuousU.comp
        (continuousOn_fst.prodMk (continuousOn_snd.add continuousOn_const))
        (fun x hx => ⟨⟨hx.1.1.le, hx.1.2.le⟩,
          ⟨by linarith [hx.2.1, Real.pi_pos], by linarith [hx.2.2]⟩⟩)
  · unfold otherHalfSubBandUpper
    split_ifs with hk0
    · exact hS.band.continuousU.mono
        (prod_mono Ioo_subset_Icc_self (fun φ hφ => ⟨hφ.1.le, by linarith [hφ.2, Real.pi_pos]⟩))
    · exact hS.continuousG ⟨k.1 - 1, by omega⟩

/-- An arc `γ` on `[a, b]` at horizontal radius `ρ*` with continuous angle `φ(s) ∈ (φ_a, φ_b)`
avoiding `u` and all `g l` cannot leave its starting sub-band `R_k`. -/
theorem otherHalf_lemmaB_arc_stays_in_subBand
    {m : ℕ} {r_in r_out φ_a φ_b : ℝ} {u : ℝ × ℝ → ℝ} {g : Fin m → ℝ × ℝ → ℝ}
    (hS : OtherHalfOrderedSheets r_in r_out φ_a φ_b u g) (k : Fin (m + 1))
    {ρstar a b : ℝ} (_hab : a ≤ b) (hρ : ρstar ∈ Ioo r_in r_out)
    {γ : ℝ → 𝔼} {φ : ℝ → ℝ}
    (hγ_cont : ContinuousOn γ (Icc a b)) (hφ_cont : ContinuousOn φ (Icc a b))
    (hφ_in : ∀ s ∈ Icc a b, φ s ∈ Ioo φ_a φ_b)
    (hproj : ∀ s ∈ Icc a b, otherHalfStep2Proj (γ s) = (ρstar : ℂ) * Complex.exp ((φ s : ℂ) * I))
    (avoidU : ∀ s ∈ Icc a b, ∀ x ∈ Icc r_in r_out ×ˢ Icc φ_a (φ_b + 2 * Real.pi),
      γ s ≠ coordinateToEuclidean (otherHalfBandMap (x.1, x.2, u x)))
    (avoidG : ∀ s ∈ Icc a b, ∀ l : Fin m, ∀ x ∈ otherHalfBandStrip r_in r_out φ_a φ_b,
      γ s ≠ coordinateToEuclidean (otherHalfBandMap (x.1, x.2, g l x)))
    (hstart : (ρstar, φ a, (γ a) 2) ∈ otherHalfSubBandCoord r_in r_out φ_a φ_b u g k) :
    ∀ s ∈ Icc a b,
      (ρstar, φ s, (γ s) 2) ∈ otherHalfSubBandCoord r_in r_out φ_a φ_b u g k ∧
      γ s = coordinateToEuclidean (otherHalfBandMap (ρstar, φ s, (γ s) 2)) := by
  have hγ_map : ∀ s ∈ Icc a b, γ s = coordinateToEuclidean (otherHalfBandMap (ρstar, φ s, (γ s) 2)) := by
    intro s hs
    have hhp := hproj s hs
    have hre : (γ s) 0 = ρstar * Real.cos (φ s) := by
      have := congrArg Complex.re hhp
      simpa [otherHalfStep2Proj, spatialGraphProjection, surfaceCartesianEquiv,
        Complex.exp_ofReal_mul_I_re] using this
    have him : (γ s) 1 = ρstar * Real.sin (φ s) := by
      have := congrArg Complex.im hhp
      simpa [otherHalfStep2Proj, spatialGraphProjection, surfaceCartesianEquiv,
        Complex.exp_ofReal_mul_I_im] using this
    ext i; fin_cases i
    · exact hre
    · exact him
    · rfl
  obtain ⟨hcLow, hcHi⟩ := otherHalfSubBand_walls_continuousOn hS k
  have hpair_cont : ContinuousOn (fun s => (ρstar, φ s)) (Icc a b) :=
    continuousOn_const.prodMk hφ_cont
  have hpair_maps : MapsTo (fun s => (ρstar, φ s)) (Icc a b) (otherHalfBandStrip r_in r_out φ_a φ_b) :=
    fun s hs => ⟨hρ, hφ_in s hs⟩
  have hht_cont : ContinuousOn (fun s => (γ s) 2) (Icc a b) :=
    (EuclideanSpace.proj (2 : Fin 3)).continuous.comp_continuousOn hγ_cont
  have hlow_c : ContinuousOn (fun s => (γ s) 2 - otherHalfSubBandLower u g k (ρstar, φ s)) (Icc a b) :=
    hht_cont.sub (hcLow.comp hpair_cont hpair_maps)
  have hhi_c : ContinuousOn (fun s => otherHalfSubBandUpper u g k (ρstar, φ s) - (γ s) 2) (Icc a b) :=
    (hcHi.comp hpair_cont hpair_maps).sub hht_cont
  intro s hs
  refine ⟨⟨hρ, hφ_in s hs, ?_, ?_⟩, hγ_map s hs⟩
  · by_contra hle
    push Not at hle
    have h0_mem : (0 : ℝ) ∈ Icc ((γ s) 2 - otherHalfSubBandLower u g k (ρstar, φ s))
        ((γ a) 2 - otherHalfSubBandLower u g k (ρstar, φ a)) :=
      ⟨sub_nonpos.mpr hle, (sub_pos.mpr hstart.2.2.1).le⟩
    obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' hs.1 (hlow_c.mono (Icc_subset_Icc_right hs.2)) h0_mem
    have ht_ab : t ∈ Icc a b := ⟨ht.1, ht.2.trans hs.2⟩
    have heq : (γ t) 2 = otherHalfSubBandLower u g k (ρstar, φ t) := sub_eq_zero.mp ht0
    unfold otherHalfSubBandLower at heq
    split_ifs at heq with hkm
    · exact avoidG t ht_ab ⟨k.1, hkm⟩ (ρstar, φ t) (hpair_maps ht_ab)
        (by rw [hγ_map t ht_ab, heq])
    · apply avoidU t ht_ab (ρstar, φ t + 2 * Real.pi)
        ⟨⟨hρ.1.le, hρ.2.le⟩, ⟨by linarith [(hφ_in t ht_ab).1, Real.pi_pos], by linarith [(hφ_in t ht_ab).2]⟩⟩
      rw [hγ_map t ht_ab, heq]
      congr 1; ext i; fin_cases i
      · change ρstar * Real.cos (φ t) = ρstar * Real.cos (φ t + 2 * Real.pi)
        rw [Real.cos_add_two_pi]
      · change ρstar * Real.sin (φ t) = ρstar * Real.sin (φ t + 2 * Real.pi)
        rw [Real.sin_add_two_pi]
      · rfl
  · by_contra hle
    push Not at hle
    have h0_mem : (0 : ℝ) ∈ Icc (otherHalfSubBandUpper u g k (ρstar, φ s) - (γ s) 2)
        (otherHalfSubBandUpper u g k (ρstar, φ a) - (γ a) 2) :=
      ⟨sub_nonpos.mpr hle, (sub_pos.mpr hstart.2.2.2).le⟩
    obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' hs.1 (hhi_c.mono (Icc_subset_Icc_right hs.2)) h0_mem
    have ht_ab : t ∈ Icc a b := ⟨ht.1, ht.2.trans hs.2⟩
    have heq : (γ t) 2 = otherHalfSubBandUpper u g k (ρstar, φ t) := (sub_eq_zero.mp ht0).symm
    unfold otherHalfSubBandUpper at heq
    split_ifs at heq with hk0
    · exact avoidU t ht_ab (ρstar, φ t)
        ⟨⟨hρ.1.le, hρ.2.le⟩, ⟨(hφ_in t ht_ab).1.le, by linarith [(hφ_in t ht_ab).2, Real.pi_pos]⟩⟩
        (by rw [hγ_map t ht_ab, heq])
    · exact avoidG t ht_ab ⟨k.1 - 1, by omega⟩ (ρstar, φ t) (hpair_maps ht_ab)
        (by rw [hγ_map t ht_ab, heq])

/-- Vertical height gap between any two points of `Q` over the SAME horizontal projection inside
a tilted slab `|⟪V_s, P - c_s⟫| ≤ H` (`‖V_s‖ = 1`, `‖verticalUnit - V_s‖ ≤ otherHalfLemmaBTiltMax`)
is at most `4 * H`. -/
theorem otherHalf_lemmaB_vertical_gap_le
    {V_s c_s : SurfaceEuclideanSpace} {H : ℝ} (_hH : 0 ≤ H) (hV_unit : ‖V_s‖ = 1)
    (hV_tilt : ‖verticalUnit - V_s‖ ≤ otherHalfLemmaBTiltMax)
    {P₁ P₂ : 𝔼} (hP₁ : |⟪V_s, P₁ - c_s⟫| ≤ H) (hP₂ : |⟪V_s, P₂ - c_s⟫| ≤ H)
    (hproj : spatialGraphProjection 0 1 (surfaceCartesianEquiv P₁) =
      spatialGraphProjection 0 1 (surfaceCartesianEquiv P₂)) :
    |P₁ 2 - P₂ 2| ≤ 4 * H := by
  have htilt_le : ‖V_s - verticalUnit‖ ≤ 1 / 2 := by
    rw [norm_sub_rev]
    exact hV_tilt.trans (by unfold otherHalfLemmaBTiltMax; norm_num)
  exact otherHalf_slab_vertical_gap_le hV_unit htilt_le
    (P₁ := surfaceCartesianEquiv P₁) (P₂ := surfaceCartesianEquiv P₂) hproj
    (by rwa [surfaceEuclidean_toCartesian])
    (by rwa [surfaceEuclidean_toCartesian])

/-! ### 2. Bundled Lemma B spiral context and discrete angular grid -/

/-- Standing hypotheses for the Lemma B spiral contradiction. -/
structure OtherHalfLemmaBHyp
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    (Y : M → Fin 3 → ℝ)
    {δb : 𝔼 → ℝ} (hδ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ δb)
    (U : TopologicalSpace.Opens 𝔼) (hU : ∀ x : 𝔼, x ∈ U ↔ 0 < δb x)
    (γU : freeLoop U) (q : C(closedDisk, U)) (Q : ℂ → U)
    {m : ℕ} (r_in r_out φ_a φ_b : ℝ) (u : ℝ × ℝ → ℝ) (g : Fin m → ℝ × ℝ → ℝ)
    (k₁ k₂ : Fin (m + 1)) (ρstar φ₁ φ₂ : ℝ)
    (V_s c_s : SurfaceEuclideanSpace) (H dir : ℝ) : Prop where
  continuousY : Continuous Y
  properY : ∀ K : Set (Fin 3 → ℝ), IsCompact K → IsCompact (Y ⁻¹' K)
  regular : ∀ qm, RegularImmersionChart Y (chartAt ℂ qm)
  minimal : ∀ qm, coordinateMeanCurvature (Y ∘ (chartAt ℂ qm).symm) ((chartAt ℂ qm) qm) = 0
  flat : ∃ C ρ : ℝ, 0 < ρ ∧ ∀ x : 𝔼, δb x = 1 → ∀ w : 𝔼, ‖w‖ ≤ ρ → 1 - C * ‖w‖ ^ 4 ≤ δb (x + w)
  hγ : IsSmoothEmbeddedLoop (E := 𝔼) γU
  hq : IsMorreyDisk (canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼)) hδ U hU) γU q
  hQ : SmoothDiskExtension (E := 𝔼) q Q
  core : ∀ z ∈ closedBall (0:ℂ) 1, δb (Q z) = 1
  harmonic : ∀ z ∈ ball (0:ℂ) 1, HarmonicAt (fun w => (Q w : 𝔼)) z
  hReg : (barrierRegularLocus Q : Set ℂ) = ball (0:ℂ) 1
  hS : OtherHalfOrderedSheets r_in r_out φ_a φ_b u g
  hU_on_Y : ∀ x ∈ Icc r_in r_out ×ˢ Icc φ_a (φ_b + 2 * Real.pi),
    ∃ qm : M, Y qm = otherHalfBandMap (x.1, x.2, u x)
  hG_on_Y : ∀ l : Fin m, ∀ x ∈ otherHalfBandStrip r_in r_out φ_a φ_b,
    ∃ qm : M, Y qm = otherHalfBandMap (x.1, x.2, g l x)
  avoidY : ∀ z ∈ ball (0:ℂ) 1, ∀ qm : M, (Q z : 𝔼) ≠ coordinateToEuclidean (Y qm)
  hk_ne : k₁ ≠ k₂
  hρ_pos : 0 < ρstar
  hr_in : r_in ≤ ρstar / 4
  hr_out : 3 * ρstar / 2 ≤ r_out
  hφ₁_in : φ_a + 4 * Real.pi ≤ φ₁ ∧ φ₁ ≤ φ_b - 4 * Real.pi
  hφ₂_in : φ_a + 4 * Real.pi ≤ φ₂ ∧ φ₂ ≤ φ_b - 4 * Real.pi
  hγ_cover : ∀ θ : loopCircle,
    ‖otherHalfStep2Proj (γU θ : 𝔼)‖ < 3 * ρstar / 4 ∨
    9 * ρstar / 8 < ‖otherHalfStep2Proj (γU θ : 𝔼)‖ ∨
    (γU θ : 𝔼) ∈ otherHalfLemmaBSubWedge r_in r_out φ_a φ_b u g k₁ ρstar φ₁ ∨
    (γU θ : 𝔼) ∈ otherHalfLemmaBSubWedge r_in r_out φ_a φ_b u g k₂ ρstar φ₂
  hbd_rho : ∀ w ∈ sphere (0:ℂ) 1, ‖otherHalfStep2Proj (Q w : 𝔼)‖ = ρstar →
    (Q w : 𝔼) ∈ otherHalfLemmaBSubWedge r_in r_out φ_a φ_b u g k₁ ρstar φ₁ ∨
    (Q w : 𝔼) ∈ otherHalfLemmaBSubWedge r_in r_out φ_a φ_b u g k₂ ρstar φ₂
  hH_pos : 0 < H
  hH_le : H ≤ otherHalfLemmaBHMax ρstar
  hV_unit : ‖V_s‖ = 1
  hV_tilt : ‖verticalUnit - V_s‖ ≤ otherHalfLemmaBTiltMax
  hSlab : ∀ z ∈ ball (0:ℂ) 1, |⟪V_s, (Q z : 𝔼) - c_s⟫| ≤ H
  hdir : dir = 1 ∨ dir = -1

/-- Number of discrete angular steps per full `2π` turn (`≥ 16`). -/
def otherHalfLemmaBKTurn (ρstar : ℝ) : ℕ :=
  Nat.ceil (64 * Real.pi * ρstar / otherHalfLemmaBRg ρstar) + 16

/-- Discrete angular step `Δφ = 2π / K_turn`. -/
def otherHalfLemmaBDPhi (ρstar : ℝ) : ℝ :=
  2 * Real.pi / (otherHalfLemmaBKTurn ρstar : ℝ)

/-- Discrete grid angle `φ_grid n = (φ₁ + dir * π) + dir * n * Δφ`. -/
def otherHalfLemmaBPhiGrid (ρstar φ₁ dir : ℝ) (n : ℕ) : ℝ :=
  (φ₁ + dir * Real.pi) + dir * (n : ℝ) * otherHalfLemmaBDPhi ρstar

/-- Point `ρ* e^{i φ}` on the circle of radius `ρ*`. -/
def otherHalfLemmaBZArc (ρstar φ : ℝ) : ℂ :=
  (ρstar : ℂ) * Complex.exp ((φ : ℂ) * I)

/-- Grid center `z_grid n = ρ* e^{i φ_grid n}`. -/
def otherHalfLemmaBZGrid (ρstar φ₁ dir : ℝ) (n : ℕ) : ℂ :=
  otherHalfLemmaBZArc ρstar (otherHalfLemmaBPhiGrid ρstar φ₁ dir n)

/-- Local `1/1600`-graph bundle centered at `z_c` through `p_c : barrierRegularLocus Q`. -/
def OtherHalfLemmaBLocalGraph {U : TopologicalSpace.Opens 𝔼} {Q : ℂ → U} (ρstar : ℝ)
    (z_c : ℂ) (p_c : barrierRegularLocus Q) (f : ℂ → barrierRegularLocus Q) : Prop :=
  f z_c = p_c ∧
  ∀ z ∈ ball z_c (otherHalfLemmaBRg ρstar),
    spatialGraphProjection 0 1 (regularLocusCartesian Q (f z)) = z ∧
    ContinuousAt f z ∧
    ContDiffAt ℝ ∞ (fun w => regularLocusCartesian Q (f w)) z ∧
    (∀ v, |fderiv ℝ (fun w => regularLocusCartesian Q (f w) 2) z v| ≤ (1 / 1600 : ℝ) * ‖v‖) ∧
    LocallyInjectiveAt (fun y => spatialGraphProjection 0 1 (regularLocusCartesian Q y)) (f z) ∧
    ∀ x ρ, closedBall x ρ ⊆ ball z_c (otherHalfLemmaBRg ρstar) → ∀ w ∈ closedBall x ρ,
      |regularLocusCartesian Q (f w) 2 - regularLocusCartesian Q (f x) 2| ≤
        (1 / 1600 : ℝ) * ‖w - x‖

/-- Pointwise band/exterior state invariant along the spiral arc. -/
def OtherHalfLemmaBArcGood {U : TopologicalSpace.Opens 𝔼} {Q : ℂ → U}
    {m : ℕ} (r_in r_out φ_a φ_b : ℝ) (u : ℝ × ℝ → ℝ) (g : Fin m → ℝ × ℝ → ℝ)
    (k₁ : Fin (m + 1)) (ρstar φ : ℝ) (p : barrierRegularLocus Q) : Prop :=
  spatialGraphProjection 0 1 (regularLocusCartesian Q p) = otherHalfLemmaBZArc ρstar φ ∧
  (φ ∈ Ioo φ_a φ_b →
    (ρstar, φ, (Q p : 𝔼) 2) ∈ otherHalfSubBandCoord r_in r_out φ_a φ_b u g k₁ ∧
    (Q p : 𝔼) = coordinateToEuclidean (otherHalfBandMap (ρstar, φ, (Q p : 𝔼) 2))) ∧
  (φ ∉ Ioo φ_a φ_b → (Q p : 𝔼) ∉ coordinateToEuclidean '' otherHalfBandSpace r_in r_out φ_a φ_b u)

/-- Valid finite prefix of length `N` for the discrete spiral continuation. -/
def OtherHalfLemmaBPrefix {U : TopologicalSpace.Opens 𝔼} {Q : ℂ → U}
    {m : ℕ} (r_in r_out φ_a φ_b : ℝ) (u : ℝ × ℝ → ℝ) (g : Fin m → ℝ × ℝ → ℝ)
    (k₁ : Fin (m + 1)) (ρstar φ₁ dir : ℝ) (p₀ : barrierRegularLocus Q)
    (N : ℕ) (p : ℕ → barrierRegularLocus Q) (f : ℕ → ℂ → barrierRegularLocus Q) : Prop :=
  p 0 = p₀ ∧
  (∀ j ≤ N,
    OtherHalfLemmaBArcGood r_in r_out φ_a φ_b u g k₁ ρstar
      (otherHalfLemmaBPhiGrid ρstar φ₁ dir j) (p j) ∧
    OtherHalfLemmaBLocalGraph ρstar (otherHalfLemmaBZGrid ρstar φ₁ dir j) (p j) (f j)) ∧
  (∀ j < N, p (j + 1) = f j (otherHalfLemmaBZGrid ρstar φ₁ dir (j + 1))) ∧
  (∀ j < N, ∀ s ∈ Icc (0:ℝ) (otherHalfLemmaBDPhi ρstar),
    OtherHalfLemmaBArcGood r_in r_out φ_a φ_b u g k₁ ρstar
      (otherHalfLemmaBPhiGrid ρstar φ₁ dir j + dir * s)
      (f j (otherHalfLemmaBZArc ρstar (otherHalfLemmaBPhiGrid ρstar φ₁ dir j + dir * s))))

theorem otherHalfLemmaBKTurn_ge16 (ρstar : ℝ) : 16 ≤ otherHalfLemmaBKTurn ρstar :=
  Nat.le_add_left _ _

theorem otherHalfLemmaBDPhi_pos {ρstar : ℝ} : 0 < otherHalfLemmaBDPhi ρstar := by
  unfold otherHalfLemmaBDPhi
  have hK : (0 : ℝ) < (otherHalfLemmaBKTurn ρstar : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 16) (otherHalfLemmaBKTurn_ge16 ρstar))
  exact div_pos (by positivity) hK

theorem otherHalfLemmaBZArc_norm {ρstar : ℝ} (hρ : 0 < ρstar) (φ : ℝ) :
    ‖otherHalfLemmaBZArc ρstar φ‖ = ρstar := by
  unfold otherHalfLemmaBZArc
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le, Complex.norm_exp_ofReal_mul_I, mul_one]

theorem otherHalfLemmaBPhiGrid_turn (ρstar φ₁ dir : ℝ) (n : ℕ) :
    otherHalfLemmaBPhiGrid ρstar φ₁ dir (n + otherHalfLemmaBKTurn ρstar) =
      otherHalfLemmaBPhiGrid ρstar φ₁ dir n + dir * (2 * Real.pi) := by
  unfold otherHalfLemmaBPhiGrid otherHalfLemmaBDPhi
  have hK : (otherHalfLemmaBKTurn ρstar : ℝ) ≠ 0 := by
    have : 0 < otherHalfLemmaBKTurn ρstar := lt_of_lt_of_le (by norm_num) (otherHalfLemmaBKTurn_ge16 ρstar)
    exact_mod_cast this.ne'
  push_cast
  field_simp [hK]
  ring

theorem otherHalfLemmaBZGrid_turn {dir : ℝ} (hdir : dir = 1 ∨ dir = -1)
    (ρstar φ₁ : ℝ) (n : ℕ) :
    otherHalfLemmaBZGrid ρstar φ₁ dir (n + otherHalfLemmaBKTurn ρstar) =
      otherHalfLemmaBZGrid ρstar φ₁ dir n := by
  unfold otherHalfLemmaBZGrid otherHalfLemmaBZArc
  rw [otherHalfLemmaBPhiGrid_turn]
  congr 1
  push_cast
  rw [add_mul, Complex.exp_add]
  rcases hdir with rfl | rfl
  · simp [Complex.exp_two_pi_mul_I]
  · have : (((-1 : ℝ) : ℂ) * (2 * ↑Real.pi) * I) = -((2 * Real.pi : ℂ) * I) := by push_cast; ring
    rw [this, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, mul_one]

theorem otherHalfLemmaBZArc_step_dist {ρstar : ℝ} (hρ : 0 < ρstar) (φ s : ℝ)
    (hs : |s| ≤ otherHalfLemmaBDPhi ρstar) :
    ‖otherHalfLemmaBZArc ρstar (φ + s) - otherHalfLemmaBZArc ρstar φ‖ ≤
      otherHalfLemmaBRg ρstar / 32 := by
  have hrG := otherHalfLemmaBRg_pos hρ
  have hKpos : (0 : ℝ) < (otherHalfLemmaBKTurn ρstar : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 16) (otherHalfLemmaBKTurn_ge16 ρstar))
  have hρΔ : ρstar * otherHalfLemmaBDPhi ρstar ≤ otherHalfLemmaBRg ρstar / 32 := by
    have hceil : 64 * Real.pi * ρstar / otherHalfLemmaBRg ρstar ≤ (otherHalfLemmaBKTurn ρstar : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_add_right _ 16)
    have hmul : 64 * Real.pi * ρstar ≤ (otherHalfLemmaBKTurn ρstar : ℝ) * otherHalfLemmaBRg ρstar :=
      (div_le_iff₀ hrG).mp hceil
    unfold otherHalfLemmaBDPhi
    rw [← mul_div_assoc, div_le_div_iff₀ hKpos (by norm_num : (0 : ℝ) < 32)]
    linarith
  have hfac : otherHalfLemmaBZArc ρstar (φ + s) - otherHalfLemmaBZArc ρstar φ =
      otherHalfLemmaBZArc ρstar φ * (Complex.exp ((s : ℂ) * I) - 1) := by
    unfold otherHalfLemmaBZArc; push_cast; rw [add_mul, Complex.exp_add]; ring
  rw [hfac, norm_mul, otherHalfLemmaBZArc_norm hρ]
  exact (mul_le_mul_of_nonneg_left ((otherHalf_norm_exp_sub_one_le s).trans hs) hρ.le).trans hρΔ

/-- Local `1/1600`-graph constructor from `OtherHalfLemmaBHyp` at any point `p` with `Π(Q p) = z_arc φ`
lying either in `R_{k₁}` at `|φ - φ₁| ≥ π` or outside `E₁`. -/
theorem otherHalf_lemmaB_mk_local_graph
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} {δb : 𝔼 → ℝ} {hδ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ δb}
    {U : TopologicalSpace.Opens 𝔼} {hU : ∀ x : 𝔼, x ∈ U ↔ 0 < δb x}
    {γU : freeLoop U} {q : C(closedDisk, U)} {Q : ℂ → U}
    {m : ℕ} {r_in r_out φ_a φ_b : ℝ} {u : ℝ × ℝ → ℝ} {g : Fin m → ℝ × ℝ → ℝ}
    {k₁ k₂ : Fin (m + 1)} {ρstar φ₁ φ₂ : ℝ} {V_s c_s : SurfaceEuclideanSpace} {H dir : ℝ}
    (ctx : OtherHalfLemmaBHyp Y hδ U hU γU q Q r_in r_out φ_a φ_b u g k₁ k₂ ρstar φ₁ φ₂ V_s c_s H dir)
    (p : barrierRegularLocus Q) (φ : ℝ)
    (hp_proj : spatialGraphProjection 0 1 (regularLocusCartesian Q p) = otherHalfLemmaBZArc ρstar φ)
    (hp_cond :
      (φ ∈ Ioo φ_a φ_b ∧ Real.pi ≤ |φ - φ₁| ∧
        (ρstar, φ, (Q p : 𝔼) 2) ∈ otherHalfSubBandCoord r_in r_out φ_a φ_b u g k₁ ∧
        (Q p : 𝔼) = coordinateToEuclidean (otherHalfBandMap (ρstar, φ, (Q p : 𝔼) 2))) ∨
      (Q p : 𝔼) ∉ coordinateToEuclidean '' otherHalfBandSpace r_in r_out φ_a φ_b u) :
    ∃ f : ℂ → barrierRegularLocus Q,
      OtherHalfLemmaBLocalGraph ρstar (otherHalfLemmaBZArc ρstar φ) p f := by
  have hp_rad : 63 * ρstar / 64 ≤ ‖otherHalfStep2Proj (Q p : 𝔼)‖ ∧
      ‖otherHalfStep2Proj (Q p : 𝔼)‖ ≤ 65 * ρstar / 64 := by
    have h1 : otherHalfStep2Proj (Q p : 𝔼) = otherHalfLemmaBZArc ρstar φ := hp_proj
    rw [h1, otherHalfLemmaBZArc_norm ctx.hρ_pos]
    constructor <;> linarith [ctx.hρ_pos]
  have hp_out₁ : ∀ q_c ∈ otherHalfSubBandCoord r_in r_out φ_a φ_b u g k₁,
      (Q p : 𝔼) = coordinateToEuclidean (otherHalfBandMap q_c) → Real.pi ≤ |q_c.2.1 - φ₁| := by
    intro q_c hqc hEq
    rcases hp_cond with ⟨_, hfar, hp_sub, hp_map⟩ | hnotE
    · have hPeq : otherHalfBandMap q_c = otherHalfBandMap (ρstar, φ, (Q p : 𝔼) 2) := by
        have := hEq.symm.trans hp_map
        simpa only [surfaceCartesian_toEuclidean] using congrArg surfaceCartesianEquiv this
      have hqeq := ctx.hS.band.map_injOn (ctx.hS.coord_subset k₁ hqc) (ctx.hS.coord_subset k₁ hp_sub) hPeq
      rw [hqeq]; exact hfar
    · exact False.elim (hnotE ⟨otherHalfBandMap q_c, ⟨q_c, ctx.hS.coord_subset k₁ hqc, rfl⟩, hEq.symm⟩)
  have hp_out₂ : ∀ q_c ∈ otherHalfSubBandCoord r_in r_out φ_a φ_b u g k₂,
      (Q p : 𝔼) = coordinateToEuclidean (otherHalfBandMap q_c) → Real.pi ≤ |q_c.2.1 - φ₂| := by
    intro q_c hqc hEq
    rcases hp_cond with ⟨_, _, hp_sub, hp_map⟩ | hnotE
    · exfalso
      have hPeq : otherHalfBandMap q_c = otherHalfBandMap (ρstar, φ, (Q p : 𝔼) 2) := by
        have := hEq.symm.trans hp_map
        simpa only [surfaceCartesian_toEuclidean] using congrArg surfaceCartesianEquiv this
      exact Set.disjoint_left.mp (ctx.hS.subBand_disjoint ctx.hk_ne)
        ⟨(ρstar, φ, (Q p : 𝔼) 2), hp_sub, rfl⟩ ⟨q_c, hqc, hPeq⟩
    · exact False.elim (hnotE ⟨otherHalfBandMap q_c, ⟨q_c, ctx.hS.coord_subset k₂ hqc, rfl⟩, hEq.symm⟩)
  have avoidS1 : ∀ z ∈ ball (0:ℂ) 1, ∀ x ∈ Icc r_in r_out ×ˢ Icc φ_a (φ_b + 2 * Real.pi),
      (Q z : 𝔼) ≠ coordinateToEuclidean (otherHalfBandMap (x.1, x.2, u x)) := fun z hz x hx => by
    obtain ⟨qm, hqm⟩ := ctx.hU_on_Y x hx
    rw [← hqm]; exact ctx.avoidY z hz qm
  have avoidG : ∀ z ∈ ball (0:ℂ) 1, ∀ l : Fin m, ∀ x ∈ otherHalfBandStrip r_in r_out φ_a φ_b,
      (Q z : 𝔼) ≠ coordinateToEuclidean (otherHalfBandMap (x.1, x.2, g l x)) := fun z hz l x hx => by
    obtain ⟨qm, hqm⟩ := ctx.hG_on_Y l x hx
    rw [← hqm]; exact ctx.avoidY z hz qm
  obtain ⟨f, hcenter, hsheet⟩ := otherHalf_lemmaB_step12_local_graph ctx.flat ctx.hγ ctx.hq ctx.hQ
    ctx.core ctx.harmonic ctx.hReg ctx.hS ctx.hρ_pos ctx.hr_in ctx.hr_out
    ⟨by linarith [ctx.hφ₁_in.1, Real.pi_pos], by linarith [ctx.hφ₁_in.2, Real.pi_pos]⟩
    ⟨by linarith [ctx.hφ₂_in.1, Real.pi_pos], by linarith [ctx.hφ₂_in.2, Real.pi_pos]⟩
    avoidS1 avoidG ctx.hγ_cover ctx.hH_pos ctx.hH_le ctx.hV_tilt ctx.hSlab p hp_rad hp_out₁ hp_out₂
  rw [hp_proj] at hcenter hsheet
  exact ⟨f, hcenter, hsheet⟩

/-! ### 3. Band-end exit helper (`Q(γ_N s_exit) ∉ E₁`) -/

/-- When an arc segment `γ` on `[0, s_end]` stays in `R_{k₁}` for `t < s_end` and hits the band end
`φ_b` (`dir = 1`) or `φ_a` (`dir = -1`) at `s_end`, the endpoint `γ s_end` lies strictly outside
`E₁` (cannot lie in another copy of `E₁` by `otherHalf_band_strictSep_iter`). -/
theorem otherHalf_lemmaB_exit_outside_band
    {m : ℕ} {r_in r_out φ_a φ_b : ℝ} {u : ℝ × ℝ → ℝ} {g : Fin m → ℝ × ℝ → ℝ}
    (hS : OtherHalfOrderedSheets r_in r_out φ_a φ_b u g) (k₁ : Fin (m + 1))
    {ρstar φ_start dir s_end : ℝ} (hρ_pos : 0 < ρstar)
    (hr_in : r_in ≤ ρstar / 4) (hr_out : 3 * ρstar / 2 ≤ r_out)
    (hdir : dir = 1 ∨ dir = -1) (hs_pos : 0 < s_end)
    (hstart_in : φ_start ∈ Ioo φ_a φ_b)
    (hend_eq : (dir = 1 → φ_start + dir * s_end = φ_b) ∧ (dir = -1 → φ_start + dir * s_end = φ_a))
    {γ : ℝ → 𝔼} (hγ_cont : ContinuousOn γ (Icc 0 s_end))
    (hγ_proj : otherHalfStep2Proj (γ s_end) = otherHalfLemmaBZArc ρstar (φ_start + dir * s_end))
    (hγ_in : ∀ t ∈ Ico (0:ℝ) s_end,
      (ρstar, φ_start + dir * t, (γ t) 2) ∈ otherHalfSubBandCoord r_in r_out φ_a φ_b u g k₁) :
    γ s_end ∉ coordinateToEuclidean '' otherHalfBandSpace r_in r_out φ_a φ_b u := by
  let hB := hS.band
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hρ_Icc : ρstar ∈ Icc r_in r_out := ⟨by linarith, by linarith⟩
  rintro ⟨P, ⟨q_c, hqc, rfl⟩, hEq⟩
  have hproj_eq : otherHalfStep2Proj (γ s_end) =
      (q_c.1 : ℂ) * Complex.exp ((q_c.2.1 : ℂ) * I) := by
    rw [← hEq]; change spatialGraphProjection 0 1 (surfaceCartesianEquiv (coordinateToEuclidean (otherHalfBandMap q_c))) = _
    rw [surfaceCartesian_toEuclidean, spatialGraphProjection_otherHalfBandMap]
  have hq1 : q_c.1 = ρstar := by
    have h1 := congrArg norm (hproj_eq.symm.trans hγ_proj)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hB.r_in_pos.trans hqc.1.1).le,
      Complex.norm_exp_ofReal_mul_I, mul_one, otherHalfLemmaBZArc_norm hρ_pos] at h1
    exact h1
  have hq2 : (γ s_end) 2 = q_c.2.2 := by rw [← hEq]; rfl
  rcases hdir with h1 | h1
  · have hφb := hend_eq.1 h1
    rw [hφb] at hγ_proj
    have hexp_eq : Complex.exp ((q_c.2.1 : ℂ) * I) = Complex.exp ((φ_b : ℂ) * I) := by
      have h1' := hproj_eq.symm.trans hγ_proj
      rw [hq1] at h1'
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hρ_pos.ne') h1'
    obtain ⟨k_int, hk_eq⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
    have hφ_shift : φ_b - q_c.2.1 = 2 * Real.pi * ((-k_int : ℤ) : ℝ) := by
      have hmul : ((q_c.2.1 - φ_b : ℝ) : ℂ) * I = ((2 * Real.pi * (k_int : ℝ) : ℝ) : ℂ) * I := by
        push_cast; linear_combination hk_eq
      have hre := Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero hmul)
      push_cast; linarith
    have hk_pos : (1 : ℤ) ≤ -k_int := by
      by_contra hle; push Not at hle
      have h0 : ((-k_int : ℤ) : ℝ) ≤ 0 := by exact_mod_cast (by omega : -k_int ≤ 0)
      have hnp : φ_b - q_c.2.1 ≤ 0 := by
        rw [hφ_shift]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) h0
      linarith [hqc.2.1.2]
    let m_nat : ℕ := Int.toNat (-k_int - 1)
    have hm_eq : q_c.2.1 + 2 * Real.pi + 2 * Real.pi * (m_nat : ℝ) = φ_b := by
      have hm1 : (m_nat : ℝ) = ((-k_int : ℤ) : ℝ) - 1 := by
        have : (m_nat : ℤ) = -k_int - 1 := Int.toNat_of_nonneg (by omega)
        exact_mod_cast this
      rw [hm1]; linarith
    have hu_le : u (ρstar, φ_b) ≤ u (ρstar, q_c.2.1 + 2 * Real.pi) := by
      rw [← hm_eq]
      exact (otherHalf_band_strictSep_iter hB hρ_Icc m_nat
        (by linarith [hqc.2.1.1, hpi_pos]) (by linarith [hpi_pos])).1
    have hle_top : (γ s_end) 2 ≤ u (ρstar, φ_b) := by
      by_contra hgt; push Not at hgt
      have hc1 : ContinuousWithinAt (fun t => (γ t) 2) (Icc 0 s_end) s_end :=
        ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp_continuousOn hγ_cont) s_end ⟨hs_pos.le, le_rfl⟩
      have hc2 : ContinuousOn (fun t => u (ρstar, φ_start + 1 * t)) (Icc 0 s_end) :=
        hB.continuousU.comp (continuousOn_const.prodMk (continuousOn_const.add (continuousOn_const.mul continuousOn_id)))
          (fun t ht => ⟨hρ_Icc, ⟨by linarith [hstart_in.1, ht.1], by rw [h1] at hφb; linarith [ht.2, hpi_pos]⟩⟩)
      have hpos_end : 0 < (γ s_end) 2 - u (ρstar, φ_start + 1 * s_end) := by
        rw [h1] at hφb; rw [hφb]; linarith
      have hev := (hc1.sub (hc2 s_end ⟨hs_pos.le, le_rfl⟩)).eventually (Ioi_mem_nhds hpos_end)
      rw [eventually_nhdsWithin_iff] at hev
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.eventually_nhds_iff.mp hev
      let t_l := max 0 (s_end - δ / 2)
      have ht_lt : t_l < s_end := max_lt hs_pos (by linarith)
      have ht_in : t_l ∈ Icc 0 s_end := ⟨le_max_left _ _, ht_lt.le⟩
      have ht_dist : dist t_l s_end < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht_lt)]
        have : s_end - δ / 2 ≤ t_l := le_max_right _ _
        linarith
      have hpos_tl : 0 < (γ t_l) 2 - u (ρstar, φ_start + 1 * t_l) := hδ_sub ht_dist ht_in
      have htl_hi : (γ t_l) 2 < u (ρstar, φ_start + dir * t_l) :=
        (hS.coord_subset k₁ (hγ_in t_l ⟨ht_in.1, ht_lt⟩)).2.2.2
      rw [h1] at htl_hi; linarith
    have hqc_lo : u (q_c.1, q_c.2.1 + 2 * Real.pi) < q_c.2.2 := hqc.2.2.1
    rw [hq1] at hqc_lo; rw [hq2] at hle_top; linarith
  · have hφa := hend_eq.2 h1
    rw [hφa] at hγ_proj
    have hexp_eq : Complex.exp ((q_c.2.1 : ℂ) * I) = Complex.exp ((φ_a : ℂ) * I) := by
      have h1' := hproj_eq.symm.trans hγ_proj
      rw [hq1] at h1'
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hρ_pos.ne') h1'
    obtain ⟨k_int, hk_eq⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
    have hφ_shift : q_c.2.1 - φ_a = 2 * Real.pi * (k_int : ℝ) := by
      have hmul : ((q_c.2.1 - φ_a : ℝ) : ℂ) * I = ((2 * Real.pi * (k_int : ℝ) : ℝ) : ℂ) * I := by
        push_cast; linear_combination hk_eq
      exact Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero hmul)
    have hk_pos : (1 : ℤ) ≤ k_int := by
      by_contra hle; push Not at hle
      have h0 : (k_int : ℝ) ≤ 0 := by exact_mod_cast (by omega : k_int ≤ 0)
      have hnp : q_c.2.1 - φ_a ≤ 0 := by
        rw [hφ_shift]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) h0
      linarith [hqc.2.1.1]
    let m_nat : ℕ := Int.toNat (k_int - 1)
    have hm_eq : φ_a + 2 * Real.pi + 2 * Real.pi * (m_nat : ℝ) = q_c.2.1 := by
      have hm1 : (m_nat : ℝ) = (k_int : ℝ) - 1 := by
        have : (m_nat : ℤ) = k_int - 1 := Int.toNat_of_nonneg (by omega)
        exact_mod_cast this
      rw [hm1]; linarith
    have hu_le : u (ρstar, q_c.2.1) ≤ u (ρstar, φ_a + 2 * Real.pi) := by
      rw [← hm_eq]
      exact (otherHalf_band_strictSep_iter hB hρ_Icc m_nat
        (by linarith [hpi_pos]) (by linarith [hqc.2.1.2, hpi_pos])).1
    have hge_bot : u (ρstar, φ_a + 2 * Real.pi) ≤ (γ s_end) 2 := by
      by_contra hlt; push Not at hlt
      have hc1 : ContinuousWithinAt (fun t => (γ t) 2) (Icc 0 s_end) s_end :=
        ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp_continuousOn hγ_cont) s_end ⟨hs_pos.le, le_rfl⟩
      have hc2 : ContinuousOn (fun t => u (ρstar, φ_start + (-1) * t + 2 * Real.pi)) (Icc 0 s_end) :=
        hB.continuousU.comp (continuousOn_const.prodMk
            ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).add continuousOn_const))
          (fun t ht => ⟨hρ_Icc, ⟨by rw [h1] at hφa; linarith [ht.2, hpi_pos], by linarith [hstart_in.2, ht.1]⟩⟩)
      have hpos_end : 0 < u (ρstar, φ_start + (-1) * s_end + 2 * Real.pi) - (γ s_end) 2 := by
        rw [h1] at hφa; rw [hφa]; linarith
      have hev := ((hc2 s_end ⟨hs_pos.le, le_rfl⟩).sub hc1).eventually (Ioi_mem_nhds hpos_end)
      rw [eventually_nhdsWithin_iff] at hev
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.eventually_nhds_iff.mp hev
      let t_l := max 0 (s_end - δ / 2)
      have ht_lt : t_l < s_end := max_lt hs_pos (by linarith)
      have ht_in : t_l ∈ Icc 0 s_end := ⟨le_max_left _ _, ht_lt.le⟩
      have ht_dist : dist t_l s_end < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht_lt)]
        have : s_end - δ / 2 ≤ t_l := le_max_right _ _
        linarith
      have hpos_tl : 0 < u (ρstar, φ_start + (-1) * t_l + 2 * Real.pi) - (γ t_l) 2 := hδ_sub ht_dist ht_in
      have htl_lo : u (ρstar, φ_start + dir * t_l + 2 * Real.pi) < (γ t_l) 2 :=
        (hS.coord_subset k₁ (hγ_in t_l ⟨ht_in.1, ht_lt⟩)).2.2.1
      rw [h1] at htl_lo; linarith
    have hqc_hi : q_c.2.2 < u (q_c.1, q_c.2.1) := hqc.2.2.2
    rw [hq1] at hqc_hi; rw [hq2] at hge_bot; linarith

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.otherHalf_norm_exp_sub_one_le
#print axioms TwoAxisHelicoid.otherHalf_band_strictSep_iter
#print axioms TwoAxisHelicoid.otherHalf_lemmaB_arc_stays_in_subBand
#print axioms TwoAxisHelicoid.otherHalf_lemmaB_vertical_gap_le
#print axioms TwoAxisHelicoid.otherHalf_lemmaB_mk_local_graph
#print axioms TwoAxisHelicoid.otherHalf_lemmaB_exit_outside_band
