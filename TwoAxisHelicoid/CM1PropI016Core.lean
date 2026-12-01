import TwoAxisHelicoid.OtherHalfStep2Trap
import TwoAxisHelicoid.TubeLiftContinuation
import TwoAxisHelicoid.TubeSheetUpgrade
import TwoAxisHelicoid.ImmersedParameterCurvatureScale
import TwoAxisHelicoid.CM1GraphCurvature
import TwoAxisHelicoid.CM1F6StripData

/-!
# CM I Prop I.0.16 Core: Helical-Channel 1-Lipschitz Bump Barrier & Initial `N₁`-Valued Multigraph

Constructs the initial horizontal `N₁`-valued `AlmostFlatMultigraph` on the regular locus
`barrierRegularLocus Q` of an unconditionally immersed F6 Morrey disk `Q` avoiding a background
`OtherHalfBand` wall `Σ_u` (`u(ρ, φ + 2π) < u(ρ, φ)`), with zero curve-length reconstruction:

1. `cm1_band_bump_compact_ball_and_stay`: a single globally `C¹` 1-Lipschitz bump function
   `F(z) = A * χ_r(r) * χ_φ(φ)` supported in the local single-turn helical box
   `[2ρ_p/3, 4ρ_p/3] × [φ_p - π/2, φ_p + π/2]` proves simultaneously that the closed intrinsic
   `2 R_s`-ball around `p` is compact (avoiding `γU`) and that every point in it remains inside
   the open single-turn helical box.
2. `cm1_band_wall_oscillation`: from gradient `≤ ε_g` of the log-polar wall `u_log`, every two
   points in the local helical box have vertical height difference `≤ 18 * ε_g * ρ_p`.
3. `cm1_band_local_log_section`: combines (1)–(2) with
   `barrier_regular_intrinsic_tilted_slab_horizontal_graph` to produce a uniform-radius
   log-polar local section `σ_p : ball w_p r_log → barrierRegularLocus Q` with slope `≤ s` and
   local injectivity of the band log-polar projection `π_log`.
4. `cm1_prop_I016_initial_multigraph`: exhausts the padded log-polar rectangle via
   `convex_exhaustion_lift` from an initial hit point `c*` and derives curvature `√2 κ r ≤ ε_Γ`
   via `cm1_small_slope_curvature_bound` on macroscopic balls of radius `ρ / 4`, yielding an
   injective horizontal `N₁`-valued `AlmostFlatMultigraph` `(Ψ, u_Γ)` on `barrierRegularLocus Q`
   strictly sandwiched between consecutive sheets of `Σ_u` (automatic E-trap spacer presence!).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Function Manifold Bundle Topology InnerProductSpace Metric
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Universal scale constants and elementary complex estimates -/

/-- Bump amplitude `A(ρ) = ρ / (18 M)` giving 1-Lipschitz bound on the local helical box. -/
def cm1PropI016BumpA (ρ : ℝ) : ℝ := ρ / (18 * otherHalfSmoothTransBound)

/-- Intrinsic ball radius `R_s(ρ) = ρ / (60 M)` (`2 R_s = ρ / (30 M) < A(ρ)`). -/
def cm1PropI016Rs (ρ : ℝ) : ℝ := ρ / (60 * otherHalfSmoothTransBound)

/-- Local horizontal slope `s(ε_Γ) = min (ε_Γ / 3000) (1 / 4)` guaranteeing `√2 κ r ≤ ε_Γ`. -/
def cm1PropI016Slope (ε_Γ : ℝ) : ℝ := min (ε_Γ / 3000) (1 / 4)

/-- Maximum background-wall gradient `ε_g` ensuring the thin-slab hypothesis holds at every scale. -/
def cm1PropI016WallGradMax (ε_Γ : ℝ) : ℝ :=
  cm1PropI016Slope ε_Γ /
    (22000000000 * otherHalfSmoothTransBound * universalStableCurvatureConstant)

/-- Uniform log-polar local-section radius `r_log(ε_Γ)`. -/
def cm1PropI016LogRadius (ε_Γ : ℝ) : ℝ :=
  min (1 / 8)
    (cm1PropI016Slope ε_Γ /
      (4 * 60 * otherHalfSmoothTransBound * universalStableCurvatureConstant * 163577856))

theorem cm1PropI016BumpA_pos {ρ : ℝ} (hρ : 0 < ρ) : 0 < cm1PropI016BumpA ρ := by
  unfold cm1PropI016BumpA; have := otherHalfSmoothTransBound_pos; positivity

theorem cm1PropI016Rs_pos {ρ : ℝ} (hρ : 0 < ρ) : 0 < cm1PropI016Rs ρ := by
  unfold cm1PropI016Rs; have := otherHalfSmoothTransBound_pos; positivity

theorem cm1PropI016Slope_pos {ε_Γ : ℝ} (hε : 0 < ε_Γ) : 0 < cm1PropI016Slope ε_Γ := by
  unfold cm1PropI016Slope; exact lt_min (by positivity) (by norm_num)

theorem cm1PropI016Slope_le_quarter (ε_Γ : ℝ) : cm1PropI016Slope ε_Γ ≤ 1 / 4 :=
  min_le_right _ _

theorem cm1PropI016Slope_le_div (ε_Γ : ℝ) : cm1PropI016Slope ε_Γ ≤ ε_Γ / 3000 :=
  min_le_left _ _

theorem cm1PropI016WallGradMax_pos {ε_Γ : ℝ} (hε : 0 < ε_Γ) : 0 < cm1PropI016WallGradMax ε_Γ := by
  unfold cm1PropI016WallGradMax
  have h1 := cm1PropI016Slope_pos hε
  have h2 := otherHalfSmoothTransBound_pos
  have h3 : 0 < universalStableCurvatureConstant :=
    lt_of_lt_of_le zero_lt_one universalStableCurvatureConstant_ge_one
  positivity

theorem cm1PropI016LogRadius_pos {ε_Γ : ℝ} (hε : 0 < ε_Γ) : 0 < cm1PropI016LogRadius ε_Γ := by
  unfold cm1PropI016LogRadius
  have h1 := cm1PropI016Slope_pos hε
  have h2 := otherHalfSmoothTransBound_pos
  have h3 : 0 < universalStableCurvatureConstant :=
    lt_of_lt_of_le zero_lt_one universalStableCurvatureConstant_ge_one
  exact lt_min (by norm_num) (by positivity)

/-- On `‖z‖ ≤ 1/2`, `‖exp z - 1‖ ≤ 2 * ‖z‖`. -/
private theorem cm1_norm_exp_sub_one_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖Complex.exp z - 1‖ ≤ 2 * ‖z‖ := by
  have hdiff : ∀ ζ ∈ closedBall (0 : ℂ) (1 / 2), DifferentiableAt ℝ Complex.exp ζ := fun ζ _ =>
    (Complex.hasDerivAt_exp ζ).differentiableAt.restrictScalars ℝ
  have hnorm : ∀ ζ ∈ closedBall (0 : ℂ) (1 / 2), ‖fderiv ℝ Complex.exp ζ‖ ≤ 2 := by
    intro ζ hζ
    have hfd : fderiv ℝ Complex.exp ζ =
        ((1 : ℂ →L[ℂ] ℂ).smulRight (Complex.exp ζ)).restrictScalars ℝ :=
      ((Complex.hasDerivAt_exp ζ).hasFDerivAt.restrictScalars ℝ).fderiv
    rw [hfd]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
    change ‖v * Complex.exp ζ‖ ≤ 2 * ‖v‖
    rw [norm_mul, Complex.norm_exp, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg v)
    have hre : ζ.re ≤ 1 / 2 := (Complex.re_le_norm ζ).trans (by simpa [mem_closedBall, dist_zero_right] using hζ)
    have hsq : Real.exp ζ.re ^ 2 ≤ 2 ^ 2 := by
      rw [sq, ← Real.exp_add]
      have h2re : ζ.re + ζ.re ≤ 1 := by linarith only [hre]
      have hexp1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      exact (Real.exp_le_exp.mpr h2re).trans (by linarith only [hexp1])
    nlinarith only [hsq, Real.exp_pos ζ.re]
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) (1 / 2) := mem_closedBall_self (by norm_num)
  have hz' : z ∈ closedBall (0 : ℂ) (1 / 2) := by simpa [mem_closedBall, dist_zero_right] using hz
  have hmv := (convex_closedBall (0 : ℂ) (1 / 2)).norm_image_sub_le_of_norm_fderiv_le hdiff hnorm h0 hz'
  simpa only [Complex.exp_zero, sub_zero] using hmv

/-- If `ζ.re > 0` then `|Complex.arg ζ| < π / 2`. -/
private theorem cm1_abs_arg_lt_pi_div_two_of_re_pos {ζ : ℂ} (hre : 0 < ζ.re) :
    |Complex.arg ζ| < Real.pi / 2 := by
  have hnorm_pos : 0 < ‖ζ‖ := norm_pos_iff.mpr fun h0 => by rw [h0, Complex.zero_re] at hre; linarith
  have hcos_pos : 0 < Real.cos (Complex.arg ζ) := by
    have h := Complex.cos_arg (show ζ ≠ 0 from norm_pos_iff.mp hnorm_pos)
    rw [h]; exact div_pos hre hnorm_pos
  have hgt := Complex.neg_pi_lt_arg ζ
  have hle := Complex.arg_le_pi ζ
  rw [abs_lt]
  constructor
  · by_contra hle'
    push Not at hle'
    have hcos_np : Real.cos (-Complex.arg ζ) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
    rw [Real.cos_neg] at hcos_np
    linarith
  · by_contra hge'
    push Not at hge'
    have hcos_np : Real.cos (Complex.arg ζ) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hge' (by linarith [hle, Real.pi_pos])
    linarith

/-! ### 2. Local helical-box 1-Lipschitz bump barrier and intrinsic-ball compactness -/

/-- Closed coordinate box `[r_lo, r_hi] × [φ_lo, φ_hi]` between `u(ρ, φ + 2π)` and `u(ρ, φ)`. -/
def cm1BandClosedBox (r_lo r_hi φ_lo φ_hi : ℝ) (u : ℝ × ℝ → ℝ) : Set (ℝ × ℝ × ℝ) :=
  {q | q.1 ∈ Icc r_lo r_hi ∧ q.2.1 ∈ Icc φ_lo φ_hi ∧
    u (q.1, q.2.1 + 2 * Real.pi) ≤ q.2.2 ∧ q.2.2 ≤ u (q.1, q.2.1)}

/-- Spatial image of `cm1BandClosedBox` in `𝔼`. -/
def cm1BandClosedBoxE (r_lo r_hi φ_lo φ_hi : ℝ) (u : ℝ × ℝ → ℝ) : Set 𝔼 :=
  (coordinateToEuclidean ∘ otherHalfBandMap) '' cm1BandClosedBox r_lo r_hi φ_lo φ_hi u

theorem cm1BandClosedBox_isCompact {r_in r_out φ_a φ_b r_lo r_hi φ_lo φ_hi : ℝ} {u : ℝ × ℝ → ℝ}
    (hB : OtherHalfBand r_in r_out φ_a φ_b u)
    (hr_lo : r_in ≤ r_lo) (hr_hi : r_hi ≤ r_out)
    (hφ_lo : φ_a ≤ φ_lo) (hφ_hi : φ_hi ≤ φ_b) :
    IsCompact (cm1BandClosedBox r_lo r_hi φ_lo φ_hi u) := by
  let R0 : Set (ℝ × ℝ) := Icc r_lo r_hi ×ˢ Icc φ_lo φ_hi
  have hR0_comp : IsCompact R0 := isCompact_Icc.prod isCompact_Icc
  have hR0_closed : R0 ⊆ Icc r_in r_out ×ˢ Icc φ_a φ_b :=
    prod_mono (Icc_subset_Icc hr_lo hr_hi) (Icc_subset_Icc hφ_lo hφ_hi)
  have hu_top_c : ContinuousOn u R0 :=
    hB.continuousU.mono (hR0_closed.trans
      (prod_mono Subset.rfl (fun φ hφ => ⟨hφ.1, by linarith [hφ.2, Real.pi_pos]⟩)))
  have hu_bot_c : ContinuousOn (fun x : ℝ × ℝ => u (x.1, x.2 + 2 * Real.pi)) R0 :=
    hB.continuousU.comp (continuousOn_fst.prodMk (continuousOn_snd.add continuousOn_const))
      (fun x hx => ⟨(hR0_closed hx).1,
        ⟨by linarith [(hR0_closed hx).2.1, Real.pi_pos], by linarith [(hR0_closed hx).2.2]⟩⟩)
  obtain ⟨M_hi, hM_hi⟩ := hR0_comp.bddAbove_image hu_top_c
  obtain ⟨M_lo, hM_lo⟩ := hR0_comp.bddBelow_image hu_bot_c
  let Box : Set (ℝ × ℝ × ℝ) := Icc r_lo r_hi ×ˢ (Icc φ_lo φ_hi ×ˢ Icc M_lo M_hi)
  have hBox_comp : IsCompact Box := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hK_sub_Box : cm1BandClosedBox r_lo r_hi φ_lo φ_hi u ⊆ Box := fun q hq => by
    have hx : (q.1, q.2.1) ∈ R0 := ⟨hq.1, hq.2.1⟩
    exact ⟨hq.1, hq.2.1, (hM_lo ⟨_, hx, rfl⟩).trans hq.2.2.1, hq.2.2.2.trans (hM_hi ⟨_, hx, rfl⟩)⟩
  have hK_cl : IsClosed (cm1BandClosedBox r_lo r_hi φ_lo φ_hi u) := by
    have hbot_s : Continuous (fun q : Box => u (q.1.1, q.1.2.1 + 2 * Real.pi)) :=
      continuousOn_iff_continuous_domRestrict.mp
        (hu_bot_c.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
          (fun _ h => ⟨h.1, h.2.1⟩))
    have htop_s : Continuous (fun q : Box => u (q.1.1, q.1.2.1)) :=
      continuousOn_iff_continuous_domRestrict.mp
        (hu_top_c.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
          (fun _ h => ⟨h.1, h.2.1⟩))
    have ht_s : Continuous (fun q : Box => q.1.2.2) :=
      (continuous_snd.comp continuous_snd).comp continuous_subtype_val
    have hsub : IsClosed {q : Box | u (q.1.1, q.1.2.1 + 2 * Real.pi) ≤ q.1.2.2 ∧
        q.1.2.2 ≤ u (q.1.1, q.1.2.1)} :=
      (isClosed_le hbot_s ht_s).inter (isClosed_le ht_s htop_s)
    have hEq : cm1BandClosedBox r_lo r_hi φ_lo φ_hi u =
        (Subtype.val : Box → ℝ × ℝ × ℝ) ''
          {q : Box | u (q.1.1, q.1.2.1 + 2 * Real.pi) ≤ q.1.2.2 ∧ q.1.2.2 ≤ u (q.1.1, q.1.2.1)} := by
      ext q; constructor
      · intro hq; exact ⟨⟨q, hK_sub_Box hq⟩, ⟨hq.2.2.1, hq.2.2.2⟩, rfl⟩
      · rintro ⟨⟨q, hbox⟩, ⟨h1, h2⟩, rfl⟩; exact ⟨hbox.1, hbox.2.1, h1, h2⟩
    rw [hEq]
    exact hBox_comp.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ hsub
  exact hBox_comp.of_isClosed_subset hK_cl hK_sub_Box

set_option maxHeartbeats 800000 in
/-- **1-Lipschitz local helical-box bump barrier on `barrierRegularLocus Q`.**
For any `p : barrierRegularLocus Q` sitting inside `otherHalfBandSpace` at `(ρ_p, φ_p, t_p)`
whose closed local box `[2ρ_p/3, 4ρ_p/3] × [φ_p - π/2, φ_p + π/2]` avoids the boundary loop `γU`,
the closed intrinsic `2 R_s`-ball around `p` is **compact**, and EVERY point `x` in it remains
inside the open single-turn helical box `(2ρ_p/3, 4ρ_p/3) × (φ_p - π/2, φ_p + π/2)`. -/
theorem cm1_band_bump_compact_ball_and_stay
    {U : TopologicalSpace.Opens 𝔼} {gM : SmoothRiemannianMetric 𝓘(ℝ, 𝔼) U}
    {γU : freeLoop U} {q : C(closedDisk, U)} (hq : IsMorreyDisk gM γU q)
    {Q : ℂ → U} (hQ : SmoothDiskExtension (E := 𝔼) q Q)
    (hReg : (barrierRegularLocus Q : Set ℂ) = ball (0 : ℂ) 1)
    {r_in r_out φ_a φ_b : ℝ} {u : ℝ × ℝ → ℝ}
    (hB : OtherHalfBand r_in r_out φ_a φ_b u)
    (avoidU : ∀ z ∈ ball (0 : ℂ) 1,
      ∀ x ∈ Icc r_in r_out ×ˢ Icc φ_a (φ_b + 2 * Real.pi),
        (Q z : 𝔼) ≠ coordinateToEuclidean (otherHalfBandMap (x.1, x.2, u x)))
    (p : barrierRegularLocus Q) {q_p : ℝ × ℝ × ℝ}
    (hqp_mem : q_p ∈ otherHalfBandCoordSet r_in r_out φ_a φ_b u)
    (hqp_eq : (Q p : 𝔼) = coordinateToEuclidean (otherHalfBandMap q_p))
    (hr_lo : r_in < 2 * q_p.1 / 3) (hr_hi : 4 * q_p.1 / 3 < r_out)
    (hφ_lo : φ_a < q_p.2.1 - Real.pi / 2) (hφ_hi : q_p.2.1 + Real.pi / 2 < φ_b)
    (hγ_avoid : ∀ θ : loopCircle,
      (γU θ : 𝔼) ∉ cm1BandClosedBoxE (2 * q_p.1 / 3) (4 * q_p.1 / 3)
        (q_p.2.1 - Real.pi / 2) (q_p.2.1 + Real.pi / 2) u) :
    IsCompact {x : barrierRegularLocus Q |
      riemannianEDistOf (barrierRegularMetric hQ) p x ≤
        ENNReal.ofReal (2 * cm1PropI016Rs q_p.1)} ∧
    ∀ x : barrierRegularLocus Q,
      riemannianEDistOf (barrierRegularMetric hQ) p x ≤
        ENNReal.ofReal (2 * cm1PropI016Rs q_p.1) →
      ∃ q_x ∈ otherHalfBandCoordSet r_in r_out φ_a φ_b u,
        (Q x : 𝔼) = coordinateToEuclidean (otherHalfBandMap q_x) ∧
        q_x.1 ∈ Ioo (2 * q_p.1 / 3) (4 * q_p.1 / 3) ∧
        q_x.2.1 ∈ Ioo (q_p.2.1 - Real.pi / 2) (q_p.2.1 + Real.pi / 2) := by
  let N := barrierRegularLocus Q
  set ρ_p : ℝ := q_p.1
  set φ_p : ℝ := q_p.2.1
  have hρ_pos : 0 < ρ_p := hB.r_in_pos.trans hqp_mem.1.1
  have hMpos : 0 < otherHalfSmoothTransBound := otherHalfSmoothTransBound_pos
  let A : ℝ := cm1PropI016BumpA ρ_p
  let R_s : ℝ := cm1PropI016Rs ρ_p
  have hA_pos : 0 < A := cm1PropI016BumpA_pos hρ_pos
  have hRs_pos : 0 < R_s := cm1PropI016Rs_pos hρ_pos
  let χ_r : ℝ → ℝ := otherHalfSmoothBump (2 * ρ_p / 3) (5 * ρ_p / 6) (7 * ρ_p / 6) (4 * ρ_p / 3)
  let χ_φ : ℝ → ℝ := otherHalfSmoothBump (φ_p - Real.pi / 2) (φ_p - Real.pi / 4)
    (φ_p + Real.pi / 4) (φ_p + Real.pi / 2)
  let E_E : Set 𝔼 := coordinateToEuclidean '' otherHalfBandSpace r_in r_out φ_a φ_b u
  have hE_open : IsOpen E_E :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toHomeomorph.isOpenMap _
      (hB.map_isOpen_image hB.coordSet_isOpen Subset.rfl)
  let S_supp : Set 𝔼 := cm1BandClosedBoxE (2 * ρ_p / 3) (4 * ρ_p / 3)
    (φ_p - Real.pi / 2) (φ_p + Real.pi / 2) u
  have hS_comp : IsCompact S_supp :=
    (cm1BandClosedBox_isCompact hB hr_lo.le hr_hi.le hφ_lo.le hφ_hi.le).image
      (coordinateToEuclidean.continuous.comp otherHalfBandMap_continuous)
  have hS_closed : IsClosed S_supp := hS_comp.isClosed
  classical
  let F : N → ℝ := fun z =>
    if h : (Q z : 𝔼) ∈ E_E then
      let q_c := (hB.homeomorph.symm ⟨surfaceCartesianEquiv (Q z : 𝔼), by
        obtain ⟨P, hP, hEq⟩ := h
        have : surfaceCartesianEquiv (Q z : 𝔼) = P := by
          rw [← hEq]; exact surfaceCartesian_toEuclidean _
        rwa [this]⟩).1
      A * χ_r q_c.1 * χ_φ q_c.2.1
    else 0
  have hF_band : ∀ (z : N) (q_c : ℝ × ℝ × ℝ), q_c ∈ otherHalfBandCoordSet r_in r_out φ_a φ_b u →
      (Q z : 𝔼) = coordinateToEuclidean (otherHalfBandMap q_c) →
      F z = A * χ_r q_c.1 * χ_φ q_c.2.1 := by
    intro z q_c hqc hQz
    have hmem : (Q z : 𝔼) ∈ E_E := ⟨otherHalfBandMap q_c, ⟨q_c, hqc, rfl⟩, hQz.symm⟩
    dsimp only [F]
    rw [dite_eq_left hmem]
    have hsymm : ∀ h' : surfaceCartesianEquiv (Q z : 𝔼) ∈ otherHalfBandSpace r_in r_out φ_a φ_b u,
        (hB.homeomorph.symm ⟨surfaceCartesianEquiv (Q z : 𝔼), h'⟩).1 = q_c := by
      intro h'
      have hP : surfaceCartesianEquiv (Q z : 𝔼) = otherHalfBandMap q_c := by
        rw [hQz]; exact surfaceCartesian_toEuclidean _
      have h1 : (⟨surfaceCartesianEquiv (Q z : 𝔼), h'⟩ : otherHalfBandSpace r_in r_out φ_a φ_b u) =
          hB.homeomorph ⟨q_c, hqc⟩ := Subtype.ext hP
      simpa only [Homeomorph.symm_apply_apply] using congrArg (fun v => (hB.homeomorph.symm v).1) h1
    rw [hsymm]
  have hQ_sm : ContDiffOn ℝ ∞ (fun w : ℂ => (Q w : 𝔼)) (N : Set ℂ) :=
    canonical_domain_extension_smoothOn hQ N (barrierRegularLocus_inside Q)
  have hQ_cont : Continuous (fun y : N => (Q y : 𝔼)) :=
    hQ_sm.continuousOn.comp_continuous continuous_subtype_val (fun y => y.2)
  -- `F` is `C¹` and 1-Lipschitz on `barrierRegularLocus Q`.
  have hF_loc : ∀ z : N, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 1 F z ∧
      ∀ v : TangentSpace 𝓘(ℝ, ℂ) z,
        ‖mvfderiv 𝓘(ℝ, ℂ) F z v‖ ≤ ‖fderiv ℝ (fun w : ℂ => (Q w : 𝔼)) z.1 v‖ := by
    intro z
    by_cases hzE : (Q z : 𝔼) ∈ E_E
    · obtain ⟨P, ⟨q_c, hqc, rfl⟩, hQz_eq⟩ := hzE
      have hQz : (Q z : 𝔼) = coordinateToEuclidean (otherHalfBandMap q_c) := hQz_eq.symm
      let φ₀ : ℝ := q_c.2.1
      have hρ_pos_c : 0 < q_c.1 := hB.r_in_pos.trans hqc.1.1
      have hnhds_E : {y : N | (Q y : 𝔼) ∈ E_E} ∈ 𝓝 z :=
        (hE_open.preimage hQ_cont).mem_nhds ⟨otherHalfBandMap q_c, ⟨q_c, hqc, rfl⟩, hQz_eq⟩
      have hproj_z : otherHalfStep2Proj (Q z : 𝔼) = (q_c.1 : ℂ) * Complex.exp ((φ₀ : ℂ) * I) := by
        rw [hQz]
        change spatialGraphProjection 0 1 (surfaceCartesianEquiv (coordinateToEuclidean (otherHalfBandMap q_c))) = _
        rw [surfaceCartesian_toEuclidean]; exact spatialGraphProjection_otherHalfBandMap q_c
      have hrot_z : otherHalfStep2Proj (Q z : 𝔼) * Complex.exp (-(φ₀ : ℂ) * I) = (q_c.1 : ℂ) := by
        rw [hproj_z, mul_assoc, ← Complex.exp_add]
        have h0 : (φ₀ : ℂ) * I + -(φ₀ : ℂ) * I = 0 := by ring
        rw [h0, Complex.exp_zero, mul_one]
      have hslit_z : otherHalfStep2Proj (Q z : 𝔼) * Complex.exp (-(φ₀ : ℂ) * I) ∈ Complex.slitPlane := by
        rw [hrot_z, Complex.mem_slitPlane_iff]; left; simp [hρ_pos_c]
      have hnhds_ang : ∀ᶠ (y : N) in 𝓝 z,
          ∃ q_y ∈ otherHalfBandCoordSet r_in r_out φ_a φ_b u,
            (Q y : 𝔼) = coordinateToEuclidean (otherHalfBandMap q_y) ∧ |q_y.2.1 - φ₀| < Real.pi := by
        have hsymm_cont : ContinuousAt
            (fun P : otherHalfBandSpace r_in r_out φ_a φ_b u => (hB.homeomorph.symm P).1.2.1)
            ⟨otherHalfBandMap q_c, ⟨q_c, hqc, rfl⟩⟩ :=
          ((continuous_fst.comp continuous_snd).comp
            (continuous_subtype_val.comp hB.homeomorph.symm.continuous)).continuousAt
        have hval : (hB.homeomorph.symm ⟨otherHalfBandMap q_c, ⟨q_c, hqc, rfl⟩⟩).1.2.1 = φ₀ := by
          change (hB.homeomorph.symm (hB.homeomorph ⟨q_c, hqc⟩)).1.2.1 = φ₀
          rw [Homeomorph.symm_apply_apply]
        have hopen_Ioo : {P : otherHalfBandSpace r_in r_out φ_a φ_b u |
            |(hB.homeomorph.symm P).1.2.1 - φ₀| < Real.pi} ∈
            𝓝 (⟨otherHalfBandMap q_c, ⟨q_c, hqc, rfl⟩⟩ : otherHalfBandSpace r_in r_out φ_a φ_b u) :=
          ((hsymm_cont.sub continuousAt_const).abs).preimage_mem_nhds
            (isOpen_Iio.mem_nhds (by
              change |(hB.homeomorph.symm ⟨otherHalfBandMap q_c, ⟨q_c, hqc, rfl⟩⟩).1.2.1 - φ₀| < Real.pi
              rw [hval, sub_self, abs_zero]; exact Real.pi_pos))
        rw [nhds_induced] at hopen_Ioo
        obtain ⟨V_s, hVs_nhds, hVs_sub⟩ := hopen_Ioo
        have hcart_cont : Continuous (fun y : N => surfaceCartesianEquiv (Q y : 𝔼)) :=
          surfaceCartesianEquiv.continuous.comp hQ_cont
        have hVs_y : (fun y : N => surfaceCartesianEquiv (Q y : 𝔼)) ⁻¹' V_s ∈ 𝓝 z :=
          hcart_cont.continuousAt.preimage_mem_nhds (by
            have : surfaceCartesianEquiv (Q z : 𝔼) = otherHalfBandMap q_c := by
              rw [hQz]; exact surfaceCartesian_toEuclidean _
            rwa [this])
        filter_upwards [hnhds_E, hVs_y] with y hyE hyV
        obtain ⟨Py, ⟨qy, hqy, rfl⟩, hQy_eq⟩ := hyE
        have hQy : (Q y : 𝔼) = coordinateToEuclidean (otherHalfBandMap qy) := hQy_eq.symm
        have hcart_y : surfaceCartesianEquiv (Q y : 𝔼) = otherHalfBandMap qy := by
          rw [hQy]; exact surfaceCartesian_toEuclidean _
        have hyV' : otherHalfBandMap qy ∈ V_s := hcart_y ▸ hyV
        have hlt := hVs_sub (a := ⟨otherHalfBandMap qy, ⟨qy, hqy, rfl⟩⟩) hyV'
        have hqy_eq : (hB.homeomorph.symm ⟨otherHalfBandMap qy, ⟨qy, hqy, rfl⟩⟩).1.2.1 = qy.2.1 := by
          change (hB.homeomorph.symm (hB.homeomorph ⟨qy, hqy⟩)).1.2.1 = qy.2.1
          rw [Homeomorph.symm_apply_apply]
        exact ⟨qy, hqy, hQy, hqy_eq ▸ hlt⟩
      let r_fn : ℂ → ℝ := fun w => ‖otherHalfStep2Proj (Q w : 𝔼)‖
      let φ_fn : ℂ → ℝ := fun w =>
        φ₀ + Complex.arg (otherHalfStep2Proj (Q w : 𝔼) * Complex.exp (-(φ₀ : ℂ) * I))
      let G : ℂ → ℝ := fun w => A * χ_r (r_fn w) * χ_φ (φ_fn w)
      have hF_eq_G : F =ᶠ[𝓝 z] fun y : N => G y.1 := by
        filter_upwards [hnhds_ang] with y ⟨qy, hqy, hQy, hlt⟩
        rw [hF_band y qy hqy hQy]
        have hinv := otherHalfLocalPolarInv_left_inv (φ₀ := φ₀) (hB.r_in_pos.trans hqy.1.1) hlt
        have hcart_y : surfaceCartesianEquiv (Q y : 𝔼) = otherHalfBandMap qy := by
          rw [hQy]; exact surfaceCartesian_toEuclidean _
        have hr_eq : r_fn y.1 = qy.1 := by
          dsimp [r_fn, otherHalfStep2Proj]
          change ‖spatialGraphProjection 0 1 (surfaceCartesianEquiv (Q y : 𝔼))‖ = qy.1
          rw [hcart_y]; exact congrArg Prod.fst hinv
        have hφ_eq : φ_fn y.1 = qy.2.1 := by
          dsimp [φ_fn, otherHalfStep2Proj]
          change φ₀ + Complex.arg (spatialGraphProjection 0 1 (surfaceCartesianEquiv (Q y : 𝔼)) *
            Complex.exp (-(φ₀ : ℂ) * I)) = qy.2.1
          rw [hcart_y]; exact congrArg (fun t : ℝ × ℝ × ℝ => t.2.1) hinv
        dsimp [G]; rw [hr_eq, hφ_eq]
      have hQ_at : ContDiffAt ℝ ∞ (fun w : ℂ => (Q w : 𝔼)) z.1 :=
        hQ_sm.contDiffAt (N.isOpen.mem_nhds z.2)
      have hproj_at : ContDiffAt ℝ ∞ (fun w : ℂ => otherHalfStep2Proj (Q w : 𝔼)) z.1 :=
        otherHalfStep2Proj.contDiff.contDiffAt.comp z.1 hQ_at
      have hproj_ne : otherHalfStep2Proj (Q z : 𝔼) ≠ 0 := by
        intro h0
        have := congrArg norm h0
        rw [hproj_z, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos_c.le,
          Complex.norm_exp_ofReal_mul_I, mul_one, norm_zero] at this
        linarith
      have hr_at : ContDiffAt ℝ ∞ r_fn z.1 := hproj_at.norm ℝ hproj_ne
      have hφ_at : ContDiffAt ℝ ∞ φ_fn z.1 := by
        have hrot_at : ContDiffAt ℝ ∞ (fun w : ℂ => otherHalfStep2Proj (Q w : 𝔼) *
            Complex.exp (-(φ₀ : ℂ) * I)) z.1 := hproj_at.mul contDiffAt_const
        change ContDiffAt ℝ ∞ (fun w : ℂ => φ₀ + (Complex.arg ∘ fun w =>
          otherHalfStep2Proj (Q w : 𝔼) * Complex.exp (-(φ₀ : ℂ) * I)) w) z.1
        exact contDiffAt_const.add ((otherHalf_arg_contDiffAt_slitPlane hslit_z).comp z.1 hrot_at)
      have hG_at : ContDiffAt ℝ ∞ G z.1 :=
        (contDiffAt_const.mul ((otherHalfSmoothBump_contDiff _ _ _ _).contDiffAt.comp z.1 hr_at)).mul
          ((otherHalfSmoothBump_contDiff _ _ _ _).contDiffAt.comp z.1 hφ_at)
      have hF_mdiff : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 1 F z :=
        ((hG_at.of_le (by simp)).contMDiffAt.comp z contMDiff_subtype_val.contMDiffAt).congr_of_eventuallyEq
          hF_eq_G
      refine ⟨hF_mdiff, fun v => ?_⟩
      have hmf : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) F z : ℂ →L[ℝ] ℝ) = fderiv ℝ G z.1 := by
        rw [hF_eq_G.mfderiv_eq]
        exact Eq.trans (mfderiv_restrict_open G N z) mfderiv_eq_fderiv
      have hmv : ‖mvfderiv 𝓘(ℝ, ℂ) F z v‖ = |fderiv ℝ G z.1 v| := by
        have hv : mvfderiv 𝓘(ℝ, ℂ) F z v = fderiv ℝ G z.1 v :=
          congrArg (fun L : ℂ →L[ℝ] ℝ => L v) hmf
        rw [hv, Real.norm_eq_abs]
      rw [hmv]
      have hχr_d : HasDerivAt χ_r (deriv χ_r (r_fn z.1)) (r_fn z.1) :=
        ((otherHalfSmoothBump_contDiff _ _ _ _).contDiffAt.differentiableAt (by simp)).hasDerivAt
      have hχφ_d : HasDerivAt χ_φ (deriv χ_φ (φ_fn z.1)) (φ_fn z.1) :=
        ((otherHalfSmoothBump_contDiff _ _ _ _).contDiffAt.differentiableAt (by simp)).hasDerivAt
      have hr_d : HasFDerivAt r_fn (fderiv ℝ r_fn z.1) z.1 :=
        (hr_at.differentiableAt (by simp)).hasFDerivAt
      have hφ_d : HasFDerivAt φ_fn (fderiv ℝ φ_fn z.1) z.1 :=
        (hφ_at.differentiableAt (by simp)).hasFDerivAt
      have hGd := ((hχr_d.comp_hasFDerivAt z.1 hr_d).const_mul A).mul (hχφ_d.comp_hasFDerivAt z.1 hφ_d)
      have hGv : fderiv ℝ G z.1 v =
          (A * χ_r (r_fn z.1)) * (deriv χ_φ (φ_fn z.1) * fderiv ℝ φ_fn z.1 v) +
          χ_φ (φ_fn z.1) * (A * (deriv χ_r (r_fn z.1) * fderiv ℝ r_fn z.1 v)) := by
        have hGd' : HasFDerivAt G _ z.1 := hGd
        rw [congrArg (fun L : ℂ →L[ℝ] ℝ => L v) hGd'.fderiv]; rfl
      have hQd : HasFDerivAt (fun w : ℂ => (Q w : 𝔼)) (fderiv ℝ (fun w : ℂ => (Q w : 𝔼)) z.1) z.1 :=
        (hQ_at.differentiableAt (by simp)).hasFDerivAt
      have hPd : HasFDerivAt (fun w : ℂ => otherHalfStep2Proj (Q w : 𝔼))
          (otherHalfStep2Proj.comp (fderiv ℝ (fun w : ℂ => (Q w : 𝔼)) z.1)) z.1 :=
        otherHalfStep2Proj.hasFDerivAt.comp z.1 hQd
      have hr_norm_le : |fderiv ℝ r_fn z.1 v| ≤ ‖fderiv ℝ (fun w : ℂ => (Q w : 𝔼)) z.1 v‖ := by
        have hpos_r : 0 < ‖otherHalfStep2Proj (Q z : 𝔼)‖ := norm_pos_iff.mpr hproj_ne
        have hsq_pos : 0 < ⟪otherHalfStep2Proj (Q z : 𝔼), otherHalfStep2Proj (Q z : 𝔼)⟫ := by
          rw [real_inner_self_eq_norm_sq]; positivity
        have hsqrt_d0 := (Real.hasDerivAt_sqrt hsq_pos.ne').comp_hasFDerivAt z.1 (hPd.inner ℝ hPd)
        have hEq_r : ((fun x => Real.sqrt x) ∘
            fun w => ⟪otherHalfStep2Proj (Q w : 𝔼), otherHalfStep2Proj (Q w : 𝔼)⟫) = r_fn := by
          funext w; change Real.sqrt ⟪otherHalfStep2Proj (Q w : 𝔼), otherHalfStep2Proj (Q w : 𝔼)⟫ = _
          rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
        have hsqrt_d : HasFDerivAt r_fn _ z.1 := hEq_r ▸ hsqrt_d0
        have hv : fderiv ℝ r_fn z.1 v =
            ‖otherHalfStep2Proj (Q z : 𝔼)‖⁻¹ *
              ⟪otherHalfStep2Proj (Q z : 𝔼), otherHalfStep2Proj (fderiv ℝ (fun w : ℂ => (Q w : 𝔼)) z.1 v)⟫ := by
          rw [congrArg (fun L : ℂ →L[ℝ] ℝ => L v) hsqrt_d.fderiv]
          change (1 / (2 * Real.sqrt ⟪otherHalfStep2Proj (Q z : 𝔼), otherHalfStep2Proj (Q z : 𝔼)⟫)) *
            (⟪otherHalfStep2Proj (Q z : 𝔼), otherHalfStep2Proj (fderiv ℝ (fun w : ℂ => (Q w : 𝔼)) z.1 v)⟫ +
              ⟪otherHalfStep2Proj (fderiv ℝ (fun w : ℂ => (Q w : 𝔼)) z.1 v), otherHalfStep2Proj (Q z : 𝔼)⟫) = _
          rw [real_inner_self_eq_norm_sq, Real.sqrt_sq hpos_r.le,
            real_inner_comm (otherHalfStep2Proj (fderiv ℝ (fun w : ℂ => (Q w : 𝔼)) z.1 v))]
          ring
        rw [hv, abs_mul, abs_of_pos (inv_pos.mpr hpos_r)]
        calc ‖otherHalfStep2Proj (Q z : 𝔼)‖⁻¹ *
              |⟪otherHalfStep2Proj (Q z : 𝔼), otherHalfStep2Proj (fderiv ℝ (fun w : ℂ => (Q w : 𝔼)) z.1 v)⟫|
            ≤ ‖otherHalfStep2Proj (Q z : 𝔼)‖⁻¹ *
              (‖otherHalfStep2Proj (Q z : 𝔼)‖ * ‖otherHalfStep2Proj (fderiv ℝ (fun w : ℂ => (Q w : 𝔼)) z.1 v)‖) :=
              mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (inv_nonneg.mpr hpos_r.le)
          _ = ‖otherHalfStep2Proj (fderiv ℝ (fun w : ℂ => (Q w : 𝔼)) z.1 v)‖ := by
              field_simp [hpos_r.ne']
          _ ≤ ‖fderiv ℝ (fun w : ℂ => (Q w : 𝔼)) z.1 v‖ := otherHalfStep2Proj_norm_le _
      have hφ_norm_le : |fderiv ℝ φ_fn z.1 v| ≤
          ‖fderiv ℝ (fun w : ℂ => (Q w : 𝔼)) z.1 v‖ / r_fn z.1 := by
        let rot : ℂ →L[ℝ] ℂ :=
          ((ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp (-(φ₀ : ℂ) * I))).restrictScalars ℝ)
        have hrot_d : HasFDerivAt (fun w : ℂ => otherHalfStep2Proj (Q w : 𝔼) *
            Complex.exp (-(φ₀ : ℂ) * I))
            (rot.comp (otherHalfStep2Proj.comp (fderiv ℝ (fun w : ℂ => (Q w : 𝔼)) z.1))) z.1 := by
          have := rot.hasFDerivAt.comp z.1 hPd
          simpa only [Function.comp_def, rot, ContinuousLinearMap.coe_restrictScalars',
            ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm] using this
        have hlog_d : HasFDerivAt Complex.log
            ((ContinuousLinearMap.toSpanSingleton ℂ
              ((otherHalfStep2Proj (Q z : 𝔼) * Complex.exp (-(φ₀ : ℂ) * I))⁻¹)).restrictScalars ℝ)
            (otherHalfStep2Proj (Q z : 𝔼) * Complex.exp (-(φ₀ : ℂ) * I)) :=
          (Complex.hasDerivAt_log hslit_z).hasFDerivAt.restrictScalars ℝ
        have him_d : HasFDerivAt (fun w : ℂ => Complex.arg (otherHalfStep2Proj (Q w : 𝔼) *
            Complex.exp (-(φ₀ : ℂ) * I)))
            (Complex.imCLM.comp
              (((ContinuousLinearMap.toSpanSingleton ℂ
                ((otherHalfStep2Proj (Q z : 𝔼) * Complex.exp (-(φ₀ : ℂ) * I))⁻¹)).restrictScalars ℝ).comp
                (rot.comp (otherHalfStep2Proj.comp (fderiv ℝ (fun w : ℂ => (Q w : 𝔼)) z.1))))) z.1 := by
          have hcomp := Complex.imCLM.hasFDerivAt.comp _ (hlog_d.comp z.1 hrot_d)
          have hEq : (fun w : ℂ => Complex.imCLM (Complex.log (otherHalfStep2Proj (Q w : 𝔼) *
              Complex.exp (-(φ₀ : ℂ) * I)))) =
              (fun w : ℂ => Complex.arg (otherHalfStep2Proj (Q w : 𝔼) *
                Complex.exp (-(φ₀ : ℂ) * I))) := by
            funext w; exact Complex.log_im _
          simpa only [Function.comp_def, hEq] using hcomp
        have hφ_fd : HasFDerivAt φ_fn _ z.1 := him_d.const_add φ₀
        have hv : fderiv ℝ φ_fn z.1 v =
            Complex.im ((otherHalfStep2Proj (Q z : 𝔼) * Complex.exp (-(φ₀ : ℂ) * I))⁻¹ *
              (Complex.exp (-(φ₀ : ℂ) * I) *
                otherHalfStep2Proj (fderiv ℝ (fun w : ℂ => (Q w : 𝔼)) z.1 v))) := by
          rw [congrArg (fun L : ℂ →L[ℝ] ℝ => L v) hφ_fd.fderiv]
          change Complex.im ((otherHalfStep2Proj (fderiv ℝ (fun w : ℂ => (Q w : 𝔼)) z.1 v) *
            Complex.exp (-(φ₀ : ℂ) * I)) *
            (otherHalfStep2Proj (Q z : 𝔼) * Complex.exp (-(φ₀ : ℂ) * I))⁻¹) = _
          congr 1; ring
        rw [hv]
        have hcancel : (otherHalfStep2Proj (Q z : 𝔼) * Complex.exp (-(φ₀ : ℂ) * I))⁻¹ *
            (Complex.exp (-(φ₀ : ℂ) * I) * otherHalfStep2Proj (fderiv ℝ (fun w : ℂ => (Q w : 𝔼)) z.1 v)) =
            otherHalfStep2Proj (fderiv ℝ (fun w : ℂ => (Q w : 𝔼)) z.1 v) / otherHalfStep2Proj (Q z : 𝔼) := by
          have hexp_ne : Complex.exp (-(φ₀ : ℂ) * I) ≠ 0 := Complex.exp_ne_zero _
          field_simp [hproj_ne, hexp_ne]
        rw [hcancel]
        exact (Complex.abs_im_le_norm _).trans (by
          rw [norm_div]; exact div_le_div_of_nonneg_right (otherHalfStep2Proj_norm_le _) (norm_nonneg _))
      by_cases hsmall : r_fn z.1 ≤ 2 * ρ_p / 3
      · have hχr0 : χ_r (r_fn z.1) = 0 :=
          otherHalfSmoothBump_eq_zero_of_le (by linarith) hsmall
        have hdχr0 : deriv χ_r (r_fn z.1) = 0 := by
          by_cases hlt : r_fn z.1 < 2 * ρ_p / 3
          · have hev : χ_r =ᶠ[𝓝 (r_fn z.1)] fun _ => (0 : ℝ) := by
              filter_upwards [isOpen_Iio.mem_nhds hlt] with s hs
              exact otherHalfSmoothBump_eq_zero_of_le (by linarith) hs.le
            rw [hev.deriv_eq, deriv_const]
          · have hmin : IsLocalMin χ_r (r_fn z.1) := Filter.Eventually.of_forall fun s => by
              rw [hχr0]; exact (otherHalfSmoothBump_bounds _ _ _ _ s).1
            exact hmin.deriv_eq_zero
        rw [hGv, hχr0, hdχr0]; simp [norm_nonneg]
      · push Not at hsmall
        have hdχr := otherHalfSmoothBump_abs_deriv_le (a := 2 * ρ_p / 3) (b := 5 * ρ_p / 6)
          (c := 7 * ρ_p / 6) (d := 4 * ρ_p / 3) (by linarith) (by linarith) (r_fn z.1)
        have hdχφ := otherHalfSmoothBump_abs_deriv_le (a := φ_p - Real.pi / 2)
          (b := φ_p - Real.pi / 4) (c := φ_p + Real.pi / 4) (d := φ_p + Real.pi / 2)
          (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (φ_fn z.1)
        have h1 : 1 / (5 * ρ_p / 6 - 2 * ρ_p / 3) + 1 / (4 * ρ_p / 3 - 7 * ρ_p / 6) = 12 / ρ_p := by
          have hs1 : 5 * ρ_p / 6 - 2 * ρ_p / 3 = ρ_p / 6 := by ring
          have hs2 : 4 * ρ_p / 3 - 7 * ρ_p / 6 = ρ_p / 6 := by ring
          rw [hs1, hs2]; field_simp [hρ_pos.ne']; ring
        have h2 : 1 / (φ_p - Real.pi / 4 - (φ_p - Real.pi / 2)) +
            1 / (φ_p + Real.pi / 2 - (φ_p + Real.pi / 4)) = 8 / Real.pi := by
          have hs1 : φ_p - Real.pi / 4 - (φ_p - Real.pi / 2) = Real.pi / 4 := by ring
          have hs2 : φ_p + Real.pi / 2 - (φ_p + Real.pi / 4) = Real.pi / 4 := by ring
          rw [hs1, hs2]; field_simp [Real.pi_pos.ne']; ring
        rw [h1] at hdχr; rw [h2] at hdχφ
        have hdχφ' : |deriv χ_φ (φ_fn z.1)| ≤ 3 * otherHalfSmoothTransBound := by
          have h8 : 8 / Real.pi ≤ 3 := by rw [div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_three]
          exact hdχφ.trans (by nlinarith [mul_le_mul_of_nonneg_left h8 hMpos.le])
        have hb_r : 0 ≤ χ_r (r_fn z.1) ∧ χ_r (r_fn z.1) ≤ 1 :=
          otherHalfSmoothBump_bounds (2 * ρ_p / 3) (5 * ρ_p / 6) (7 * ρ_p / 6) (4 * ρ_p / 3) (r_fn z.1)
        have hb_φ : 0 ≤ χ_φ (φ_fn z.1) ∧ χ_φ (φ_fn z.1) ≤ 1 :=
          otherHalfSmoothBump_bounds (φ_p - Real.pi / 2) (φ_p - Real.pi / 4)
            (φ_p + Real.pi / 4) (φ_p + Real.pi / 2) (φ_fn z.1)
        have hφ_le2 : |fderiv ℝ φ_fn z.1 v| ≤
            ‖fderiv ℝ (fun w : ℂ => (Q w : 𝔼)) z.1 v‖ / (2 * ρ_p / 3) :=
          hφ_norm_le.trans (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hsmall.le)
        rw [hGv]
        have htri := abs_add_le
          ((A * χ_r (r_fn z.1)) * (deriv χ_φ (φ_fn z.1) * fderiv ℝ φ_fn z.1 v))
          (χ_φ (φ_fn z.1) * (A * (deriv χ_r (r_fn z.1) * fderiv ℝ r_fn z.1 v)))
        have ht1 : |(A * χ_r (r_fn z.1)) * (deriv χ_φ (φ_fn z.1) * fderiv ℝ φ_fn z.1 v)| ≤
            (1 / 4 : ℝ) * ‖fderiv ℝ (fun w : ℂ => (Q w : 𝔼)) z.1 v‖ := by
          simp only [abs_mul, abs_of_pos hA_pos, abs_of_nonneg hb_r.1]
          have hA_mul : A * (3 * otherHalfSmoothTransBound) / (2 * ρ_p / 3) = 1 / 4 := by
            dsimp [A, cm1PropI016BumpA]; field_simp [hMpos.ne', hρ_pos.ne']; ring
          have hprod1 : A * χ_r (r_fn z.1) ≤ A * 1 := mul_le_mul_of_nonneg_left hb_r.2 hA_pos.le
          have hprod2 : |deriv χ_φ (φ_fn z.1)| * |fderiv ℝ φ_fn z.1 v| ≤
              (3 * otherHalfSmoothTransBound) * (‖fderiv ℝ (fun w : ℂ => (Q w : 𝔼)) z.1 v‖ / (2 * ρ_p / 3)) :=
            mul_le_mul hdχφ' hφ_le2 (abs_nonneg _) (by positivity)
          calc A * χ_r (r_fn z.1) * (|deriv χ_φ (φ_fn z.1)| * |fderiv ℝ φ_fn z.1 v|)
              ≤ A * 1 * ((3 * otherHalfSmoothTransBound) *
                  (‖fderiv ℝ (fun w : ℂ => (Q w : 𝔼)) z.1 v‖ / (2 * ρ_p / 3))) :=
                mul_le_mul hprod1 hprod2 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
            _ = (A * (3 * otherHalfSmoothTransBound) / (2 * ρ_p / 3)) *
                  ‖fderiv ℝ (fun w : ℂ => (Q w : 𝔼)) z.1 v‖ := by ring
            _ = (1 / 4 : ℝ) * ‖fderiv ℝ (fun w : ℂ => (Q w : 𝔼)) z.1 v‖ := by rw [hA_mul]
        have ht2 : |χ_φ (φ_fn z.1) * (A * (deriv χ_r (r_fn z.1) * fderiv ℝ r_fn z.1 v))| ≤
            (2 / 3 : ℝ) * ‖fderiv ℝ (fun w : ℂ => (Q w : 𝔼)) z.1 v‖ := by
          simp only [abs_mul, abs_of_pos hA_pos, abs_of_nonneg hb_φ.1]
          have hA_mul : A * (otherHalfSmoothTransBound * (12 / ρ_p)) = 2 / 3 := by
            dsimp [A, cm1PropI016BumpA]; field_simp [hMpos.ne', hρ_pos.ne']; ring
          have hprod1 : |deriv χ_r (r_fn z.1)| * |fderiv ℝ r_fn z.1 v| ≤
              (otherHalfSmoothTransBound * (12 / ρ_p)) * ‖fderiv ℝ (fun w : ℂ => (Q w : 𝔼)) z.1 v‖ :=
            mul_le_mul hdχr hr_norm_le (abs_nonneg _) (by positivity)
          have hprod2 : A * (|deriv χ_r (r_fn z.1)| * |fderiv ℝ r_fn z.1 v|) ≤
              A * ((otherHalfSmoothTransBound * (12 / ρ_p)) * ‖fderiv ℝ (fun w : ℂ => (Q w : 𝔼)) z.1 v‖) :=
            mul_le_mul_of_nonneg_left hprod1 hA_pos.le
          calc χ_φ (φ_fn z.1) * (A * (|deriv χ_r (r_fn z.1)| * |fderiv ℝ r_fn z.1 v|))
              ≤ 1 * (A * ((otherHalfSmoothTransBound * (12 / ρ_p)) *
                  ‖fderiv ℝ (fun w : ℂ => (Q w : 𝔼)) z.1 v‖)) :=
                mul_le_mul hb_φ.2 hprod2 (mul_nonneg hA_pos.le (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
                  zero_le_one
            _ = (A * (otherHalfSmoothTransBound * (12 / ρ_p))) *
                  ‖fderiv ℝ (fun w : ℂ => (Q w : 𝔼)) z.1 v‖ := by ring
            _ = (2 / 3 : ℝ) * ‖fderiv ℝ (fun w : ℂ => (Q w : 𝔼)) z.1 v‖ := by rw [hA_mul]
        linarith only [htri, ht1, ht2, norm_nonneg (fderiv ℝ (fun w : ℂ => (Q w : 𝔼)) z.1 v)]
    · -- Case 2: `Q z ∉ E_E`; since `Q z` avoids `Σ_u`, `Q z ∉ S_supp`, so `F = 0` near `z`.
      have hz_not_S : (Q z : 𝔼) ∉ S_supp := by
        rintro ⟨⟨qr, qφ, qt⟩, hqc, hEq⟩
        have hz_ball : z.1 ∈ ball (0 : ℂ) 1 := by rw [← hReg]; exact z.2
        have hqr : qr ∈ Ioo r_in r_out := ⟨by linarith [hqc.1.1], by linarith [hqc.1.2]⟩
        have hqφ : qφ ∈ Ioo φ_a φ_b := ⟨by linarith [hqc.2.1.1], by linarith [hqc.2.1.2]⟩
        have hlt1 : u (qr, qφ + 2 * Real.pi) < qt := by
          refine lt_of_le_of_ne hqc.2.2.1 fun he => ?_
          apply avoidU z.1 hz_ball (qr, qφ + 2 * Real.pi)
            ⟨⟨hqr.1.le, hqr.2.le⟩, ⟨by linarith [hqφ.1, Real.pi_pos], by linarith [hqφ.2]⟩⟩
          rw [← hEq, Function.comp_apply, ← he]
          congr 1; ext i; fin_cases i
          · change qr * Real.cos qφ = qr * Real.cos (qφ + 2 * Real.pi); rw [Real.cos_add_two_pi]
          · change qr * Real.sin qφ = qr * Real.sin (qφ + 2 * Real.pi); rw [Real.sin_add_two_pi]
          · rfl
        have hlt2 : qt < u (qr, qφ) := by
          refine lt_of_le_of_ne hqc.2.2.2 fun he => ?_
          exact avoidU z.1 hz_ball (qr, qφ)
            ⟨⟨hqr.1.le, hqr.2.le⟩, ⟨hqφ.1.le, by linarith [hqφ.2, Real.pi_pos]⟩⟩
            (by rw [← hEq, Function.comp_apply, he])
        exact hzE ⟨otherHalfBandMap (qr, qφ, qt), ⟨(qr, qφ, qt), ⟨hqr, hqφ, hlt1, hlt2⟩, rfl⟩, hEq⟩
      have hF_zero_nhds : F =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
        filter_upwards [(hS_closed.isOpen_compl.preimage hQ_cont).mem_nhds hz_not_S] with y hy
        by_cases hyE : (Q y : 𝔼) ∈ E_E
        · obtain ⟨Py, ⟨qy, hqy, rfl⟩, hQy_eq⟩ := hyE
          rw [hF_band y qy hqy hQy_eq.symm]
          by_cases hr1 : qy.1 ≤ 2 * ρ_p / 3
          · dsimp only [χ_r]; rw [otherHalfSmoothBump_eq_zero_of_le (by linarith) hr1]; ring
          · by_cases hr2 : 4 * ρ_p / 3 ≤ qy.1
            · dsimp only [χ_r]; rw [otherHalfSmoothBump_eq_zero_of_ge (by linarith) hr2]; ring
            · by_cases hφ1 : qy.2.1 ≤ φ_p - Real.pi / 2
              · dsimp only [χ_φ]; rw [otherHalfSmoothBump_eq_zero_of_le (by linarith [Real.pi_pos]) hφ1]; ring
              · by_cases hφ2 : φ_p + Real.pi / 2 ≤ qy.2.1
                · dsimp only [χ_φ]; rw [otherHalfSmoothBump_eq_zero_of_ge (by linarith [Real.pi_pos]) hφ2]; ring
                · exfalso; push Not at hr1 hr2 hφ1 hφ2
                  exact hy ⟨qy, ⟨⟨hr1.le, hr2.le⟩, ⟨hφ1.le, hφ2.le⟩, hqy.2.2.1.le, hqy.2.2.2.le⟩, hQy_eq⟩
        · dsimp only [F]; rw [dite_eq_right hyE]
      refine ⟨contMDiffAt_const.congr_of_eventuallyEq hF_zero_nhds, fun v => ?_⟩
      have hmf : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) F z = 0 := by
        rw [hF_zero_nhds.mfderiv_eq]; exact mfderiv_const (x := z) (c := (0 : ℝ))
      have hv0 : mvfderiv 𝓘(ℝ, ℂ) F z v = 0 := by
        change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) F z v = 0; rw [hmf, zero_apply]
      rw [hv0, norm_zero]; exact norm_nonneg _
  -- Apply `edist_le_riemannianEDist_of_differential_bound` to `F`.
  have hF_edist : ∀ x : N, edist (F p) (F x) ≤ riemannianEDistOf (barrierRegularMetric hQ) p x := by
    intro x
    let g := barrierRegularMetric hQ
    let _ : Bundle.RiemannianBundle (TangentSpace 𝓘(ℝ, ℂ) : N → Type _) := ⟨g.toRiemannianMetric⟩
    refine edist_le_riemannianEDist_of_differential_bound (I := 𝓘(ℝ, ℂ)) (X := F)
      (fun z => (hF_loc z).1) (fun z v => ?_) p x
    have h1 := (hF_loc z).2 v
    have hnorm_v : ‖v‖ = ‖fderiv ℝ (fun w : ℂ => (Q w : 𝔼)) z.1 v‖ := by
      rw [norm_eq_sqrt_real_inner]
      have hinner : g.inner z v v =
          inner ℝ (mvfderiv 𝓘(ℝ, ℂ) (fun y : N => (Q y : 𝔼)) z v)
            (mvfderiv 𝓘(ℝ, ℂ) (fun y : N => (Q y : 𝔼)) z v) := by
        change inner ℝ (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, 𝔼) (fun y : N => (Q y : 𝔼)) z v)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, 𝔼) (fun y : N => (Q y : 𝔼)) z v) = _
        rfl
      have hmfQ : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, 𝔼) (fun y : N => (Q y : 𝔼)) z : ℂ →L[ℝ] 𝔼) =
          fderiv ℝ (fun w : ℂ => (Q w : 𝔼)) z.1 :=
        Eq.trans (mfderiv_restrict_open (fun w : ℂ => (Q w : 𝔼)) N z) mfderiv_eq_fderiv
      have hmvQ : mvfderiv 𝓘(ℝ, ℂ) (fun y : N => (Q y : 𝔼)) z v =
          fderiv ℝ (fun w : ℂ => (Q w : 𝔼)) z.1 v :=
        congrArg (fun L : ℂ →L[ℝ] 𝔼 => L v) hmfQ
      change Real.sqrt (g.inner z v v) = _
      rw [hinner, hmvQ, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
    rwa [hnorm_v]
  have hFp : F p = A := by
    rw [hF_band p q_p hqp_mem hqp_eq]
    have hr1 : χ_r ρ_p = 1 :=
      otherHalfSmoothBump_eq_one (by linarith) (by linarith) (by linarith) (by linarith)
    have hφ1 : χ_φ φ_p = 1 :=
      otherHalfSmoothBump_eq_one (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    rw [hr1, hφ1, mul_one, mul_one]
  -- Every `x` in the closed `2 R_s`-ball has `F x > 0`, hence stays in the open local helical box!
  have hstay : ∀ x : N,
      riemannianEDistOf (barrierRegularMetric hQ) p x ≤ ENNReal.ofReal (2 * R_s) →
      ∃ q_x ∈ otherHalfBandCoordSet r_in r_out φ_a φ_b u,
        (Q x : 𝔼) = coordinateToEuclidean (otherHalfBandMap q_x) ∧
        q_x.1 ∈ Ioo (2 * ρ_p / 3) (4 * ρ_p / 3) ∧
        q_x.2.1 ∈ Ioo (φ_p - Real.pi / 2) (φ_p + Real.pi / 2) := by
    intro x hx
    have hed : edist (F p) (F x) ≤ ENNReal.ofReal (2 * R_s) := (hF_edist x).trans hx
    rw [edist_dist] at hed
    have hdist : |F p - F x| ≤ 2 * R_s := by
      have := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hed
      rwa [Real.dist_eq] at this
    have h2Rs_lt_A : 2 * R_s < A := by
      dsimp only [R_s, A, cm1PropI016Rs, cm1PropI016BumpA]
      rw [show 2 * (ρ_p / (60 * otherHalfSmoothTransBound)) =
          ρ_p / (30 * otherHalfSmoothTransBound) by ring]
      exact div_lt_div_of_pos_left hρ_pos (by positivity) (by linarith)
    have hFx_pos : 0 < F x := by
      have := (abs_le.mp hdist).2; rw [hFp] at this; linarith only [this, h2Rs_lt_A]
    have hxE : (Q x : 𝔼) ∈ E_E := by
      by_contra hnot
      have h0 : F x = 0 := by dsimp only [F]; rw [dite_eq_right hnot]
      linarith
    obtain ⟨Px, ⟨q_x, hqx, rfl⟩, hQx_eq⟩ := hxE
    have hFx_eq := hF_band x q_x hqx hQx_eq.symm
    have hqr_lo : 2 * ρ_p / 3 < q_x.1 := by
      by_contra hle; push Not at hle
      have : χ_r q_x.1 = 0 := otherHalfSmoothBump_eq_zero_of_le (by linarith) hle
      rw [this, mul_zero, zero_mul] at hFx_eq; linarith
    have hqr_hi : q_x.1 < 4 * ρ_p / 3 := by
      by_contra hge; push Not at hge
      have : χ_r q_x.1 = 0 := otherHalfSmoothBump_eq_zero_of_ge (by linarith) hge
      rw [this, mul_zero, zero_mul] at hFx_eq; linarith
    have hqφ_lo : φ_p - Real.pi / 2 < q_x.2.1 := by
      by_contra hle; push Not at hle
      have : χ_φ q_x.2.1 = 0 := otherHalfSmoothBump_eq_zero_of_le (by linarith [Real.pi_pos]) hle
      rw [this, mul_zero] at hFx_eq; linarith
    have hqφ_hi : q_x.2.1 < φ_p + Real.pi / 2 := by
      by_contra hge; push Not at hge
      have : χ_φ q_x.2.1 = 0 := otherHalfSmoothBump_eq_zero_of_ge (by linarith [Real.pi_pos]) hge
      rw [this, mul_zero] at hFx_eq; linarith
    exact ⟨q_x, hqx, hQx_eq.symm, ⟨hqr_lo, hqr_hi⟩, ⟨hqφ_lo, hqφ_hi⟩⟩
  refine ⟨?_, hstay⟩
  refine barrier_regular_intrinsic_ball_isCompact_of_avoid_nhds hq hQ hReg p (by positivity)
    (W := S_suppᶜ) hS_closed.isOpen_compl hγ_avoid fun x hx hQxW => ?_
  obtain ⟨q_x, hqx, hQx, hqr, hqφ⟩ := hstay x hx
  exact hQxW ⟨q_x, ⟨⟨hqr.1.le, hqr.2.le⟩, ⟨hqφ.1.le, hqφ.2.le⟩, hqx.2.2.1.le, hqx.2.2.2.le⟩, hQx.symm⟩

/-! ### 3. Vertical slab bound from background-wall gradient -/

/-- Any two points in the local helical box `(2ρ_p/3, 4ρ_p/3) × (φ_p - π/2, φ_p + π/2)` between
consecutive sheets of a wall `u(ρ, φ) = u_log(log ρ + φ i)` with `|∇ u_log| ≤ ε_g e^{re w}`
have vertical separation at most `18 * ε_g * ρ_p`. -/
theorem cm1_band_wall_oscillation
    {r_in r_out φ_a φ_b : ℝ} {u : ℝ × ℝ → ℝ} {u_log : ℂ → ℝ} {ε_g ρ_p φ_p : ℝ}
    (hr_in : 0 < r_in) (hε : 0 ≤ ε_g)
    (hr_lo : r_in < 2 * ρ_p / 3) (hr_hi : 4 * ρ_p / 3 < r_out)
    (hφ_lo : φ_a < φ_p - Real.pi / 2) (hφ_hi : φ_p + Real.pi / 2 < φ_b)
    (hu_eq : ∀ ρ ∈ Ioo r_in r_out, ∀ φ ∈ Ioo φ_a (φ_b + 2 * Real.pi),
      u (ρ, φ) = u_log ⟨Real.log ρ, φ⟩)
    (hu_sm : ∀ w : ℂ, Real.log r_in < w.re → w.re < Real.log r_out →
      φ_a < w.im → w.im < φ_b + 2 * Real.pi → ContDiffAt ℝ ∞ u_log w)
    (hu_grad : ∀ w : ℂ, Real.log r_in < w.re → w.re < Real.log r_out →
      φ_a < w.im → w.im < φ_b + 2 * Real.pi →
      fderiv ℝ u_log w 1 ^ 2 + fderiv ℝ u_log w I ^ 2 ≤ ε_g ^ 2 * Real.exp (2 * w.re))
    {q₁ q₂ : ℝ × ℝ × ℝ}
    (h1 : q₁ ∈ otherHalfBandCoordSet r_in r_out φ_a φ_b u)
    (h2 : q₂ ∈ otherHalfBandCoordSet r_in r_out φ_a φ_b u)
    (hr1 : q₁.1 ∈ Ioo (2 * ρ_p / 3) (4 * ρ_p / 3))
    (hr2 : q₂.1 ∈ Ioo (2 * ρ_p / 3) (4 * ρ_p / 3))
    (hφ1 : q₁.2.1 ∈ Ioo (φ_p - Real.pi / 2) (φ_p + Real.pi / 2))
    (hφ2 : q₂.2.1 ∈ Ioo (φ_p - Real.pi / 2) (φ_p + Real.pi / 2)) :
    |q₁.2.2 - q₂.2.2| ≤ 18 * ε_g * ρ_p := by
  have hρ_pos : 0 < ρ_p := by linarith
  let Rect : Set ℂ := {w | Real.log (2 * ρ_p / 3) ≤ w.re ∧ w.re ≤ Real.log (4 * ρ_p / 3) ∧
    φ_p - Real.pi / 2 ≤ w.im ∧ w.im ≤ φ_p + 5 * Real.pi / 2}
  have hRect_conv : Convex ℝ Rect := by
    intro a ha b hb α β hα hβ hab
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Complex.add_re, Complex.add_im, Complex.real_smul,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    · calc Real.log (2 * ρ_p / 3) = (α + β) * Real.log (2 * ρ_p / 3) := by rw [hab, one_mul]
        _ = α * Real.log (2 * ρ_p / 3) + β * Real.log (2 * ρ_p / 3) := add_mul _ _ _
        _ ≤ α * a.re + β * b.re := add_le_add (mul_le_mul_of_nonneg_left ha.1 hα) (mul_le_mul_of_nonneg_left hb.1 hβ)
    · calc α * a.re + β * b.re ≤ α * Real.log (4 * ρ_p / 3) + β * Real.log (4 * ρ_p / 3) :=
            add_le_add (mul_le_mul_of_nonneg_left ha.2.1 hα) (mul_le_mul_of_nonneg_left hb.2.1 hβ)
        _ = (α + β) * Real.log (4 * ρ_p / 3) := (add_mul _ _ _).symm
        _ = Real.log (4 * ρ_p / 3) := by rw [hab, one_mul]
    · calc φ_p - Real.pi / 2 = (α + β) * (φ_p - Real.pi / 2) := by rw [hab, one_mul]
        _ = α * (φ_p - Real.pi / 2) + β * (φ_p - Real.pi / 2) := add_mul _ _ _
        _ ≤ α * a.im + β * b.im := add_le_add (mul_le_mul_of_nonneg_left ha.2.2.1 hα) (mul_le_mul_of_nonneg_left hb.2.2.1 hβ)
    · calc α * a.im + β * b.im ≤ α * (φ_p + 5 * Real.pi / 2) + β * (φ_p + 5 * Real.pi / 2) :=
            add_le_add (mul_le_mul_of_nonneg_left ha.2.2.2 hα) (mul_le_mul_of_nonneg_left hb.2.2.2 hβ)
        _ = (α + β) * (φ_p + 5 * Real.pi / 2) := (add_mul _ _ _).symm
        _ = φ_p + 5 * Real.pi / 2 := by rw [hab, one_mul]
  have hRect_in : ∀ w ∈ Rect, Real.log r_in < w.re ∧ w.re < Real.log r_out ∧
      φ_a < w.im ∧ w.im < φ_b + 2 * Real.pi := fun w hw =>
    ⟨(Real.log_lt_log hr_in hr_lo).trans_le hw.1,
      hw.2.1.trans_lt (Real.log_lt_log (by positivity) hr_hi),
      hφ_lo.trans_le hw.2.2.1,
      by linarith [hw.2.2.2, hφ_hi]⟩
  have hLip : ∀ w₁ ∈ Rect, ∀ w₂ ∈ Rect, |u_log w₁ - u_log w₂| ≤ 18 * ε_g * ρ_p := by
    intro w₁ hw₁ w₂ hw₂
    have hdiff : ∀ w ∈ Rect, DifferentiableAt ℝ u_log w := fun w hw =>
      have hin := hRect_in w hw
      (hu_sm w hin.1 hin.2.1 hin.2.2.1 hin.2.2.2).differentiableAt (by simp)
    have hnorm : ∀ w ∈ Rect, ‖fderiv ℝ u_log w‖ ≤ ε_g * (4 * ρ_p / 3) := by
      intro w hw
      have hin := hRect_in w hw
      have hg := hu_grad w hin.1 hin.2.1 hin.2.2.1 hin.2.2.2
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      rw [Real.norm_eq_abs, real_linear_complex_expansion (fderiv ℝ u_log w) v]
      simp only [smul_eq_mul]
      apply abs_le_of_sq_le_sq _ (by positivity)
      have hvsq : v.re ^ 2 + v.im ^ 2 = ‖v‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have hcs : (v.re * fderiv ℝ u_log w 1 + v.im * fderiv ℝ u_log w I) ^ 2 ≤
          ‖v‖ ^ 2 * (fderiv ℝ u_log w 1 ^ 2 + fderiv ℝ u_log w I ^ 2) := by
        rw [← hvsq]; nlinarith only [sq_nonneg (v.re * fderiv ℝ u_log w I - v.im * fderiv ℝ u_log w 1)]
      have hexp_le : Real.exp w.re ≤ 4 * ρ_p / 3 := by
        calc Real.exp w.re ≤ Real.exp (Real.log (4 * ρ_p / 3)) := Real.exp_le_exp.mpr hw.2.1
          _ = 4 * ρ_p / 3 := Real.exp_log (by positivity)
      have hexp_sq : Real.exp (2 * w.re) ≤ (4 * ρ_p / 3) ^ 2 := by
        rw [show 2 * w.re = w.re + w.re by ring, Real.exp_add, ← sq]
        exact pow_le_pow_left₀ (Real.exp_pos _).le hexp_le 2
      have hmul : ε_g ^ 2 * Real.exp (2 * w.re) ≤ (ε_g * (4 * ρ_p / 3)) ^ 2 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_left hexp_sq (sq_nonneg _)
      have hprod : ‖v‖ ^ 2 * (fderiv ℝ u_log w 1 ^ 2 + fderiv ℝ u_log w I ^ 2) ≤
          ‖v‖ ^ 2 * (ε_g * (4 * ρ_p / 3)) ^ 2 :=
        mul_le_mul_of_nonneg_left (hg.trans hmul) (sq_nonneg _)
      nlinarith only [hcs, hprod]
    have hmv := hRect_conv.norm_image_sub_le_of_norm_fderiv_le hdiff hnorm hw₂ hw₁
    rw [Real.norm_eq_abs] at hmv
    have hre_diff : |w₁.re - w₂.re| ≤ 1 := by
      have hlog2 : Real.log (4 * ρ_p / 3) - Real.log (2 * ρ_p / 3) = Real.log 2 := by
        rw [← Real.log_div (by positivity) (by positivity)]
        congr 1; field_simp [hρ_pos.ne']; ring
      have hlog2_lt : Real.log 2 < 1 := by
        rw [Real.log_lt_iff_lt_exp (by norm_num)]
        exact lt_trans (by norm_num) Real.exp_one_gt_d9
      rw [abs_le]; constructor <;> linarith only [hw₁.1, hw₁.2.1, hw₂.1, hw₂.2.1, hlog2, hlog2_lt]
    have him_diff : |w₁.im - w₂.im| ≤ 10 := by
      have hpi := Real.pi_lt_d2
      rw [abs_le]; constructor <;> linarith only [hw₁.2.2.1, hw₁.2.2.2, hw₂.2.2.1, hw₂.2.2.2, hpi]
    have hdist : ‖w₁ - w₂‖ ≤ 11 := by
      have hsq : ‖w₁ - w₂‖ ^ 2 ≤ 11 ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
        have h1sq : (w₁.re - w₂.re) ^ 2 ≤ 1 ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hre_diff 2
        have h2sq : (w₁.im - w₂.im) ^ 2 ≤ 10 ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) him_diff 2
        nlinarith only [h1sq, h2sq]
      nlinarith only [hsq, norm_nonneg (w₁ - w₂)]
    have hbound : ε_g * (4 * ρ_p / 3) * ‖w₁ - w₂‖ ≤ 18 * ε_g * ρ_p := by
      have := mul_le_mul_of_nonneg_left hdist (by positivity : 0 ≤ ε_g * (4 * ρ_p / 3))
      nlinarith only [this, hε, hρ_pos]
    exact hmv.trans hbound
  have hmemR : ∀ (q : ℝ × ℝ × ℝ), q.1 ∈ Ioo (2 * ρ_p / 3) (4 * ρ_p / 3) →
      q.2.1 ∈ Ioo (φ_p - Real.pi / 2) (φ_p + Real.pi / 2) →
      (⟨Real.log q.1, q.2.1⟩ : ℂ) ∈ Rect ∧ (⟨Real.log q.1, q.2.1 + 2 * Real.pi⟩ : ℂ) ∈ Rect := by
    intro q hr hφ
    have hl1 : Real.log (2 * ρ_p / 3) ≤ Real.log q.1 := (Real.log_lt_log (by positivity) hr.1).le
    have hl2 : Real.log q.1 ≤ Real.log (4 * ρ_p / 3) := (Real.log_lt_log (by linarith [hr.1]) hr.2).le
    exact ⟨⟨hl1, hl2, hφ.1.le, by linarith [hφ.2, Real.pi_pos]⟩,
      ⟨hl1, hl2, by linarith [hφ.1, Real.pi_pos], by linarith [hφ.2]⟩⟩
  obtain ⟨hw1, hw1s⟩ := hmemR q₁ hr1 hφ1
  obtain ⟨hw2, hw2s⟩ := hmemR q₂ hr2 hφ2
  have hu1_hi : q₁.2.2 < u_log ⟨Real.log q₁.1, q₁.2.1⟩ := by
    rw [← hu_eq q₁.1 h1.1 q₁.2.1 ⟨h1.2.1.1, by linarith [h1.2.1.2, Real.pi_pos]⟩]; exact h1.2.2.2
  have hu1_lo : u_log ⟨Real.log q₁.1, q₁.2.1 + 2 * Real.pi⟩ < q₁.2.2 := by
    rw [← hu_eq q₁.1 h1.1 (q₁.2.1 + 2 * Real.pi) ⟨by linarith [h1.2.1.1, Real.pi_pos], by linarith [h1.2.1.2]⟩]
    exact h1.2.2.1
  have hu2_hi : q₂.2.2 < u_log ⟨Real.log q₂.1, q₂.2.1⟩ := by
    rw [← hu_eq q₂.1 h2.1 q₂.2.1 ⟨h2.2.1.1, by linarith [h2.2.1.2, Real.pi_pos]⟩]; exact h2.2.2.2
  have hu2_lo : u_log ⟨Real.log q₂.1, q₂.2.1 + 2 * Real.pi⟩ < q₂.2.2 := by
    rw [← hu_eq q₂.1 h2.1 (q₂.2.1 + 2 * Real.pi) ⟨by linarith [h2.2.1.1, Real.pi_pos], by linarith [h2.2.1.2]⟩]
    exact h2.2.2.1
  have hA := (abs_le.mp (hLip _ hw1 _ hw2s)).2
  have hB := (abs_le.mp (hLip _ hw2 _ hw1s)).2
  exact abs_le.mpr ⟨by linarith only [hu1_lo, hu2_hi, hB], by linarith only [hu1_hi, hu2_lo, hA]⟩

/-! ### 4. Band log-polar projection and uniform-radius local log-polar sections -/

/-- Band log-polar projection `π_log : barrierRegularLocus Q → ℂ`: maps any point inside
`otherHalfBandSpace` to `log ρ + φ i` via `hB.homeomorph.symm` (and `0` outside the band). -/
def cm1BandLogProj {U : TopologicalSpace.Opens 𝔼} {Q : ℂ → U}
    {r_in r_out φ_a φ_b : ℝ} {u : ℝ × ℝ → ℝ}
    (hB : OtherHalfBand r_in r_out φ_a φ_b u) (z : barrierRegularLocus Q) : ℂ :=
  by
    classical
    exact if h : surfaceCartesianEquiv (Q z : 𝔼) ∈ otherHalfBandSpace r_in r_out φ_a φ_b u then
      let q_c := (hB.homeomorph.symm ⟨surfaceCartesianEquiv (Q z : 𝔼), h⟩).1
      ⟨Real.log q_c.1, q_c.2.1⟩
    else 0

theorem cm1BandLogProj_of_band {U : TopologicalSpace.Opens 𝔼} {Q : ℂ → U}
    {r_in r_out φ_a φ_b : ℝ} {u : ℝ × ℝ → ℝ}
    (hB : OtherHalfBand r_in r_out φ_a φ_b u) {z : barrierRegularLocus Q} {q_c : ℝ × ℝ × ℝ}
    (hqc : q_c ∈ otherHalfBandCoordSet r_in r_out φ_a φ_b u)
    (hQz : (Q z : 𝔼) = coordinateToEuclidean (otherHalfBandMap q_c)) :
    cm1BandLogProj hB z = ⟨Real.log q_c.1, q_c.2.1⟩ := by
  classical
  have hcart : surfaceCartesianEquiv (Q z : 𝔼) = otherHalfBandMap q_c := by
    rw [hQz]; exact surfaceCartesian_toEuclidean _
  have hmem : surfaceCartesianEquiv (Q z : 𝔼) ∈ otherHalfBandSpace r_in r_out φ_a φ_b u :=
    hcart ▸ ⟨q_c, hqc, rfl⟩
  unfold cm1BandLogProj
  rw [dite_eq_left hmem]
  have h1 : (⟨surfaceCartesianEquiv (Q z : 𝔼), hmem⟩ : otherHalfBandSpace r_in r_out φ_a φ_b u) =
      hB.homeomorph ⟨q_c, hqc⟩ := Subtype.ext hcart
  have h2 := congrArg (fun v => (hB.homeomorph.symm v).1) h1
  rw [Homeomorph.symm_apply_apply] at h2
  rw [h2]

theorem cm1BandLogProj_exp_eq {U : TopologicalSpace.Opens 𝔼} {Q : ℂ → U}
    {r_in r_out φ_a φ_b : ℝ} {u : ℝ × ℝ → ℝ}
    (hB : OtherHalfBand r_in r_out φ_a φ_b u) {z : barrierRegularLocus Q} {q_c : ℝ × ℝ × ℝ}
    (hqc : q_c ∈ otherHalfBandCoordSet r_in r_out φ_a φ_b u)
    (hQz : (Q z : 𝔼) = coordinateToEuclidean (otherHalfBandMap q_c)) :
    Complex.exp (cm1BandLogProj hB z) =
      spatialGraphProjection 0 1 (regularLocusCartesian Q z) := by
  rw [cm1BandLogProj_of_band hB hqc hQz]
  have hcart : regularLocusCartesian Q z = otherHalfBandMap q_c := by
    change surfaceCartesianEquiv (Q z : 𝔼) = _; rw [hQz]; exact surfaceCartesian_toEuclidean _
  rw [hcart, spatialGraphProjection_otherHalfBandMap]
  have hρ_pos : 0 < q_c.1 := hB.r_in_pos.trans hqc.1.1
  apply Complex.ext
  · simp [Complex.exp_re, Real.exp_log hρ_pos, Complex.mul_re, Complex.exp_ofReal_mul_I_im]
  · simp [Complex.exp_im, Real.exp_log hρ_pos, Complex.mul_im, Complex.exp_ofReal_mul_I_re]

/-- **Uniform-radius local log-polar section through any interior band point.** -/
theorem cm1_band_local_log_section
    {δb : 𝔼 → ℝ} (hδ : ContMDiff 𝓘(ℝ, 𝔼) 𝓘(ℝ, ℝ) ∞ δb)
    (U : TopologicalSpace.Opens 𝔼) (hU : ∀ x, x ∈ U ↔ 0 < δb x)
    (flat : ∃ C ρ : ℝ, 0 < ρ ∧ ∀ x : 𝔼, δb x = 1 → ∀ w : 𝔼, ‖w‖ ≤ ρ → 1 - C * ‖w‖ ^ 4 ≤ δb (x + w))
    {γU : freeLoop U} (hγ : IsSmoothEmbeddedLoop (E := 𝔼) γU)
    {q : C(closedDisk, U)}
    (hq : IsMorreyDisk (canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼)) hδ U hU) γU q)
    {Q : ℂ → U} (hQ : SmoothDiskExtension (E := 𝔼) q Q)
    (core : ∀ z ∈ closedBall (0 : ℂ) 1, δb (Q z) = 1)
    (harmonic : ∀ z ∈ ball (0 : ℂ) 1, HarmonicAt (fun w => (Q w : 𝔼)) z)
    (hReg : (barrierRegularLocus Q : Set ℂ) = ball (0 : ℂ) 1)
    {r_in r_out φ_a φ_b : ℝ} {u : ℝ × ℝ → ℝ} {u_log : ℂ → ℝ} {ε_g ε_Γ : ℝ}
    (hB : OtherHalfBand r_in r_out φ_a φ_b u)
    (hε_Γ : 0 < ε_Γ) (hε_g_pos : 0 < ε_g) (hε_g_le : ε_g ≤ cm1PropI016WallGradMax ε_Γ)
    (hu_eq : ∀ ρ ∈ Ioo r_in r_out, ∀ φ ∈ Ioo φ_a (φ_b + 2 * Real.pi),
      u (ρ, φ) = u_log ⟨Real.log ρ, φ⟩)
    (hu_sm : ∀ w : ℂ, Real.log r_in < w.re → w.re < Real.log r_out →
      φ_a < w.im → w.im < φ_b + 2 * Real.pi → ContDiffAt ℝ ∞ u_log w)
    (hu_grad : ∀ w : ℂ, Real.log r_in < w.re → w.re < Real.log r_out →
      φ_a < w.im → w.im < φ_b + 2 * Real.pi →
      fderiv ℝ u_log w 1 ^ 2 + fderiv ℝ u_log w I ^ 2 ≤ ε_g ^ 2 * Real.exp (2 * w.re))
    (avoidU : ∀ z ∈ ball (0 : ℂ) 1,
      ∀ x ∈ Icc r_in r_out ×ˢ Icc φ_a (φ_b + 2 * Real.pi),
        (Q z : 𝔼) ≠ coordinateToEuclidean (otherHalfBandMap (x.1, x.2, u x)))
    (p : barrierRegularLocus Q) {q_p : ℝ × ℝ × ℝ}
    (hqp_mem : q_p ∈ otherHalfBandCoordSet r_in r_out φ_a φ_b u)
    (hqp_eq : (Q p : 𝔼) = coordinateToEuclidean (otherHalfBandMap q_p))
    (hr_lo : r_in < 2 * q_p.1 / 3) (hr_hi : 4 * q_p.1 / 3 < r_out)
    (hφ_lo : φ_a < q_p.2.1 - Real.pi / 2) (hφ_hi : q_p.2.1 + Real.pi / 2 < φ_b)
    (hγ_avoid : ∀ θ : loopCircle,
      (γU θ : 𝔼) ∉ cm1BandClosedBoxE (2 * q_p.1 / 3) (4 * q_p.1 / 3)
        (q_p.2.1 - Real.pi / 2) (q_p.2.1 + Real.pi / 2) u) :
    let w_p : ℂ := ⟨Real.log q_p.1, q_p.2.1⟩
    let r_log : ℝ := cm1PropI016LogRadius ε_Γ
    let s : ℝ := cm1PropI016Slope ε_Γ
    ∃ σ : ℂ → barrierRegularLocus Q,
      σ w_p = p ∧
      ContinuousOn σ (ball w_p r_log) ∧
      ∀ w ∈ ball w_p r_log,
        (∃ q_w ∈ otherHalfBandCoordSet r_in r_out φ_a φ_b u,
          (Q (σ w) : 𝔼) = coordinateToEuclidean (otherHalfBandMap q_w) ∧
          q_w.1 = Real.exp w.re ∧ q_w.2.1 = w.im) ∧
        cm1BandLogProj hB (σ w) = w ∧
        LocallyInjectiveAt (cm1BandLogProj hB) (σ w) ∧
        ContDiffAt ℝ ∞ (fun w' => regularLocusCartesian Q (σ w')) w ∧
        (∀ v : ℂ, |fderiv ℝ (fun w' => regularLocusCartesian Q (σ w') 2) w v| ≤
          s * Real.exp w.re * ‖v‖) := by
  intro w_p r_log s
  have hρ_pos : 0 < q_p.1 := hB.r_in_pos.trans hqp_mem.1.1
  have hRs_pos : 0 < cm1PropI016Rs q_p.1 := cm1PropI016Rs_pos hρ_pos
  have hs_pos : 0 < s := cm1PropI016Slope_pos hε_Γ
  have hs_lt1 : s < 1 := lt_of_le_of_lt (cm1PropI016Slope_le_quarter ε_Γ) (by norm_num)
  have hMpos : 0 < otherHalfSmoothTransBound := otherHalfSmoothTransBound_pos
  have hCpos : 0 < universalStableCurvatureConstant :=
    lt_of_lt_of_le zero_lt_one universalStableCurvatureConstant_ge_one
  obtain ⟨hcomp, hstay⟩ := cm1_band_bump_compact_ball_and_stay hq hQ hReg hB avoidU p hqp_mem hqp_eq
    hr_lo hr_hi hφ_lo hφ_hi hγ_avoid
  have hlocalSlab : ∀ x : barrierRegularLocus Q,
      riemannianEDistOf (barrierRegularMetric hQ) p x ≤ ENNReal.ofReal (cm1PropI016Rs q_p.1) →
      |⟪verticalUnit, (Q x : 𝔼) - (Q p : 𝔼)⟫| ≤ 18 * ε_g * q_p.1 := by
    intro x hx
    have hx2 : riemannianEDistOf (barrierRegularMetric hQ) p x ≤
        ENNReal.ofReal (2 * cm1PropI016Rs q_p.1) :=
      hx.trans (ENNReal.ofReal_le_ofReal (by linarith))
    obtain ⟨q_x, hqx, hQx, hqr, hqφ⟩ := hstay x hx2
    have hinner : ⟪verticalUnit, (Q x : 𝔼) - (Q p : 𝔼)⟫ = q_x.2.2 - q_p.2.2 := by
      rw [hQx, hqp_eq, ← map_sub]
      simp [verticalUnit, coordinateToEuclidean, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, Fin.sum_univ_three, otherHalfBandMap]
    rw [hinner]
    exact cm1_band_wall_oscillation hB.r_in_pos hε_g_pos.le hr_lo hr_hi hφ_lo hφ_hi
      hu_eq hu_sm hu_grad hqx hqp_mem hqr ⟨by linarith, by linarith⟩
      hqφ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hthin : 18 * ε_g * q_p.1 ≤
      s * cm1PropI016Rs q_p.1 / (20000000 * universalStableCurvatureConstant) := by
    have h1 : ε_g * (22000000000 * otherHalfSmoothTransBound * universalStableCurvatureConstant) ≤ s :=
      (le_div_iff₀ (by positivity)).mp hε_g_le
    dsimp only [cm1PropI016Rs]
    rw [le_div_iff₀ (by positivity : 0 < 20000000 * universalStableCurvatureConstant)]
    have h1' : ε_g * (21600000000 * otherHalfSmoothTransBound * universalStableCurvatureConstant) ≤ s := by
      have hpos : 0 < ε_g * otherHalfSmoothTransBound * universalStableCurvatureConstant := by positivity
      linarith only [h1, hpos]
    have hmul : 18 * ε_g * q_p.1 * (20000000 * universalStableCurvatureConstant) *
        (60 * otherHalfSmoothTransBound) ≤ s * q_p.1 := by
      calc 18 * ε_g * q_p.1 * (20000000 * universalStableCurvatureConstant) *
            (60 * otherHalfSmoothTransBound)
          = (ε_g * (21600000000 * otherHalfSmoothTransBound * universalStableCurvatureConstant)) * q_p.1 := by ring
        _ ≤ s * q_p.1 := mul_le_mul_of_nonneg_right h1' hρ_pos.le
    have hdiv := (le_div_iff₀ (by positivity : 0 < 60 * otherHalfSmoothTransBound)).mpr hmul
    simpa only [mul_div_assoc] using hdiv
  obtain ⟨f, hfc, hfball⟩ := barrier_regular_intrinsic_tilted_slab_horizontal_graph hδ U hU flat
    hγ hq hQ core harmonic p hRs_pos hcomp (V_s := verticalUnit) (h := 18 * ε_g * q_p.1)
    (θ_tilt := 0) (s := s) (by positivity) hs_pos hs_lt1 hlocalSlab
    (by simp) (by positivity) hthin
  have hproj_p : spatialGraphProjection 0 1 (regularLocusCartesian Q p) = Complex.exp w_p := by
    rw [← cm1BandLogProj_exp_eq hB hqp_mem hqp_eq, cm1BandLogProj_of_band hB hqp_mem hqp_eq]
  rw [hproj_p] at hfc hfball
  let rG : ℝ := cm1PropI016Rs q_p.1 / universalStableCurvatureConstant * (s / 163577856)
  have hexp_in : ∀ w ∈ ball w_p r_log, Complex.exp w ∈ ball (Complex.exp w_p) rG := by
    intro w hw
    rw [mem_ball, dist_eq_norm] at hw ⊢
    have hr1 : r_log ≤ 1 / 8 := min_le_left _ _
    have hr2 : r_log ≤ s / (4 * 60 * otherHalfSmoothTransBound * universalStableCurvatureConstant * 163577856) :=
      min_le_right _ _
    have hsub : ‖Complex.exp w - Complex.exp w_p‖ =
        ‖Complex.exp w_p‖ * ‖Complex.exp (w - w_p) - 1‖ := by
      rw [← norm_mul, mul_sub, mul_one, ← Complex.exp_add, add_sub_cancel]
    rw [hsub, Complex.norm_exp, show w_p.re = Real.log q_p.1 from rfl, Real.exp_log hρ_pos]
    have h2 := cm1_norm_exp_sub_one_le (z := w - w_p) (by linarith only [hw, hr1])
    have hrG_eq : rG = q_p.1 * (s / (60 * otherHalfSmoothTransBound * universalStableCurvatureConstant * 163577856)) := by
      dsimp only [rG, cm1PropI016Rs]; field_simp [hMpos.ne', hCpos.ne']
    rw [hrG_eq]
    calc q_p.1 * ‖Complex.exp (w - w_p) - 1‖
        ≤ q_p.1 * (2 * ‖w - w_p‖) := mul_le_mul_of_nonneg_left h2 hρ_pos.le
      _ < q_p.1 * (2 * r_log) := by nlinarith only [hw, hρ_pos]
      _ ≤ q_p.1 * (s / (60 * otherHalfSmoothTransBound * universalStableCurvatureConstant * 163577856)) := by
          have : 2 * r_log ≤ s / (60 * otherHalfSmoothTransBound * universalStableCurvatureConstant * 163577856) := by
            have hr2' : 4 * r_log ≤ s / (60 * otherHalfSmoothTransBound * universalStableCurvatureConstant * 163577856) := by
              calc 4 * r_log ≤ 4 * (s / (4 * 60 * otherHalfSmoothTransBound * universalStableCurvatureConstant * 163577856)) :=
                    mul_le_mul_of_nonneg_left hr2 (by norm_num)
                _ = s / (60 * otherHalfSmoothTransBound * universalStableCurvatureConstant * 163577856) := by ring
            have hrlog_pos := cm1PropI016LogRadius_pos hε_Γ
            linarith only [hr2', hrlog_pos]
          exact mul_le_mul_of_nonneg_left this hρ_pos.le
  refine ⟨fun w => f (Complex.exp w), hfc, ?_, fun w hw => ?_⟩
  · intro w hw
    exact ((hfball (Complex.exp w) (hexp_in w hw)).2.2.1.comp
      Complex.continuous_exp.continuousAt).continuousWithinAt
  · obtain ⟨hdist, hproj, hcont, hsm, hslp, _, hinj⟩ := hfball (Complex.exp w) (hexp_in w hw)
    have hdist2 : riemannianEDistOf (barrierRegularMetric hQ) p (f (Complex.exp w)) ≤
        ENNReal.ofReal (2 * cm1PropI016Rs q_p.1) :=
      hdist.trans (ENNReal.ofReal_le_ofReal (by linarith))
    obtain ⟨q_w, hqw, hQw, _, hqφ⟩ := hstay (f (Complex.exp w)) hdist2
    have hproj_eq : (q_w.1 : ℂ) * Complex.exp ((q_w.2.1 : ℂ) * I) = Complex.exp w := by
      have h1 : spatialGraphProjection 0 1 (regularLocusCartesian Q (f (Complex.exp w))) =
          spatialGraphProjection 0 1 (otherHalfBandMap q_w) := by
        congr 1; change surfaceCartesianEquiv (Q (f (Complex.exp w)) : 𝔼) = _
        rw [hQw]; exact surfaceCartesian_toEuclidean _
      rw [← hproj, h1, spatialGraphProjection_otherHalfBandMap]
    have hqr_eq : q_w.1 = Real.exp w.re := by
      have hn := congrArg norm hproj_eq
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hB.r_in_pos.trans hqw.1.1).le,
        Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_exp] at hn
      exact hn
    have hqφ_eq : q_w.2.1 = w.im := by
      have hexp_eq : Complex.exp ((q_w.2.1 : ℂ) * I) = Complex.exp ((w.im : ℂ) * I) := by
        have hpos : (Real.exp w.re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
        apply mul_left_cancel₀ hpos
        rw [← hqr_eq, hproj_eq]
        have hsplit : w = (w.re : ℂ) + (w.im : ℂ) * I := (Complex.re_add_im w).symm
        conv_lhs => rw [hsplit]
        rw [Complex.exp_add, ← Complex.ofReal_exp, ← hqr_eq]
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
      have hre : q_w.2.1 - w.im = (k : ℝ) * (2 * Real.pi) := by
        have hI : ((q_w.2.1 : ℂ) - (w.im : ℂ)) * I = (k : ℂ) * (2 * Real.pi * I) := by linear_combination hk
        have hc : (q_w.2.1 : ℂ) - (w.im : ℂ) = (k : ℂ) * (2 * Real.pi) :=
          mul_right_cancel₀ Complex.I_ne_zero (by simpa [mul_assoc] using hI)
        have := congrArg Complex.re hc
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.intCast_re,
          Complex.ofReal_im, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat,
          mul_zero, zero_mul, sub_zero] at this
        exact this
      have hw_im : |w.im - q_p.2.1| < 1 / 8 := by
        have h1 : |w.im - w_p.im| ≤ ‖w - w_p‖ := by
          rw [← Complex.sub_im]; exact Complex.abs_im_le_norm _
        have h2 : ‖w - w_p‖ < r_log := by simpa [mem_ball, dist_eq_norm] using hw
        exact h1.trans_lt (h2.trans_le (min_le_left _ _))
      have hdiff_lt : |q_w.2.1 - w.im| < 2 * Real.pi := by
        have hpi := Real.pi_gt_three
        have h1 := abs_lt.mp hw_im
        rw [abs_lt]; constructor <;> linarith only [hqφ.1, hqφ.2, h1.1, h1.2, hpi]
      have hk0 : k = 0 := by
        by_contra hne
        have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by
          have : (1 : ℤ) ≤ |k| := Int.one_le_abs hne
          exact_mod_cast this
        rw [hre, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hdiff_lt
        nlinarith only [h1, hdiff_lt, Real.pi_pos]
      rw [hk0, Int.cast_zero, zero_mul] at hre; linarith
    have hlog_eq : cm1BandLogProj hB (f (Complex.exp w)) = w := by
      rw [cm1BandLogProj_of_band hB hqw hQw, hqr_eq, hqφ_eq, Real.log_exp]
    have hinj_log : LocallyInjectiveAt (cm1BandLogProj hB) (f (Complex.exp w)) := by
      obtain ⟨O, hO, hOinj⟩ := hinj
      have hQ_sm_N : Continuous (fun y : barrierRegularLocus Q => (Q y : 𝔼)) :=
        (canonical_domain_extension_smoothOn hQ (barrierRegularLocus Q)
          (barrierRegularLocus_inside Q)).continuousOn.comp_continuous continuous_subtype_val
          (fun y => y.2)
      let E_E : Set 𝔼 := coordinateToEuclidean '' otherHalfBandSpace r_in r_out φ_a φ_b u
      have hE_open : IsOpen E_E :=
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toHomeomorph.isOpenMap _
          (hB.map_isOpen_image hB.coordSet_isOpen Subset.rfl)
      have hE_nhds : {y : barrierRegularLocus Q | (Q y : 𝔼) ∈ E_E} ∈ 𝓝 (f (Complex.exp w)) :=
        (hE_open.preimage hQ_sm_N).mem_nhds ⟨otherHalfBandMap q_w, ⟨q_w, hqw, rfl⟩, hQw.symm⟩
      refine ⟨O ∩ {y | (Q y : 𝔼) ∈ E_E}, Filter.inter_mem hO hE_nhds, ?_⟩
      intro y₁ hy₁ y₂ hy₂ heq
      obtain ⟨_, ⟨q₁, hq₁, rfl⟩, hQy₁⟩ := hy₁.2
      obtain ⟨_, ⟨q₂, hq₂, rfl⟩, hQy₂⟩ := hy₂.2
      have hp1 := cm1BandLogProj_exp_eq hB hq₁ hQy₁.symm
      have hp2 := cm1BandLogProj_exp_eq hB hq₂ hQy₂.symm
      exact hOinj hy₁.1 hy₂.1 (by
        change spatialGraphProjection 0 1 (regularLocusCartesian Q y₁) =
          spatialGraphProjection 0 1 (regularLocusCartesian Q y₂)
        rw [← hp1, ← hp2, heq])
    have hsm_comp : ContDiffAt ℝ ∞ (fun w' => regularLocusCartesian Q (f (Complex.exp w'))) w :=
      hsm.comp w Complex.contDiff_exp.contDiffAt
    have hslp_comp : ∀ v : ℂ,
        |fderiv ℝ (fun w' => regularLocusCartesian Q (f (Complex.exp w')) 2) w v| ≤
          s * Real.exp w.re * ‖v‖ := by
      intro v
      have hdiff_f : DifferentiableAt ℝ (fun z => regularLocusCartesian Q (f z) 2) (Complex.exp w) :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).contDiff.contDiffAt.comp _
          hsm).differentiableAt (by simp)
      have hfd_exp : HasFDerivAt Complex.exp
          (((1 : ℂ →L[ℂ] ℂ).smulRight (Complex.exp w)).restrictScalars ℝ) w :=
        (Complex.hasDerivAt_exp w).hasFDerivAt.restrictScalars ℝ
      have hfd := (hdiff_f.hasFDerivAt.comp w hfd_exp).fderiv
      have hv_eq : fderiv ℝ (fun w' => regularLocusCartesian Q (f (Complex.exp w')) 2) w v =
          fderiv ℝ (fun z => regularLocusCartesian Q (f z) 2) (Complex.exp w) (v * Complex.exp w) := by
        exact congrArg (fun L : ℂ →L[ℝ] ℝ => L v) hfd
      rw [hv_eq]
      calc |fderiv ℝ (fun z => regularLocusCartesian Q (f z) 2) (Complex.exp w) (v * Complex.exp w)|
          ≤ s * ‖v * Complex.exp w‖ := hslp (v * Complex.exp w)
        _ = s * Real.exp w.re * ‖v‖ := by rw [norm_mul, Complex.norm_exp]; ring
    exact ⟨⟨q_w, hqw, hQw, hqr_eq, hqφ_eq⟩, hlog_eq, hinj_log, hsm_comp, hslp_comp⟩

/-! ### 5. Main theorem: CM I Prop I.0.16 initial `N₁`-valued `AlmostFlatMultigraph` on `Q` -/

/-- Curvature transfer for a continuous small-slope log-polar lift on a padded rectangle. -/
private theorem cm1_log_lift_curvature_bound
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {X : M → Fin 3 → ℝ}
    (regX : ∀ p : M, RegularImmersionChart X (chartAt ℂ p))
    (minimalX : ∀ p : M, coordinateMeanCurvature (X ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p) = 0)
    {Ψ : ℂ → M} {u_Γ : ℂ → ℝ} {r₁ r₂ α ε_Γ : ℝ} {N₁ : ℕ}
    (hr₁_pos : 0 < r₁) (hr₁₂ : r₁ < r₂) (hε_Γ : 0 < ε_Γ)
    (hΨ_cont : ContinuousOn Ψ {w | Real.log (r₁ / 2) ≤ w.re ∧ w.re ≤ Real.log (2 * r₂) ∧
      α - Real.pi / 2 ≤ w.im ∧ w.im ≤ α + 2 * Real.pi * N₁ + Real.pi / 2})
    (hΨ_graph : ∀ w : ℂ, Real.log (r₁ / 2) < w.re → w.re < Real.log (2 * r₂) →
      α - Real.pi / 2 < w.im → w.im < α + 2 * Real.pi * N₁ + Real.pi / 2 →
      X (Ψ w) = logarithmicGraph u_Γ w)
    (hΨ_sm : ∀ w : ℂ, Real.log (r₁ / 2) < w.re → w.re < Real.log (2 * r₂) →
      α - Real.pi / 2 < w.im → w.im < α + 2 * Real.pi * N₁ + Real.pi / 2 →
      ContDiffAt ℝ ∞ (fun w' => X (Ψ w')) w ∧ ContDiffAt ℝ ∞ u_Γ w ∧
      ∀ v : ℂ, |fderiv ℝ u_Γ w v| ≤ cm1PropI016Slope ε_Γ * Real.exp w.re * ‖v‖)
    {w₀ : ℂ} (hw₀ : w₀ ∈ almostFlatLogRegion r₁ r₂ α N₁) :
    Real.sqrt 2 * surfaceCurvatureScale X (Ψ w₀) * Real.exp w₀.re ≤ ε_Γ := by
  let s : ℝ := cm1PropI016Slope ε_Γ
  have hs_pos : 0 < s := cm1PropI016Slope_pos hε_Γ
  let K : Set ℂ := {w | Real.log (r₁ / 2) ≤ w.re ∧ w.re ≤ Real.log (2 * r₂) ∧
    α - Real.pi / 2 ≤ w.im ∧ w.im ≤ α + 2 * Real.pi * N₁ + Real.pi / 2}
  let K_int : Set ℂ := {w | Real.log (r₁ / 2) < w.re ∧ w.re < Real.log (2 * r₂) ∧
    α - Real.pi / 2 < w.im ∧ w.im < α + 2 * Real.pi * N₁ + Real.pi / 2}
  have hKint_open : IsOpen K_int :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt Complex.continuous_re continuous_const).inter
        ((isOpen_lt continuous_const Complex.continuous_im).inter
          (isOpen_lt Complex.continuous_im continuous_const)))
  have hKint_sub : K_int ⊆ K := fun w hw => ⟨hw.1.le, hw.2.1.le, hw.2.2.1.le, hw.2.2.2.le⟩
  set z₀ : ℂ := Complex.exp w₀
  set ρ₀ : ℝ := Real.exp w₀.re
  have hρ₀_eq : ‖z₀‖ = ρ₀ := Complex.norm_exp w₀
  have hρ₀_pos : 0 < ρ₀ := Real.exp_pos w₀.re
  have hρ₀_lo : r₁ < ρ₀ := by
    have := Real.exp_lt_exp.mpr hw₀.1; rwa [Real.exp_log hr₁_pos] at this
  have hρ₀_hi : ρ₀ < r₂ := by
    have := Real.exp_lt_exp.mpr hw₀.2.1; rwa [Real.exp_log (hr₁_pos.trans hr₁₂)] at this
  let w_loc : ℂ → ℂ := fun z => w₀ + Complex.log (z / z₀)
  have hwloc_props : ∀ z ∈ ball z₀ (ρ₀ / 4),
      z / z₀ ∈ Complex.slitPlane ∧
      w_loc z ∈ K_int ∧
      Complex.exp (w_loc z) = z ∧
      ContDiffAt ℝ ∞ w_loc z ∧
      HasDerivAt w_loc z⁻¹ z := by
    intro z hz
    set ζ : ℂ := z / z₀
    have hz₀_ne : z₀ ≠ 0 := Complex.exp_ne_zero w₀
    have hζ_sub : ‖ζ - 1‖ < 1 / 4 := by
      have h1 : ζ - 1 = (z - z₀) / z₀ := by dsimp only [ζ]; field_simp [hz₀_ne]
      rw [h1, norm_div, hρ₀_eq]
      have hdz : ‖z - z₀‖ < ρ₀ / 4 := by simpa [mem_ball, dist_eq_norm] using hz
      exact (div_lt_iff₀ hρ₀_pos).mpr (by linarith only [hdz])
    have hζ_re : 3 / 4 < ζ.re := by
      have h1 : |ζ.re - 1| ≤ ‖ζ - 1‖ := by
        have := Complex.abs_re_le_norm (ζ - 1); simpa using this
      linarith only [(abs_lt.mp (h1.trans_lt hζ_sub)).1]
    have hζ_slit : ζ ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith only [hζ_re]))
    have hζ_ne : ζ ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hζ_re; linarith
    have hζ_norm_lo : 3 / 4 < ‖ζ‖ := hζ_re.trans_le (Complex.re_le_norm ζ)
    have hζ_norm_hi : ‖ζ‖ < 5 / 4 := by
      have h2 : ‖ζ‖ ≤ ‖ζ - 1‖ + 1 := by
        have : ζ = (ζ - 1) + 1 := by ring
        calc ‖ζ‖ = ‖(ζ - 1) + 1‖ := by rw [← this]
          _ ≤ ‖ζ - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
          _ = ‖ζ - 1‖ + 1 := by simp
      linarith only [h2, hζ_sub]
    have hexp_wloc : Complex.exp (w_loc z) = z := by
      dsimp only [w_loc]
      rw [Complex.exp_add, Complex.exp_log hζ_ne]
      change z₀ * (z / z₀) = z
      exact mul_div_cancel₀ z hz₀_ne
    have hre_wloc : Real.exp (w_loc z).re = ρ₀ * ‖ζ‖ := by
      rw [← Complex.norm_exp, hexp_wloc]
      have hz_eq : z = z₀ * ζ := (mul_div_cancel₀ z hz₀_ne).symm
      rw [hz_eq, norm_mul, hρ₀_eq]
    have hwloc_Kint : w_loc z ∈ K_int := by
      have hre1 : Real.log (r₁ / 2) < (w_loc z).re := by
        rw [← Real.exp_lt_exp, Real.exp_log (by positivity), hre_wloc]
        nlinarith only [hρ₀_lo, hζ_norm_lo, hρ₀_pos]
      have hre2 : (w_loc z).re < Real.log (2 * r₂) := by
        rw [← Real.exp_lt_exp, Real.exp_log (by linarith), hre_wloc]
        nlinarith only [hρ₀_hi, hζ_norm_hi, hρ₀_pos]
      have harg := cm1_abs_arg_lt_pi_div_two_of_re_pos (by linarith only [hζ_re])
      have him_eq : (w_loc z).im = w₀.im + Complex.arg ζ := by
        dsimp only [w_loc]; rw [Complex.add_im, Complex.log_im]
      have ha := abs_lt.mp harg
      exact ⟨hre1, hre2, by rw [him_eq]; linarith only [hw₀.2.2.1, ha.1],
        by rw [him_eq]; linarith only [hw₀.2.2.2, ha.2]⟩
    have hlog_sm : ContDiffAt ℝ ∞ Complex.log ζ := by
      have heq : Complex.log = fun u : ℂ => (Real.log ‖u‖ : ℂ) + (Complex.arg u : ℂ) * I := by
        funext u; apply Complex.ext <;> simp [Complex.log_re, Complex.log_im]
      rw [heq]
      have hre_sm : ContDiffAt ℝ ∞ (fun u : ℂ => (Real.log ‖u‖ : ℂ)) ζ :=
        Complex.ofRealCLM.contDiff.contDiffAt.comp _
          ((Real.contDiffAt_log.mpr (norm_ne_zero_iff.mpr hζ_ne)).comp ζ (contDiffAt_id.norm ℝ hζ_ne))
      have him_sm : ContDiffAt ℝ ∞ (fun u : ℂ => (Complex.arg u : ℂ) * I) ζ :=
        (Complex.ofRealCLM.contDiff.contDiffAt.comp _ (otherHalf_arg_contDiffAt_slitPlane hζ_slit)).mul
          contDiffAt_const
      exact hre_sm.add him_sm
    have hwloc_sm : ContDiffAt ℝ ∞ w_loc z :=
      contDiffAt_const.add (hlog_sm.comp z (contDiffAt_id.div_const z₀))
    have hwloc_deriv : HasDerivAt w_loc z⁻¹ z := by
      have hdiv : HasDerivAt (fun t : ℂ => t / z₀) z₀⁻¹ z := by
        simpa only [one_div] using (hasDerivAt_id' z).div_const z₀
      have hcomp := (Complex.hasDerivAt_log hζ_slit).comp z hdiv
      have hz_ne : z ≠ 0 := fun h0 => hζ_ne (by dsimp only [ζ]; rw [h0, zero_div])
      have hinv : ζ⁻¹ * z₀⁻¹ = z⁻¹ := by
        dsimp only [ζ]; field_simp [hz₀_ne, hz_ne]
      rw [hinv] at hcomp
      exact hcomp.const_add w₀
    exact ⟨hζ_slit, hwloc_Kint, hexp_wloc, hwloc_sm, hwloc_deriv⟩
  let φ_loc : ℂ → M := Ψ ∘ w_loc
  let U_loc : ℂ → ℝ := fun z => X (φ_loc z) 2
  have hφ_cont : ∀ z ∈ ball z₀ (ρ₀ / 4), ContinuousAt φ_loc z := fun z hz => by
    have h1 := hwloc_props z hz
    exact (hΨ_cont.continuousAt (Filter.mem_of_superset (hKint_open.mem_nhds h1.2.1) hKint_sub)).comp
      h1.2.2.2.1.continuousAt
  have hφ_sm : ∀ z ∈ ball z₀ (ρ₀ / 4), ContDiffAt ℝ ∞ (fun z' => X (φ_loc z')) z := fun z hz => by
    have h1 := hwloc_props z hz
    have hw := h1.2.1
    exact (hΨ_sm (w_loc z) hw.1 hw.2.1 hw.2.2.1 hw.2.2.2).1.comp z h1.2.2.2.1
  have hφ_proj : ∀ z ∈ ball z₀ (ρ₀ / 4), spatialGraphProjection 0 1 (X (φ_loc z)) = z := fun z hz => by
    have h1 := hwloc_props z hz
    have hw := h1.2.1
    have hgraph := hΨ_graph (w_loc z) hw.1 hw.2.1 hw.2.2.1 hw.2.2.2
    change spatialGraphProjection 0 1 (X (Ψ (w_loc z))) = z
    rw [hgraph]
    have : spatialGraphProjection 0 1 (logarithmicGraph u_Γ (w_loc z)) = Complex.exp (w_loc z) := by
      apply Complex.ext <;> simp [spatialGraphProjection, logarithmicGraph]
    rw [this, h1.2.2.1]
  have hgraphs := section_height_minimal_graph regX minimalX isOpen_ball hφ_cont hφ_sm hφ_proj
  have hU_slope : ∀ z ∈ ball z₀ (ρ₀ / 4), ‖utsMgGrad U_loc z‖ ≤ s := by
    intro z hz
    have h1 := hwloc_props z hz
    have hw := h1.2.1
    have hdir_le : ∀ v : ℂ, |fderiv ℝ U_loc z v| ≤ s * ‖v‖ := by
      intro v
      have hU_eq : U_loc =ᶠ[𝓝 z] fun z' => u_Γ (w_loc z') := by
        filter_upwards [isOpen_ball.mem_nhds hz] with z' hz'
        have hw' := (hwloc_props z' hz').2.1
        change X (Ψ (w_loc z')) 2 = u_Γ (w_loc z')
        rw [hΨ_graph (w_loc z') hw'.1 hw'.2.1 hw'.2.2.1 hw'.2.2.2]; rfl
      have hdiff_u : DifferentiableAt ℝ u_Γ (w_loc z) :=
        (hΨ_sm (w_loc z) hw.1 hw.2.1 hw.2.2.1 hw.2.2.2).2.1.differentiableAt (by simp)
      have hfd_wloc : HasFDerivAt w_loc
          (((1 : ℂ →L[ℂ] ℂ).smulRight z⁻¹).restrictScalars ℝ) z :=
        h1.2.2.2.2.hasFDerivAt.restrictScalars ℝ
      have hfd : fderiv ℝ U_loc z =
          (fderiv ℝ u_Γ (w_loc z)).comp (((1 : ℂ →L[ℂ] ℂ).smulRight z⁻¹).restrictScalars ℝ) := by
        rw [hU_eq.fderiv_eq]
        exact (hdiff_u.hasFDerivAt.comp z hfd_wloc).fderiv
      have hv_eq : fderiv ℝ U_loc z v = fderiv ℝ u_Γ (w_loc z) (v * z⁻¹) := by
        rw [hfd]; rfl
      rw [hv_eq]
      have hbound := (hΨ_sm (w_loc z) hw.1 hw.2.1 hw.2.2.1 hw.2.2.2).2.2 (v * z⁻¹)
      have hnorm_z : ‖z‖ = Real.exp (w_loc z).re := by
        conv_lhs => rw [← h1.2.2.1]
        exact Complex.norm_exp (w_loc z)
      have hz_ne : ‖z‖ ≠ 0 := by rw [hnorm_z]; exact (Real.exp_pos _).ne'
      calc |fderiv ℝ u_Γ (w_loc z) (v * z⁻¹)|
          ≤ s * Real.exp (w_loc z).re * ‖v * z⁻¹‖ := hbound
        _ = s * ‖z‖ * (‖v‖ * ‖z‖⁻¹) := by rw [← hnorm_z, norm_mul, norm_inv]
        _ = s * ‖v‖ := by field_simp [hz_ne]
    let d : ℂ := utsMgGrad U_loc z
    have hd_sq : ‖d‖ ^ 2 = fderiv ℝ U_loc z 1 ^ 2 + fderiv ℝ U_loc z I ^ 2 := by
      rw [uts_mg_grad_norm_sq]
    have hd_val : fderiv ℝ U_loc z d = ‖d‖ ^ 2 := by
      rw [real_linear_complex_expansion (fderiv ℝ U_loc z) d, hd_sq]
      dsimp only [d, utsMgGrad]; simp only [smul_eq_mul]; ring
    have hle := hdir_le d
    rw [hd_val, abs_of_nonneg (sq_nonneg _)] at hle
    by_cases hd0 : ‖d‖ = 0
    · rw [hd0]; exact hs_pos.le
    · have hdpos : 0 < ‖d‖ := lt_of_le_of_ne (norm_nonneg d) (Ne.symm hd0)
      nlinarith only [hle, hdpos]
  have hcurv_U := cm1_small_slope_curvature_bound (u := U_loc) (a := z₀) (R := ρ₀ / 4) (ε := s)
    (by positivity) ((cm1PropI016Slope_le_quarter ε_Γ).trans (by norm_num))
    (fun z hz => (hgraphs z hz).2.1) (fun z hz => (hgraphs z hz).2.2) hU_slope
  have hwloc_z0 : w_loc z₀ = w₀ := by
    dsimp only [w_loc]
    rw [div_self (Complex.exp_ne_zero w₀), Complex.log_one, add_zero]
  have hφ_z0 : φ_loc z₀ = Ψ w₀ := by change Ψ (w_loc z₀) = Ψ w₀; rw [hwloc_z0]
  have hcurv_eq : chartCurvatureScale (euclideanGraph U_loc) z₀ =
      surfaceCurvatureScale X (Ψ w₀) := by
    have hball_z0 : z₀ ∈ ball z₀ (ρ₀ / 4) := mem_ball_self (by positivity : 0 < ρ₀ / 4)
    have hgerm : X ∘ φ_loc =ᶠ[𝓝 z₀] euclideanGraph U_loc := by
      filter_upwards [isOpen_ball.mem_nhds hball_z0] with z hz
      exact (hgraphs z hz).1
    have hreg_eucl : ∀ z ∈ ball z₀ (ρ₀ / 4),
        ContDiffAt ℝ ∞ (euclideanGraph U_loc) z ∧ Injective (fderiv ℝ (euclideanGraph U_loc) z) :=
      fun z hz => ⟨euclideanGraph_contDiffAt (hgraphs z hz).2.1,
        euclideanGraph_immersion ((hgraphs z hz).2.1.differentiableAt (by simp))⟩
    have hreg_par : ∀ z ∈ ball z₀ (ρ₀ / 4),
        ContDiffAt ℝ ∞ (X ∘ φ_loc) z ∧ Injective (fderiv ℝ (X ∘ φ_loc) z) := fun z hz => by
      have hgerm_z : X ∘ φ_loc =ᶠ[𝓝 z] euclideanGraph U_loc := by
        filter_upwards [isOpen_ball.mem_nhds hz] with z' hz'
        exact (hgraphs z' hz').1
      exact ⟨(hreg_eucl z hz).1.congr_of_eventuallyEq hgerm_z,
        by rw [hgerm_z.fderiv_eq]; exact (hreg_eucl z hz).2⟩
    have hpar := continuous_minimal_parameter_curvature_scale regX minimalX isOpen_ball
      hball_z0 (hφ_cont z₀ hball_z0) hreg_par
    have hmin_eucl : coordinateMeanCurvature (euclideanGraph U_loc) z₀ = 0 :=
      (euclideanGraph_zero_mean_curvature_iff ((hgraphs z₀ hball_z0).2.1.of_le (by norm_num))).mpr
        (hgraphs z₀ hball_z0).2.2
    have hmin_par : coordinateMeanCurvature (X ∘ φ_loc) z₀ = 0 := by
      rwa [coordinateMeanCurvature_congr hgerm]
    rw [← hφ_z0, ← hpar]
    exact local_minimal_curvature_scale_of_change (X := euclideanGraph U_loc) (Y := X ∘ φ_loc)
      (k := id) isOpen_ball isOpen_ball hreg_eucl hreg_par hball_z0 hball_z0 hmin_eucl hmin_par
      hgerm.symm contDiffAt_id
  rw [← hcurv_eq]
  have hcurv_mul : chartCurvatureScale (euclideanGraph U_loc) z₀ * ρ₀ ≤ 2048 * s := by
    have h1 : 512 * s / (ρ₀ / 4) * ρ₀ = 2048 * s := by field_simp [hρ₀_pos.ne']; ring
    calc chartCurvatureScale (euclideanGraph U_loc) z₀ * ρ₀
        ≤ 512 * s / (ρ₀ / 4) * ρ₀ := mul_le_mul_of_nonneg_right hcurv_U hρ₀_pos.le
      _ = 2048 * s := h1
  have hsq2_le : Real.sqrt 2 * 2048 ≤ 3000 := by
    have hsq : (Real.sqrt 2 * 2048) ^ 2 ≤ 3000 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith only [hsq, Real.sqrt_nonneg 2]
  have h3000s : 3000 * s ≤ ε_Γ := by
    have := cm1PropI016Slope_le_div ε_Γ; linarith only [this]
  calc Real.sqrt 2 * chartCurvatureScale (euclideanGraph U_loc) z₀ * ρ₀
      = Real.sqrt 2 * (chartCurvatureScale (euclideanGraph U_loc) z₀ * ρ₀) := by ring
    _ ≤ Real.sqrt 2 * (2048 * s) := mul_le_mul_of_nonneg_left hcurv_mul (Real.sqrt_nonneg 2)
    _ = (Real.sqrt 2 * 2048) * s := by ring
    _ ≤ 3000 * s := mul_le_mul_of_nonneg_right hsq2_le hs_pos.le
    _ ≤ ε_Γ := h3000s

/-- **CM I Prop I.0.16 initial `N₁`-valued `AlmostFlatMultigraph` on an F6 Morrey disk `Q`.**
Given an unconditionally immersed F6 Morrey disk `Q` avoiding an `OtherHalfBand` wall `Σ_u`
with small gradient `ε_g ≤ cm1PropI016WallGradMax ε_Γ`, a boundary loop `γU` avoiding the padded
channel box, and a single interior hit point `c*` in the channel, produces an injective
horizontal `N₁`-valued `AlmostFlatMultigraph` `(Ψ, u_Γ)` on `barrierRegularLocus Q` over
`(r₁, r₂) × (α, α + 2π N₁)` with gradient `≤ ε_Γ`, curvature `√2 κ r ≤ ε_Γ`, passing through `c*`,
and strictly sandwiched between consecutive sheets of `Σ_u`. -/
theorem cm1_prop_I016_initial_multigraph
    {δb : 𝔼 → ℝ} (hδ : ContMDiff 𝓘(ℝ, 𝔼) 𝓘(ℝ, ℝ) ∞ δb)
    (U : TopologicalSpace.Opens 𝔼) (hU : ∀ x, x ∈ U ↔ 0 < δb x)
    (flat : ∃ C ρ : ℝ, 0 < ρ ∧ ∀ x : 𝔼, δb x = 1 → ∀ w : 𝔼, ‖w‖ ≤ ρ → 1 - C * ‖w‖ ^ 4 ≤ δb (x + w))
    {γU : freeLoop U} (hγ : IsSmoothEmbeddedLoop (E := 𝔼) γU)
    {q : C(closedDisk, U)}
    (hq : IsMorreyDisk (canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼)) hδ U hU) γU q)
    {Q : ℂ → U} (hQ : SmoothDiskExtension (E := 𝔼) q Q)
    (core : ∀ z ∈ closedBall (0 : ℂ) 1, δb (Q z) = 1)
    (harmonic : ∀ z ∈ ball (0 : ℂ) 1, HarmonicAt (fun w => (Q w : 𝔼)) z)
    (hReg : (barrierRegularLocus Q : Set ℂ) = ball (0 : ℂ) 1)
    {r_in r_out φ_a φ_b : ℝ} {u : ℝ × ℝ → ℝ} {u_log : ℂ → ℝ} {ε_g ε_Γ : ℝ}
    (hB : OtherHalfBand r_in r_out φ_a φ_b u)
    (hε_Γ : 0 < ε_Γ) (hε_g_pos : 0 < ε_g) (hε_g_le : ε_g ≤ cm1PropI016WallGradMax ε_Γ)
    (hu_eq : ∀ ρ ∈ Ioo r_in r_out, ∀ φ ∈ Ioo φ_a (φ_b + 2 * Real.pi),
      u (ρ, φ) = u_log ⟨Real.log ρ, φ⟩)
    (hu_sm : ∀ w : ℂ, Real.log r_in < w.re → w.re < Real.log r_out →
      φ_a < w.im → w.im < φ_b + 2 * Real.pi → ContDiffAt ℝ ∞ u_log w)
    (hu_grad : ∀ w : ℂ, Real.log r_in < w.re → w.re < Real.log r_out →
      φ_a < w.im → w.im < φ_b + 2 * Real.pi →
      fderiv ℝ u_log w 1 ^ 2 + fderiv ℝ u_log w I ^ 2 ≤ ε_g ^ 2 * Real.exp (2 * w.re))
    (avoidU : ∀ z ∈ ball (0 : ℂ) 1,
      ∀ x ∈ Icc r_in r_out ×ˢ Icc φ_a (φ_b + 2 * Real.pi),
        (Q z : 𝔼) ≠ coordinateToEuclidean (otherHalfBandMap (x.1, x.2, u x)))
    {r₁ r₂ α : ℝ} {N₁ : ℕ} (hr₁_pos : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (hpad_rlo : r_in < r₁ / 3) (hpad_rhi : 8 * r₂ / 3 < r_out)
    (hpad_φlo : φ_a < α - Real.pi) (hpad_φhi : α + 2 * Real.pi * N₁ + Real.pi < φ_b)
    (hγ_avoid : ∀ θ : loopCircle,
      (γU θ : 𝔼) ∉ cm1BandClosedBoxE (r₁ / 3) (8 * r₂ / 3)
        (α - Real.pi) (α + 2 * Real.pi * N₁ + Real.pi) u)
    {cstar : barrierRegularLocus Q} {q_star : ℝ × ℝ × ℝ}
    (hqstar_mem : q_star ∈ otherHalfBandCoordSet r_in r_out φ_a φ_b u)
    (hqstar_eq : (Q cstar : 𝔼) = coordinateToEuclidean (otherHalfBandMap q_star))
    (hqstar_r : q_star.1 ∈ Icc (r₁ / 2) (2 * r₂))
    (hqstar_φ : q_star.2.1 ∈ Icc (α - Real.pi / 2) (α + 2 * Real.pi * N₁ + Real.pi / 2)) :
    ∃ (Ψ : ℂ → barrierRegularLocus Q) (u_Γ : ℂ → ℝ),
      AlmostFlatMultigraph (regularLocusCartesian Q)
        (surfaceCurvatureScale (regularLocusCartesian Q))
        (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ u_Γ r₁ r₂ α N₁ ε_Γ ∧
      InjOn (regularLocusCartesian Q ∘ Ψ) (almostFlatLogRegion r₁ r₂ α N₁) ∧
      InjOn Ψ (almostFlatLogRegion r₁ r₂ α N₁) ∧
      Ψ ⟨Real.log q_star.1, q_star.2.1⟩ = cstar ∧
      ∀ w ∈ almostFlatLogRegion r₁ r₂ α N₁,
        u (Real.exp w.re, w.im + 2 * Real.pi) < u_Γ w ∧ u_Γ w < u (Real.exp w.re, w.im) := by
  let N := barrierRegularLocus Q
  let s : ℝ := cm1PropI016Slope ε_Γ
  let r_log : ℝ := cm1PropI016LogRadius ε_Γ
  have hs_pos : 0 < s := cm1PropI016Slope_pos hε_Γ
  have hrlog_pos : 0 < r_log := cm1PropI016LogRadius_pos hε_Γ
  -- Padded convex bounded log-polar rectangle `K`.
  let K : Set ℂ := {w | Real.log (r₁ / 2) ≤ w.re ∧ w.re ≤ Real.log (2 * r₂) ∧
    α - Real.pi / 2 ≤ w.im ∧ w.im ≤ α + 2 * Real.pi * N₁ + Real.pi / 2}
  have hK_conv : Convex ℝ K := by
    intro a ha b hb t₁ t₂ ht₁ ht₂ hsum
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Complex.add_re, Complex.add_im, Complex.real_smul,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    · calc Real.log (r₁ / 2) = (t₁ + t₂) * Real.log (r₁ / 2) := by rw [hsum, one_mul]
        _ = t₁ * Real.log (r₁ / 2) + t₂ * Real.log (r₁ / 2) := add_mul _ _ _
        _ ≤ t₁ * a.re + t₂ * b.re := add_le_add (mul_le_mul_of_nonneg_left ha.1 ht₁) (mul_le_mul_of_nonneg_left hb.1 ht₂)
    · calc t₁ * a.re + t₂ * b.re ≤ t₁ * Real.log (2 * r₂) + t₂ * Real.log (2 * r₂) :=
            add_le_add (mul_le_mul_of_nonneg_left ha.2.1 ht₁) (mul_le_mul_of_nonneg_left hb.2.1 ht₂)
        _ = (t₁ + t₂) * Real.log (2 * r₂) := (add_mul _ _ _).symm
        _ = Real.log (2 * r₂) := by rw [hsum, one_mul]
    · calc α - Real.pi / 2 = (t₁ + t₂) * (α - Real.pi / 2) := by rw [hsum, one_mul]
        _ = t₁ * (α - Real.pi / 2) + t₂ * (α - Real.pi / 2) := add_mul _ _ _
        _ ≤ t₁ * a.im + t₂ * b.im := add_le_add (mul_le_mul_of_nonneg_left ha.2.2.1 ht₁) (mul_le_mul_of_nonneg_left hb.2.2.1 ht₂)
    · calc t₁ * a.im + t₂ * b.im ≤ t₁ * (α + 2 * Real.pi * N₁ + Real.pi / 2) + t₂ * (α + 2 * Real.pi * N₁ + Real.pi / 2) :=
            add_le_add (mul_le_mul_of_nonneg_left ha.2.2.2 ht₁) (mul_le_mul_of_nonneg_left hb.2.2.2 ht₂)
        _ = (t₁ + t₂) * (α + 2 * Real.pi * N₁ + Real.pi / 2) := (add_mul _ _ _).symm
        _ = α + 2 * Real.pi * N₁ + Real.pi / 2 := by rw [hsum, one_mul]
  have hK_bdd : Bornology.IsBounded K := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
    refine ⟨max |Real.log (r₁ / 2)| |Real.log (2 * r₂)| +
      max |α - Real.pi / 2| |α + 2 * Real.pi * N₁ + Real.pi / 2|, fun w hw => ?_⟩
    rw [mem_closedBall, dist_zero_right]
    have hre : |w.re| ≤ max |Real.log (r₁ / 2)| |Real.log (2 * r₂)| :=
      abs_le.mpr ⟨by linarith [neg_abs_le (Real.log (r₁ / 2)), le_max_left |Real.log (r₁ / 2)| |Real.log (2 * r₂)|, hw.1],
        by linarith [le_abs_self (Real.log (2 * r₂)), le_max_right |Real.log (r₁ / 2)| |Real.log (2 * r₂)|, hw.2.1]⟩
    have him : |w.im| ≤ max |α - Real.pi / 2| |α + 2 * Real.pi * N₁ + Real.pi / 2| :=
      abs_le.mpr ⟨by linarith [neg_abs_le (α - Real.pi / 2), le_max_left |α - Real.pi / 2| |α + 2 * Real.pi * N₁ + Real.pi / 2|, hw.2.2.1],
        by linarith [le_abs_self (α + 2 * Real.pi * N₁ + Real.pi / 2), le_max_right |α - Real.pi / 2| |α + 2 * Real.pi * N₁ + Real.pi / 2|, hw.2.2.2]⟩
    calc ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
      _ ≤ _ := add_le_add hre him
  let k₀ : ℂ := ⟨Real.log q_star.1, q_star.2.1⟩
  have hk₀ : k₀ ∈ K :=
    ⟨(Real.log_le_log (by positivity) hqstar_r.1),
      (Real.log_le_log (by linarith [hqstar_r.1]) hqstar_r.2), hqstar_φ.1, hqstar_φ.2⟩
  -- `Good x` means `x` lies in `otherHalfBandSpace` with log-polar coordinate in `K`.
  let Good : N → Prop := fun x =>
    ∃ q_x ∈ otherHalfBandCoordSet r_in r_out φ_a φ_b u,
      (Q x : 𝔼) = coordinateToEuclidean (otherHalfBandMap q_x) ∧
      (⟨Real.log q_x.1, q_x.2.1⟩ : ℂ) ∈ K
  have hGood_start : cm1BandLogProj hB cstar = k₀ := cm1BandLogProj_of_band hB hqstar_mem hqstar_eq
  have hGood₀ : Good cstar := ⟨q_star, hqstar_mem, hqstar_eq, hk₀⟩
  -- Local section selector for every `Good x`.
  have hsec_ex : ∀ x : N, ∃ σ_x : ℂ → N, Good x →
      σ_x (cm1BandLogProj hB x) = x ∧
      ContinuousOn σ_x (ball (cm1BandLogProj hB x) r_log) ∧
      ∀ w ∈ ball (cm1BandLogProj hB x) r_log,
        (∃ q_w ∈ otherHalfBandCoordSet r_in r_out φ_a φ_b u,
          (Q (σ_x w) : 𝔼) = coordinateToEuclidean (otherHalfBandMap q_w) ∧
          q_w.1 = Real.exp w.re ∧ q_w.2.1 = w.im) ∧
        cm1BandLogProj hB (σ_x w) = w ∧
        LocallyInjectiveAt (cm1BandLogProj hB) (σ_x w) ∧
        ContDiffAt ℝ ∞ (fun w' => regularLocusCartesian Q (σ_x w')) w ∧
        (∀ v : ℂ, |fderiv ℝ (fun w' => regularLocusCartesian Q (σ_x w') 2) w v| ≤
          s * Real.exp w.re * ‖v‖) := by
    intro x
    by_cases hx : Good x
    · obtain ⟨q_x, hqx, hQx, hqxK⟩ := hx
      have hqx_r1 : r₁ / 2 ≤ q_x.1 := by
        have := Real.exp_le_exp.mpr hqxK.1
        rwa [Real.exp_log (by positivity), Real.exp_log (hB.r_in_pos.trans hqx.1.1)] at this
      have hqx_r2 : q_x.1 ≤ 2 * r₂ := by
        have := Real.exp_le_exp.mpr hqxK.2.1
        rwa [Real.exp_log (hB.r_in_pos.trans hqx.1.1), Real.exp_log (by linarith)] at this
      have hγ_loc : ∀ θ : loopCircle,
          (γU θ : 𝔼) ∉ cm1BandClosedBoxE (2 * q_x.1 / 3) (4 * q_x.1 / 3)
            (q_x.2.1 - Real.pi / 2) (q_x.2.1 + Real.pi / 2) u := by
        intro θ ⟨q_b, hqb, hEq⟩
        exact hγ_avoid θ ⟨q_b, ⟨⟨by linarith [hqb.1.1], by linarith [hqb.1.2]⟩,
          ⟨by linarith [hqb.2.1.1, hqxK.2.2.1], by linarith [hqb.2.1.2, hqxK.2.2.2]⟩,
          hqb.2.2.1, hqb.2.2.2⟩, hEq⟩
      obtain ⟨σ_x, hσ_c, hσ_cont, hσ_ball⟩ :=
        cm1_band_local_log_section hδ U hU flat hγ hq hQ core harmonic hReg hB
          hε_Γ hε_g_pos hε_g_le hu_eq hu_sm hu_grad avoidU x hqx hQx
          (by linarith) (by linarith) (by linarith [hqxK.2.2.1]) (by linarith [hqxK.2.2.2]) hγ_loc
      refine ⟨σ_x, fun _ => ?_⟩
      rw [cm1BandLogProj_of_band hB hqx hQx]
      exact ⟨hσ_c, hσ_cont, hσ_ball⟩
    · exact ⟨fun _ => x, fun h => absurd h hx⟩
  choose σ hσ using hsec_ex
  -- Exhaust `K` via `convex_exhaustion_lift`.
  obtain ⟨Ψ, hΨ_cont, hΨ_K, hΨ_start⟩ :=
    convex_exhaustion_lift hK_conv hK_bdd hk₀ hGood_start
      (s := r_log / 2) (r := r_log) (by positivity) (by linarith) Good hGood₀ σ
      (fun x hx => (hσ x hx).1)
      (fun x hx => (hσ x hx).2.1)
      (fun x hx w hw => ((hσ x hx).2.2 w hw).2.1)
      (fun x hx w hw => ((hσ x hx).2.2 w hw).2.2.1)
      (fun n ψ _ hliftψ hgoodA _ hgerm w hw => by
        have hmem_th : w ∈ thickening r_log (K ∩ closedBall k₀ (n * (r_log / 2))) :=
          convex_ball_step_subset_thickening hK_conv hk₀ (by positivity) hrlog_pos (by linarith) hw
        obtain ⟨u₀, hu₀, hdist, hfev⟩ := hgerm w hmem_th
        have hψw : ψ w = σ (ψ u₀) w := hfev.self_of_nhds
        have hgu₀ : Good (ψ u₀) := hgoodA u₀ hu₀
        have hπu₀ : cm1BandLogProj hB (ψ u₀) = u₀ :=
          hliftψ u₀ (self_subset_thickening hrlog_pos _ hu₀)
        rw [hψw]
        obtain ⟨⟨q_w, hqw, hQw, hqr, hqφ⟩, _⟩ := (hσ (ψ u₀) hgu₀).2.2 w (by
          rw [hπu₀, mem_ball]; exact hdist)
        refine ⟨q_w, hqw, hQw, ?_⟩
        rw [hqr, hqφ, Real.log_exp]
        exact hw.1)
  let u_Γ : ℂ → ℝ := fun w => regularLocusCartesian Q (Ψ w) 2
  -- Extract band coordinates, `logarithmicGraph` formula, and strict sheet sandwich on `K`.
  have hΨ_band : ∀ w ∈ K,
      (Real.exp w.re, w.im, u_Γ w) ∈ otherHalfBandCoordSet r_in r_out φ_a φ_b u ∧
      regularLocusCartesian Q (Ψ w) = logarithmicGraph u_Γ w := by
    intro w hw
    obtain ⟨hπw, ⟨q_w, hqw, hQw, _⟩⟩ := hΨ_K w hw
    have hlog_eq : (⟨Real.log q_w.1, q_w.2.1⟩ : ℂ) = w :=
      (cm1BandLogProj_of_band hB hqw hQw).symm.trans hπw
    have hre_eq : Real.log q_w.1 = w.re := congrArg Complex.re hlog_eq
    have him_eq : q_w.2.1 = w.im := congrArg Complex.im hlog_eq
    have hr_eq : q_w.1 = Real.exp w.re := by
      rw [← hre_eq, Real.exp_log (hB.r_in_pos.trans hqw.1.1)]
    have hcart : regularLocusCartesian Q (Ψ w) = otherHalfBandMap q_w := by
      change surfaceCartesianEquiv (Q (Ψ w) : 𝔼) = _
      rw [hQw]; exact surfaceCartesian_toEuclidean _
    have ht_eq : q_w.2.2 = u_Γ w := by
      dsimp only [u_Γ]; rw [hcart]; rfl
    have hq_eq : q_w = (Real.exp w.re, w.im, u_Γ w) := Prod.ext hr_eq (Prod.ext him_eq ht_eq)
    refine ⟨hq_eq ▸ hqw, ?_⟩
    rw [hcart, hq_eq]
    ext i; fin_cases i
    · simp [otherHalfBandMap, logarithmicGraph, Complex.exp_re]
    · simp [otherHalfBandMap, logarithmicGraph, Complex.exp_im]
    · rfl
  -- Open interior `K_int ⊆ K` containing `almostFlatLogRegion r₁ r₂ α N₁`.
  let K_int : Set ℂ := {w | Real.log (r₁ / 2) < w.re ∧ w.re < Real.log (2 * r₂) ∧
    α - Real.pi / 2 < w.im ∧ w.im < α + 2 * Real.pi * N₁ + Real.pi / 2}
  have hKint_open : IsOpen K_int :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt Complex.continuous_re continuous_const).inter
        ((isOpen_lt continuous_const Complex.continuous_im).inter
          (isOpen_lt Complex.continuous_im continuous_const)))
  have hKint_sub : K_int ⊆ K := fun w hw => ⟨hw.1.le, hw.2.1.le, hw.2.2.1.le, hw.2.2.2.le⟩
  have hReg_sub_Kint : almostFlatLogRegion r₁ r₂ α N₁ ⊆ K_int := fun w hw =>
    ⟨(Real.log_lt_log (by positivity) (by linarith)).trans hw.1,
      hw.2.1.trans (Real.log_lt_log (by linarith) (by linarith)),
      by linarith [hw.2.2.1, Real.pi_pos],
      by linarith [hw.2.2.2, Real.pi_pos]⟩
  -- Locally around every `w ∈ K_int`, `Ψ` agrees with `σ (Ψ w)`.
  have hΨ_germ : ∀ w ∈ K_int, Ψ =ᶠ[𝓝 w] σ (Ψ w) := by
    intro w hw
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hKint_open w hw
    let r' : ℝ := min δ r_log
    have hr'_pos : 0 < r' := lt_min hδ_pos hrlog_pos
    have hball_K : ball w r' ⊆ K := (ball_subset_ball (min_le_left _ _)).trans (hδ_sub.trans hKint_sub)
    have hball_r : ball w r' ⊆ ball (cm1BandLogProj hB (Ψ w)) r_log := by
      rw [(hΨ_K w (hKint_sub hw)).1]; exact ball_subset_ball (min_le_right _ _)
    have hg := (hΨ_K w (hKint_sub hw)).2
    have hEq : EqOn (σ (Ψ w)) Ψ (ball w r') :=
      lift_eqOn_of_isPreconnected (convex_ball w r').isPreconnected
        ((hσ (Ψ w) hg).2.1.mono hball_r)
        (hΨ_cont.mono hball_K)
        (fun z hz => ((hσ (Ψ w) hg).2.2 z (hball_r hz)).2.1.trans (hΨ_K z (hball_K hz)).1.symm)
        (fun z hz => ((hσ (Ψ w) hg).2.2 z (hball_r hz)).2.2.1)
        (mem_ball_self hr'_pos)
        (by
          have hcenter := (hσ (Ψ w) hg).1
          rwa [(hΨ_K w (hKint_sub hw)).1] at hcenter)
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr'_pos)] with z hz
    exact (hEq hz).symm
  -- Smoothness and directional slope on `K_int`.
  have hΨ_sm_Kint : ∀ w ∈ K_int,
      ContDiffAt ℝ ∞ (fun w' => regularLocusCartesian Q (Ψ w')) w ∧
      ContDiffAt ℝ ∞ u_Γ w ∧
      ∀ v : ℂ, |fderiv ℝ u_Γ w v| ≤ s * Real.exp w.re * ‖v‖ := by
    intro w hw
    have hg := (hΨ_K w (hKint_sub hw)).2
    have hmem : w ∈ ball (cm1BandLogProj hB (Ψ w)) r_log := by
      rw [(hΨ_K w (hKint_sub hw)).1]; exact mem_ball_self hrlog_pos
    have hspec := (hσ (Ψ w) hg).2.2 w hmem
    have hsmX : ContDiffAt ℝ ∞ (fun w' => regularLocusCartesian Q (Ψ w')) w :=
      hspec.2.2.2.1.congr_of_eventuallyEq ((hΨ_germ w hw).fun_comp (regularLocusCartesian Q))
    have hsmU : ContDiffAt ℝ ∞ u_Γ w :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).contDiff.contDiffAt.comp w hsmX
    have hfd_eq : fderiv ℝ u_Γ w = fderiv ℝ (fun w' => regularLocusCartesian Q (σ (Ψ w) w') 2) w :=
      ((hΨ_germ w hw).fun_comp (fun y => regularLocusCartesian Q y 2)).fderiv_eq
    refine ⟨hsmX, hsmU, fun v => ?_⟩
    rw [hfd_eq]; exact hspec.2.2.2.2 v
  -- Extract regularity and minimality of `regularLocusCartesian Q` on `barrierRegularLocus Q`.
  obtain ⟨_, _, regX, minimalX, _, _⟩ :=
    canonical_domain_regular_stable_immersion hδ U hU flat hq hQ core harmonic N
      (barrierRegularLocus_inside Q) (barrierRegularLocus_regular Q)
  -- Build `AlmostFlatMultigraph`.
  have hmg : AlmostFlatMultigraph (regularLocusCartesian Q)
      (surfaceCurvatureScale (regularLocusCartesian Q))
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ u_Γ r₁ r₂ α N₁ ε_Γ := by
    refine
      { orthogonal := fun a b => rfl
        continuous := hΨ_cont.mono (hReg_sub_Kint.trans hKint_sub)
        graph := fun w hw => (hΨ_band w (hKint_sub (hReg_sub_Kint hw))).2
        smooth := fun w hw => (hΨ_sm_Kint w (hReg_sub_Kint hw)).2.1
        minimal := ?_
        gradient := ?_
        curvature := ?_ }
    · -- Minimal equation on `almostFlatLogRegion`.
      intro w hw
      have hwK := hReg_sub_Kint hw
      have hcont_at : ContinuousAt Ψ w :=
        hΨ_cont.continuousAt (Filter.mem_of_superset (hKint_open.mem_nhds hwK) hKint_sub)
      have hzero := continuous_minimal_surface_parameter regX minimalX hcont_at (hΨ_sm_Kint w hwK).1
      have hgerm_lg : regularLocusCartesian Q ∘ Ψ =ᶠ[𝓝 w] logarithmicGraph u_Γ := by
        filter_upwards [hKint_open.mem_nhds hwK] with w' hw'
        exact (hΨ_band w' (hKint_sub hw')).2
      rwa [coordinateMeanCurvature_congr hgerm_lg] at hzero
    · -- Gradient bound on `almostFlatLogRegion`.
      intro w hw
      have hslp := (hΨ_sm_Kint w (hReg_sub_Kint hw)).2.2
      let v : ℂ := ⟨fderiv ℝ u_Γ w 1, fderiv ℝ u_Γ w I⟩
      have hv_sq : ‖v‖ ^ 2 = fderiv ℝ u_Γ w 1 ^ 2 + fderiv ℝ u_Γ w I ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; dsimp only [v]; ring
      have hdir : fderiv ℝ u_Γ w v = ‖v‖ ^ 2 := by
        rw [real_linear_complex_expansion (fderiv ℝ u_Γ w) v, hv_sq]
        dsimp only [v]; simp only [smul_eq_mul]; ring
      have hv_le : ‖v‖ ≤ s * Real.exp w.re := by
        have h1 := hslp v
        rw [hdir, abs_of_nonneg (sq_nonneg _)] at h1
        by_cases hv0 : ‖v‖ = 0
        · rw [hv0]; positivity
        · have hvpos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
          nlinarith only [h1, hvpos]
      have hs_le : s ≤ ε_Γ := (cm1PropI016Slope_le_div ε_Γ).trans (by linarith only [hε_Γ])
      have hv_le' : ‖v‖ ≤ ε_Γ * Real.exp w.re :=
        hv_le.trans (mul_le_mul_of_nonneg_right hs_le (Real.exp_pos _).le)
      have hsq : ‖v‖ ^ 2 ≤ (ε_Γ * Real.exp w.re) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hv_le' 2
      rw [hv_sq, mul_pow, ← Real.exp_nat_mul] at hsq
      simpa only [Nat.cast_ofNat] using hsq
    · -- Curvature bound `√2 κ(Ψ w₀) e^{re w₀} ≤ ε_Γ` via `cm1_log_lift_curvature_bound`.
      intro w₀ hw₀
      exact cm1_log_lift_curvature_bound regX minimalX hr₁_pos hr₁₂ hε_Γ hΨ_cont
        (fun w h1 h2 h3 h4 => (hΨ_band w ⟨h1.le, h2.le, h3.le, h4.le⟩).2)
        (fun w h1 h2 h3 h4 => hΨ_sm_Kint w ⟨h1, h2, h3, h4⟩) hw₀
  -- Strict sheet ordering and injectivity.
  have hsand : ∀ w ∈ almostFlatLogRegion r₁ r₂ α N₁,
      u (Real.exp w.re, w.im + 2 * Real.pi) < u_Γ w ∧ u_Γ w < u (Real.exp w.re, w.im) := by
    intro w hw
    have hb := (hΨ_band w (hKint_sub (hReg_sub_Kint hw))).1
    exact ⟨hb.2.2.1, hb.2.2.2⟩
  have hord : ∀ w ∈ almostFlatLogRegion r₁ r₂ α N₁,
      w + logarithmicGraphStep ∈ almostFlatLogRegion r₁ r₂ α N₁ →
      u_Γ (w + logarithmicGraphStep) < u_Γ w := by
    intro w hw hw'
    have h1 := (hsand (w + logarithmicGraphStep) hw').2
    have h2 := (hsand w hw).1
    have hre : (w + logarithmicGraphStep).re = w.re := by simp [logarithmicGraphStep]
    have him : (w + logarithmicGraphStep).im = w.im + 2 * Real.pi := by simp [logarithmicGraphStep]
    rw [hre, him] at h1
    exact h1.trans h2
  obtain ⟨hinjX, hinjΨ⟩ := cm1_multigraph_injOn_of_strict_sheet_order hmg (Or.inr hord)
  exact ⟨Ψ, u_Γ, hmg, hinjX, hinjΨ, hΨ_start, hsand⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm1_band_bump_compact_ball_and_stay
#print axioms TwoAxisHelicoid.cm1_band_wall_oscillation
#print axioms TwoAxisHelicoid.cm1_band_local_log_section
#print axioms TwoAxisHelicoid.cm1_prop_I016_initial_multigraph
