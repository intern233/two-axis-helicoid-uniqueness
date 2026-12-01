import TwoAxisHelicoid.AlmostFlatSubsectorParameterMass
import TwoAxisHelicoid.QuantitativeSmallMassCurvature
import TwoAxisHelicoid.AlmostFlatSubsectorSelection

/-!
# CM I §II.1, step T6 (A6): the curvature decay (II.1.29)

CM I (II.1.29) bounds `|A|²` at a point `y` of the selected subsector by
`C ρ(y)⁻² / log Ω₁`, "by stability and the mean value inequality". Here the stability is
not needed: the quantitative Choi–Schoen estimate (`quantitative_small_mass_curvature_bound`)
is applied on a box surface `(N, h)` of the parameter strip, whose intrinsic balls are compact
(`almost_flat_parameter_box_ball`) and whose curvature mass is at most the box total curvature
(`almost_flat_parameter_mass_le`).

* `almost_flat_parameter_curvature_decay`: the box form. If the closed intrinsic `2ρ`-ball about
  `z` has room inside a closed box `[a, b] × [c, d]` of small total curvature, then
  `κ(z)² ≤ TC / (ε₀ ρ²)`.
* `almost_flat_parameter_sector_decay`: the sector form (II.1.29). On a strip with `V ≥ 0` and
  base geodesic curvature `k_g ≥ 1/(2r₁)`, a box `[a, b] × [c, d]` with `a ≤ 3t/4`, `5t/4 ≤ b`
  (`t = re z`) whose lateral sides are at base arc length `≥ r₁` from `z` gives
  `κ(z)² t² ≤ 64 TC / ε₀`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Bundle Manifold Complex Filter Metric MeasureTheory Topology
open scoped Manifold ContDiff Topology TwoAxisHelicoid.PlateauOperators ENNReal Interval
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
  DifferentialGeometry.Geometry.Measure

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

private local instance almostFlatParameterDecayMeasurable (N : TopologicalSpace.Opens ℂ) :
    MeasurableSpace N := borel N
private local instance almostFlatParameterDecayBorel (N : TopologicalSpace.Opens ℂ) :
    BorelSpace N := ⟨rfl⟩
private local instance almostFlatParameterDecayLocallyCompact (N : TopologicalSpace.Opens ℂ) :
    LocallyCompactSpace N :=
  N.isOpen.locallyCompactSpace
private local instance almostFlatParameterDecaySigmaCompact (N : TopologicalSpace.Opens ℂ) :
    SigmaCompactSpace N := by infer_instance

/-- **(II.1.29), box form (A6).** Let `N = (a', b') × (c', d') ⊆ W` carry the strip metric and
let `G` be a nondecreasing `C¹` lateral comparison function with `|G′(im w)| ≤ J(w)` on `N`. If
`re` has room `2ρ` inside `[a, b]` and `G ∘ im` has room `2ρ` inside `(G c, G d)` at `z`, and
the total curvature of `[a, b] × [c, d]` is below the Choi–Schoen threshold, then
`κ(z)² ≤ TC / (ε₀ ρ²)`. -/
theorem almost_flat_parameter_curvature_decay {X : ℂ → Fin 3 → ℝ} {J : ℂ → ℝ} {W : Set ℂ}
    {L R : ℝ} (fermi : AlmostFlatFermiSurface X J W L R)
    {a' a b b' c' c d d' : ℝ} (ha : a' < a) (hb : b < b') (hc : c' < c) (hd : d < d')
    (inside : almostFlatBox a' b' c' d' ⊆ W)
    {G : ℝ → ℝ} (smoothG : ContDiff ℝ 1 G) (monoG : Monotone G)
    (slope : ∀ w ∈ almostFlatBox a' b' c' d', |deriv G w.im| ≤ J w)
    {z : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (roomT : a ≤ z.re - 2 * ρ ∧ z.re + 2 * ρ ≤ b)
    (roomS : G c < G z.im - 2 * ρ ∧ G z.im + 2 * ρ < G d)
    (small : almostFlatTotalCurvature J a b c d < smallMassThreshold) :
    chartCurvatureScale X z ^ 2 ≤
      almostFlatTotalCurvature J a b c d / (smallMassThreshold * ρ ^ 2) := by
  obtain ⟨h, coefficients⟩ := almost_flat_parameter_metric_exists fermi.smoothJ fermi.positiveJ
  have hab : a ≤ b := by linarith [roomT.1, roomT.2]
  have hcz : c < z.im := by
    by_contra below
    have := monoG (not_lt.mp below)
    linarith [roomS.1]
  have hzd : z.im < d := by
    by_contra above
    have := monoG (not_lt.mp above)
    linarith [roomS.2]
  have hzN : z ∈ almostFlatBox a' b' c' d' :=
    ⟨by linarith [roomT.1], by linarith [roomT.2], hc.trans hcz, hzd.trans hd⟩
  let q : almostFlatParameterBox a' b' c' d' := ⟨z, hzN⟩
  obtain ⟨smoothXN, isometricXN, regularXN, minimalXN, nonpositiveN, -, scale⟩ :=
    almost_flat_parameter_surface fermi h coefficients (almostFlatParameterBox a' b' c' d') inside
  have preconnected : PreconnectedSpace (almostFlatParameterBox a' b' c' d') :=
    almost_flat_parameter_box_preconnected a' b' c' d'
  obtain ⟨member, compact⟩ := almost_flat_parameter_box_ball h coefficients ha hb hc hd smoothG
    monoG slope q (by positivity : (0:ℝ) ≤ 2 * ρ) roomT roomS
  have boxInside : Icc a b ×ℂ Icc c d ⊆ ((almostFlatParameterBox a' b' c' d' :
      TopologicalSpace.Opens ℂ) : Set ℂ) := by
    intro w hw
    rw [Complex.mem_reProdIm] at hw
    exact ⟨ha.trans_le hw.1.1, hw.1.2.trans_lt hb, hc.trans_le hw.2.1, hw.2.2.trans_lt hd⟩
  have nonneg : ∀ w ∈ Icc a b ×ℂ Icc c d, 0 ≤ almostFlatPotential J w := fun w hw =>
    (almost_flat_fermi_potential_scale fermi (inside (boxInside hw))).2
  have mass := almost_flat_parameter_mass_le fermi.smoothJ fermi.positiveJ h coefficients
    (almostFlatParameterBox a' b' c' d') hab (hcz.trans hzd).le boxInside nonneg member
  have bound := quantitative_small_mass_curvature_bound
    (h.restrictOpen (almostFlatParameterBox a' b' c' d')) smoothXN isometricXN regularXN
    minimalXN nonpositiveN q hρ compact (mass.trans_lt small)
  rw [scale q] at bound
  exact bound.trans (div_le_div_of_nonneg_right mass
    (mul_pos smallMassThreshold_pos (pow_pos hρ 2)).le)

/-- The total curvature of a box grows with its radial interval where `V ≥ 0`. -/
theorem almost_flat_parameter_total_curvature_mono {J : ℂ → ℝ} (smoothJ : ContDiff ℝ ∞ J)
    (positiveJ : ∀ z, 0 < J z) {a a₁ b₁ b c d : ℝ} (ha : a ≤ a₁) (hab : a₁ ≤ b₁) (hb : b₁ ≤ b)
    (hcd : c ≤ d) (nonneg : ∀ z ∈ Icc a b ×ℂ Icc c d, 0 ≤ almostFlatPotential J z) :
    almostFlatTotalCurvature J a₁ b₁ c d ≤ almostFlatTotalCurvature J a b c d := by
  have continuousP : Continuous (fun z => almostFlatPotential J z * J z) :=
    (almost_flat_potential_smooth smoothJ positiveJ).continuous.mul smoothJ.continuous
  have level := almost_flat_level_integral_continuous continuousP c d
  unfold almostFlatTotalCurvature
  apply intervalIntegral.integral_mono_interval ha hab hb
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    apply intervalIntegral.integral_nonneg hcd
    intro s hs
    have member : polarParameterCLM (t, s) ∈ Icc a b ×ℂ Icc c d := by
      rw [Complex.mem_reProdIm, polarParameterCLM_re, polarParameterCLM_im]
      exact ⟨Ioc_subset_Icc_self ht, hs⟩
    exact mul_nonneg (nonneg _ member) (positiveJ _).le
  · exact level.intervalIntegrable a b

/-- **(II.1.29), sector form (A6).** On a Fermi strip with base geodesic curvature
`k_g ≥ 1/(2r₁)`, let `z` be a point with `t = re z > 0` and let `[a, b] × [c, d]` be a box of the
strip with `a ≤ 3t/4 < 5t/4 ≤ b < R` whose lateral sides are at base arc length at least `r₁`
from `z`. If its total curvature is below the Choi–Schoen threshold `ε₀`, then
`κ(z)² t² ≤ 64 TC / ε₀`. -/
theorem almost_flat_parameter_sector_decay {X : ℂ → Fin 3 → ℝ} {J : ℂ → ℝ} {W : Set ℂ}
    {L R : ℝ} (fermi : AlmostFlatFermiSurface X J W L R) {r₁ : ℝ} (hr : 0 < r₁)
    (base : ∀ s ∈ Icc 0 L,
      J (polarParameterCLM (0, s)) ≤ 2 * r₁ * radialPartial J (polarParameterCLM (0, s)))
    {z : ℂ} (ht : 0 < z.re) {a b c d : ℝ} (ha : 0 ≤ a) (hat : a ≤ 3 * z.re / 4)
    (hbt : 5 * z.re / 4 ≤ b) (hb : b < R) (hc : 0 < c) (hd : d < L)
    (left : r₁ ≤ almostFlatLevelLength J c z.im 0) (right : r₁ ≤ almostFlatLevelLength J z.im d 0)
    (small : almostFlatTotalCurvature J a b c d < smallMassThreshold) :
    chartCurvatureScale X z ^ 2 * z.re ^ 2 ≤
      64 * almostFlatTotalCurvature J a b c d / smallMassThreshold := by
  set t := z.re with htdef
  have smoothJ := fermi.smoothJ
  have positiveJ := fermi.positiveJ
  -- the base arc length and the lateral comparison function
  obtain ⟨arcMono, -⟩ := almost_flat_base_arclength_strictMono smoothJ positiveJ
  have slice := almost_flat_slice_continuous smoothJ.continuous 0
  have arcDeriv : ∀ s, HasDerivAt (fun s => almostFlatLevelLength J 0 s 0)
      (J (polarParameterCLM (0, s))) s :=
    fun s => (slice.integral_hasStrictDerivAt 0 s).hasDerivAt
  set k : ℝ := 1 + t / (4 * r₁) with hk
  have kpos : 0 < k := by rw [hk]; positivity
  let G : ℝ → ℝ := fun s => k * almostFlatLevelLength J 0 s 0
  have GDeriv : ∀ s, HasDerivAt G (k * J (polarParameterCLM (0, s))) s :=
    fun s => (arcDeriv s).const_mul k
  have derivG : deriv G = fun s => k * J (polarParameterCLM (0, s)) :=
    funext fun s => (GDeriv s).deriv
  have smoothG : ContDiff ℝ 1 G := by
    rw [contDiff_one_iff_deriv, derivG]
    exact ⟨fun s => (GDeriv s).differentiableAt, continuous_const.mul slice⟩
  have monoG : Monotone G := fun x y hxy =>
    mul_le_mul_of_nonneg_left (arcMono.monotone hxy) kpos.le
  -- `V ≥ 0` on the closed strip
  have nonnegW : ∀ w ∈ W, 0 ≤ almostFlatPotential J w := fun w hw =>
    (almost_flat_fermi_potential_scale fermi hw).2
  have inStrip : almostFlatBox (t / 2) R 0 L ⊆ W := fun w hw =>
    fermi.closed (almostFlatStrip_subset_closedStrip L R
      (almostFlatBox_subset_strip (by positivity) le_rfl le_rfl le_rfl hw))
  -- the slope bound `k J(0, s) ≤ J(w)` for `re w ≥ t/2`
  have slope : ∀ w ∈ almostFlatBox (t / 2) R 0 L, |deriv G w.im| ≤ J w := by
    intro w hw
    rw [show deriv G w.im = k * J (polarParameterCLM (0, w.im)) from (GDeriv w.im).deriv]
    have hs : w.im ∈ Icc 0 L := ⟨hw.2.2.1.le, hw.2.2.2.le⟩
    have nonnegRay : ∀ τ ∈ Ioo 0 R, 0 ≤ almostFlatPotential J (polarParameterCLM (τ, w.im)) := by
      intro τ hτ
      apply nonnegW
      apply fermi.closed
      rw [almostFlatClosedStrip]
      simp only [mem_ofPred_eq, polarParameterCLM_re, polarParameterCLM_im]
      exact ⟨hτ.1.le, hτ.2.le, hs.1, hs.2⟩
    have ray := (almost_flat_ray_lower smoothJ positiveJ nonnegRay w.re
      ⟨(by linarith [hw.1] : (0:ℝ) ≤ w.re), hw.2.1.le⟩).1
    have identify : polarParameterCLM (w.re, w.im) = w :=
      Complex.ext (polarParameterCLM_re w.re w.im) (polarParameterCLM_im w.re w.im)
    rw [identify] at ray
    have kgeo := base w.im hs
    have j0 := positiveJ (polarParameterCLM (0, w.im))
    have dJ : 0 ≤ radialPartial J (polarParameterCLM (0, w.im)) := by
      by_contra negative
      push Not at negative
      nlinarith
    rw [abs_of_nonneg (mul_nonneg kpos.le j0.le), hk]
    have reBig : t / 2 ≤ w.re := hw.1.le
    have step : (1 + t / (4 * r₁)) * J (polarParameterCLM (0, w.im)) ≤
        J (polarParameterCLM (0, w.im)) + w.re * radialPartial J (polarParameterCLM (0, w.im)) := by
      have h1 : t / (4 * r₁) * J (polarParameterCLM (0, w.im)) ≤
          t / 2 * radialPartial J (polarParameterCLM (0, w.im)) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0:ℝ) < 4 * r₁)]
        nlinarith [mul_le_mul_of_nonneg_left kgeo ht.le]
      nlinarith [mul_le_mul_of_nonneg_right reBig dJ]
    linarith
  -- lateral room from the base arc length
  have arcSplit : ∀ x y : ℝ, almostFlatLevelLength J 0 y 0 - almostFlatLevelLength J 0 x 0 =
      almostFlatLevelLength J x y 0 := by
    intro x y
    unfold almostFlatLevelLength
    exact intervalIntegral.integral_interval_sub_left (slice.intervalIntegrable 0 y)
      (slice.intervalIntegrable 0 x)
  have roomS : G c < G z.im - 2 * (t / 8) ∧ G z.im + 2 * (t / 8) < G d := by
    have e1 := arcSplit c z.im
    have e2 := arcSplit z.im d
    have kr : k * r₁ = r₁ + t / 4 := by
      rw [hk, add_mul, one_mul, div_mul_eq_mul_div, mul_div_mul_right _ _ hr.ne']
    have e1' : k * almostFlatLevelLength J 0 z.im 0 - k * almostFlatLevelLength J 0 c 0 =
        k * almostFlatLevelLength J c z.im 0 := by rw [← e1]; ring
    have e2' : k * almostFlatLevelLength J 0 d 0 - k * almostFlatLevelLength J 0 z.im 0 =
        k * almostFlatLevelLength J z.im d 0 := by rw [← e2]; ring
    have l1 : k * r₁ ≤ k * almostFlatLevelLength J c z.im 0 := mul_le_mul_of_nonneg_left left kpos.le
    have l2 : k * r₁ ≤ k * almostFlatLevelLength J z.im d 0 :=
      mul_le_mul_of_nonneg_left right kpos.le
    constructor
    · change k * almostFlatLevelLength J 0 c 0 < k * almostFlatLevelLength J 0 z.im 0 - 2 * (t / 8)
      linarith
    · change k * almostFlatLevelLength J 0 z.im 0 + 2 * (t / 8) < k * almostFlatLevelLength J 0 d 0
      linarith
  have roomT : 3 * t / 4 ≤ t - 2 * (t / 8) ∧ t + 2 * (t / 8) ≤ 5 * t / 4 :=
    ⟨by linarith, by linarith⟩
  -- the lateral interval
  have hcz : c < z.im := by
    by_contra below
    have := monoG (not_lt.mp below)
    linarith [roomS.1]
  have hzd : z.im < d := by
    by_contra above
    have := monoG (not_lt.mp above)
    linarith [roomS.2]
  have nonnegBox : ∀ w ∈ Icc a b ×ℂ Icc c d, 0 ≤ almostFlatPotential J w := by
    intro w hw
    rw [Complex.mem_reProdIm] at hw
    apply nonnegW
    apply fermi.closed
    exact ⟨ha.trans hw.1.1, hw.1.2.trans hb.le, hc.le.trans hw.2.1, hw.2.2.trans hd.le⟩
  have compare := almost_flat_parameter_total_curvature_mono smoothJ positiveJ hat
    (by linarith : 3 * t / 4 ≤ 5 * t / 4) hbt (hcz.trans hzd).le nonnegBox
  have decay := almost_flat_parameter_curvature_decay fermi (by linarith : t / 2 < 3 * t / 4)
    (by linarith : 5 * t / 4 < R) hc hd inStrip smoothG monoG slope
    (by positivity : (0:ℝ) < t / 8) roomT roomS (compare.trans_lt small)
  have tsq : 0 < t ^ 2 := pow_pos ht 2
  have threshold := smallMassThreshold_pos
  calc chartCurvatureScale X z ^ 2 * t ^ 2 ≤
      almostFlatTotalCurvature J (3 * t / 4) (5 * t / 4) c d /
        (smallMassThreshold * (t / 8) ^ 2) * t ^ 2 :=
        mul_le_mul_of_nonneg_right decay tsq.le
    _ = 64 * almostFlatTotalCurvature J (3 * t / 4) (5 * t / 4) c d / smallMassThreshold := by
        field_simp
        ring
    _ ≤ 64 * almostFlatTotalCurvature J a b c d / smallMassThreshold := by
        apply div_le_div_of_nonneg_right _ threshold.le
        linarith

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.almost_flat_parameter_curvature_decay
#print axioms TwoAxisHelicoid.almost_flat_parameter_total_curvature_mono
#print axioms TwoAxisHelicoid.almost_flat_parameter_sector_decay
