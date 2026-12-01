import TwoAxisHelicoid.AlmostFlatSubsectorParameter
import TwoAxisHelicoid.ImmersionLengthDistance

/-!
# CM I §II.1, step T6 (A6): intrinsic balls of box surfaces

For the strip metric `h` (`dt² + J² ds²`) on an open parameter set `N`:
* `almost_flat_parameter_lipschitz`: a map whose differential is bounded by the strip
  metric is `1`-Lipschitz for the intrinsic distance of `(N, h)`;
* `almost_flat_parameter_box_ball`: on a box surface `N = (a', b') × (c', d')`, the closed
  intrinsic `ρ`-ball about `z` lies over a closed box `[a, b] × [c, d] ⊆ N` and is compact,
  as soon as `re` has room `ρ` inside `[a, b]` and a lateral comparison function `G`
  (`|G′(s)| ≤ J`, e.g. a multiple of the arc length of the base curve) has room `ρ` inside
  `[G c, G d]`.

These are the compact intrinsic balls on which Choi–Schoen (II.1.29) is applied.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Bundle Manifold Complex Filter Metric MeasureTheory Topology
open scoped Manifold ContDiff Topology TwoAxisHelicoid.PlateauOperators ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- The open box `(a', b') × (c', d')` as an open subset of the parameter plane. -/
def almostFlatParameterBox (a' b' c' d' : ℝ) : TopologicalSpace.Opens ℂ :=
  ⟨almostFlatBox a' b' c' d', isOpen_almostFlatBox a' b' c' d'⟩

theorem almost_flat_parameter_box_coe (a' b' c' d' : ℝ) :
    ((almostFlatParameterBox a' b' c' d' : TopologicalSpace.Opens ℂ) : Set ℂ) =
      almostFlatBox a' b' c' d' := rfl

theorem almost_flat_parameter_box_convex (a' b' c' d' : ℝ) : Convex ℝ (almostFlatBox a' b' c' d') := by
  have e : almostFlatBox a' b' c' d' =
      Complex.reLm ⁻¹' Ioo a' b' ∩ Complex.imLm ⁻¹' Ioo c' d' := by
    ext z
    simp [almostFlatBox, and_assoc]
  rw [e]
  exact ((convex_Ioo a' b').linear_preimage _).inter ((convex_Ioo c' d').linear_preimage _)

/-- A box surface is preconnected. -/
theorem almost_flat_parameter_box_preconnected (a' b' c' d' : ℝ) :
    PreconnectedSpace (almostFlatParameterBox a' b' c' d') :=
  Subtype.preconnectedSpace (almost_flat_parameter_box_convex a' b' c' d').isPreconnected

/-- A map of the plane whose differential is bounded by the strip metric on an open set `N`
is `1`-Lipschitz for the intrinsic distance of `(N, h)`. -/
theorem almost_flat_parameter_lipschitz {J : ℂ → ℝ} (h : SmoothRiemannianMetric 𝓘(ℝ,ℂ) ℂ)
    (coefficients : ∀ z v w, h.inner z v w = polarDiagonalBilinear J z v w)
    (N : TopologicalSpace.Opens ℂ) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : ℂ → E} (smoothF : ContDiff ℝ 1 F)
    (bound : ∀ z ∈ N, ∀ v : ℂ, ‖fderiv ℝ F z v‖ ≤ Real.sqrt (polarDiagonalBilinear J z v v))
    (q q' : N) : edist (F q) (F q') ≤ riemannianEDistOf (h.restrictOpen N) q q' := by
  let : RiemannianBundle (TangentSpace 𝓘(ℝ,ℂ) : N → Type _) :=
    ⟨(h.restrictOpen N).toRiemannianMetric⟩
  have smoothFN : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E) 1 (fun p : N => F p) :=
    smoothF.contMDiff.comp ((contMDiff_subtype_val (I := 𝓘(ℝ,ℂ)) (n := ∞)).of_le (by simp))
  have result := edist_le_riemannianEDist_of_differential_bound (I := 𝓘(ℝ,ℂ))
    (X := fun p : N => F p) smoothFN (fun p v => by
      have value : mvfderiv 𝓘(ℝ,ℂ) (fun p : N => F p) p v = fderiv ℝ F p (show ℂ from v) := by
        simp only [mvfderiv, ContinuousLinearMap.comp_apply]
        rw [mfderiv_restrict_open F N p, mfderiv_eq_fderiv]
        rfl
      have metricNorm : ‖v‖ = Real.sqrt ((h.restrictOpen N).inner p v v) := by
        rw [norm_eq_sqrt_real_inner]
        rfl
      rw [value, metricNorm, SmoothRiemannianMetric.restrictOpen_inner]
      calc ‖fderiv ℝ F p (show ℂ from v)‖ ≤ Real.sqrt (polarDiagonalBilinear J p v v) :=
            bound p p.property v
        _ = Real.sqrt (h.inner p v v) := congrArg Real.sqrt (coefficients (p:ℂ) v v).symm)
    q q'
  exact result

/-- The real part is `1`-Lipschitz for the intrinsic distance. -/
theorem almost_flat_parameter_re_lipschitz {J : ℂ → ℝ} (h : SmoothRiemannianMetric 𝓘(ℝ,ℂ) ℂ)
    (coefficients : ∀ z v w, h.inner z v w = polarDiagonalBilinear J z v w)
    (N : TopologicalSpace.Opens ℂ) (q q' : N) :
    ENNReal.ofReal |(q : ℂ).re - (q' : ℂ).re| ≤ riemannianEDistOf (h.restrictOpen N) q q' := by
  have bound : ∀ z ∈ N, ∀ v : ℂ, ‖fderiv ℝ (⇑Complex.reCLM) z v‖ ≤
      Real.sqrt (polarDiagonalBilinear J z v v) := by
    intro z _ v
    rw [ContinuousLinearMap.fderiv, Complex.reCLM_apply, Real.norm_eq_abs,
      polarDiagonalBilinear_apply]
    apply Real.abs_le_sqrt
    nlinarith [sq_nonneg (J z * v.im)]
  have result := almost_flat_parameter_lipschitz h coefficients N Complex.reCLM.contDiff bound q q'
  rwa [edist_dist, Real.dist_eq, Complex.reCLM_apply, Complex.reCLM_apply] at result

/-- A lateral comparison function `G ∘ im` with `|G′| ≤ J` is `1`-Lipschitz. -/
theorem almost_flat_parameter_lateral_lipschitz {J : ℂ → ℝ}
    (h : SmoothRiemannianMetric 𝓘(ℝ,ℂ) ℂ)
    (coefficients : ∀ z v w, h.inner z v w = polarDiagonalBilinear J z v w)
    (N : TopologicalSpace.Opens ℂ) {G : ℝ → ℝ} (smoothG : ContDiff ℝ 1 G)
    (slope : ∀ w ∈ N, |deriv G w.im| ≤ J w) (q q' : N) :
    ENNReal.ofReal |G (q : ℂ).im - G (q' : ℂ).im| ≤ riemannianEDistOf (h.restrictOpen N) q q' := by
  have differentiableG : Differentiable ℝ G := smoothG.differentiable one_ne_zero
  have derivative (z : ℂ) : HasFDerivAt (G ∘ ⇑Complex.imCLM)
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv G z.im)).comp Complex.imCLM) z :=
    (differentiableG z.im).hasDerivAt.hasFDerivAt.comp z Complex.imCLM.hasFDerivAt
  have bound : ∀ z ∈ N, ∀ v : ℂ, ‖fderiv ℝ (G ∘ ⇑Complex.imCLM) z v‖ ≤
      Real.sqrt (polarDiagonalBilinear J z v v) := by
    intro z hz v
    rw [(derivative z).fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, one_apply_eq_self, Complex.imCLM_apply,
      smul_eq_mul, Real.norm_eq_abs, polarDiagonalBilinear_apply]
    apply Real.abs_le_sqrt
    have hs := slope z hz
    have hJ : deriv G z.im ^ 2 ≤ J z ^ 2 := by
      have := abs_le.mp hs
      nlinarith [abs_nonneg (deriv G z.im)]
    nlinarith [mul_le_mul_of_nonneg_left hJ (sq_nonneg v.im), sq_nonneg v.re]
  have result := almost_flat_parameter_lipschitz h coefficients N
    (smoothG.comp Complex.imCLM.contDiff) bound q q'
  rwa [edist_dist, Real.dist_eq, Function.comp_apply, Function.comp_apply, Complex.imCLM_apply,
    Complex.imCLM_apply] at result

/-- **Box balls (A6).** On the box surface `N = (a', b') × (c', d')` with the strip metric, let
`G` be a nondecreasing `C¹` lateral comparison function with `|G′(im w)| ≤ J(w)` on `N`. If
`re` has room `ρ` inside `[a, b]` and `G ∘ im` has room `ρ` inside `(G c, G d)` at `z`, then
the closed intrinsic `ρ`-ball about `z` lies over the closed box `[a, b] × [c, d] ⊆ N`, and it
is compact. -/
theorem almost_flat_parameter_box_ball {J : ℂ → ℝ} (h : SmoothRiemannianMetric 𝓘(ℝ,ℂ) ℂ)
    (coefficients : ∀ z v w, h.inner z v w = polarDiagonalBilinear J z v w)
    {a' a b b' c' c d d' : ℝ} (ha : a' < a) (hb : b < b') (hc : c' < c) (hd : d < d')
    {G : ℝ → ℝ} (smoothG : ContDiff ℝ 1 G) (monoG : Monotone G)
    (slope : ∀ w ∈ almostFlatBox a' b' c' d', |deriv G w.im| ≤ J w)
    (z : almostFlatParameterBox a' b' c' d') {ρ : ℝ} (hρ : 0 ≤ ρ)
    (roomT : a ≤ (z : ℂ).re - ρ ∧ (z : ℂ).re + ρ ≤ b)
    (roomS : G c < G (z : ℂ).im - ρ ∧ G (z : ℂ).im + ρ < G d) :
    (∀ q ∈ {q | riemannianEDistOf (h.restrictOpen (almostFlatParameterBox a' b' c' d')) z q ≤
        ENNReal.ofReal ρ}, (q : ℂ) ∈ Icc a b ×ℂ Icc c d) ∧
      IsCompact {q | riemannianEDistOf (h.restrictOpen (almostFlatParameterBox a' b' c' d')) z q ≤
        ENNReal.ofReal ρ} := by
  have member : ∀ q ∈ {q | riemannianEDistOf (h.restrictOpen (almostFlatParameterBox a' b' c' d'))
      z q ≤ ENNReal.ofReal ρ}, (q : ℂ) ∈ Icc a b ×ℂ Icc c d := by
    intro q hq
    have hq' : riemannianEDistOf (h.restrictOpen (almostFlatParameterBox a' b' c' d')) z q ≤
        ENNReal.ofReal ρ := hq
    have reBound := (almost_flat_parameter_re_lipschitz h coefficients
      (almostFlatParameterBox a' b' c' d') z q).trans hq'
    have imBound := (almost_flat_parameter_lateral_lipschitz h coefficients
      (almostFlatParameterBox a' b' c' d') smoothG slope z q).trans hq'
    rw [ENNReal.ofReal_le_ofReal_iff hρ] at reBound imBound
    have re₁ := (abs_le.mp reBound).1
    have re₂ := (abs_le.mp reBound).2
    have im₁ := (abs_le.mp imBound).1
    have im₂ := (abs_le.mp imBound).2
    rw [Complex.mem_reProdIm]
    refine ⟨⟨by linarith [roomT.1], by linarith [roomT.2]⟩, ⟨?_, ?_⟩⟩
    · by_contra lower
      have := monoG (le_of_lt (not_le.mp lower))
      linarith [roomS.1]
    · by_contra upper
      have := monoG (le_of_lt (not_le.mp upper))
      linarith [roomS.2]
  refine ⟨member, ?_⟩
  have preconnected : PreconnectedSpace (almostFlatParameterBox a' b' c' d') :=
    almost_flat_parameter_box_preconnected a' b' c' d'
  have closed := intrinsic_surface_closed_ball_isClosed
    (h.restrictOpen (almostFlatParameterBox a' b' c' d')) z hρ
  have boxInside : Icc a b ×ℂ Icc c d ⊆ ((almostFlatParameterBox a' b' c' d' :
      TopologicalSpace.Opens ℂ) : Set ℂ) := by
    intro w hw
    rw [Complex.mem_reProdIm] at hw
    exact ⟨ha.trans_le hw.1.1, hw.1.2.trans_lt hb, hc.trans_le hw.2.1, hw.2.2.trans_lt hd⟩
  have compactK : IsCompact {q : almostFlatParameterBox a' b' c' d' |
      (q : ℂ) ∈ Icc a b ×ℂ Icc c d} := by
    rw [Subtype.isCompact_iff]
    have image : (Subtype.val '' {q : almostFlatParameterBox a' b' c' d' |
        (q : ℂ) ∈ Icc a b ×ℂ Icc c d}) = Icc a b ×ℂ Icc c d := by
      ext w
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact hq
      · intro hw
        exact ⟨⟨w, boxInside hw⟩, hw, rfl⟩
    rw [image]
    exact isCompact_Icc.reProdIm isCompact_Icc
  exact compactK.of_isClosed_subset closed member

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.almost_flat_parameter_box_convex
#print axioms TwoAxisHelicoid.almost_flat_parameter_box_preconnected
#print axioms TwoAxisHelicoid.almost_flat_parameter_lipschitz
#print axioms TwoAxisHelicoid.almost_flat_parameter_re_lipschitz
#print axioms TwoAxisHelicoid.almost_flat_parameter_lateral_lipschitz
#print axioms TwoAxisHelicoid.almost_flat_parameter_box_ball
