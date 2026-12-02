import TwoAxisHelicoid.PaperEndTopology
import TwoAxisHelicoid.PaperBlowdownSingularSet
import TwoAxisHelicoid.PuncturedMinimalUnitNormal
import TwoAxisHelicoid.FlatMinimalSurfacePlane
import TwoAxisHelicoid.CompactDoublePoleModel
import TwoAxisHelicoid.BernsteinBreinerConformalFilling
import TwoAxisHelicoid.GeometricEndFromCapDifferentials
import TwoAxisHelicoid.PuncturedCurveNoncompact
import TwoAxisHelicoid.GeometricExteriorSimilarity
import TwoAxisHelicoid.PhysicalEndPeripheralResidue
import TwoAxisHelicoid.ZeroFluxHelicoidTube
import TwoAxisHelicoid.PaperTubeEuclideanCoordinates
import TwoAxisHelicoid.ExteriorHeightEscape

/-!
# Construction-Theorem 2.9: Unconditional Raw Curvature & `(2)+(3) ⟹ (4)` Bridge

This lightweight module (zero `TraceData` imports) establishes three unconditional results for
**every** raw `PaperSurface` (no straight lines, no symmetry, and no asymptotic helicoid assumed):

1. `paper_has_positive_curvature`: every `PaperSurface` has a point of strictly positive curvature
   scale `0 < surfaceCurvatureScale s.position p` (derived directly from non-planarity
   `s.not_contained_in_parametric_plane` and `minimal_zero_curvature_affine_plane`).
2. `paper_blowdown_singular_origin`: for every shrinking sequence `a_n → 0⁺`, every blowdown
   curvature singular set `S` of a raw `PaperSurface` contains the origin `0 ∈ S` (generalizing
   `paper_two_axis_blowdown_singular_origin` to all surfaces in `PaperSurface`, without lines).
3. `paper_construction_2_9_part_4_of_parts_2_3`: **Construction-Theorem 2.9(2)+(3) ⟹
   2.9(4)** unconditionally — for EVERY raw `PaperSurface s` and ANY Bernstein–Breiner
   compactification with double poles and holomorphic logarithmic remainder
   (`Construction29Parts23Model s.position`), there exists a helicoid `H` (`IsHelicoid H`)
   with `DistTendsToZero s.image H`.
4. `bernstein_breiner_asymptotic_helicoid_of_parts_2_3` and `theorem_1_2_of_parts_2_3`:
   reducing `BernsteinBreinerAsymptoticHelicoid` (Construction-Theorem 2.9(4)) and
   `Theorem12` (Theorem 1.2, given `Theorem12GivenAsymptoticHelicoids`) directly to
   Construction-Theorem 2.9(2)+(3).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology Bornology Matrix MeasureTheory
open scoped Topology OnePoint ContDiff Manifold RealInnerProductSpace

/-! ### Part 1: Raw Positive Curvature & Blowdown Singular Origin (No Lines Assumed) -/

private theorem orthogonal_plane_parametrization (n : Fin 3 → ℝ) (hn : n ⬝ᵥ n = 1) :
    ∃ T : ℂ →L[ℝ] (Fin 3 → ℝ), Function.Injective T ∧
      ∀ v : Fin 3 → ℝ, n ⬝ᵥ v = 0 → v ∈ range T := by
  let a := n 0
  let b := n 1
  let c := n 2
  have hnorm : a ^ 2 + b ^ 2 + c ^ 2 = 1 := by
    have := hn
    simp only [dotProduct, Fin.sum_univ_three] at this
    nlinarith
  by_cases hab : a ^ 2 + b ^ 2 = 0
  · have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hc : c ≠ 0 := by intro hc0; rw [ha, hb, hc0] at hnorm; norm_num at hnorm
    let Tlin : ℂ →ₗ[ℝ] (Fin 3 → ℝ) :=
      { toFun := fun z => ![z.re, z.im, 0]
        map_add' := fun z w => by ext j; fin_cases j <;> simp
        map_smul' := fun r z => by ext j; fin_cases j <;> simp }
    refine ⟨Tlin.toContinuousLinearMap, ?_, ?_⟩
    · intro z w h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      exact Complex.ext h0 h1
    · intro v hv
      have hdot : a * v 0 + b * v 1 + c * v 2 = 0 := by
        simpa only [dotProduct, Fin.sum_univ_three] using hv
      rw [ha, hb] at hdot
      have hv2 : v 2 = 0 := (mul_eq_zero.mp (by linarith)).resolve_left hc
      refine ⟨⟨v 0, v 1⟩, ?_⟩
      ext j; fin_cases j <;> simp [Tlin, hv2]
  · have hpos : 0 < a ^ 2 + b ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hab)
    let u₁ : Fin 3 → ℝ := ![-b, a, 0]
    let u₂ : Fin 3 → ℝ := ![-a * c, -b * c, a ^ 2 + b ^ 2]
    let Tlin : ℂ →ₗ[ℝ] (Fin 3 → ℝ) :=
      { toFun := fun z => z.re • u₁ + z.im • u₂
        map_add' := fun z w => by
          simp only [Complex.add_re, Complex.add_im, add_smul]; abel
        map_smul' := fun r z => by
          simp only [RingHom.id_apply, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, Complex.mul_im, zero_mul, sub_zero, add_zero, smul_add, smul_smul] }
    have hu11 : u₁ ⬝ᵥ u₁ = a ^ 2 + b ^ 2 := by
      simp [u₁, dotProduct, Fin.sum_univ_three]; ring
    have hu22 : u₂ ⬝ᵥ u₂ = (a ^ 2 + b ^ 2) := by
      simp [u₂, dotProduct, Fin.sum_univ_three]
      nlinarith [hnorm]
    have hu12 : u₁ ⬝ᵥ u₂ = 0 := by
      simp [u₁, u₂, dotProduct, Fin.sum_univ_three]; ring
    refine ⟨Tlin.toContinuousLinearMap, ?_, ?_⟩
    · intro z w h
      have hdiff : (z - w).re • u₁ + (z - w).im • u₂ = 0 := by
        have h' : Tlin z - Tlin w = 0 := sub_eq_zero.mpr h
        rw [← map_sub] at h'
        exact h'
      have h1 : (z - w).re * (a ^ 2 + b ^ 2) = 0 := by
        have := congrArg (fun x => u₁ ⬝ᵥ x) hdiff
        simp only [dotProduct_add, dotProduct_smul, dotProduct_zero, hu11, hu12,
          smul_eq_mul, mul_zero, add_zero] at this
        exact this
      have h2 : (z - w).im * (a ^ 2 + b ^ 2) = 0 := by
        have := congrArg (fun x => u₂ ⬝ᵥ x) hdiff
        simp only [dotProduct_add, dotProduct_smul, dotProduct_zero, dotProduct_comm u₂ u₁,
          hu12, hu22, smul_eq_mul, mul_zero, zero_add] at this
        exact this
      have hre : (z - w).re = 0 := (mul_eq_zero.mp h1).resolve_right hab
      have him : (z - w).im = 0 := (mul_eq_zero.mp h2).resolve_right hab
      exact sub_eq_zero.mp (Complex.ext hre him)
    · intro v hv
      have hdot : a * v 0 + b * v 1 + c * v 2 = 0 := by
        simpa only [dotProduct, Fin.sum_univ_three] using hv
      let x : ℝ := (u₁ ⬝ᵥ v) / (a ^ 2 + b ^ 2)
      let y : ℝ := (u₂ ⬝ᵥ v) / (a ^ 2 + b ^ 2)
      have hx_eq : x * (a ^ 2 + b ^ 2) = -b * v 0 + a * v 1 := by
        dsimp only [x]
        rw [div_mul_cancel₀ _ hab]
        simp [u₁, dotProduct, Fin.sum_univ_three]
      have hy_eq : y * (a ^ 2 + b ^ 2) = -a * c * v 0 - b * c * v 1 + (a ^ 2 + b ^ 2) * v 2 := by
        dsimp only [y]
        rw [div_mul_cancel₀ _ hab]
        simp [u₂, dotProduct, Fin.sum_univ_three]; ring
      refine ⟨⟨x, y⟩, ?_⟩
      ext j
      fin_cases j
      · change x * (-b) + y * (-a * c) = v 0
        have : (x * (-b) + y * (-a * c)) * (a ^ 2 + b ^ 2) = v 0 * (a ^ 2 + b ^ 2) := by
          have h1 : (x * (-b) + y * (-a * c)) * (a ^ 2 + b ^ 2) =
              (-b) * (x * (a ^ 2 + b ^ 2)) + (-a * c) * (y * (a ^ 2 + b ^ 2)) := by ring
          rw [h1, hx_eq, hy_eq]
          linear_combination a * (a * v 0 + b * v 1) * hnorm - a * (a ^ 2 + b ^ 2) * hdot
        exact mul_right_cancel₀ hab this
      · change x * a + y * (-b * c) = v 1
        have : (x * a + y * (-b * c)) * (a ^ 2 + b ^ 2) = v 1 * (a ^ 2 + b ^ 2) := by
          have h1 : (x * a + y * (-b * c)) * (a ^ 2 + b ^ 2) =
              a * (x * (a ^ 2 + b ^ 2)) + (-b * c) * (y * (a ^ 2 + b ^ 2)) := by ring
          rw [h1, hx_eq, hy_eq]
          linear_combination b * (a * v 0 + b * v 1) * hnorm - b * (a ^ 2 + b ^ 2) * hdot
        exact mul_right_cancel₀ hab this
      · change x * 0 + y * (a ^ 2 + b ^ 2) = v 2
        have : (x * 0 + y * (a ^ 2 + b ^ 2)) * (a ^ 2 + b ^ 2) = v 2 * (a ^ 2 + b ^ 2) := by
          have h1 : (x * 0 + y * (a ^ 2 + b ^ 2)) * (a ^ 2 + b ^ 2) =
              (a ^ 2 + b ^ 2) * (y * (a ^ 2 + b ^ 2)) := by ring
          rw [h1, hy_eq]
          linear_combination (a ^ 2 + b ^ 2) * v 2 * hnorm - c * (a ^ 2 + b ^ 2) * hdot
        exact mul_right_cancel₀ hab this

/-- **Unconditional positive curvature for EVERY raw `PaperSurface`**: no straight lines or
asymptotic helicoids are assumed. Nonflatness follows directly from `minimal_zero_curvature_affine_plane`
and `s.not_contained_in_parametric_plane`. -/
theorem paper_has_positive_curvature (s : PaperSurface) :
    ∃ p : s.carrier, 0 < surfaceCurvatureScale s.position p := by
  classical
  let _ := punctured_torus_is_path_connected s.modelTorus
  let _ : ConnectedSpace s.carrier :=
    s.topologicalType.symm.surjective.connectedSpace s.topologicalType.symm.continuous
  obtain ⟨o⟩ := Nonempty.map s.topologicalType.symm (inferInstance : Nonempty {q : PeriodTorus s.modelTorus // q ≠ 0})
  by_contra hno
  have hzero (p : s.carrier) : surfaceCurvatureScale s.position p = 0 :=
    le_antisymm (le_of_not_gt fun h => hno ⟨p, h⟩) (surfaceCurvatureScale_nonnegative _ _)
  obtain ⟨N, hN_cont, hN_unit, hN_perp⟩ := punctured_minimal_immersion_continuous_unit_normal
    s.topologicalType s.smooth s.immersion s.minimal
  obtain ⟨_, hplane⟩ := minimal_zero_curvature_affine_plane s.closedEmbedding.isEmbedding
    s.regular_charts s.minimal hN_cont hN_unit hN_perp hzero o
  let n : Fin 3 → ℝ := surfaceCartesianEquiv (N o)
  have hn_unit : n ⬝ᵥ n = 1 := by
    have h1 : ‖N o‖ ^ 2 = 1 := by rw [hN_unit o]; norm_num
    have h2 : ⟪N o, N o⟫ = ‖N o‖ ^ 2 := real_inner_self_eq_norm_sq (N o)
    have h3 : ⟪N o, N o⟫ = n ⬝ᵥ n := by
      rw [show N o = coordinateToEuclidean n from (surfaceEuclidean_toCartesian (N o)).symm,
        coordinateToEuclidean_apply, EuclideanSpace.inner_toLp_toLp, star_trivial]
    linarith
  obtain ⟨T, hT_inj, hT_range⟩ := orthogonal_plane_parametrization n hn_unit
  apply s.not_contained_in_parametric_plane T hT_inj (s.position o)
  rintro _ ⟨p, rfl⟩
  have hp_orth : n ⬝ᵥ (s.position p - s.position o) = 0 := by
    have h1 := hplane p
    have hinner (w : Fin 3 → ℝ) : ⟪N o, coordinateToEuclidean w⟫ = n ⬝ᵥ w := by
      rw [show N o = coordinateToEuclidean n from (surfaceEuclidean_toCartesian (N o)).symm,
        coordinateToEuclidean_apply, coordinateToEuclidean_apply,
        EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
    have hsub : coordinateToEuclidean (s.position p - s.position o) =
        coordinateToEuclidean (s.position p) - coordinateToEuclidean (s.position o) :=
      map_sub coordinateToEuclidean (s.position p) (s.position o)
    rw [← hinner, hsub, inner_sub_right]
    linarith
  obtain ⟨z, hz⟩ := hT_range (s.position p - s.position o) hp_orth
  refine ⟨z, ?_⟩
  change s.position o + T z = s.position p
  rw [hz, add_sub_cancel]

/-- **Unconditional blowdown singular origin for EVERY raw `PaperSurface`**: for every shrinking
sequence `a_n → 0⁺`, every blowdown curvature singular set `S` contains `0 ∈ S`, with ZERO
straight-line hypotheses. -/
theorem paper_blowdown_singular_origin (s : PaperSurface)
    (a : ℕ → ℝ) (positive : ∀ n, 0 < a n) (shrinks : Tendsto a atTop (𝓝 0))
    {S : Set E3}
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ K : ℝ, ∀ᶠ n in atTop,
      ∀ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V →
        surfaceCurvatureScale (fun q => a n • s.position q) p ≤ K) : (0 : E3) ∈ S := by
  obtain ⟨p, curved⟩ := paper_has_positive_curvature s
  have positiveLimit : Tendsto a atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨shrinks, Eventually.of_forall positive⟩
  have inverse := tendsto_inv_nhdsGT_zero.comp positiveLimit
  have diverges := inverse.const_mul_atTop curved
  have actual : Tendsto (fun n => surfaceCurvatureScale (fun q => a n • s.position q) p) atTop atTop := by
    have equal (n : ℕ) : surfaceCurvatureScale (fun q => a n • s.position q) p =
        surfaceCurvatureScale s.position p * (a n)⁻¹ := by
      simpa only [sub_zero, div_eq_mul_inv] using positive_surface_dilation_curvature
        s.regular_charts s.minimal (positive n) 0 p
    simpa only [equal, Function.comp_def] using diverges
  have converges : Tendsto (fun n => a n • coordinateToEuclidean (s.position p)) atTop (𝓝 (0 : E3)) := by
    simpa only [zero_smul] using shrinks.smul_const (coordinateToEuclidean (s.position p))
  exact curvature_blowup_seed_mem_singular regular (fun _ => p) converges actual

/-! ### Part 2: Unconditional Construction-Theorem 2.9(2)+(3) ⟹ 2.9(4) -/

private theorem weierstrassTriple_of_nullGauss_height_one {p : Fin 3 → ℂ}
    (hnull : ComplexNull p) (hp2 : p 2 = 1) {g : ℂ} (hg : nullGauss p = g) :
    p = weierstrassTriple g 1 := by
  have hp2_ne : p 2 ≠ 0 := hp2.symm ▸ one_ne_zero
  obtain ⟨h0, h1⟩ := null_gauss_reconstruct hnull hp2_ne
  rw [hp2, hg] at h0 h1
  funext j
  fin_cases j
  · change p 0 = (g⁻¹ - g) / 2 * 1
    rw [← h0]; ring
  · change p 1 = I * (g⁻¹ + g) / 2 * 1
    rw [← h1]; ring
  · change p 2 = 1
    exact hp2

private theorem harmonicImmersionChart_const_smul {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] {X : M → Fin 3 → ℝ} {e : OpenPartialHomeomorph M ℂ}
    (he : HarmonicImmersionChart X e) {k : ℝ} (hk : k ≠ 0) :
    HarmonicImmersionChart (fun x => k • X x) e := by
  intro z hz
  obtain ⟨hh, hc, hr⟩ := he z hz
  have hdiff : DifferentiableAt ℝ (X ∘ e.symm) z :=
    (analyticAt_pi_iff.mpr fun j => _root_.HarmonicAt.analyticAt (hh j)).differentiableAt
  have hcomp : ((fun x => k • X x) ∘ e.symm) = k • (X ∘ e.symm) := rfl
  have hfd : fderiv ℝ (k • (X ∘ e.symm)) z = k • fderiv ℝ (X ∘ e.symm) z :=
    (hdiff.hasFDerivAt.const_smul k).fderiv
  refine ⟨fun j => (hh j).const_smul (c := k), ?_, ?_⟩
  · rw [hcomp]
    apply (conformalCoordinateDerivatives_iff_dot (hdiff.const_smul k)).mpr
    have hdot := (conformalCoordinateDerivatives_iff_dot hdiff).mp hc
    rw [hfd]
    simp only [_root_.smul_apply, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    exact ⟨by rw [hdot.1], by rw [hdot.2, mul_zero, mul_zero]⟩
  · intro u v huv
    rw [hcomp, hfd] at huv
    exact hr (smul_right_injective (Fin 3 → ℝ) hk huv)

private theorem circleIntegral_reciprocal_weierstrass {r : ℝ} (hr : 0 < r) (f : ℂ → ℂ) :
    (∮ z in C(0, r), (-1 / z ^ 2) * f z⁻¹) = -(∮ w in C(0, r⁻¹), f w) := by
  have hper : Function.Periodic (fun θ : ℝ => deriv (circleMap 0 r) θ • ((-1 / (circleMap 0 r θ) ^ 2) * f (circleMap 0 r θ)⁻¹)) (2 * Real.pi) := by
    intro θ
    have h1 : circleMap 0 r (θ + 2 * Real.pi) = circleMap 0 r θ := periodic_circleMap 0 r θ
    simp only [deriv_circleMap, h1]
  have hneg_eq : ∀ θ : ℝ,
      deriv (circleMap 0 r) (-θ) • ((-1 / (circleMap 0 r (-θ)) ^ 2) * f (circleMap 0 r (-θ))⁻¹) =
        -(deriv (circleMap 0 r⁻¹) θ • f (circleMap 0 r⁻¹ θ)) := by
    intro θ
    have hcm_inv : (circleMap 0 r (-θ))⁻¹ = circleMap 0 r⁻¹ θ := by
      simp only [circleMap, zero_add, mul_inv, Complex.ofReal_inv, ← Complex.exp_neg]
      congr 1; simp
    have hcm_ne : circleMap 0 r (-θ) ≠ 0 := by
      simp only [circleMap, zero_add]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)
    simp only [deriv_circleMap, smul_eq_mul, hcm_inv]
    have hinv_eq : circleMap 0 r (-θ) * (-1 / circleMap 0 r (-θ) ^ 2) = -(circleMap 0 r (-θ))⁻¹ := by
      field_simp [hcm_ne]
    calc (circleMap 0 r (-θ) * I) * (-1 / circleMap 0 r (-θ) ^ 2 * f (circleMap 0 r⁻¹ θ))
        = (circleMap 0 r (-θ) * (-1 / circleMap 0 r (-θ) ^ 2)) * (I * f (circleMap 0 r⁻¹ θ)) := by ring
      _ = -(circleMap 0 r (-θ))⁻¹ * (I * f (circleMap 0 r⁻¹ θ)) := by rw [hinv_eq]
      _ = -(circleMap 0 r⁻¹ θ * I * f (circleMap 0 r⁻¹ θ)) := by rw [hcm_inv]; ring
  unfold circleIntegral
  have hshift := hper.intervalIntegral_add_eq (t := -(2 * Real.pi)) (s := 0)
  have h1 : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      deriv (circleMap 0 r) θ • ((-1 / (circleMap 0 r θ) ^ 2) * f (circleMap 0 r θ)⁻¹) =
      ∫ θ in (-(2 * Real.pi))..(0 : ℝ),
        deriv (circleMap 0 r) θ • ((-1 / (circleMap 0 r θ) ^ 2) * f (circleMap 0 r θ)⁻¹) := by
    simpa only [neg_add_cancel, zero_add] using hshift.symm
  rw [h1]
  have h2 := intervalIntegral.integral_comp_neg
    (f := fun θ : ℝ => deriv (circleMap 0 r) θ • ((-1 / (circleMap 0 r θ) ^ 2) * f (circleMap 0 r θ)⁻¹))
    (a := (0 : ℝ)) (b := 2 * Real.pi)
  rw [neg_zero] at h2
  rw [← h2]
  have h3 : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      deriv (circleMap 0 r) (-θ) • ((-1 / (circleMap 0 r (-θ)) ^ 2) * f (circleMap 0 r (-θ))⁻¹)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), -(deriv (circleMap 0 r⁻¹) θ • f (circleMap 0 r⁻¹ θ)) :=
    intervalIntegral.integral_congr fun θ _ => hneg_eq θ
  rw [h3, intervalIntegral.integral_neg]

private theorem scale_helicoidSurface (k : ℝ) (hk : k ≠ 0) :
    (fun x : E3 => k⁻¹ • x) '' helicoidSurface 1 = helicoidSurface k⁻¹ := by
  ext x
  constructor
  · rintro ⟨_, ⟨⟨r, θ⟩, rfl⟩, rfl⟩
    refine ⟨(k⁻¹ * r, θ), ?_⟩
    apply PiLp.ext; intro j
    fin_cases j <;> simp [helicoidMap, mul_assoc]
  · rintro ⟨⟨r, θ⟩, rfl⟩
    refine ⟨helicoidMap 1 (k * r, θ), ⟨(k * r, θ), rfl⟩, ?_⟩
    apply PiLp.ext; intro j
    fin_cases j
    · change k⁻¹ * (k * r * Real.cos θ) = r * Real.cos θ
      field_simp [hk]
    · change k⁻¹ * (k * r * Real.sin θ) = r * Real.sin θ
      field_simp [hk]
    · simp [helicoidMap]

private theorem infDist_smul_eq (k : ℝ) (hk : k ≠ 0) (y : E3) (S : Set E3) :
    infDist (k • y) ((fun z : E3 => k • z) '' S) = |k| * infDist y S := by
  have hk_pos : 0 < |k| := abs_pos.mpr hk
  by_cases hS : S.Nonempty
  · have hneS : Nonempty S := hS.to_subtype
    have hneKS : Nonempty ((fun z : E3 => k • z) '' S) := (hS.image _).to_subtype
    have hdist (s : E3) : dist (k • y) (k • s) = |k| * dist y s := by
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs]
    apply le_antisymm
    · rw [← div_le_iff₀' hk_pos, Metric.infDist_eq_iInf (x := y) (s := S)]
      refine le_ciInf ?_
      rintro ⟨s, hs⟩
      rw [div_le_iff₀' hk_pos, ← hdist s]
      exact Metric.infDist_le_dist_of_mem ⟨s, hs, rfl⟩
    · rw [Metric.infDist_eq_iInf (x := k • y) (s := (fun z : E3 => k • z) '' S)]
      refine le_ciInf ?_
      rintro ⟨_, ⟨s, hs, rfl⟩⟩
      rw [hdist s]
      exact mul_le_mul_of_nonneg_left (Metric.infDist_le_dist_of_mem hs) hk_pos.le
  · rw [Set.not_nonempty_iff_eq_empty] at hS
    simp [hS]

private theorem dist_tends_isometry_image {M H : Set E3} (V : E3 ≃ᵢ E3)
    (h : DistTendsToZero (V '' M) H) : DistTendsToZero M (V.symm '' H) := by
  intro ε hε
  obtain ⟨R, hR⟩ := h ε hε
  refine ⟨R + ‖V 0‖, fun x hx hRx => ?_⟩
  have hn : R ≤ ‖V x‖ := by
    have := V.dist_eq x 0
    rw [dist_zero_right] at this
    have h3 := norm_sub_le (V x) (V 0)
    rw [← dist_eq_norm, this] at h3
    linarith
  have e1 := Metric.infDist_image V.isometry (x := x) (t := V.symm '' H)
  rw [image_image] at e1
  have e2 : (fun z => V (V.symm z)) '' H = H := by
    ext y; simp
  rw [e2] at e1
  rw [← e1]
  exact hR (V x) ⟨x, hx, rfl⟩ hn

private def verticalRotationI_isometry : E3 ≃ᵢ E3 :=
  (HelicoidSpatialFrame.mk
    { toLinearMap := (verticalRotation I).toLinearMap
      invFun := verticalRotation (-I)
      left_inv := fun v => by
        ext j; fin_cases j <;> simp [verticalRotation_apply]
      right_inv := fun v => by
        ext j; fin_cases j <;> simp [verticalRotation_apply]
      continuous_toFun := (verticalRotation I).continuous
      continuous_invFun := (verticalRotation (-I)).continuous }
    (fun u v => by
      simp [verticalRotation_apply, dotProduct, Fin.sum_univ_three]; ring)
    0).isometry

private theorem verticalRotationI_isometry_apply (v : Fin 3 → ℝ) :
    verticalRotationI_isometry (coordinateToEuclidean v) =
      coordinateToEuclidean (verticalRotation I v) := by
  apply PiLp.ext; intro j
  fin_cases j <;> simp [verticalRotationI_isometry, HelicoidSpatialFrame.isometry,
    HelicoidSpatialFrame.homeo, euclideanOrientationIsometry, verticalRotation_apply]

/-- Exact data of Construction-Theorem 2.9(2) and 2.9(3) (`consthm:bb`, `main_sysv2.tex:568–569`):
a compact Riemann surface `model` with puncture `point`, conformal equivalence `marking`
with `M`, a rigid Euclidean frame `frame`, a centered holomorphic chart `chart` at `point`,
double poles of the height differential `dh'` and logarithmic Gauss differential `Ω' = dg'/g'`
at `point` (`CompactDoublePoleModel`), together with a real constant `pitch` (`α' ∈ ℝ`) such that
`Ω' - i α' dh'` extends holomorphically across `point`. -/
structure Construction29Parts23Model {M : Type*} [TopologicalSpace M] (X : M → Fin 3 → ℝ)
    extends CompactDoublePoleModel X where
  pitch : ℝ
  remainder : ∃ Q : ℂ → ℂ, AnalyticAt ℂ Q 0 ∧ ∀ᶠ z in 𝓝[≠] (0 : ℂ),
    immersionGaussLogDerivative (frame.homeo ∘ spatial ∘ chart.symm) z -
      I * (pitch : ℂ) * immersionComplexCoefficient (frame.homeo ∘ spatial ∘ chart.symm) z 2 = Q z

private theorem abstract_conformal_filling_double_pole_end_germ
    {M N : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ,ℂ) ω M]
    [TopologicalSpace N] [T2Space N] [CompactSpace N] [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ,ℂ) ω N]
    (b : M) (p : N) (j : M ≃ₜ {q : N // q ≠ p})
    (hj : IsLocalDiffeomorph 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (fun x => (j x).1))
    (χ : OpenPartialHomeomorph N ℂ) (hχ : χ ∈ IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω N)
    (hp : p ∈ χ.source) (h0 : χ p = 0)
    (X : M → Fin 3 → ℝ) (Z : N → Fin 3 → ℝ) (hZ : ∀ x, Z (j x).1 = X x)
    (hh : MeromorphicAt (fun z => immersionComplexCoefficient (Z ∘ χ.symm) z 2) 0)
    (hho : meromorphicOrderAt (fun z => immersionComplexCoefficient (Z ∘ χ.symm) z 2) 0 = -2)
    (hg : MeromorphicAt (immersionGaussLogDerivative (Z ∘ χ.symm)) 0)
    (hgo : meromorphicOrderAt (immersionGaussLogDerivative (Z ∘ χ.symm)) 0 = -2) :
    ∃ P : GeometricDoublePoleEnd X,
      (immersionComplexCoefficient (X ∘ P.endChart.coord.symm) =ᶠ[𝓝[≠] (0 : ℂ)]
        immersionComplexCoefficient (Z ∘ χ.symm)) ∧
      (immersionGaussLogDerivative (X ∘ P.endChart.coord.symm) =ᶠ[𝓝[≠] (0 : ℂ)]
        immersionGaussLogDerivative (Z ∘ χ.symm)) := by
  obtain ⟨S, hm, D, hDx, hinf, hinc⟩ := abstract_punctured_conformal_filling p j hj
  let _ := S
  have hman : IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) := hm
  let d := D.toHomeomorph.toOpenPartialHomeomorph.trans χ
  have hd : d ∈ IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω (OnePoint M) := by
    apply d.mem_maximalAtlas_of_contMDiffOn
    · intro q hq
      exact ((contMDiffAt_of_mem_maximalAtlas hχ hq.2).comp q D.contMDiff.contMDiffAt).contMDiffWithinAt
    · intro w hw
      exact (D.symm.contMDiff.contMDiffAt.comp w (contMDiffAt_symm_of_mem_maximalAtlas hχ hw.1)).contMDiffWithinAt
  have hmem : D OnePoint.infty ∈ χ.source := hinf.symm ▸ hp
  have hs0 : OnePoint.infty ∈ d.source := ⟨mem_univ _, hmem⟩
  have hdz : d OnePoint.infty = 0 := (congrArg χ hinf).trans h0
  have he : ((fun q : OnePoint M => q.elim 0 X) ∘ d.symm) =ᶠ[𝓝[≠] (0 : ℂ)] Z ∘ χ.symm := by
    have ht : (0 : ℂ) ∈ χ.target := h0 ▸ χ.map_source hp
    filter_upwards [nhdsWithin_le_nhds (χ.open_target.mem_nhds ht), self_mem_nhdsWithin] with w hw hn
    have hwp : χ.symm w ≠ p := fun h => hn ((χ.right_inv hw).symm.trans ((congrArg χ h).trans h0))
    let a : {q : N // q ≠ p} := ⟨χ.symm w, hwp⟩
    let x := j.symm a
    have hx : (j x).1 = χ.symm w := congrArg Subtype.val (j.apply_symm_apply a)
    have hx' : D.symm (χ.symm w) = (x : OnePoint M) :=
      D.toHomeomorph.symm_apply_eq.mpr ((hDx x).trans hx).symm
    change (D.symm (χ.symm w)).elim 0 X = Z (χ.symm w)
    rw [hx', ← hx]
    exact (hZ x).symm
  obtain ⟨E, heE, hsE, hiE⟩ := compact_point_chart_gives_punctured_end b d hs0 hdz
  have hc : E.coord ∈ IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M := by
    apply E.coord.mem_maximalAtlas_of_contMDiffOn
    · intro x hx
      have h := (contMDiffAt_of_mem_maximalAtlas hd (hsE x hx)).comp x (hinc x).contMDiffAt
      exact (h.congr_of_eventuallyEq (Eventually.of_forall heE)).contMDiffWithinAt
    · intro w hw
      have hwt : w ∈ d.target := by
        have h := d.map_source (hsE _ (E.coord.map_target hw))
        rwa [← heE, E.coord.right_inv hw] at h
      have h := ((hiE w hw) ▸ conformal_filling_finite_projection hinc b (E.coord.symm w)).comp w
        (contMDiffAt_symm_of_mem_maximalAtlas hd hwt)
      apply ContMDiffAt.contMDiffWithinAt
      apply h.congr_of_eventuallyEq
      filter_upwards [E.coord.open_target.mem_nhds hw] with v hv
      exact congrArg (fun q : OnePoint M => q.elim b id) (hiE v hv)
  have heq : (X ∘ E.coord.symm) =ᶠ[𝓝[≠] (0 : ℂ)] ((fun q : OnePoint M => q.elim 0 X) ∘ d.symm) := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) E.radius_pos),
      self_mem_nhdsWithin] with w hw hn
    exact congrArg (fun q : OnePoint M => q.elim 0 X) (hiE w (E.mem_target_of_ball_ne hw hn))
  obtain ⟨hcoeff, hlog⟩ := spatial_equal_germ_end_coefficients (heq.trans he)
  have hh' := hcoeff.fun_comp (fun A => A 2)
  exact ⟨⟨E, hc, hh.congr hh'.symm, (meromorphicOrderAt_congr hh').trans hho,
    hg.congr hlog.symm, (meromorphicOrderAt_congr hlog).trans hgo⟩, hcoeff, hlog⟩

/-- **Construction-Theorem 2.9(2)+(3) ⟹ 2.9(4) (Unconditional for EVERY raw `PaperSurface`)**:
given ANY Bernstein–Breiner compactification with double poles and holomorphic logarithmic
remainder (`Construction29Parts23Model s.position`) on ANY raw `PaperSurface s` (no straight
lines, no symmetry, no flux or asymptotic hypothesis), `s.image` is unconditionally asymptotic
to a helicoid `H` (`IsHelicoid H ∧ DistTendsToZero s.image H`). -/
theorem paper_construction_2_9_part_4_of_parts_2_3 (s : PaperSurface)
    (A : Construction29Parts23Model s.position) :
    ∃ H : Set E3, IsHelicoid H ∧ DistTendsToZero s.image H := by
  have transfer {e : OpenPartialHomeomorph s.carrier ℂ} (h : InducedIsothermalChart s.position e) :
      HarmonicImmersionChart s.position e :=
    real_minimal_isothermal_chart_harmonic s.smooth s.immersion s.minimal h
  obtain ⟨S, man, iso, mark⟩ :=
    puncture_pullback_isothermal_atlas A.point A.marking s.position A.spatial A.agrees A.isothermal
  let _ := S
  let _ := man
  let _ := punctured_complex_curve_noncompact A.point
  let _ : NoncompactSpace s.carrier := ⟨fun h => noncompact_univ {q : A.model // q ≠ A.point} (by
    simpa only [image_univ, A.marking.surjective.range_eq] using h.image A.marking.continuous)⟩
  let F := A.frame
  let Y := F.homeo ∘ s.position
  have cy : IsClosedEmbedding Y := F.homeo.isClosedEmbedding.comp s.closedEmbedding
  have harm := fun e he => transfer (iso e he)
  have yc := orthogonal_affine_harmonic_charts s.position harm F.linear.toLinearEquiv F.orthogonal F.offset
  let _ := punctured_torus_is_path_connected s.modelTorus
  obtain ⟨b₀⟩ := Nonempty.map s.topologicalType.symm (inferInstance : Nonempty {q : PeriodTorus s.modelTorus // q ≠ 0})
  obtain ⟨P, hcoeff_P, hlog_P⟩ := abstract_conformal_filling_double_pole_end_germ b₀ A.point A.marking mark
    A.chart A.holomorphic A.end_mem A.centered Y (F.homeo ∘ A.spatial)
    (fun x => congrArg F.homeo (A.agrees x)) A.height A.heightOrder A.gauss A.gaussOrder
  obtain ⟨Rp, hRp_pos, hRp_zero⟩ :=
    physical_harmonic_end_zero_peripheral_flux yc P.endChart P.holomorphic 2
  have hperiod (R₀ : ℝ) (hR₀ : 0 < R₀) : ∃ r ∈ Ioo (0 : ℝ) R₀,
      (∮ z in C(0, r), immersionComplexCoefficient (Y ∘ P.endChart.coord.symm) z 2) = 0 := by
    let r := min Rp R₀ / 2
    have hlt : r < min Rp R₀ := half_lt_self (lt_min hRp_pos hR₀)
    exact ⟨r, ⟨half_pos (lt_min hRp_pos hR₀), hlt.trans_le (min_le_right _ _)⟩,
      hRp_zero r ⟨half_pos (lt_min hRp_pos hR₀), hlt.trans_le (min_le_left _ _)⟩⟩
  obtain ⟨Q, hQa, hQeq⟩ := A.remainder
  have hrem_P : ∃ Q : ℂ → ℂ, AnalyticAt ℂ Q 0 ∧ ∀ᶠ w in 𝓝[≠] (0 : ℂ),
      immersionGaussLogDerivative (Y ∘ P.endChart.coord.symm) w -
        I * (A.pitch : ℂ) * immersionComplexCoefficient (Y ∘ P.endChart.coord.symm) w 2 = Q w := by
    refine ⟨Q, hQa, ?_⟩
    filter_upwards [hcoeff_P, hlog_P, hQeq] with w hcw hlw hqw
    rw [hlw, hcw]
    exact hqw
  obtain ⟨D₀, _, hbase₀⟩ := geometric_exterior_of_cap_differentials yc P hperiod hrem_P
  have reg₀ : ∀ᶠ w in cobounded ℂ, DifferentiableAt ℝ (Y ∘ D₀.chart.symm) w :=
    exterior_immersion_eventually_differentiable Y yc D₀.holomorphic D₀.target
  let k : ℝ := D₀.pitch
  have hk : k ≠ 0 := D₀.pitch_ne
  obtain ⟨D, hD_pitch, hD_corr0⟩ := D₀.scaled reg₀ hk
  have hD_pitch1 : D.pitch = 1 := by rw [hD_pitch]; exact div_self hk
  have hD_corr_zero : D.correction 0 = 0 := hD_corr0.trans hbase₀
  let Y₁ : s.carrier → Fin 3 → ℝ := fun x => k • Y x
  have yc₁ : ∀ e ∈ atlas ℂ s.carrier, HarmonicImmersionChart Y₁ e :=
    fun e he => harmonicImmersionChart_const_smul (yc e he) hk
  have hY₁_cont : Continuous Y₁ := (continuous_const_smul k).comp cy.continuous
  let _ : LocallyCompactSpace s.carrier := ChartedSpace.locallyCompactSpace ℂ s.carrier
  have tails : HasConnectedCompactTails s.carrier :=
    homeomorphic_punctured_surface_connected_tails (0 : PeriodTorus s.modelTorus) s.topologicalType
  have hesc : Tendsto (fun x => ‖D.chart x‖) (cocompact s.carrier) atTop :=
    true_exterior_height_coordinate_escapes tails D.chart D.target D.core _
      ((continuous_apply 2).comp hY₁_cont) D.heightOffset D.height
  let E_end : PuncturedComplexEnd s.carrier :=
    exteriorCoordinateComplexEnd D.chart D.positive D.target D.core hesc
  have hE_hol : E_end.coord ∈ IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω s.carrier :=
    reciprocalExteriorChart_mem_maximalAtlas D.chart D.positive D.target D.holomorphic
  -- Peripheral zero flux on all three coordinates from PhysicalEndPeripheralResidue
  have hflux_each (j : Fin 3) : ∃ Rf : ℝ, 0 < Rf ∧ ∀ rf ∈ Ioo (0 : ℝ) Rf,
      (∮ z in C(0, rf), immersionComplexCoefficient (Y₁ ∘ E_end.coord.symm) z j) = 0 :=
    physical_harmonic_end_zero_peripheral_flux yc₁ E_end hE_hol j
  choose Rf hRf_pos hRf_zero using hflux_each
  -- Pick a single large radius R so D.correction is analytic on ball 0 R⁻¹, D.gauss holds, etc.
  have hD_an_nhds : ∀ᶠ z in 𝓝 (0 : ℂ), AnalyticAt ℂ D.correction z :=
    D.analytic.eventually_analyticAt
  obtain ⟨δ_an, hδ_an_pos, hδ_an⟩ := Metric.eventually_nhds_iff.mp hD_an_nhds
  obtain ⟨R_g, hR_g⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).mem_iff.mp D.gauss
  let R_an : ℝ := δ_an⁻¹
  let R : ℝ := max (max D.radius R_g) R_an + 1
  have hR_pos : 0 < R := by
    have : 0 < D.radius := D.positive
    dsimp only [R]; linarith [le_max_left D.radius R_g, le_max_left (max D.radius R_g) R_an]
  have hR_gt_rad : D.radius < R := by
    dsimp only [R]; linarith [le_max_left D.radius R_g, le_max_left (max D.radius R_g) R_an]
  have hR_gt_g : R_g < R := by
    dsimp only [R]; linarith [le_max_right D.radius R_g, le_max_left (max D.radius R_g) R_an]
  have hR_gt_an : R_an < R := by
    dsimp only [R]; linarith [le_max_right (max D.radius R_g) R_an]
  -- Pick a small peripheral radius rf ∈ (0, min(Rf j, E_end.radius, R⁻¹))
  let Rf_min : ℝ := min (min (Rf 0) (Rf 1)) (Rf 2)
  have hRf_min_pos : 0 < Rf_min := lt_min (lt_min (hRf_pos 0) (hRf_pos 1)) (hRf_pos 2)
  let rf : ℝ := min (min Rf_min E_end.radius) R⁻¹ / 2
  have hrf_pos : 0 < rf := half_pos (lt_min (lt_min hRf_min_pos E_end.radius_pos) (inv_pos.mpr hR_pos))
  have hrf_lt_Rf (j : Fin 3) : rf < Rf j := by
    have h1 : rf < Rf_min := (half_lt_self (lt_min (lt_min hRf_min_pos E_end.radius_pos)
      (inv_pos.mpr hR_pos))).trans_le ((min_le_left _ _).trans (min_le_left _ _))
    fin_cases j
    · exact h1.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    · exact h1.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    · exact h1.trans_le (min_le_right _ _)
  have hrf_lt_end : rf < E_end.radius :=
    (half_lt_self (lt_min (lt_min hRf_min_pos E_end.radius_pos)
      (inv_pos.mpr hR_pos))).trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hrf_lt_invR : rf < R⁻¹ :=
    (half_lt_self (lt_min (lt_min hRf_min_pos E_end.radius_pos)
      (inv_pos.mpr hR_pos))).trans_le (min_le_right _ _)
  let r : ℝ := rf⁻¹
  have hr_gt_R : R < r := by
    dsimp only [r]
    rw [lt_inv_comm₀ hR_pos hrf_pos]
    exact hrf_lt_invR
  -- Verify all hypotheses of zero_flux_helicoidal_end_arbitrarily_thin on X_ext := Y₁ ∘ D.chart.symm
  let X_ext : ℂ → Fin 3 → ℝ := Y₁ ∘ D.chart.symm
  let F_ext : ℂ → ℂ := fun w => D.correction w⁻¹
  have hF_tendsto : Tendsto F_ext (cobounded ℂ) (𝓝 0) := by
    have hinv : Tendsto (fun w : ℂ => w⁻¹) (cobounded ℂ) (𝓝 0) :=
      tendsto_inv₀_cobounded
    simpa only [F_ext, Function.comp_def, hD_corr_zero] using D.analytic.continuousAt.tendsto.comp hinv
  have hF_hol : ∀ w : ℂ, R < ‖w‖ → DifferentiableAt ℂ F_ext w := by
    intro w hw
    have hw_ne : w ≠ 0 := norm_pos_iff.mp (hR_pos.trans hw)
    have hwinv_lt : dist w⁻¹ 0 < δ_an := by
      rw [dist_zero_right, norm_inv]
      have : R_an < ‖w‖ := hR_gt_an.trans hw
      rw [inv_lt_comm₀ (norm_pos_iff.mpr hw_ne) hδ_an_pos]
      exact this
    exact (hδ_an hwinv_lt).differentiableAt.comp w (differentiableAt_inv hw_ne)
  have hX_harm : HarmonicImmersionChart Y₁ D.chart :=
    harmonic_immersion_chart_maximal yc₁ D.holomorphic
  have hX_deriv : ∀ w : ℂ, R < ‖w‖ →
      HasFDerivAt X_ext (nullRealDerivative (weierstrassTriple (Complex.exp (I * w + F_ext w)) 1)) w := by
    intro w hw
    have hw_tgt : w ∈ D.chart.target := by rw [D.target]; exact hR_gt_rad.trans hw
    have ha := hX_harm w hw_tgt
    have hdiff : DifferentiableAt ℝ X_ext w :=
      (analyticAt_pi_iff.mpr fun j => _root_.HarmonicAt.analyticAt (ha.1 j)).differentiableAt
    have hnull : ComplexNull (immersionComplexCoefficient X_ext w) :=
      immersionComplexCoefficient_null ha.2.1
    have hloc_h : (fun z => X_ext z 2) =ᶠ[𝓝 w] (fun z : ℂ => D.heightOffset + z.re) := by
      filter_upwards [D.chart.open_target.mem_nhds hw_tgt] with z hz
      have hht := D.height (D.chart.symm z) (D.chart.map_target hz)
      rw [D.chart.right_inv hz] at hht
      exact hht
    have hp2 : immersionComplexCoefficient X_ext w 2 = 1 := by
      change scalarComplexCoefficient (fun z => X_ext z 2) w = 1
      have hsame : scalarComplexCoefficient (fun z => X_ext z 2) w =
          scalarComplexCoefficient (fun z : ℂ => D.heightOffset + z.re) w := by
        unfold scalarComplexCoefficient; rw [hloc_h.fderiv_eq]
      exact hsame.trans (scalarComplexCoefficient_of_real_part (hasDerivAt_id w) D.heightOffset)
    have hgw : nullGauss (immersionComplexCoefficient X_ext w) = Complex.exp (I * w + F_ext w) := by
      have hw_compl : w ∈ (closedBall (0 : ℂ) R_g)ᶜ := by
        rw [mem_compl_iff, mem_closedBall, dist_zero_right, not_le]
        exact hR_gt_g.trans hw
      have hg := hR_g.2 hw_compl
      change nullGauss (immersionComplexCoefficient X_ext w) =
        Complex.exp (I * (D.pitch : ℂ) * w + D.correction w⁻¹) at hg
      rw [hD_pitch1, Complex.ofReal_one, mul_one] at hg
      exact hg
    have htriple := weierstrassTriple_of_nullGauss_height_one hnull hp2 hgw
    rw [← htriple]
    exact immersionComplexCoefficient_hasFDerivAt hdiff
  have hflux_zero : ∀ j : Fin 3, (exteriorFluxCircle hR_pos hr_gt_R).spatialConormalFlux X_ext j = 0 := by
    intro j
    have hcont : ContinuousOn (fun w => immersionComplexCoefficient X_ext w j) {w : ℂ | R < ‖w‖} := by
      intro w hw
      have hw_tgt : w ∈ D.chart.target := by rw [D.target]; exact hR_gt_rad.trans hw
      exact (scalarComplexCoefficient_analyticAt ((hX_harm w hw_tgt).1 j)).continuousAt.continuousWithinAt
    have hhd : ∀ w : ℂ, R < ‖w‖ → HasFDerivAt X_ext (nullRealDerivative (immersionComplexCoefficient X_ext w)) w := by
      intro w hw
      have hw_tgt : w ∈ D.chart.target := by rw [D.target]; exact hR_gt_rad.trans hw
      have hdiff : DifferentiableAt ℝ X_ext w :=
        (analyticAt_pi_iff.mpr fun i => _root_.HarmonicAt.analyticAt ((hX_harm w hw_tgt).1 i)).differentiableAt
      exact immersionComplexCoefficient_hasFDerivAt hdiff
    have hhn : ∀ w : ℂ, R < ‖w‖ → ComplexNull (immersionComplexCoefficient X_ext w) := by
      intro w hw
      have hw_tgt : w ∈ D.chart.target := by rw [D.target]; exact hR_gt_rad.trans hw
      exact immersionComplexCoefficient_null (hX_harm w hw_tgt).2.1
    rw [(exteriorFluxCircle hR_pos hr_gt_R).spatialConormalFlux_eq_im X_ext
      (immersionComplexCoefficient X_ext) hhd hhn j hcont]
    have hint_eq : (exteriorFluxCircle hR_pos hr_gt_R).integral
        (fun w => immersionComplexCoefficient X_ext w j) =
        ∮ w in C(0, r), immersionComplexCoefficient X_ext w j := by
      simp only [exteriorFluxCircle, ComplexPeriodArc.integral, circleIntegral, deriv_circleMap, smul_eq_mul]
    rw [hint_eq]
    have hcirc0 : (∮ w in C(0, r), immersionComplexCoefficient X_ext w j) = 0 := by
      have hper0 := hRf_zero j rf ⟨hrf_pos, hrf_lt_Rf j⟩
      have hagree : ∀ z ∈ sphere (0 : ℂ) rf,
          immersionComplexCoefficient (Y₁ ∘ E_end.coord.symm) z j =
            (-1 / z ^ 2) * immersionComplexCoefficient X_ext z⁻¹ j := by
        intro z hz
        rw [mem_sphere_zero_iff_norm] at hz
        have hz_ne : z ≠ 0 := norm_pos_iff.mp (hz ▸ hrf_pos)
        have hzinv_gt : R < ‖z⁻¹‖ := by
          rw [norm_inv, hz]; exact hr_gt_R
        have hzinv_tgt : z⁻¹ ∈ D.chart.target := by
          rw [D.target]; exact hR_gt_rad.trans hzinv_gt
        have hdiff_inv : DifferentiableAt ℝ X_ext z⁻¹ :=
          (analyticAt_pi_iff.mpr fun i => _root_.HarmonicAt.analyticAt ((hX_harm z⁻¹ hzinv_tgt).1 i)).differentiableAt
        have hfun_eq : (Y₁ ∘ E_end.coord.symm) = (X_ext ∘ fun w : ℂ => w⁻¹) := rfl
        rw [hfun_eq]
        have hi : HasDerivAt (fun w : ℂ => w⁻¹) (-1 / z ^ 2) z := by
          simpa only [neg_div, one_div] using hasDerivAt_inv hz_ne
        exact immersionComplexCoefficient_comp_holomorphic hdiff_inv hi j
      have hci : (∮ z in C(0, rf), immersionComplexCoefficient (Y₁ ∘ E_end.coord.symm) z j) =
          ∮ z in C(0, rf), (-1 / z ^ 2) * immersionComplexCoefficient X_ext z⁻¹ j :=
        circleIntegral.integral_congr hrf_pos.le hagree
      rw [hci, circleIntegral_reciprocal_weierstrass hrf_pos (fun w => immersionComplexCoefficient X_ext w j)] at hper0
      exact neg_eq_zero.mp hper0
    rw [hcirc0, Complex.zero_im]
  -- Apply zero_flux_helicoidal_end_arbitrarily_thin!
  obtain ⟨b, hthin⟩ := zero_flux_helicoidal_end_arbitrarily_thin hR_pos hr_gt_R hF_tendsto hF_hol hX_deriv hflux_zero
  -- Undo scaling k ≠ 0 and Euclidean isometry V : x ↦ verticalRotation I (F.homeo x - k⁻¹ • b)
  let V_trans : E3 ≃ᵢ E3 := IsometryEquiv.addRight (-(coordinateToEuclidean (k⁻¹ • b)))
  let V : E3 ≃ᵢ E3 := (F.isometry.trans V_trans).trans verticalRotationI_isometry
  have hV_apply (p : s.carrier) :
      k • V (coordinateToEuclidean (s.position p)) =
        coordinateToEuclidean (verticalRotation I (Y₁ p - b)) := by
    have h1 : F.isometry (coordinateToEuclidean (s.position p)) = coordinateToEuclidean (Y p) := by
      apply PiLp.ext; intro j
      fin_cases j <;> simp [F, Y, HelicoidSpatialFrame.isometry, HelicoidSpatialFrame.homeo,
        euclideanOrientationIsometry]
    have h2 : V_trans (coordinateToEuclidean (Y p)) = coordinateToEuclidean (Y p - k⁻¹ • b) := by
      apply PiLp.ext; intro j
      change Y p j + -(k⁻¹ * b j) = Y p j - k⁻¹ * b j
      ring
    change k • verticalRotationI_isometry (V_trans (F.isometry (coordinateToEuclidean (s.position p)))) = _
    rw [h1, h2, verticalRotationI_isometry_apply]
    apply PiLp.ext; intro j
    have hlin : k • verticalRotation I (Y p - k⁻¹ • b) = verticalRotation I (Y₁ p - b) := by
      rw [← map_smul, smul_sub, smul_smul, mul_inv_cancel₀ hk, one_smul]
    exact congrFun hlin j
  refine ⟨V.symm '' helicoidSurface k⁻¹, ⟨V.symm '' x3Axis, V.symm, k⁻¹, inv_ne_zero hk, rfl, rfl⟩, ?_⟩
  apply dist_tends_isometry_image V
  intro ε hε
  have hε_pos : 0 < |k| * ε / 2 := by positivity
  obtain ⟨S₀, hS₀⟩ := hthin (|k| * ε / 2) hε_pos
  -- Complement of {p ∈ D.chart.source | max S₀ D.radius < ‖D.chart p‖} is compact in s.carrier
  let S₁ : ℝ := max S₀ D.radius + 1
  have hS₁_gt_rad : D.radius < S₁ := by dsimp only [S₁]; linarith [le_max_right S₀ D.radius]
  have hS₁_gt_S0 : S₀ < S₁ := by dsimp only [S₁]; linarith [le_max_left S₀ D.radius]
  have hK_compact : ∃ K' : Set s.carrier, IsCompact K' ∧
      ∀ p : s.carrier, p ∉ K' → p ∈ D.chart.source ∧ S₁ < ‖D.chart p‖ := by
    have hmem_src : D.chart.source ∈ cocompact s.carrier := by
      simpa only [compl_compl] using D.core.compl_mem_cocompact
    have hmem_far : {p : s.carrier | S₁ < ‖D.chart p‖} ∈ cocompact s.carrier :=
      hesc.eventually_gt_atTop S₁
    obtain ⟨K', hK'_comp, hK'_sub⟩ := mem_cocompact.mp (Filter.inter_mem hmem_src hmem_far)
    exact ⟨K', hK'_comp, fun p hp => hK'_sub hp⟩
  obtain ⟨K', hK'_comp, hK'_out⟩ := hK_compact
  obtain ⟨B, hB⟩ := (hK'_comp.image (V.continuous.comp (coordinateToEuclidean.continuous.comp
    s.closedEmbedding.continuous))).isBounded.subset_closedBall (0 : E3)
  refine ⟨B + 1, ?_⟩
  rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩ hnorm
  have hp_out : p ∉ K' := by
    intro hmem
    have := hB ⟨p, hmem, rfl⟩
    rw [mem_closedBall, dist_zero_right] at this
    change ‖V (coordinateToEuclidean (s.position p))‖ ≤ B at this
    change B + 1 ≤ ‖V (coordinateToEuclidean (s.position p))‖ at hnorm
    linarith
  obtain ⟨hp_src, hp_gt⟩ := hK'_out p hp_out
  let w : ℂ := D.chart p
  have hw_gt : S₀ < ‖w‖ := hS₁_gt_S0.trans hp_gt
  obtain ⟨htgt, hdist⟩ := hS₀ w hw_gt
  have hX_eq : X_ext w = Y₁ p := congrArg Y₁ (D.chart.left_inv hp_src)
  rw [hX_eq] at htgt hdist
  have htube : paperTubeCoordinates (k • V (coordinateToEuclidean (s.position p))) =
      coordinateToTube (verticalRotation I (Y₁ p - b)) := by
    rw [hV_apply p]
    rfl
  have hmem_tube : k • V (coordinateToEuclidean (s.position p)) ∈ paperDistanceTube :=
    (paperTubeCoordinates_mem_target _).mp (htube.symm ▸ htgt)
  have hinf1 : infDist (k • V (coordinateToEuclidean (s.position p))) (helicoidSurface 1) ≤ |k| * ε / 2 := by
    rw [← paperSignedDistance_abs hmem_tube]
    change |helicoidSignedDistance (paperTubeCoordinates (k • V (coordinateToEuclidean (s.position p))))| ≤ _
    rw [htube]
    exact hdist
  have hinf_scale : infDist (k • V (coordinateToEuclidean (s.position p))) (helicoidSurface 1) =
      |k| * infDist (V (coordinateToEuclidean (s.position p))) (helicoidSurface k⁻¹) := by
    have hS : helicoidSurface 1 = (fun z : E3 => k • z) '' helicoidSurface k⁻¹ := by
      rw [← scale_helicoidSurface k hk, image_image]
      ext z; simp [smul_smul, mul_inv_cancel₀ hk]
    rw [hS, infDist_smul_eq k hk]
  rw [hinf_scale] at hinf1
  have hk_pos : 0 < |k| := abs_pos.mpr hk
  have hle : infDist (V (coordinateToEuclidean (s.position p))) (helicoidSurface k⁻¹) ≤ ε / 2 := by
    have : |k| * infDist (V (coordinateToEuclidean (s.position p))) (helicoidSurface k⁻¹) ≤ |k| * (ε / 2) := by
      linarith
    exact le_of_mul_le_mul_left this hk_pos
  change infDist (V (coordinateToEuclidean (s.position p))) (helicoidSurface k⁻¹) < ε
  linarith

/-- Global Construction-Theorem 2.9(2)+(3) ⟹ Construction-Theorem 2.9(4)
(`BernsteinBreinerAsymptoticHelicoid`). -/
theorem bernstein_breiner_asymptotic_helicoid_of_parts_2_3
    (h23 : ∀ s : PaperSurface, Nonempty (Construction29Parts23Model s.position)) :
    BernsteinBreinerAsymptoticHelicoid := by
  rintro M ⟨s, rfl⟩
  obtain ⟨A⟩ := h23 s
  exact paper_construction_2_9_part_4_of_parts_2_3 s A

/-- Theorem 1.2 (`Paper.Theorem12`) reduced directly to Construction-Theorem 2.9(2)+(3) on
two-axis surfaces (combined with `theorem_1_2_given_asymptotic_helicoids` from
`PaperMainTheorems`). -/
theorem theorem_1_2_of_two_axis_parts_2_3
    (hMain : Theorem12GivenAsymptoticHelicoids)
    (h23 : ∀ s : PaperSurface, ContainsOrthogonalLines s.image →
      Nonempty (Construction29Parts23Model s.position)) :
    Theorem12 := by
  intro M₁ M₂ h₁ o₁ h₂ o₂
  obtain ⟨s₁, rfl⟩ := h₁
  obtain ⟨s₂, rfl⟩ := h₂
  obtain ⟨A₁⟩ := h23 s₁ o₁
  obtain ⟨A₂⟩ := h23 s₂ o₂
  exact hMain s₁.image s₂.image ⟨s₁, rfl⟩ o₁
    (paper_construction_2_9_part_4_of_parts_2_3 s₁ A₁)
    ⟨s₂, rfl⟩ o₂
    (paper_construction_2_9_part_4_of_parts_2_3 s₂ A₂)

end TwoAxisHelicoid.Paper
