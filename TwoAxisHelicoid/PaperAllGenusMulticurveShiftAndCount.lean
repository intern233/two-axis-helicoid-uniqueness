import TwoAxisHelicoid.PaperCompactMultipleCurveResolution
import TwoAxisHelicoid.PaperActualSelfCrossingSpinCorrection
import TwoAxisHelicoid.PaperActualTransverseSpinCorrection
import TwoAxisHelicoid.PaperSelfTransverseDoublePoints
import TwoAxisHelicoid.PaperEverySurfaceFiniteTransverseCurves
import TwoAxisHelicoid.PaperAllGenusSpinInvariance

/-!
# General-Position Smooth Multicurves on Arbitrary Riemann Surfaces: Shifts, Reindexing, and Finite Crossings

Core infrastructure for all-genus embedded multicurve resolution:
1. Canonical `OrientationCircle` coordinate `circleCoord : OrientationCircle → [0, 1)`.
2. Parametric shift `regularSpinCurveShift` conserving `tangentClass`, `H₁`, and `spinValue`.
3. `SmoothGeneralPositionMulticurve Y`: finite crossing set `crossingPairs_finite`,
   `crossingCount`, zero-crossing embedding/disjointness criterion, reindexing (`reindex`),
   single-curve shifting (`shiftAt`), finite-crossing margin (`exists_other_crossing_margin`),
   and inductive list-head permutation (`list_bring_to_front`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
noncomputable section

namespace TwoAxisHelicoid.Paper

open Complex Set Filter Topology Metric Bundle CategoryTheory
open scoped Topology ContDiff Manifold

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-! ## Section 1: `OrientationCircle` Parameter & Derivative Helpers -/

theorem orientationCircle_coe_eq_iff (a b : ℝ) :
    (a : OrientationCircle) = (b : OrientationCircle) ↔ ∃ k : ℤ, a - b = k := by
  rw [QuotientAddGroup.eq]
  change -a + b ∈ AddSubgroup.zmultiples (1 : ℝ) ↔ ∃ k : ℤ, a - b = k
  rw [AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    simp only [zsmul_eq_mul, mul_one, Int.cast_neg] at hk ⊢
    linarith
  · rintro ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    simp only [zsmul_eq_mul, mul_one, Int.cast_neg]
    linarith

theorem orientationCircle_coe_injOn_Ico {a b : ℝ} (ha : a ∈ Ico (0 : ℝ) 1) (hb : b ∈ Ico (0 : ℝ) 1)
    (h : (a : OrientationCircle) = (b : OrientationCircle)) : a = b := by
  obtain ⟨k, hk⟩ := (orientationCircle_coe_eq_iff a b).mp h
  have hk0 : k = 0 := by
    have hlt1 : (k : ℝ) < 1 := by linarith [ha.2, hb.1]
    have hgt1 : (-1 : ℝ) < (k : ℝ) := by linarith [ha.1, hb.2]
    have h1 : k < 1 := by exact_mod_cast hlt1
    have h2 : -1 < k := by exact_mod_cast hgt1
    omega
  subst hk0
  simp only [Int.cast_zero] at hk
  linarith

theorem orientationCircle_exists_unique_Ico (θ : OrientationCircle) :
    ∃! t : ℝ, t ∈ Ico (0 : ℝ) 1 ∧ (t : OrientationCircle) = θ := by
  induction θ using QuotientAddGroup.induction_on with
  | H x =>
    refine ⟨Int.fract x, ⟨⟨Int.fract_nonneg x, Int.fract_lt_one x⟩, ?_⟩, ?_⟩
    · apply (orientationCircle_coe_eq_iff (Int.fract x) x).mpr
      refine ⟨-⌊x⌋, ?_⟩
      simp only [Int.fract, Int.cast_neg]
      ring
    · rintro y ⟨hy, hyeq⟩
      exact orientationCircle_coe_injOn_Ico hy ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
        (hyeq.trans ((orientationCircle_coe_eq_iff (Int.fract x) x).mpr
          ⟨-⌊x⌋, by simp only [Int.fract, Int.cast_neg]; ring⟩).symm)

def circleCoord (θ : OrientationCircle) : ℝ :=
  (orientationCircle_exists_unique_Ico θ).choose

theorem circleCoord_mem (θ : OrientationCircle) : circleCoord θ ∈ Ico (0 : ℝ) 1 :=
  (orientationCircle_exists_unique_Ico θ).choose_spec.1.1

theorem circleCoord_coe (θ : OrientationCircle) : (circleCoord θ : OrientationCircle) = θ :=
  (orientationCircle_exists_unique_Ico θ).choose_spec.1.2

theorem circleCoord_eq_of_Ico {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    circleCoord (t : OrientationCircle) = t :=
  orientationCircle_coe_injOn_Ico (circleCoord_mem _) ht (circleCoord_coe _)

theorem orientationCircle_mk_Ioo_isOpen (a b : ℝ) :
    IsOpen ((fun t : ℝ => (t : OrientationCircle)) '' Ioo a b) :=
  QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo

theorem orientationCircle_shift_Ioo_isOpen (a ε : ℝ) :
    IsOpen ((fun t : ℝ => ((a + t : ℝ) : OrientationCircle)) '' Ioo (-ε) ε) := by
  have h : (fun t : ℝ => ((a + t : ℝ) : OrientationCircle)) '' Ioo (-ε) ε =
      (fun s : ℝ => (s : OrientationCircle)) '' Ioo (a - ε) (a + ε) := by
    ext θ; constructor
    · rintro ⟨t, ⟨h1, h2⟩, rfl⟩; exact ⟨a + t, ⟨by linarith, by linarith⟩, rfl⟩
    · rintro ⟨s, ⟨h1, h2⟩, rfl⟩; exact ⟨s - a, ⟨by linarith, by linarith⟩, by ring_nf⟩
  rw [h]
  exact orientationCircle_mk_Ioo_isOpen (a - ε) (a + ε)

theorem crossingDeterminant_real_mul (r₁ r₂ : ℝ) (a b : ℂ) :
    crossingDeterminant ((r₁ : ℂ) * a) ((r₂ : ℂ) * b) = r₁ * r₂ * crossingDeterminant a b := by
  simp only [crossingDeterminant, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem deriv_comp_affine_complex {f : ℝ → ℂ} {t c d : ℝ} :
    deriv (fun s : ℝ => f (c * s + d)) t = (c : ℂ) * deriv f (c * t + d) := by
  by_cases hc : c = 0
  · subst hc; simp
  · by_cases hd : DifferentiableAt ℝ f (c * t + d)
    · have hlin : HasDerivAt (fun s : ℝ => c * s + d) c t := by
        simpa using ((hasDerivAt_id t).const_mul c).add_const d
      have hcomp : HasDerivAt (fun s : ℝ => f (c * s + d)) (c • deriv f (c * t + d)) t :=
        hd.hasDerivAt.scomp t hlin
      rw [hcomp.deriv, Complex.real_smul]
    · have hnot : ¬ DifferentiableAt ℝ (fun s : ℝ => f (c * s + d)) t := by
        intro hdiff
        have hlin2 : HasDerivAt (fun u : ℝ => c⁻¹ * (u - d)) c⁻¹ (c * t + d) := by
          simpa using ((hasDerivAt_id (c * t + d)).sub_const d).const_mul c⁻¹
        have hpt : c⁻¹ * (c * t + d - d) = t := by
          rw [add_sub_cancel_right, inv_mul_cancel_left₀ hc]
        have hdiff' : DifferentiableAt ℝ (fun s : ℝ => f (c * s + d)) (c⁻¹ * (c * t + d - d)) := by
          rwa [hpt]
        have hcomp := hdiff'.comp (c * t + d) hlin2.differentiableAt
        have heq : ((fun s : ℝ => f (c * s + d)) ∘ fun u : ℝ => c⁻¹ * (u - d)) = f := by
          ext u; simp [← mul_assoc, mul_inv_cancel₀ hc]
        rw [heq] at hcomp
        exact hd hcomp
      rw [deriv_zero_of_not_differentiableAt hnot, deriv_zero_of_not_differentiableAt hd, mul_zero]

/-! ## Section 2: Parametric Shift of a Smooth Regular Spin Curve -/

/-- Shifting the parameter of a smooth regular spin curve by `a : ℝ` (`θ ↦ u(θ + a)`). -/
def regularSpinCurveShift (u : RegularSpinCurve Y)
    (hu : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ (circleRealParameter u.map)) (a : ℝ) : RegularSpinCurve Y where
  map := ⟨fun θ => u.map (θ + (a : OrientationCircle)),
    u.map.continuous.comp (continuous_id.add continuous_const)⟩
  smooth := by
    change ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (fun t : ℝ => u.map ((t : OrientationCircle) + (a : OrientationCircle)))
    have h1 : (fun t : ℝ => u.map ((t : OrientationCircle) + (a : OrientationCircle))) =
        (fun t : ℝ => (circleRealParameter u.map) (t + a)) := by
      ext t; change u.map ((t : OrientationCircle) + (a : OrientationCircle)) = u.map ((t + a : ℝ) : OrientationCircle)
      rw [QuotientAddGroup.mk_add]
    rw [h1]
    exact (hu.comp (contMDiff_id.add contMDiff_const)).of_le (by simp)
  regular := by
    intro t
    let g : ℝ → ℂ := fun s => chartAt ℂ (u.map ((t + a : ℝ) : OrientationCircle)) (u.map (s : OrientationCircle))
    have h1 : (fun r : ℝ => chartAt ℂ (u.map ((t : OrientationCircle) + (a : OrientationCircle)))
        (u.map ((r : OrientationCircle) + (a : OrientationCircle)))) = fun r => g (r + a) := by
      ext r; simp only [g, QuotientAddGroup.mk_add]
    change deriv (fun r : ℝ => chartAt ℂ (u.map ((t : OrientationCircle) + (a : OrientationCircle)))
      (u.map ((r : OrientationCircle) + (a : OrientationCircle)))) t ≠ 0
    rw [h1, deriv_comp_add_const (f := g) a]
    exact u.regular (t + a)

theorem regularSpinCurveShift_smooth (u : RegularSpinCurve Y)
    (hu : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ (circleRealParameter u.map)) (a : ℝ) :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ (circleRealParameter (regularSpinCurveShift u hu a).map) := by
  have h1 : (circleRealParameter (regularSpinCurveShift u hu a).map : ℝ → Y) =
      (fun t : ℝ => circleRealParameter u.map (t + a)) := by
    ext t
    change u.map ((t : OrientationCircle) + (a : OrientationCircle)) = u.map ((t + a : ℝ) : OrientationCircle)
    rw [QuotientAddGroup.mk_add]
  change ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ (circleRealParameter (regularSpinCurveShift u hu a).map : ℝ → Y)
  rw [h1]
  exact hu.comp (contMDiff_id.add contMDiff_const)

theorem regularSpinCurveShift_tangentClass (u : RegularSpinCurve Y)
    (hu : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ (circleRealParameter u.map)) (a : ℝ) :
    (regularSpinCurveShift u hu a).tangentClass = u.tangentClass := by
  let v := regularSpinCurveShift u hu a
  have hv := regularSpinCurveShift_smooth u hu a
  have ru : ∀ t, SmoothRegularSurfaceGerm (circleRealParameter u.map) t := fun t => ⟨hu t, u.regular t⟩
  have rv : ∀ t, SmoothRegularSurfaceGerm (circleRealParameter v.map) t := fun t => ⟨hv t, v.regular t⟩
  let F := scaledCurveRealTangent 1 one_ne_zero (circleRealParameter u.map) ru
  let G := scaledCurveRealTangent 1 one_ne_zero (circleRealParameter v.map) rv
  have hper : Function.Periodic F 1 := scaledRealCircleTangent_periodic u.map ru 1 one_ne_zero
  have hGF : ∀ t : ℝ, G t = F (t + a) := by
    intro t
    have hveq : (circleRealParameter v.map : ℝ → Y) = fun r => circleRealParameter u.map (r + a) := by
      ext r; change u.map ((r : OrientationCircle) + (a : OrientationCircle)) = u.map ((r + a : ℝ) : OrientationCircle)
      rw [QuotientAddGroup.mk_add]
    exact scaled_germ_tangent_of_affine_agreement
      (f := circleRealParameter v.map) (g := circleRealParameter u.map)
      (low := t - 1) (hi := t + 1) (by linarith) (⟨by linarith, by linarith⟩ : t ∈ Icc (t - 1) (t + 1))
      (fun r => r + a) 1 1 1 (by ring) one_ne_zero one_ne_zero
      (by simpa using (hasDerivAt_id t).add_const a)
      (rv t) (ru (t + a)) (fun r _ => congrFun hveq r)
  have hedge_eq : affineCurveEdge G 0 1 = affineCurveEdge F a (a + 1) := by
    apply generalPathEdgeClass_congr_points
    intro s
    rw [affineCurveSegment_apply, affineCurveSegment_apply, hGF]
    apply congrArg F
    ring
  have hzero : affineCurveEdge F a a = 0 := by
    have h : affineCurveEdge F a a = affineCurveEdge F a a + affineCurveEdge F a a :=
      affineCurveEdge_join F a a a
    have h2 := congrArg (fun x => x - affineCurveEdge F a a) h
    simp only [sub_self, add_sub_cancel_right] at h2
    exact h2.symm
  have hcut : affineCurveEdge F 0 1 = affineCurveEdge F a (a + 1) := by
    have h := affineCurveEdge_periodic_cut F hper a a
    rw [hzero, zero_add] at h
    exact h
  apply (ModuleCat.mono_iff_injective ((geometricSingularComplex (SurfaceNonzeroTangent Y)).homologyι 1)).mp inferInstance
  rw [genuineTangentClass_scaled_edge v hv 1 zero_lt_one,
      genuineTangentClass_scaled_edge u hu 1 zero_lt_one]
  exact hedge_eq.trans hcut.symm

theorem regularSpinCurveShift_homology (u : RegularSpinCurve Y)
    (hu : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ (circleRealParameter u.map)) (a : ℝ) :
    geometricCircleHomologyClass (regularSpinCurveShift u hu a).map = geometricCircleHomologyClass u.map := by
  have h := congrArg (geometricSingularH1Map (nonzeroTangentProjection (Y := Y)))
    (regularSpinCurveShift_tangentClass u hu a)
  simpa only [RegularSpinCurve.tangentClass, regularCurveTangentH1_projection] using h

theorem regularSpinCurveShift_spinValue
    (E : Y → Type*) [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)]
    [∀ b, Module ℂ (E b)] [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ, ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := Y)) (hμ : IsSurfaceSpinSquare E μ)
    (u : RegularSpinCurve Y) (hu : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ (circleRealParameter u.map)) (a : ℝ) :
    (regularSpinCurveShift u hu a).spinValue E μ hμ = u.spinValue E μ hμ := by
  rw [RegularSpinCurve.spin_eq_character, RegularSpinCurve.spin_eq_character,
      regularSpinCurveShift_tangentClass u hu a]

/-! ## Section 3: Smooth General-Position Multicurves & Finiteness of Crossings -/

/-- A finite collection of `C^∞` regular closed curves on `Y` in general position:
all coincidences (self-crossings and inter-curve crossings) are transverse, and there are no triple points. -/
structure SmoothGeneralPositionMulticurve (Y : Type)
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] where
  curves : List (RegularSpinCurve Y)
  smooth : ∀ i : Fin curves.length,
    ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ (circleRealParameter curves[i].map)
  transverse : ∀ (i j : Fin curves.length) (a b : ℝ),
    (i, (a : OrientationCircle)) ≠ (j, (b : OrientationCircle)) →
    curves[i].map (a : OrientationCircle) = curves[j].map (b : OrientationCircle) →
    let c := chartAt ℂ (curves[i].map (a : OrientationCircle))
    crossingDeterminant
      (deriv (c ∘ circleRealParameter curves[i].map) a)
      (deriv (c ∘ circleRealParameter curves[j].map) b) ≠ 0
  noTriple : ∀ (i j k : Fin curves.length) (a b c : OrientationCircle),
    curves[i].map a = curves[j].map b →
    curves[j].map b = curves[k].map c →
    (i, a) = (j, b) ∨ (i, a) = (k, c) ∨ (j, b) = (k, c)

namespace SmoothGeneralPositionMulticurve

/-- Total continuous map from the compact disjoint union `Fin n × OrientationCircle` into `Y`. -/
def totalMap (M : SmoothGeneralPositionMulticurve Y) : C(Fin M.curves.length × OrientationCircle, Y) where
  toFun p := M.curves[p.1].map p.2
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro ⟨i, θ⟩
    have hopen : IsOpen ({i} ×ˢ (univ : Set OrientationCircle)) :=
      (isOpen_discrete _).prod isOpen_univ
    have hcont : ContinuousAt (fun p : Fin M.curves.length × OrientationCircle => M.curves[i].map p.2) (i, θ) :=
      (M.curves[i].map.continuous.comp continuous_snd).continuousAt
    refine hcont.congr ?_
    filter_upwards [hopen.mem_nhds ⟨rfl, trivial⟩] with ⟨j, φ⟩ ⟨hj, _⟩
    simp only [mem_singleton_iff] at hj
    subst hj; rfl

/-- Ordered pairs of distinct domain points mapping to the same point of `Y`. -/
def crossingPairs (M : SmoothGeneralPositionMulticurve Y) :
    Set ((Fin M.curves.length × OrientationCircle) × (Fin M.curves.length × OrientationCircle)) :=
  {p | p.1 ≠ p.2 ∧ M.totalMap p.1 = M.totalMap p.2}

theorem crossingPairs_isClosed [T2Space Y] (M : SmoothGeneralPositionMulticurve Y) :
    IsClosed M.crossingPairs := by
  rw [← isOpen_compl_iff]
  rw [isOpen_iff_mem_nhds]
  intro ⟨⟨i, θ₁⟩, ⟨j, θ₂⟩⟩ hnot
  by_cases hneq : M.totalMap (i, θ₁) ≠ M.totalMap (j, θ₂)
  · obtain ⟨U, V, hUo, hVo, h1, h2, hdisj⟩ := t2_separation hneq
    have hopen : IsOpen ((M.totalMap ⁻¹' U) ×ˢ (M.totalMap ⁻¹' V)) :=
      (hUo.preimage M.totalMap.continuous).prod (hVo.preimage M.totalMap.continuous)
    refine Filter.mem_of_superset (hopen.mem_nhds ⟨h1, h2⟩) ?_
    rintro ⟨p, q⟩ ⟨hp, hq⟩ ⟨_, heq⟩
    exact Set.disjoint_left.mp hdisj hp (heq ▸ hq)
  · push Not at hneq
    have hsame : (i, θ₁) = (j, θ₂) := by
      by_contra hne
      exact hnot ⟨hne, hneq⟩
    cases hsame
    obtain ⟨U, hUo, hθU, hinj⟩ := regular_closed_curve_locally_injective M.curves[i] (M.smooth i) θ₁
    let W : Set (Fin M.curves.length × OrientationCircle) := {i} ×ˢ U
    have hWo : IsOpen W := (isOpen_discrete _).prod hUo
    refine Filter.mem_of_superset ((hWo.prod hWo).mem_nhds ⟨⟨rfl, hθU⟩, ⟨rfl, hθU⟩⟩) ?_
    rintro ⟨⟨i₁, φ₁⟩, ⟨i₂, φ₂⟩⟩ ⟨⟨hi₁, hφ₁⟩, ⟨hi₂, hφ₂⟩⟩ ⟨hne, heq⟩
    simp only [mem_singleton_iff] at hi₁ hi₂
    subst hi₁; subst hi₂
    have hφ : φ₁ = φ₂ := hinj hφ₁ hφ₂ heq
    exact hne (Prod.ext rfl hφ)

theorem crossingPairs_finite [T2Space Y] (M : SmoothGeneralPositionMulticurve Y) :
    M.crossingPairs.Finite := by
  have hcomp : IsCompact M.crossingPairs := M.crossingPairs_isClosed.isCompact
  have hdisc : ∀ x : M.crossingPairs, IsOpen ({x} : Set M.crossingPairs) := by
    rintro ⟨⟨⟨i, θ₁⟩, ⟨j, θ₂⟩⟩, hmem⟩
    let a := circleCoord θ₁
    let b := circleCoord θ₂
    have ha : (a : OrientationCircle) = θ₁ := circleCoord_coe θ₁
    have hb : (b : OrientationCircle) = θ₂ := circleCoord_coe θ₂
    have hcross : circleRealParameter M.curves[i].map a = circleRealParameter M.curves[j].map b := by
      change M.curves[i].map (a : OrientationCircle) = M.curves[j].map (b : OrientationCircle)
      rw [ha, hb]; exact hmem.2
    have htr := M.transverse i j a b (by rw [ha, hb]; exact hmem.1) (by rw [ha, hb]; exact hmem.2)
    obtain ⟨ε, hε, hiso⟩ := surface_transverse_coincidence_isolated (M.smooth i) (M.smooth j) a b hcross htr
    let δ := min ε (1 / 4)
    have hδ : 0 < δ := lt_min hε (by norm_num)
    let U₁ : Set (Fin M.curves.length × OrientationCircle) :=
      {i} ×ˢ ((fun t : ℝ => (t : OrientationCircle)) '' Ioo (a - δ) (a + δ))
    let U₂ : Set (Fin M.curves.length × OrientationCircle) :=
      {j} ×ˢ ((fun t : ℝ => (t : OrientationCircle)) '' Ioo (b - δ) (b + δ))
    have hU₁o : IsOpen U₁ := (isOpen_discrete _).prod (orientationCircle_mk_Ioo_isOpen _ _)
    have hU₂o : IsOpen U₂ := (isOpen_discrete _).prod (orientationCircle_mk_Ioo_isOpen _ _)
    rw [isOpen_induced_iff]
    refine ⟨U₁ ×ˢ U₂, hU₁o.prod hU₂o, ?_⟩
    ext ⟨⟨⟨i', φ₁⟩, ⟨j', φ₂⟩⟩, hmem'⟩
    simp only [mem_preimage, mem_singleton_iff, Subtype.mk.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hi', ⟨t₁, ht₁, rfl⟩⟩, ⟨hj', ⟨t₂, ht₂, rfl⟩⟩⟩
      simp only [mem_singleton_iff] at hi' hj'
      subst hi'; subst hj'
      have ht₁b : t₁ ∈ ball a ε := by
        rw [mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [ht₁.1, ht₁.2, min_le_left ε (1 / 4)]
      have ht₂b : t₂ ∈ ball b ε := by
        rw [mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [ht₂.1, ht₂.2, min_le_left ε (1 / 4)]
      have ⟨heq1, heq2⟩ := hiso t₁ ht₁b t₂ ht₂b hmem'.2
      subst heq1; subst heq2
      exact ⟨⟨rfl, ha⟩, ⟨rfl, hb⟩⟩
    · rintro ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      exact ⟨⟨rfl, ⟨a, ⟨by linarith, by linarith⟩, ha⟩⟩, ⟨rfl, ⟨b, ⟨by linarith, by linarith⟩, hb⟩⟩⟩
  have hcomp_sub : IsCompact (univ : Set M.crossingPairs) := (isCompact_iff_compactSpace.mp hcomp).isCompact_univ
  obtain ⟨S, hS⟩ := hcomp_sub.elim_finite_subcover (fun x : M.crossingPairs => ({x} : Set M.crossingPairs))
    hdisc (fun x _ => mem_iUnion.mpr ⟨x, rfl⟩)
  have hfin_sub : (univ : Set M.crossingPairs).Finite := by
    refine (S.finite_toSet.biUnion fun x _ => finite_singleton x).subset ?_
    intro x hx
    obtain ⟨y, hyS, hxy⟩ := mem_iUnion₂.mp (hS hx)
    exact mem_biUnion hyS hxy
  have hEq : Subtype.val '' (univ : Set M.crossingPairs) = M.crossingPairs := by
    ext x; simp
  rw [← hEq]
  exact hfin_sub.image Subtype.val

/-- Number of ordered crossing pairs of `M` (always even: `2 × #crossings`). -/
def crossingCount [T2Space Y] (M : SmoothGeneralPositionMulticurve Y) : ℕ :=
  M.crossingPairs_finite.toFinset.card

theorem crossingCount_eq_zero_iff [T2Space Y] (M : SmoothGeneralPositionMulticurve Y) :
    M.crossingCount = 0 ↔
      (∀ i : Fin M.curves.length, Topology.IsEmbedding M.curves[i].map) ∧
      (∀ i j : Fin M.curves.length, i ≠ j → Disjoint (range M.curves[i].map) (range M.curves[j].map)) := by
  unfold crossingCount
  rw [Finset.card_eq_zero, Finite.toFinset_eq_empty]
  constructor
  · intro hempty
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · have hinj : Function.Injective M.curves[i].map := by
        intro θ₁ θ₂ h
        by_contra hne
        have : ((i, θ₁), (i, θ₂)) ∈ M.crossingPairs := ⟨fun heq => hne (congrArg Prod.snd heq), h⟩
        rw [hempty] at this
        exact this
      exact (M.curves[i].map.continuous.isClosedEmbedding hinj).isEmbedding
    · rw [Set.disjoint_left]
      rintro y ⟨θ₁, rfl⟩ ⟨θ₂, heq⟩
      have : ((i, θ₁), (j, θ₂)) ∈ M.crossingPairs := ⟨fun h => hij (congrArg Prod.fst h), heq.symm⟩
      rw [hempty] at this
      exact this
  · rintro ⟨hemb, hdisj⟩
    ext ⟨⟨i, θ₁⟩, ⟨j, θ₂⟩⟩
    simp only [mem_empty_iff_false, iff_false]
    rintro ⟨hne, heq⟩
    by_cases hij : i = j
    · subst hij
      have hθ : θ₁ = θ₂ := (hemb i).injective heq
      exact hne (Prod.ext rfl hθ)
    · exact Set.disjoint_left.mp (hdisj i j hij) ⟨θ₁, rfl⟩ ⟨θ₂, heq.symm⟩

/-- Reindexing/permuting the curve list preserves `SmoothGeneralPositionMulticurve` and `crossingCount`. -/
def reindex (M : SmoothGeneralPositionMulticurve Y) (L : List (RegularSpinCurve Y))
    (e : Fin L.length ≃ Fin M.curves.length) (he : ∀ i, L[i] = M.curves[e i]) :
    SmoothGeneralPositionMulticurve Y where
  curves := L
  smooth i := by rw [he i]; exact M.smooth (e i)
  transverse i j a b hne hcross := by
    simp only [he i, he j] at hcross ⊢
    exact M.transverse (e i) (e j) a b
      (fun h => by injection h with h1 h2; exact hne (Prod.ext (e.injective h1) h2)) hcross
  noTriple i j k a b c h1 h2 := by
    simp only [he i, he j, he k] at h1 h2
    rcases M.noTriple (e i) (e j) (e k) a b c h1 h2 with h | h | h
    · injection h with h1 h2; exact Or.inl (Prod.ext (e.injective h1) h2)
    · injection h with h1 h2; exact Or.inr (Or.inl (Prod.ext (e.injective h1) h2))
    · injection h with h1 h2; exact Or.inr (Or.inr (Prod.ext (e.injective h1) h2))

theorem reindex_crossingCount [T2Space Y] (M : SmoothGeneralPositionMulticurve Y)
    (L : List (RegularSpinCurve Y)) (e : Fin L.length ≃ Fin M.curves.length)
    (he : ∀ i, L[i] = M.curves[e i]) :
    (M.reindex L e he).crossingCount = M.crossingCount := by
  unfold crossingCount
  let M' := M.reindex L e he
  let φ : (Fin M'.curves.length × OrientationCircle) × (Fin M'.curves.length × OrientationCircle) ≃
      (Fin M.curves.length × OrientationCircle) × (Fin M.curves.length × OrientationCircle) :=
    (e.prodCongr (Equiv.refl _)).prodCongr (e.prodCongr (Equiv.refl _))
  refine Finset.card_bij (fun p _ => φ p) ?_ ?_ ?_
  · intro p hp
    rw [Finite.mem_toFinset] at hp ⊢
    rcases p with ⟨⟨i, θ₁⟩, ⟨j, θ₂⟩⟩
    refine ⟨fun h => by
      injection h with h1 h2
      exact hp.1 (Prod.ext (e.injective h1) h2), ?_⟩
    change M.curves[e i].map θ₁ = M.curves[e j].map θ₂
    rw [← he i, ← he j]; exact hp.2
  · intro p₁ _ p₂ _ h; exact φ.injective h
  · intro q hq
    rw [Finite.mem_toFinset] at hq
    refine ⟨φ.symm q, ?_, φ.apply_symm_apply q⟩
    rw [Finite.mem_toFinset]
    rcases q with ⟨⟨i, θ₁⟩, ⟨j, θ₂⟩⟩
    refine ⟨fun h => by
      injection h with h1 h2
      exact hq.1 (Prod.ext (e.symm.injective h1) h2), ?_⟩
    change L[e.symm i].map θ₁ = L[e.symm j].map θ₂
    simp only [he (e.symm i), he (e.symm j), e.apply_symm_apply]
    exact hq.2

/-- Replacing curve `i₀` by a parametric shift preserves `SmoothGeneralPositionMulticurve` and `crossingCount`. -/
def shiftAt (M : SmoothGeneralPositionMulticurve Y) (i₀ : Fin M.curves.length) (a₀ : ℝ) :
    SmoothGeneralPositionMulticurve Y :=
  let u_sh := regularSpinCurveShift M.curves[i₀] (M.smooth i₀) a₀
  let L' := M.curves.set i₀.1 u_sh
  let finCast : Fin L'.length ≃ Fin M.curves.length := finCongr List.length_set
  have hget_eq : ∀ k : Fin L'.length, finCast k = i₀ → L'[k] = u_sh := by
    intro k hk
    have hk1 : k.1 = i₀.1 := congrArg Fin.val hk
    change (M.curves.set i₀.1 u_sh)[k.1] = u_sh
    simp [hk1]
  have hget_ne : ∀ k : Fin L'.length, finCast k ≠ i₀ → L'[k] = M.curves[finCast k] := by
    intro k hk
    have hk1 : i₀.1 ≠ k.1 := fun h => hk (Fin.ext h.symm)
    have hk_lt : k.1 < M.curves.length := (finCast k).2
    change (M.curves.set i₀.1 u_sh)[k.1] = M.curves[k.1]'hk_lt
    exact List.getElem_set_ne hk1 k.2
  { curves := L'
    smooth := fun i => by
      by_cases hi : finCast i = i₀
      · rw [hget_eq i hi]; exact regularSpinCurveShift_smooth _ _ _
      · rw [hget_ne i hi]; exact M.smooth (finCast i)
    transverse := fun i j a b hne hcross => by
      let shiftR : Fin M.curves.length → ℝ → ℝ := fun k t => if k = i₀ then t + a₀ else t
      have hmap : ∀ (k : Fin L'.length) (t : ℝ),
          L'[k].map (t : OrientationCircle) = M.curves[finCast k].map ((shiftR (finCast k) t : ℝ) : OrientationCircle) := by
        intro k t
        by_cases hk : finCast k = i₀
        · have hMc : M.curves[finCast k] = M.curves[i₀] := by simp [hk]
          rw [hget_eq k hk, hMc]
          simp only [shiftR, hk, ↓reduceIte]
          change M.curves[i₀].map ((t : OrientationCircle) + (a₀ : OrientationCircle)) = _
          rw [QuotientAddGroup.mk_add]
        · rw [hget_ne k hk]
          simp only [shiftR, hk, ↓reduceIte]
      have hderiv : ∀ (k : Fin L'.length) (t : ℝ) (c : OpenPartialHomeomorph Y ℂ),
          deriv (c ∘ circleRealParameter L'[k].map) t =
            deriv (c ∘ circleRealParameter M.curves[finCast k].map) (shiftR (finCast k) t) := by
        intro k t c
        by_cases hk : finCast k = i₀
        · have hMc : M.curves[finCast k] = M.curves[i₀] := by simp [hk]
          rw [hget_eq k hk, hMc]
          simp only [shiftR, hk, ↓reduceIte]
          have hfun : (c ∘ circleRealParameter u_sh.map) =
              fun s => (c ∘ circleRealParameter M.curves[i₀].map) (s + a₀) := by
            ext s
            change c (M.curves[i₀].map ((s : OrientationCircle) + (a₀ : OrientationCircle))) =
              c (M.curves[i₀].map ((s + a₀ : ℝ) : OrientationCircle))
            rw [QuotientAddGroup.mk_add]
          rw [hfun, deriv_comp_add_const]
        · rw [hget_ne k hk]
          simp only [shiftR, hk, ↓reduceIte]
      have hcross' : M.curves[finCast i].map ((shiftR (finCast i) a : ℝ) : OrientationCircle) =
          M.curves[finCast j].map ((shiftR (finCast j) b : ℝ) : OrientationCircle) := by
        rw [← hmap i a, ← hmap j b]; exact hcross
      have hne' : (finCast i, ((shiftR (finCast i) a : ℝ) : OrientationCircle)) ≠
          (finCast j, ((shiftR (finCast j) b : ℝ) : OrientationCircle)) := by
        intro heq
        injection heq with hij hθ
        have hij0 : i = j := finCast.injective hij
        rw [← hij] at hθ
        have hab : (a : OrientationCircle) = (b : OrientationCircle) := by
          dsimp only [shiftR] at hθ
          split_ifs at hθ
          · rw [QuotientAddGroup.mk_add, QuotientAddGroup.mk_add] at hθ
            exact add_right_cancel hθ
          · exact hθ
        exact hne (Prod.ext hij0 hab)
      dsimp only
      rw [hderiv i a, hderiv j b, hmap i a]
      exact M.transverse (finCast i) (finCast j) (shiftR (finCast i) a) (shiftR (finCast j) b) hne' hcross'
    noTriple := fun i j k a b c h1 h2 => by
      let shiftC : Fin M.curves.length → OrientationCircle → OrientationCircle :=
        fun r θ => if r = i₀ then θ + (a₀ : OrientationCircle) else θ
      have hmap : ∀ (r : Fin L'.length) (θ : OrientationCircle),
          L'[r].map θ = M.curves[finCast r].map (shiftC (finCast r) θ) := by
        intro r θ
        by_cases hr : finCast r = i₀
        · have hMc : M.curves[finCast r] = M.curves[i₀] := by simp [hr]
          rw [hget_eq r hr, hMc]
          simp only [shiftC, hr, ↓reduceIte]; rfl
        · rw [hget_ne r hr]; simp only [shiftC, hr, ↓reduceIte]
      have hinj : ∀ {r₁ r₂ : Fin L'.length} {θ₁ θ₂ : OrientationCircle},
          (finCast r₁, shiftC (finCast r₁) θ₁) = (finCast r₂, shiftC (finCast r₂) θ₂) →
          (r₁, θ₁) = (r₂, θ₂) := by
        intro r₁ r₂ θ₁ θ₂ heq
        injection heq with hr' hθ
        have hr : r₁ = r₂ := finCast.injective hr'
        subst hr
        dsimp only [shiftC] at hθ
        split_ifs at hθ
        · exact Prod.ext rfl (add_right_cancel hθ)
        · exact Prod.ext rfl hθ
      rw [hmap i a, hmap j b] at h1
      rw [hmap j b, hmap k c] at h2
      rcases M.noTriple (finCast i) (finCast j) (finCast k) _ _ _ h1 h2 with h | h | h
      · exact Or.inl (hinj h)
      · exact Or.inr (Or.inl (hinj h))
      · exact Or.inr (Or.inr (hinj h)) }

theorem shiftAt_crossingCount [T2Space Y] (M : SmoothGeneralPositionMulticurve Y)
    (i₀ : Fin M.curves.length) (a₀ : ℝ) :
    (M.shiftAt i₀ a₀).crossingCount = M.crossingCount := by
  unfold crossingCount
  have hlen : (M.shiftAt i₀ a₀).curves.length = M.curves.length := List.length_set
  let eIdx : Fin (M.shiftAt i₀ a₀).curves.length ≃ Fin M.curves.length := finCongr hlen
  let shiftC : Fin M.curves.length → OrientationCircle ≃ OrientationCircle :=
    fun r => if r = i₀ then Equiv.addRight (a₀ : OrientationCircle) else Equiv.refl _
  let ψ : Fin (M.shiftAt i₀ a₀).curves.length × OrientationCircle ≃ Fin M.curves.length × OrientationCircle :=
    { toFun := fun p => (eIdx p.1, shiftC (eIdx p.1) p.2)
      invFun := fun q => (eIdx.symm q.1, (shiftC q.1).symm q.2)
      left_inv := fun ⟨r, θ⟩ => by simp
      right_inv := fun ⟨r, θ⟩ => by simp }
  have hmap : ∀ p, (M.shiftAt i₀ a₀).totalMap p = M.totalMap (ψ p) := by
    rintro ⟨r, θ⟩
    change (M.curves.set i₀.1 (regularSpinCurveShift M.curves[i₀] (M.smooth i₀) a₀))[r.1].map θ =
      M.curves[eIdx r].map (shiftC (eIdx r) θ)
    by_cases hr : eIdx r = i₀
    · have hr1 : r.1 = i₀.1 := congrArg Fin.val hr
      have hMc : M.curves[eIdx r] = M.curves[i₀] := by simp [hr]
      rw [hMc]
      simp only [shiftC, hr, ↓reduceIte, hr1, List.getElem_set_self]
      rfl
    · have hr1 : i₀.1 ≠ r.1 := fun h => hr (Fin.ext h.symm)
      have hr_lt : r.1 < M.curves.length := (eIdx r).2
      simp only [shiftC, hr, ↓reduceIte, Equiv.refl_apply]
      change (M.curves.set i₀.1 _)[r.1].map θ = (M.curves[r.1]'hr_lt).map θ
      rw [List.getElem_set_ne hr1]
  let φ := ψ.prodCongr ψ
  refine Finset.card_bij (fun p _ => φ p) ?_ ?_ ?_
  · intro p hp
    rw [Finite.mem_toFinset] at hp ⊢
    refine ⟨fun h => hp.1 (ψ.injective h), ?_⟩
    change M.totalMap (ψ p.1) = M.totalMap (ψ p.2)
    rw [← hmap p.1, ← hmap p.2]; exact hp.2
  · intro p₁ _ p₂ _ h; exact φ.injective h
  · intro q hq
    rw [Finite.mem_toFinset] at hq
    refine ⟨φ.symm q, ?_, φ.apply_symm_apply q⟩
    rw [Finite.mem_toFinset]
    refine ⟨fun h => hq.1 (ψ.symm.injective h), ?_⟩
    have h1 := hmap (ψ.symm q.1)
    have h2 := hmap (ψ.symm q.2)
    rw [ψ.apply_symm_apply] at h1 h2
    change (M.shiftAt i₀ a₀).totalMap (ψ.symm q.1) = (M.shiftAt i₀ a₀).totalMap (ψ.symm q.2)
    rw [h1, h2]; exact hq.2

theorem shiftAt_sum_eq {G : Type*} [AddCommMonoid G] (M : SmoothGeneralPositionMulticurve Y)
    (i₀ : Fin M.curves.length) (a₀ : ℝ) (f : RegularSpinCurve Y → G)
    (hf : f (regularSpinCurveShift M.curves[i₀] (M.smooth i₀) a₀) = f M.curves[i₀]) :
    ((M.shiftAt i₀ a₀).curves.map f).sum = (M.curves.map f).sum := by
  change ((M.curves.set i₀.1 (regularSpinCurveShift M.curves[i₀] (M.smooth i₀) a₀)).map f).sum = _
  rw [List.map_set, hf]
  have h1 : (M.curves.map f).set i₀.1 (f M.curves[i₀]) = M.curves.map f := by
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2
      by_cases hk : k = i₀.1
      · subst hk; simp
      · simp [List.getElem_set_ne (Ne.symm hk)]
  rw [h1]

/-- Finite set of all crossing domain coordinates other than `p₁` and `p₂`, yielding a
strictly positive separation `η > 0` for the two arcs around `p₁` and `p₂`. -/
theorem exists_other_crossing_margin [T2Space Y] (M : SmoothGeneralPositionMulticurve Y)
    (p₁ p₂ : Fin M.curves.length × OrientationCircle) :
    ∃ η : ℝ, 0 < η ∧ η < 1 / 4 ∧
      ∀ (i : Fin M.curves.length) (t : ℝ),
        (((i, (t : OrientationCircle)) ≠ p₁ ∧ (i, (t : OrientationCircle)) ≠ p₂) →
          (∃ q, ((i, (t : OrientationCircle)), q) ∈ M.crossingPairs) →
          ((i = p₁.1 → ∀ s ∈ Icc (-2 * η) (2 * η),
            (t : OrientationCircle) ≠ p₁.2 + (s : OrientationCircle)) ∧
           (i = p₂.1 → ∀ s ∈ Icc (-2 * η) (2 * η),
            (t : OrientationCircle) ≠ p₂.2 + (s : OrientationCircle)))) := by
  let Bad : Set (Fin M.curves.length × OrientationCircle) :=
    (Prod.fst '' M.crossingPairs) \ {p₁, p₂}
  have hBad_fin : Bad.Finite := (M.crossingPairs_finite.image Prod.fst).subset Set.sdiff_subset
  have hBad_closed : IsClosed Bad := hBad_fin.isClosed
  have h1 : p₁ ∉ Bad := fun h => h.2 (Or.inl rfl)
  have h2 : p₂ ∉ Bad := fun h => h.2 (Or.inr rfl)
  have hopen : IsOpen Badᶜ := hBad_closed.isOpen_compl
  have hcont₁ : Continuous (fun s : ℝ => (p₁.1, p₁.2 + (s : OrientationCircle))) :=
    continuous_const.prodMk (continuous_const.add QuotientAddGroup.continuous_mk)
  have hcont₂ : Continuous (fun s : ℝ => (p₂.1, p₂.2 + (s : OrientationCircle))) :=
    continuous_const.prodMk (continuous_const.add QuotientAddGroup.continuous_mk)
  have h0₁ : (0 : ℝ) ∈ (fun s : ℝ => (p₁.1, p₁.2 + (s : OrientationCircle))) ⁻¹' Badᶜ := by
    simpa using h1
  have h0₂ : (0 : ℝ) ∈ (fun s : ℝ => (p₂.1, p₂.2 + (s : OrientationCircle))) ⁻¹' Badᶜ := by
    simpa using h2
  obtain ⟨r₁, hr₁, hsub₁⟩ := Metric.isOpen_iff.mp (hopen.preimage hcont₁) 0 h0₁
  obtain ⟨r₂, hr₂, hsub₂⟩ := Metric.isOpen_iff.mp (hopen.preimage hcont₂) 0 h0₂
  let η : ℝ := min (min r₁ r₂ / 4) (1 / 8)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  refine ⟨η, hη, (min_le_right _ _).trans_lt (by norm_num), ?_⟩
  intro i t ⟨hne1, hne2⟩ ⟨q, hq⟩
  have hbad : (i, (t : OrientationCircle)) ∈ Bad :=
    ⟨⟨((i, (t : OrientationCircle)), q), hq, rfl⟩, fun h => by rcases h with h | h; exact hne1 h; exact hne2 h⟩
  constructor
  · intro hi s hs heq
    have hs_ball : s ∈ ball (0 : ℝ) r₁ := by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_lt]
      have hηr : η ≤ r₁ / 4 := (min_le_left _ _).trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
      constructor <;> linarith [hs.1, hs.2]
    have hnot : (p₁.1, p₁.2 + (s : OrientationCircle)) ∉ Bad := hsub₁ hs_ball
    exact hnot (by rw [← hi, ← heq]; exact hbad)
  · intro hi s hs heq
    have hs_ball : s ∈ ball (0 : ℝ) r₂ := by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_lt]
      have hηr : η ≤ r₂ / 4 := (min_le_left _ _).trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
      constructor <;> linarith [hs.1, hs.2]
    have hnot : (p₂.1, p₂.2 + (s : OrientationCircle)) ∉ Bad := hsub₂ hs_ball
    exact hnot (by rw [← hi, ← heq]; exact hbad)

/-- Permuting index `i` to the head of a list with an explicit `Fin` equivalence (proved cleanly by list induction). -/
theorem list_bring_to_front {α : Type*} (L : List α) (i : Fin L.length) :
    ∃ (rest : List α) (e : Fin (L[i] :: rest).length ≃ Fin L.length),
      (L[i] :: rest).Perm L ∧ e ⟨0, by simp⟩ = i ∧ ∀ k, (L[i] :: rest)[k] = L[e k] := by
  induction L with
  | nil => exact Fin.elim0 i
  | cons a tl ih =>
    refine Fin.cases ?_ ?_ i
    · exact ⟨tl, Equiv.refl _, List.Perm.refl _, rfl, fun _ => rfl⟩
    · intro j
      obtain ⟨rest, e_tl, hperm_tl, he0, he_tl⟩ := ih j
      have hlen : (tl[j] :: rest).length = tl.length := hperm_tl.length_eq
      let lift_e : Fin (a :: tl[j] :: rest).length ≃ Fin (a :: tl).length :=
        { toFun := fun k =>
            if h0 : k.1 = 0 then ⟨0, by simp⟩
            else
              let idx : Fin (tl[j] :: rest).length :=
                ⟨k.1 - 1, by have := k.2; simp only [List.length_cons] at this ⊢; omega⟩
              ⟨(e_tl idx).1 + 1, by have := (e_tl idx).2; simp only [List.length_cons]; omega⟩
          invFun := fun k =>
            if h0 : k.1 = 0 then ⟨0, by simp⟩
            else
              let idx : Fin tl.length :=
                ⟨k.1 - 1, by have := k.2; simp only [List.length_cons] at this ⊢; omega⟩
              ⟨(e_tl.symm idx).1 + 1, by have := (e_tl.symm idx).2; simp only [List.length_cons] at this ⊢; omega⟩
          left_inv := fun ⟨k, hk⟩ => by
            dsimp only
            by_cases h0 : k = 0
            · subst h0; simp
            · simp only [h0, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
                Nat.add_sub_cancel, Fin.eta, Equiv.symm_apply_apply]
              apply Fin.ext; dsimp only; omega
          right_inv := fun ⟨k, hk⟩ => by
            dsimp only
            by_cases h0 : k = 0
            · subst h0; simp
            · simp only [h0, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
                Nat.add_sub_cancel, Fin.eta, Equiv.apply_symm_apply]
              apply Fin.ext; dsimp only; omega }
      let swap01 : Fin (tl[j] :: a :: rest).length ≃ Fin (a :: tl[j] :: rest).length :=
        { toFun := fun k =>
            if h0 : k.1 = 0 then ⟨1, by simp⟩
            else if h1 : k.1 = 1 then ⟨0, by simp⟩
            else ⟨k.1, by simp only [List.length_cons] at *; omega⟩
          invFun := fun k =>
            if h0 : k.1 = 0 then ⟨1, by simp⟩
            else if h1 : k.1 = 1 then ⟨0, by simp⟩
            else ⟨k.1, by simp only [List.length_cons] at *; omega⟩
          left_inv := fun ⟨k, hk⟩ => by
            dsimp only
            by_cases h0 : k = 0
            · subst h0; simp
            · by_cases h1 : k = 1
              · subst h1; simp
              · simp [h0, h1]
          right_inv := fun ⟨k, hk⟩ => by
            dsimp only
            by_cases h0 : k = 0
            · subst h0; simp
            · by_cases h1 : k = 1
              · subst h1; simp
              · simp [h0, h1] }
      refine ⟨a :: rest, swap01.trans lift_e,
        (List.Perm.swap a tl[j] rest).trans (List.Perm.cons a hperm_tl), ?_, ?_⟩
      · apply Fin.ext
        change (e_tl ⟨0, by simp⟩).1 + 1 = j.1 + 1
        rw [he0]
      · intro ⟨k, hk⟩
        have hcongr : ∀ {l : List α} {p q : ℕ} {hp : p < l.length} {hq : q < l.length},
            p = q → l[p]'hp = l[q]'hq := by
          rintro l p _ hp hq rfl; rfl
        cases k with
        | zero =>
          have hval : ((swap01.trans lift_e) ⟨0, hk⟩).1 = j.1 + 1 := by
            change (e_tl ⟨0, by simp⟩).1 + 1 = j.1 + 1; rw [he0]
          exact (hcongr hval).symm
        | succ m =>
          cases m with
          | zero =>
            have hval : ((swap01.trans lift_e) ⟨1, hk⟩).1 = 0 := rfl
            have h1 : (a :: tl)[((swap01.trans lift_e) ⟨1, hk⟩).1] = (a :: tl)[0]'(by simp) :=
              hcongr hval
            exact h1.symm
          | succ r =>
            have hr_lt : r + 1 < (tl[j] :: rest).length := by
              simp only [List.length_cons] at hk ⊢; omega
            have hval : ((swap01.trans lift_e) ⟨r + 2, hk⟩).1 = (e_tl ⟨r + 1, hr_lt⟩).1 + 1 := rfl
            have h1 : (a :: tl)[((swap01.trans lift_e) ⟨r + 2, hk⟩).1] =
                (a :: tl)[(e_tl ⟨r + 1, hr_lt⟩).1 + 1]'(by have := (e_tl ⟨r + 1, hr_lt⟩).2; simp only [List.length_cons]; omega) :=
              hcongr hval
            exact (he_tl ⟨r + 1, hr_lt⟩).trans h1.symm

end SmoothGeneralPositionMulticurve
end TwoAxisHelicoid.Paper
