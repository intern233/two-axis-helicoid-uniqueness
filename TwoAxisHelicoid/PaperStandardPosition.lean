import TwoAxisHelicoid.PaperModelMarking
import TwoAxisHelicoid.PuncturedBiholomorphicFilling
import TwoAxisHelicoid.AsymptoticHorizontalRuling
import TwoAxisHelicoid.CertifiedEmbeddedRepresentative
import TwoAxisHelicoid.UniqueAsymptoticVerticalAxis
import TwoAxisHelicoid.HelicoidAsymptoticLines
import TwoAxisHelicoid.AffineHelicoidAsymptotics
import TwoAxisHelicoid.OriginalSurfaceSchwarz
import TwoAxisHelicoid.SimilaritySymmetry

/-!
# Theorem 1.5 (`thm:class`)(2)

Proposition `prop:standard`(3) (a surface of `𝓒` moved by `U` with `U(Z_H) = x₃`-axis and
`U(ℓ) = x₁`-axis is in standard position), the classification of the surfaces in standard
position as dilations `κ M₀` of the model surface (lines of `M`, half-turn symmetries of `M₀`,
and the impossibility of exchanging the two axes), and Theorem 1.5 (`thm:class`)(2).
-/

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section

namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Metric Topology Bornology Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace ComplexConjugate

theorem graphEnd_dist' {M H : Set E3} (hM : IsEmbeddedMinimalPuncturedTorus M)
    (h : HasC1GraphEnd M H) : DistTendsToZero M H := by
  obtain ⟨s, rfl⟩ := hM
  obtain ⟨U, p, hp, hH, hg⟩ := h
  obtain ⟨F, hF⟩ := frame_of_isometry U
  have himg : (s.transport F).image = U.symm '' s.image := by
    change range (coordinateToEuclidean ∘ (F.homeo ∘ s.position)) =
      U.symm '' range (coordinateToEuclidean ∘ s.position)
    rw [← range_comp]
    congr 1
    funext q
    exact hF (s.position q)
  have hd := graph_end_dist (s.transport F) hp (himg ▸ hg)
  rw [himg] at hd
  have := dist_isometry_image U.symm hd
  rwa [IsometryEquiv.symm_symm, ← hH] at this

theorem mem_x3Axis (s : ℝ) : coordinateToEuclidean ![0, 0, s] ∈ x3Axis := ⟨s, rfl⟩

theorem mem_x3Axis_iff (x : E3) : x ∈ x3Axis ↔ WithLp.ofLp x 0 = 0 ∧ WithLp.ofLp x 1 = 0 := by
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩
    refine ⟨WithLp.ofLp x 2, ?_⟩
    rw [← coord_ofLp x]
    apply congrArg coordinateToEuclidean
    ext j
    fin_cases j <;> simp [h0, h1]

/-- An isometry preserving the `x₃`-axis has the form
`v ↦ (cos β v₁ - ε sin β v₂, sin β v₁ + ε cos β v₂, δ v₃ + b)` with `ε, δ = ±1`. -/
theorem isometry_fix_x3 (V : E3 ≃ᵢ E3) (hV : V '' x3Axis = x3Axis) :
    ∃ (β ε δ b : ℝ), (ε = 1 ∨ ε = -1) ∧ (δ = 1 ∨ δ = -1) ∧ ∀ v : Fin 3 → ℝ,
      WithLp.ofLp (V (coordinateToEuclidean v)) =
        ![Real.cos β * v 0 - ε * Real.sin β * v 1, Real.sin β * v 0 + ε * Real.cos β * v 1,
          δ * v 2 + b] := by
  obtain ⟨T, b, hT, hV'⟩ := isometry_affine_coefficients V
  have onAxis (s : ℝ) : b 0 + T ![0, 0, s] 0 = 0 ∧ b 1 + T ![0, 0, s] 1 = 0 := by
    have hm : V (coordinateToEuclidean ![0, 0, s]) ∈ x3Axis :=
      hV ▸ mem_image_of_mem V (mem_x3Axis s)
    rw [mem_x3Axis_iff, hV'] at hm
    exact hm
  have hT0 : T ![0, 0, 0] = 0 := by
    have : (![0, 0, 0] : Fin 3 → ℝ) = 0 := by ext j; fin_cases j <;> rfl
    rw [this, map_zero]
  have z0 := onAxis 0
  rw [hT0] at z0
  simp only [Pi.zero_apply, add_zero] at z0
  have z1 := onAxis 1
  rw [z0.1, z0.2, zero_add, zero_add] at z1
  have dot (u w : Fin 3 → ℝ) : u ⬝ᵥ w = u 0 * w 0 + u 1 * w 1 + u 2 * w 2 := by
    simp [dotProduct, Fin.sum_univ_three]
  obtain ⟨a1, ha1⟩ : ∃ x, T ![1, 0, 0] 0 = x := ⟨_, rfl⟩
  obtain ⟨a2, ha2⟩ : ∃ x, T ![1, 0, 0] 1 = x := ⟨_, rfl⟩
  obtain ⟨a3, ha3⟩ : ∃ x, T ![1, 0, 0] 2 = x := ⟨_, rfl⟩
  obtain ⟨c1, hc1⟩ : ∃ x, T ![0, 1, 0] 0 = x := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ x, T ![0, 1, 0] 1 = x := ⟨_, rfl⟩
  obtain ⟨c3, hc3⟩ : ∃ x, T ![0, 1, 0] 2 = x := ⟨_, rfl⟩
  obtain ⟨d3, hd3⟩ : ∃ x, T ![0, 0, 1] 2 = x := ⟨_, rfl⟩
  have n3 := hT ![0, 0, 1] ![0, 0, 1]
  have n1 := hT ![1, 0, 0] ![1, 0, 0]
  have n2 := hT ![0, 1, 0] ![0, 1, 0]
  have o13 := hT ![1, 0, 0] ![0, 0, 1]
  have o23 := hT ![0, 1, 0] ![0, 0, 1]
  have o12 := hT ![1, 0, 0] ![0, 1, 0]
  rw [dot, dot] at n3 n1 n2 o13 o23 o12
  simp only [z1.1, z1.2, ha1, ha2, ha3, hc1, hc2, hc3, hd3] at n3 n1 n2 o13 o23 o12
  norm_num at n3 n1 n2 o13 o23 o12
  have hne : d3 ≠ 0 := fun h => by rw [h] at n3; norm_num at n3
  have h13 : a3 = 0 := o13.resolve_right hne
  have h23 : c3 = 0 := o23.resolve_right hne
  rw [h13] at n1 o12
  rw [h23] at n2 o12
  have hu : a1 ^ 2 + a2 ^ 2 = 1 := by linear_combination n1
  have hv : c1 ^ 2 + c2 ^ 2 = 1 := by linear_combination n2
  have hε : (a1 * c2 - a2 * c1) * (a1 * c2 - a2 * c1) = 1 := by
    linear_combination (c1 ^ 2 + c2 ^ 2) * hu + hv - (a1 * c1 + a2 * c2) * o12
  have e1 : c1 = -(a1 * c2 - a2 * c1) * a2 := by linear_combination a1 * o12 - c1 * hu
  have e2 : c2 = (a1 * c2 - a2 * c1) * a1 := by linear_combination a2 * o12 - c2 * hu
  have hz : (⟨a1, a2⟩ : ℂ) ≠ 0 := by
    intro h
    have h1 : a1 = 0 := congrArg Complex.re h
    have h2 : a2 = 0 := congrArg Complex.im h
    rw [h1, h2] at hu; norm_num at hu
  have hn : ‖(⟨a1, a2⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk, Real.sqrt_eq_one]; linear_combination hu
  refine ⟨Complex.arg ⟨a1, a2⟩, a1 * c2 - a2 * c1, d3, b 2, mul_self_eq_one_iff.mp hε,
    mul_self_eq_one_iff.mp (by linear_combination n3), fun v => ?_⟩
  have hcos : Real.cos (Complex.arg ⟨a1, a2⟩) = a1 := by
    rw [Complex.cos_arg hz, hn, div_one]
  have hsin : Real.sin (Complex.arg ⟨a1, a2⟩) = a2 := by
    rw [Complex.sin_arg, hn, div_one]
  rw [hcos, hsin, hV']
  have hv' : v = v 0 • ![1, 0, 0] + v 1 • ![0, 1, 0] + v 2 • ![0, 0, 1] := by
    ext j; fin_cases j <;> simp
  rw [hv', map_add, map_add, map_smul, map_smul, map_smul]
  ext j
  fin_cases j
  · simp
    rw [ha1, hc1, z1.1, z0.1]
    linear_combination (v 1) * e1
  · simp
    rw [ha2, hc2, z1.2, z0.2]
    linear_combination (v 1) * e2
  · simp
    rw [ha3, hc3, hd3, h13, h23]
    ring

theorem helicoid_image_frame (V : E3 ≃ᵢ E3) {β ε δ b : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hf : ∀ v : Fin 3 → ℝ, WithLp.ofLp (V (coordinateToEuclidean v)) =
      ![Real.cos β * v 0 - ε * Real.sin β * v 1, Real.sin β * v 0 + ε * Real.cos β * v 1,
        δ * v 2 + b]) (q : ℝ) :
    V '' helicoidSurface q = (fun x => x + coordinateToEuclidean ![0, 0, b - δ * ε * q * β]) ''
      helicoidSurface (δ * ε * q) := by
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hcs (θ : ℝ) : Real.cos (β + ε * θ) = Real.cos β * Real.cos θ - ε * Real.sin β * Real.sin θ ∧
      Real.sin (β + ε * θ) = Real.sin β * Real.cos θ + ε * Real.cos β * Real.sin θ := by
    rcases hε with rfl | rfl <;> simp [Real.cos_add, Real.sin_add]
  have key (r θ : ℝ) : V (helicoidMap q (r, θ)) =
      helicoidMap (δ * ε * q) (r, β + ε * θ) + coordinateToEuclidean ![0, 0, b - δ * ε * q * β] := by
    rw [← coord_ofLp (V (helicoidMap q (r, θ)))]
    simp only [helicoidMap]
    rw [hf, ← map_add]
    apply congrArg coordinateToEuclidean
    ext j
    fin_cases j
    · simp [(hcs θ).1]; ring
    · simp [(hcs θ).2]; ring
    · simp; linear_combination (-(δ * q * θ)) * hεε
  ext x
  constructor
  · rintro ⟨_, ⟨⟨r, θ⟩, rfl⟩, rfl⟩
    exact ⟨_, ⟨(r, β + ε * θ), rfl⟩, (key r θ).symm⟩
  · rintro ⟨_, ⟨⟨r, φ⟩, rfl⟩, rfl⟩
    refine ⟨helicoidMap q (r, ε * (φ - β)), ⟨_, rfl⟩, ?_⟩
    have e : β + ε * (ε * (φ - β)) = φ := by linear_combination (φ - β) * hεε
    rw [key, e]

theorem phase_of_x1 {M : Set E3} (s : PaperSurface) (hs : s.image = M) {q' c : ℝ} (hq' : q' ≠ 0)
    (hd : DistTendsToZero M
      ((fun x => x + coordinateToEuclidean ![0, 0, c]) '' helicoidSurface q'))
    (h1 : x1Axis ⊆ M) : ∃ k : ℤ, c = k * Real.pi * q' := by
  subst hs
  have hne : ((fun x => x + coordinateToEuclidean ![0, 0, c]) '' helicoidSurface q').Nonempty :=
    (Set.range_nonempty _).image _
  have ha := approaches_of_dist s hne hd
  have hpre : coordinateToEuclidean ⁻¹'
      ((fun x => x + coordinateToEuclidean ![0, 0, c]) '' helicoidSurface q') =
      (fun x => ![0, 0, c] + ContinuousLinearMap.id ℝ (Fin 3 → ℝ) x) ''
        range (axisRuledHelicoid I q'⁻¹ 0) := by
    rw [← helicoid_preimage q' hq']
    ext v
    constructor
    · rintro ⟨y, hy, hyv⟩
      refine ⟨v - ![0, 0, c], ?_, by simp only [ContinuousLinearMap.id_apply, add_sub_cancel]⟩
      show coordinateToEuclidean (v - ![0, 0, c]) ∈ helicoidSurface q'
      rw [map_sub, ← hyv, add_sub_cancel_right]
      exact hy
    · rintro ⟨w, hw, rfl⟩
      refine ⟨coordinateToEuclidean w, hw, ?_⟩
      simp only [ContinuousLinearMap.id_apply, map_add]
      exact add_comm _ _
  rw [hpre] at ha
  have ha' := ha.affine_image (ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) (-![0, 0, c])
  rw [image_image] at ha'
  simp only [ContinuousLinearMap.id_apply, neg_add_cancel_left, image_id'] at ha'
  have hline : ∀ r : ℝ, ![0, 0, -c] + r • ![(1 : ℂ).re, (1 : ℂ).im, 0] ∈
      (fun x => -![0, 0, c] + x) '' range s.position := by
    intro r
    obtain ⟨p, hp⟩ := h1 ⟨r, rfl⟩
    refine ⟨s.position p, ⟨p, rfl⟩, ?_⟩
    have e : s.position p = ![r, 0, 0] := congrArg WithLp.ofLp hp
    rw [e]
    ext j
    fin_cases j <;> simp
  have ht := horizontal_line_tangent_to_ruling ha' ![0, 0, -c] 1 norm_one hline
  have e2 : (![0, 0, -c] : Fin 3 → ℝ) 2 = -c := rfl
  rw [e2] at ht
  simp only [Complex.one_re, Complex.one_im, one_mul, zero_mul] at ht
  rw [mul_neg, Real.sin_neg, neg_eq_zero] at ht
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp ht
  refine ⟨k, ?_⟩
  rw [show c = q' * (q'⁻¹ * c) by field_simp, ← hk]
  ring

theorem helicoid_translate_pi (q : ℝ) (k : ℤ) :
    (fun x => x + coordinateToEuclidean ![0, 0, k * Real.pi * q]) '' helicoidSurface q =
      helicoidSurface q := by
  have hs : Real.sin (k * Real.pi) = 0 := Real.sin_int_mul_pi k
  obtain ⟨σ, hσ, hσ2⟩ : ∃ σ, Real.cos (k * Real.pi) = σ ∧ σ * σ = 1 :=
    ⟨_, rfl, by nlinarith [Real.sin_sq_add_cos_sq (k * Real.pi)]⟩
  have key (r θ : ℝ) : helicoidMap q (r, θ) + coordinateToEuclidean ![0, 0, k * Real.pi * q] =
      helicoidMap q (σ * r, θ + k * Real.pi) := by
    simp only [helicoidMap, ← map_add]
    apply congrArg coordinateToEuclidean
    ext j
    fin_cases j
    · simp [Real.cos_add, hs, hσ]; linear_combination (-(r * Real.cos θ)) * hσ2
    · simp [Real.sin_add, hs, hσ]; linear_combination (-(r * Real.sin θ)) * hσ2
    · simp; ring
  ext x
  constructor
  · rintro ⟨_, ⟨⟨r, θ⟩, rfl⟩, rfl⟩
    exact ⟨(σ * r, θ + k * Real.pi), (key r θ).symm⟩
  · rintro ⟨⟨r, θ⟩, rfl⟩
    refine ⟨helicoidMap q (σ * r, θ - k * Real.pi), ⟨_, rfl⟩, ?_⟩
    have e1 : σ * (σ * r) = r := by linear_combination r * hσ2
    have e2 : θ - k * Real.pi + k * Real.pi = θ := by ring
    simp only
    rw [key, e1, e2]

/-! ### Lines on a helicoid; the axis is determined by the helicoid (Definition-Lemma `deflem:axis`) -/

theorem line_eq_of_subset {L₁ L₂ : Set E3} {v₁ v₂ : E3} (h₁ : IsLineWithDirection L₁ v₁)
    (h₂ : IsLineWithDirection L₂ v₂) (h : L₁ ⊆ L₂) : L₁ = L₂ := by
  obtain ⟨hv₁, a, rfl⟩ := h₁
  obtain ⟨-, b, rfl⟩ := h₂
  obtain ⟨s₀, hs₀⟩ := h ⟨0, rfl⟩
  obtain ⟨s₁, hs₁⟩ := h ⟨1, rfl⟩
  simp only [zero_smul, add_zero, one_smul] at hs₀ hs₁
  have hv : v₁ = (s₁ - s₀) • v₂ := by
    rw [sub_smul]
    have := congrArg (fun x => x - a) hs₁
    simp only [add_sub_cancel_left] at this
    rw [← this, ← hs₀]
    abel
  have hd : s₁ - s₀ ≠ 0 := fun h0 => hv₁ (by rw [hv, h0, zero_smul])
  apply Subset.antisymm h
  rintro _ ⟨s, rfl⟩
  refine ⟨(s - s₀) / (s₁ - s₀), ?_⟩
  dsimp only
  rw [hv, smul_smul, div_mul_cancel₀ _ hd, ← hs₀, sub_smul]
  abel

/-- The ruling of `H_p` at height `h`. -/
def helicoidRuling (p h : ℝ) : Set E3 := range fun r : ℝ => helicoidMap p (r, h / p)

theorem helicoidRuling_line (p h : ℝ) :
    IsLineWithDirection (helicoidRuling p h)
      (coordinateToEuclidean ![Real.cos (h / p), Real.sin (h / p), 0]) := by
  refine ⟨?_, coordinateToEuclidean ![0, 0, p * (h / p)], ?_⟩
  · intro h0
    have e0 := congrArg (fun x : E3 => WithLp.ofLp x 0) h0
    have e1 := congrArg (fun x : E3 => WithLp.ofLp x 1) h0
    simp at e0 e1
    have := Real.sin_sq_add_cos_sq (h / p)
    rw [e0, e1] at this
    norm_num at this
  · unfold helicoidRuling
    congr 1
    funext r
    simp only [helicoidMap]
    rw [← map_smul, ← map_add]
    apply congrArg coordinateToEuclidean
    ext j; fin_cases j <;> simp

theorem x3Axis_sub_helicoid {p : ℝ} (hp : p ≠ 0) : x3Axis ⊆ helicoidSurface p := by
  rintro _ ⟨s, rfl⟩
  refine ⟨(0, s / p), ?_⟩
  simp only [helicoidMap]
  apply congrArg coordinateToEuclidean
  ext j; fin_cases j <;> simp [mul_div_cancel₀ s hp]

theorem helicoidRuling_sub {p : ℝ} (h : ℝ) : helicoidRuling p h ⊆ helicoidSurface p := by
  rintro _ ⟨r, rfl⟩
  exact ⟨_, rfl⟩

theorem helicoidRuling_height {p h : ℝ} (hp : p ≠ 0) {x : E3} (hx : x ∈ helicoidRuling p h) :
    WithLp.ofLp x 2 = h := by
  obtain ⟨r, rfl⟩ := hx
  simp [helicoidMap, mul_div_cancel₀ h hp]

/-- A straight line contained in `H_p` is the axis or a ruling. -/
theorem helicoid_line_cases {p : ℝ} (hp : p ≠ 0) {L : Set E3} {v : E3}
    (hL : IsLineWithDirection L v) (hs : L ⊆ helicoidSurface p) :
    L = x3Axis ∨ ∃ h : ℝ, L = helicoidRuling p h := by
  have hS : ApproachesSetAtInfinity (range (axisRuledHelicoid I p⁻¹ 0))
      (range (axisRuledHelicoid I p⁻¹ 0)) := fun ε hε => ⟨0, fun x hx _ => ⟨x, hx, by simpa⟩⟩
  obtain ⟨hv, a, rfl⟩ := hL
  have l : ∀ t : ℝ, WithLp.ofLp a + t • WithLp.ofLp v ∈ range (axisRuledHelicoid I p⁻¹ 0) := by
    intro t
    rw [← helicoid_preimage p hp]
    exact hs ⟨t, rfl⟩
  rcases line_approaching_helicoid_horizontal_or_vertical (inv_ne_zero hp) hS _ _ l with
    h2 | ⟨h0, h1⟩
  · right
    refine ⟨WithLp.ofLp a 2, line_eq_of_subset ⟨hv, a, rfl⟩ (helicoidRuling_line p _) ?_⟩
    rintro _ ⟨t, rfl⟩
    obtain ⟨⟨r, θ⟩, hrθ⟩ := hs ⟨t, rfl⟩
    have e2 := congrArg (fun x : E3 => WithLp.ofLp x 2) hrθ
    simp [helicoidMap, h2] at e2
    refine ⟨r, ?_⟩
    have hrθ' : helicoidMap p (r, θ) = a + t • v := hrθ
    dsimp only
    rw [← hrθ']
    congr 2
    field_simp
    linarith
  · left
    have hv2 : WithLp.ofLp v 2 ≠ 0 := by
      intro h2
      apply hv
      rw [← coord_ofLp v]
      have : WithLp.ofLp v = 0 := by ext j; fin_cases j <;> simp [h0, h1, h2]
      rw [this, map_zero]
    have hall (z : ℝ) : (![WithLp.ofLp a 0, WithLp.ofLp a 1, z] : Fin 3 → ℝ) ∈
        range (axisRuledHelicoid I p⁻¹ 0) := by
      have e : (![WithLp.ofLp a 0, WithLp.ofLp a 1, z] : Fin 3 → ℝ) =
          WithLp.ofLp a + ((z - WithLp.ofLp a 2) / WithLp.ofLp v 2) • WithLp.ofLp v := by
        ext j; fin_cases j <;> simp [h0, h1]; field_simp; ring
      rw [e]; exact l _
    obtain ⟨ha0, ha1⟩ := vertical_line_in_helicoid_end_is_central (inv_ne_zero hp) hS _ _ hall
    have hve : v = WithLp.ofLp v 2 • e3 := by
      rw [← coord_ofLp v, e3, ← map_smul]
      apply congrArg coordinateToEuclidean
      ext j; fin_cases j <;> simp [h0, h1]
    rw [hve, range_line_reparam a e3 _ hv2]
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨WithLp.ofLp a 2 + t, ?_⟩
      dsimp only
      rw [e3]
      conv_rhs => rw [← coord_ofLp a]
      rw [← map_smul, ← map_add]
      apply congrArg coordinateToEuclidean
      ext j; fin_cases j <;> simp [ha0, ha1]
    · rintro ⟨z, rfl⟩
      refine ⟨z - WithLp.ofLp a 2, ?_⟩
      dsimp only
      rw [e3]
      conv_lhs => rw [← coord_ofLp a]
      rw [← map_smul, ← map_add]
      apply congrArg coordinateToEuclidean
      ext j; fin_cases j <;> simp [ha0, ha1]

/-- The axis of `H_p` is the set of points of `H_p` lying on two different lines of `H_p`. -/
theorem axis_iff_two_lines {p : ℝ} (hp : p ≠ 0) (x : E3) :
    x ∈ x3Axis ↔ ∃ (L₁ L₂ : Set E3) (v₁ v₂ : E3), IsLineWithDirection L₁ v₁ ∧
      IsLineWithDirection L₂ v₂ ∧ L₁ ⊆ helicoidSurface p ∧ L₂ ⊆ helicoidSurface p ∧
      x ∈ L₁ ∧ x ∈ L₂ ∧ L₁ ≠ L₂ := by
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨x3Axis, helicoidRuling p z, e3, _, x3Axis_vertical, helicoidRuling_line p z,
      x3Axis_sub_helicoid hp, helicoidRuling_sub z, ⟨z, rfl⟩, ⟨0, ?_⟩, fun h => ?_⟩
    · simp only [helicoidMap]
      apply congrArg coordinateToEuclidean
      ext j; fin_cases j <;> simp [mul_div_cancel₀ z hp]
    · have hm : helicoidMap p (1, z / p) ∈ x3Axis := h ▸ ⟨1, rfl⟩
      rw [mem_x3Axis_iff] at hm
      simp [helicoidMap] at hm
      have := Real.sin_sq_add_cos_sq (z / p)
      rw [hm.1, hm.2] at this
      norm_num at this
  · rintro ⟨L₁, L₂, v₁, v₂, h₁, h₂, s₁, s₂, x₁, x₂, hne⟩
    rcases helicoid_line_cases hp h₁ s₁ with e | ⟨k₁, e₁⟩
    · exact e ▸ x₁
    rcases helicoid_line_cases hp h₂ s₂ with e | ⟨k₂, e₂⟩
    · exact e ▸ x₂
    exfalso
    apply hne
    have hk₁ := helicoidRuling_height hp (e₁ ▸ x₁)
    have hk₂ := helicoidRuling_height hp (e₂ ▸ x₂)
    rw [e₁, e₂, ← hk₁, ← hk₂]

/-- Definition-Lemma `deflem:axis`: a Euclidean isometry carrying `H_q` onto `H_p` carries the
axis onto the axis. -/
theorem helicoid_isometry_axis {p q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) (V : E3 ≃ᵢ E3)
    (hV : V '' helicoidSurface q = helicoidSurface p) : V '' x3Axis = x3Axis := by
  have step (V : E3 ≃ᵢ E3) {p q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0)
      (hV : V '' helicoidSurface q = helicoidSurface p) : V '' x3Axis ⊆ x3Axis := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨L₁, L₂, v₁, v₂, h₁, h₂, s₁, s₂, x₁, x₂, hne⟩ := (axis_iff_two_lines hq x).mp hx
    refine (axis_iff_two_lines hp (V x)).mpr ⟨V '' L₁, V '' L₂, _, _, line_isometry V h₁,
      line_isometry V h₂, hV ▸ image_mono s₁, hV ▸ image_mono s₂, mem_image_of_mem V x₁,
      mem_image_of_mem V x₂, fun h => hne (V.injective.image_injective h)⟩
  apply Subset.antisymm (step V hp hq hV)
  intro y hy
  have hV' : V.symm '' helicoidSurface p = helicoidSurface q := by
    rw [← hV, image_image]; simp
  refine ⟨V.symm y, step V.symm hq hp hV' ⟨y, hy, rfl⟩, V.apply_symm_apply y⟩

/-! ### Graph ends under symmetries of helicoids (Lemma `lem:graph-end-invariance`(1)) -/

/-- If an isometry `V` carries `H_q(φ⁻¹ b) + t N_q(φ⁻¹ b)` to `H_p(b) + s t N_p(b)` for the
affine map `φ⁻¹(b) = (σ b₁, ε b₂ + γ)`, then `V` carries `C¹` graph ends over `H_q` to `C¹`
graph ends over `H_p`. -/
theorem graphEnd_reparam {S : Set E3} {q p σ ε s γ : ℝ} (V : E3 ≃ᵢ E3)
    (hσ : σ * σ = 1) (hε : ε * ε = 1) (hs : s * s = 1) (hpq : p ^ 2 = q ^ 2)
    (hV : ∀ (b : ℝ × ℝ) (t : ℝ),
      V (helicoidMap q (σ * b.1, ε * b.2 + γ) + t • helicoidNormal q (σ * b.1, ε * b.2 + γ)) =
        helicoidMap p b + (s * t) • helicoidNormal p b)
    (h : HasC1GraphEndOverStandard S q) : HasC1GraphEndOverStandard (V '' S) p := by
  obtain ⟨K, W, u, hK, hKS, hWo, hWc, hu, ⟨e, he⟩, hdec⟩ := h
  let A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (σ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ε • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hA (b : ℝ × ℝ) : A b = (σ * b.1, ε * b.2) := by simp [A]
  let fi : ℝ × ℝ → ℝ × ℝ := fun b => A b + (0, γ)
  have hfi (b : ℝ × ℝ) : fi b = (σ * b.1, ε * b.2 + γ) := by
    simp only [fi, hA, Prod.mk_add_mk, add_zero]
  let fo : ℝ × ℝ → ℝ × ℝ := fun b => (σ * b.1, ε * (b.2 - γ))
  have fo_fi (b : ℝ × ℝ) : fo (fi b) = b := by
    rw [hfi]; ext
    · simp only [fo]; linear_combination b.1 * hσ
    · simp only [fo]; linear_combination b.2 * hε
  have fi_fo (b : ℝ × ℝ) : fi (fo b) = b := by
    rw [hfi]; ext
    · simp only [fo]; linear_combination b.1 * hσ
    · simp only [fo]; linear_combination (b.2 - γ) * hε
  have cfi : Continuous fi := A.continuous.add continuous_const
  have cfo : Continuous fo :=
    (continuous_const.mul continuous_fst).prodMk
      (continuous_const.mul (continuous_snd.sub continuous_const))
  let W' := fi ⁻¹' W
  have hWo' : IsOpen W' := hWo.preimage cfi
  have hWc' : IsCompact W'ᶜ := by
    have : W'ᶜ = fo '' Wᶜ := by
      ext b
      constructor
      · intro hb; exact ⟨fi b, hb, fo_fi b⟩
      · rintro ⟨y, hy, rfl⟩
        change fi (fo y) ∉ W
        rw [fi_fo]; exact hy
    rw [this]; exact hWc.image cfo
  let u' : ℝ × ℝ → ℝ := fun b => s * u (fi b)
  let φ : W' ≃ₜ W :=
    { toFun := fun b => ⟨fi b, b.2⟩
      invFun := fun b => ⟨fo b, show fi (fo b) ∈ W by rw [fi_fo]; exact b.2⟩
      left_inv := fun b => Subtype.ext (fo_fi b)
      right_inv := fun b => Subtype.ext (fi_fo b)
      continuous_toFun := continuous_induced_rng.2 (cfi.comp continuous_subtype_val)
      continuous_invFun := continuous_induced_rng.2 (cfo.comp continuous_subtype_val) }
  have hdiff : V '' S \ V '' K = V '' (S \ K) := (image_diff V.injective S K).symm
  let ψ : (S \ K : Set E3) ≃ₜ (V '' S \ V '' K : Set E3) :=
    { toFun := fun x => ⟨V x, by rw [hdiff]; exact mem_image_of_mem V x.2⟩
      invFun := fun y => ⟨V.symm y, by
        have hy : (y : E3) ∈ V '' (S \ K) := by rw [← hdiff]; exact y.2
        obtain ⟨x, hx, hxy⟩ := hy
        rw [← hxy, V.symm_apply_apply]
        exact hx⟩
      left_inv := fun x => Subtype.ext (V.symm_apply_apply x)
      right_inv := fun y => Subtype.ext (V.apply_symm_apply y)
      continuous_toFun := continuous_induced_rng.2 (V.continuous.comp continuous_subtype_val)
      continuous_invFun := continuous_induced_rng.2
        (V.symm.continuous.comp continuous_subtype_val) }
  have hdiffAt (b : ℝ × ℝ) (hb : b ∈ W') : DifferentiableAt ℝ u (fi b) :=
    (hu.differentiableOn one_ne_zero).differentiableAt (hWo.mem_nhds hb)
  have hfd (b : ℝ × ℝ) (hb : b ∈ W') : fderiv ℝ u' b = s • (fderiv ℝ u (fi b)).comp A :=
    (((hdiffAt b hb).hasFDerivAt.comp b (A.hasFDerivAt.add_const (0, γ))).const_mul s).fderiv
  have hgrad (b : ℝ × ℝ) (hb : b ∈ W') :
      helicoidGradNorm p u' b = helicoidGradNorm q u (fi b) := by
    unfold helicoidGradNorm
    rw [hfd b hb]
    congr 1
    have e1 : A (1, 0) = σ • ((1 : ℝ), (0 : ℝ)) := by rw [hA]; simp
    have e2 : A (0, 1) = ε • ((0 : ℝ), (1 : ℝ)) := by rw [hA]; simp
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, e1, e2, map_smul,
      smul_eq_mul]
    rw [hfi]
    have d : (σ * b.1) ^ 2 + q ^ 2 = b.1 ^ 2 + p ^ 2 := by
      linear_combination b.1 ^ 2 * hσ - hpq
    rw [d]
    have n1 (x : ℝ) : (s * (σ * x)) ^ 2 = x ^ 2 := by
      linear_combination x ^ 2 * σ * σ * hs + x ^ 2 * hσ
    have n2 (x : ℝ) : (s * (ε * x)) ^ 2 = x ^ 2 := by
      linear_combination x ^ 2 * ε * ε * hs + x ^ 2 * hε
    rw [n1, n2]
  have habs : |s| = 1 := by
    rcases mul_self_eq_one_iff.mp hs with h | h <;> simp [h]
  refine ⟨V '' K, W', u', hK.image V.continuous, image_mono hKS, hWo', hWc',
    contDiffOn_const.mul (hu.comp (A.contDiff.add contDiff_const).contDiffOn (fun b hb => hb)),
    ⟨φ.trans (e.trans ψ), fun b => ?_⟩, ?_⟩
  · change V (e (φ b) : E3) = _
    rw [he]
    change V (helicoidMap q (fi b) + u (fi b) • helicoidNormal q (fi b)) = _
    rw [hfi, hV]
    simp only [u', hfi]
  · have hL : Tendsto fi (cobounded (ℝ × ℝ) ⊓ 𝓟 W') (cobounded (ℝ × ℝ) ⊓ 𝓟 W) := by
      refine Tendsto.inf ?_ (tendsto_principal_principal.mpr fun b hb => hb)
      rw [← tendsto_norm_atTop_iff_cobounded]
      have hb0 : Tendsto (fun b : ℝ × ℝ => ‖b‖ + -|γ|) (cobounded (ℝ × ℝ)) atTop :=
        tendsto_atTop_add_const_right _ _ tendsto_norm_cobounded_atTop
      refine tendsto_atTop_mono (fun b => ?_) hb0
      rw [hfi]
      have hσ1 : |σ| = 1 := by rcases mul_self_eq_one_iff.mp hσ with h | h <;> simp [h]
      have hε1 : |ε| = 1 := by rcases mul_self_eq_one_iff.mp hε with h | h <;> simp [h]
      simp only [Prod.norm_def, Real.norm_eq_abs, abs_mul, hσ1, one_mul]
      have t1 : |b.2| - |γ| ≤ |ε * b.2 + γ| := by
        have := abs_sub_abs_le_abs_sub (ε * b.2) (-γ)
        rw [abs_mul, hε1, one_mul, abs_neg, sub_neg_eq_add] at this
        exact this
      rcases le_total |b.1| |b.2| with hb | hb
      · rw [max_eq_right hb]
        exact (by linarith : |b.2| + -|γ| ≤ |ε * b.2 + γ|).trans (le_max_right _ _)
      · rw [max_eq_left hb]
        exact (by linarith [abs_nonneg γ] : |b.1| + -|γ| ≤ |b.1|).trans (le_max_left _ _)
    have hcomp := hdec.comp hL
    refine hcomp.congr' ?_
    filter_upwards [inf_le_right (a := cobounded (ℝ × ℝ)) (mem_principal_self W')] with b hb
    simp only [Function.comp_apply]
    rw [hgrad b hb]
    simp only [u', abs_mul, habs, one_mul]

/-- The explicit symmetry: an isometry preserving the `x₃`-axis with phase `kπ`. -/
theorem frame_reparam (V : E3 ≃ᵢ E3) {β ε δ b q k σ : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hδ : δ = 1 ∨ δ = -1) (hσ : σ = 1 ∨ σ = -1)
    (hf : ∀ v : Fin 3 → ℝ, WithLp.ofLp (V (coordinateToEuclidean v)) =
      ![Real.cos β * v 0 - ε * Real.sin β * v 1, Real.sin β * v 0 + ε * Real.cos β * v 1,
        δ * v 2 + b])
    (hc : b - δ * ε * q * β = k * Real.pi * (δ * ε * q))
    (hcos : Real.cos (k * Real.pi) = σ) (hsin : Real.sin (k * Real.pi) = 0)
    (r θ t : ℝ) :
    V (helicoidMap q (σ * r, ε * (θ - β - k * Real.pi)) +
        t • helicoidNormal q (σ * r, ε * (θ - β - k * Real.pi))) =
      helicoidMap (δ * ε * q) (r, θ) + ((δ * σ) * t) • helicoidNormal (δ * ε * q) (r, θ) := by
  set x := θ - β - k * Real.pi with hx
  have hθ : θ = β + x + k * Real.pi := by rw [hx]; ring
  have cθ : Real.cos θ = σ * (Real.cos β * Real.cos x - Real.sin β * Real.sin x) := by
    rw [hθ, Real.cos_add, Real.cos_add, Real.sin_add, hcos, hsin]; ring
  have sθ : Real.sin θ = σ * (Real.sin β * Real.cos x + Real.cos β * Real.sin x) := by
    rw [hθ, Real.sin_add, Real.sin_add, Real.cos_add, hcos, hsin]; ring
  have hρ : (σ * r) ^ 2 + q ^ 2 = r ^ 2 + (δ * ε * q) ^ 2 := by
    rcases hσ with rfl | rfl <;> rcases hδ with rfl | rfl <;> rcases hε with rfl | rfl <;> ring
  simp only [helicoidMap, helicoidNormal]
  rw [hρ]
  set ρ := (Real.sqrt (r ^ 2 + (δ * ε * q) ^ 2))⁻¹
  rw [smul_smul, smul_smul, ← map_smul, ← map_smul, ← map_add, ← map_add,
    ← coord_ofLp (V _), hf]
  apply congrArg coordinateToEuclidean
  rw [cθ, sθ]
  ext j
  fin_cases j
  · rcases hσ with rfl | rfl <;> rcases hδ with rfl | rfl <;> rcases hε with rfl | rfl <;>
      simp <;> ring
  · rcases hσ with rfl | rfl <;> rcases hδ with rfl | rfl <;> rcases hε with rfl | rfl <;>
      simp <;> ring
  · simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases hσ with rfl | rfl <;> rcases hδ with rfl | rfl <;> rcases hε with rfl | rfl <;>
      linear_combination hc

theorem graphEnd_of_standard {M : Set E3} {p : ℝ} (hp : p ≠ 0)
    (h : HasC1GraphEndOverStandard M p) : HasC1GraphEnd M (helicoidSurface p) :=
  ⟨IsometryEquiv.refl E3, p, hp, (image_id _).symm, by
    rw [show ⇑(IsometryEquiv.refl E3).symm = id from rfl, image_id]
    exact h⟩

/-- Proposition `prop:standard`(3) and the first assertion of Theorem 1.5 (`thm:class`)(2): `U(M)` has a
`C¹` graph end over `H_p` itself and contains the `x₃`-axis and the `x₁`-axis. -/
theorem standard_position {M H Z ℓ : Set E3} (hM : InClassC M) (hd : IsClassCData M H Z ℓ)
    (U : E3 ≃ᵢ E3) (hZ : U '' Z = x3Axis) (hℓ : U '' ℓ = x1Axis) :
    ∃ p, InStandardPosition (U '' M) p ∧ U '' H = helicoidSurface p := by
  obtain ⟨w, v, ⟨W, q, hq, rfl, rfl⟩, hg, hZM, -, -, hℓM, -⟩ := hd
  obtain ⟨W₀, q₀, hq₀, hH₀, hgs⟩ := hg
  -- the frame of the graph end has the same axis (Definition-Lemma `deflem:axis`)
  have hax : (W₀.trans W.symm) '' x3Axis = x3Axis := by
    refine helicoid_isometry_axis hq hq₀ _ ?_
    have e : ⇑(W₀.trans W.symm) = W.symm ∘ W₀ := rfl
    rw [e, image_comp, ← hH₀, image_image]
    simp
  have hW₀ : W₀ '' x3Axis = W '' x3Axis := by
    have e : ⇑(W₀.trans W.symm) = W.symm ∘ W₀ := rfl
    rw [e, image_comp] at hax
    have h2 := congrArg (fun S => W '' S) hax
    simp only [image_image, IsometryEquiv.apply_symm_apply] at h2
    exact h2
  set V := W₀.trans U with hVdef
  have hVc : ⇑V = U ∘ W₀ := rfl
  have hV : V '' x3Axis = x3Axis := by rw [hVc, image_comp, hW₀, hZ]
  obtain ⟨β, ε, δ, b, hε, hδ, hf⟩ := isometry_fix_x3 V hV
  have hδε : δ * ε ≠ 0 := by rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl <;> norm_num
  have hq' : δ * ε * q₀ ≠ 0 := mul_ne_zero hδε hq₀
  have hUH : U '' (W '' helicoidSurface q) =
      (fun x => x + coordinateToEuclidean ![0, 0, b - δ * ε * q₀ * β]) ''
        helicoidSurface (δ * ε * q₀) := by
    rw [hH₀, ← helicoid_image_frame V hε hf q₀, hVc, image_comp]
  have hC := classC_isometry U hM
  have hg' := graphEnd_isometry U ⟨W₀, q₀, hq₀, hH₀, hgs⟩
  have hdist := graphEnd_dist' hC.1 hg'
  rw [hUH] at hdist
  obtain ⟨s1, hs1⟩ := hC.1
  have h1 : x1Axis ⊆ U '' M := hℓ ▸ image_mono hℓM
  obtain ⟨k, hk⟩ := phase_of_x1 s1 hs1 hq' hdist h1
  have hsin : Real.sin (k * Real.pi) = 0 := Real.sin_int_mul_pi k
  obtain ⟨σ, hcos, hσ⟩ : ∃ σ, Real.cos (k * Real.pi) = σ ∧ (σ = 1 ∨ σ = -1) :=
    ⟨_, rfl, mul_self_eq_one_iff.mp (by nlinarith [Real.sin_sq_add_cos_sq (k * Real.pi)])⟩
  have pm (x : ℝ) (hx : x = 1 ∨ x = -1) : x * x = 1 := by rcases hx with rfl | rfl <;> norm_num
  have hgo : HasC1GraphEndOverStandard (V '' (W₀.symm '' M)) (δ * ε * q₀) := by
    refine graphEnd_reparam (σ := σ) (ε := ε) (s := δ * σ) (γ := -(ε * (β + k * Real.pi))) V
      (pm σ hσ) (pm ε hε) (by linear_combination σ * σ * pm δ hδ + pm σ hσ)
      (by linear_combination q₀ ^ 2 * ε * ε * pm δ hδ + q₀ ^ 2 * pm ε hε) (fun c t => ?_) hgs
    have e : ε * c.2 + -(ε * (β + k * Real.pi)) = ε * (c.2 - β - k * Real.pi) := by ring
    rw [e]
    exact frame_reparam V hε hδ hσ hf hk hcos hsin c.1 c.2 t
  have hM' : V '' (W₀.symm '' M) = U '' M := by
    rw [image_image]
    congr 1
    funext m
    rw [hVc, Function.comp_apply, W₀.apply_symm_apply]
  rw [hM'] at hgo
  rw [hk, helicoid_translate_pi] at hUH
  exact ⟨δ * ε * q₀, ⟨hC, hq', hgo, hZ ▸ image_mono hZM, h1⟩, hUH⟩

/-! ### Positional surfaces whose horizontal line is the `x₁`-axis -/

theorem opah_axes (σ : OriginalPositionallyAsymptoticHelicoid) (h0 : σ.axes.horizontalPoint = 0)
    (h1 : σ.axes.horizontalDirection = 1) : x3Axis ⊆ σ.image ∧ x1Axis ⊆ σ.image := by
  constructor
  · rintro _ ⟨t, rfl⟩
    obtain ⟨q, hq⟩ := σ.axes.vertical t
    exact ⟨q, congrArg coordinateToEuclidean hq⟩
  · rintro _ ⟨t, rfl⟩
    obtain ⟨q, hq⟩ := σ.axes.horizontal t
    refine ⟨q, ?_⟩
    change coordinateToEuclidean (σ.position q) = _
    rw [hq, h0, h1]
    apply congrArg coordinateToEuclidean
    ext j; fin_cases j <;> simp

theorem opah_dist (σ : OriginalPositionallyAsymptoticHelicoid) :
    DistTendsToZero σ.image (helicoidSurface σ.axes.pitch⁻¹) := by
  have := dist_of_approaches (ofPositional σ) _ σ.approaches
  rwa [helicoid_image _ σ.axes.pitch_ne] at this

theorem opah_halfTurnX (σ : OriginalPositionallyAsymptoticHelicoid)
    (h0 : σ.axes.horizontalPoint = 0) (h1 : σ.axes.horizontalDirection = 1) :
    halfTurnX '' range σ.position = range σ.position := by
  have line : ∀ r : ℝ, (0 : Fin 3 → ℝ) + r • ![(1 : ℂ).re, (1 : ℂ).im, 0] ∈
      range (ofPositional σ).position := by
    intro r
    have := σ.axes.horizontal r
    rw [h0, h1] at this
    exact this
  have := halfTurn_preserves (ofPositional σ) 0 1 norm_one line
  have e : horizontalLineHalfTurn 0 ![(1 : ℂ).re, (1 : ℂ).im, 0] = halfTurnX := by
    funext P
    ext j
    fin_cases j
    · simp [horizontalLineHalfTurn, halfTurnX, dotProduct, Fin.sum_univ_three]; ring
    · simp [horizontalLineHalfTurn, halfTurnX, dotProduct, Fin.sum_univ_three]
    · simp [horizontalLineHalfTurn, halfTurnX, dotProduct, Fin.sum_univ_three]
  rw [e] at this
  exact this

theorem paper_halfTurnZ (s : PaperSurface)
    (axis : ∀ t : ℝ, (![0, 0, t] : Fin 3 → ℝ) ∈ range s.position) :
    halfTurnZ '' range s.position = range s.position := by
  let _ := punctured_torus_is_path_connected s.modelTorus
  let _ : ConnectedSpace s.carrier :=
    s.topologicalType.symm.surjective.connectedSpace s.topologicalType.symm.continuous
  obtain ⟨S, man, charts⟩ :=
    punctured_torus_minimal_induced_harmonic_atlas s.topologicalType s.smooth s.immersion s.minimal
  let _ := S
  let _ := man
  obtain ⟨f, _, inv, move⟩ := vertical_schwarz_on_original_surface s.closedEmbedding charts axis
  apply Subset.antisymm
  · rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
    exact ⟨f q, move q⟩
  · rintro _ ⟨q, rfl⟩
    refine ⟨s.position (f q), ⟨f q, rfl⟩, ?_⟩
    rw [← move, inv q]

theorem opah_halfTurnZ (σ : OriginalPositionallyAsymptoticHelicoid) :
    halfTurnZ '' range σ.position = range σ.position :=
  paper_halfTurnZ (ofPositional σ) σ.axes.vertical

theorem opah_lines (σ : OriginalPositionallyAsymptoticHelicoid) (h0 : σ.axes.horizontalPoint = 0)
    (h1 : σ.axes.horizontalDirection = 1) {ℓ : Set E3} {v : E3} (hℓ : IsLineWithDirection ℓ v)
    (hs : ℓ ⊆ σ.image) : ℓ = x3Axis ∨ ℓ = x1Axis := by
  obtain ⟨A, l⟩ := line_coords (ofPositional σ) hℓ hs
  rcases line_approaching_helicoid_horizontal_or_vertical σ.axes.pitch_ne σ.approaches A _ l with
    hv | ⟨hv0, hv1⟩
  · right
    have hor : IsHorizontalLine ℓ := ⟨v, hℓ, by rw [inner_e3]; exact hv⟩
    rw [horizontal_unique σ ℓ hor hs]
    simp only [h0, h1]
    have key (t : ℝ) : coordinateToEuclidean 0 + t • coordinateToEuclidean ![(1 : ℂ).re, (1 : ℂ).im, 0] =
        coordinateToEuclidean ![t, 0, 0] := by
      rw [← map_smul, ← map_add]
      apply congrArg coordinateToEuclidean
      ext j; fin_cases j <;> simp
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t, (key t).symm⟩
    · rintro ⟨t, rfl⟩
      exact ⟨t, key t⟩
  · left
    obtain ⟨hv, a, rfl⟩ := hℓ
    have hv2 : WithLp.ofLp v 2 ≠ 0 := by
      intro h2
      apply hv
      rw [← coord_ofLp v]
      have : WithLp.ofLp v = 0 := by ext j; fin_cases j <;> simp [hv0, hv1, h2]
      rw [this, map_zero]
    have hve : v = WithLp.ofLp v 2 • e3 := by
      rw [← coord_ofLp v, e3, ← map_smul]
      apply congrArg coordinateToEuclidean
      ext j; fin_cases j <;> simp [hv0, hv1]
    have hvert : IsVerticalLine (range fun t : ℝ => a + t • v) := by
      refine ⟨e3_ne_zero, a, ?_⟩
      rw [hve, range_line_reparam a e3 _ hv2]
    exact vertical_unique σ _ hvert hs

theorem std_opah {M : Set E3} {p : ℝ} (h : InStandardPosition M p) :
    ∃ σ : OriginalPositionallyAsymptoticHelicoid, σ.image = M ∧ σ.axes.horizontalPoint = 0 ∧
      σ.axes.horizontalDirection = 1 := by
  obtain ⟨hC, hp, hg, h3, h1⟩ := h
  obtain ⟨s, rfl⟩ := hC.1
  have hd := graphEnd_dist' ⟨s, rfl⟩ (graphEnd_of_standard hp hg)
  have ha : ApproachesSetAtInfinity (range s.position)
      (coordinateToEuclidean ⁻¹' helicoidSurface p) :=
    approaches_of_dist s (Set.range_nonempty (helicoidMap p)) hd
  rw [helicoid_preimage p hp] at ha
  let axes : OriginalHelicoidAxes (range s.position) := {
    horizontalDirection := 1, unit := norm_one, horizontalPoint := 0
    horizontal := fun r => by
      obtain ⟨q, hq⟩ := h1 ⟨r, rfl⟩
      refine ⟨q, ?_⟩
      have e : s.position q = ![r, 0, 0] := congrArg WithLp.ofLp hq
      rw [e]
      ext j; fin_cases j <;> simp
    vertical := fun r => by
      obtain ⟨q, hq⟩ := h3 ⟨r, rfl⟩
      exact ⟨q, congrArg WithLp.ofLp hq⟩
    pitch := p⁻¹, pitch_ne := inv_ne_zero hp }
  exact ⟨s.toPositional axes ha, rfl, rfl, rfl⟩

theorem model_opah : ∃ σ : OriginalPositionallyAsymptoticHelicoid, σ.image = paperM0 ∧
    σ.axes.horizontalPoint = 0 ∧ σ.axes.horizontalDirection = 1 := by
  have hi : Function.Injective certifiedTorusImmersion := manuscript_theorem_one_one.2.2.1.injective
  obtain ⟨s, hs, h0, h1, -⟩ := certified_original_representative_of_injective hi
  refine ⟨s.toPositional, ?_, h0, h1⟩
  change s.image = paperM0
  rw [hs]
  congr 1

/-! ### Distances under similarities; points of a graph end -/

theorem dist_smul_image {S T : Set E3} {k : ℝ} (hk : 0 < k) (hT : T.Nonempty)
    (h : DistTendsToZero S T) :
    DistTendsToZero ((fun x => k • x) '' S) ((fun x => k • x) '' T) := by
  intro ε hε
  obtain ⟨R, hR⟩ := h (ε / k) (div_pos hε hk)
  refine ⟨k * R, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ hn
  have hn' : R ≤ ‖x‖ := by
    rw [norm_smul, Real.norm_of_nonneg hk.le] at hn
    exact le_of_mul_le_mul_left hn hk
  obtain ⟨y, hy, hxy⟩ := (Metric.infDist_lt_iff hT).mp (hR x hx hn')
  calc infDist (k • x) ((fun x => k • x) '' T) ≤ dist (k • x) (k • y) :=
        Metric.infDist_le_dist_of_mem ⟨y, hy, rfl⟩
    _ = k * dist x y := by rw [dist_smul₀, Real.norm_of_nonneg hk.le]
    _ < k * (ε / k) := by gcongr
    _ = ε := by field_simp

theorem dist_isometry_image' {S T : Set E3} (V : E3 ≃ᵢ E3) (h : DistTendsToZero S T) :
    DistTendsToZero (V '' S) (V '' T) := by
  have e : V.symm '' (V '' S) = S := by
    rw [image_image]
    simp
  have := dist_isometry_image V.symm (M := V '' S) (H := T) (by rw [e]; exact h)
  rwa [IsometryEquiv.symm_symm] at this

theorem helicoidMap_norm_upper (p : ℝ) (b : ℝ × ℝ) : ‖helicoidMap p b‖ ≤ (1 + |p|) * ‖b‖ := by
  have h1 : b.1 ^ 2 ≤ ‖b‖ ^ 2 := by
    rw [← sq_abs, ← Real.norm_eq_abs]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le b) 2
  have h2 : b.2 ^ 2 ≤ ‖b‖ ^ 2 := by
    rw [← sq_abs, ← Real.norm_eq_abs]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le b) 2
  have hsq : ‖helicoidMap p b‖ ^ 2 ≤ ((1 + |p|) * ‖b‖) ^ 2 := by
    rw [helicoidMap, norm_coord_sq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    have hcs := Real.cos_sq_add_sin_sq b.2
    have hp2 : p ^ 2 = |p| ^ 2 := (sq_abs p).symm
    nlinarith [abs_nonneg p, norm_nonneg b, mul_nonneg (abs_nonneg p) (sq_nonneg ‖b‖)]
  calc ‖helicoidMap p b‖ = Real.sqrt (‖helicoidMap p b‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (((1 + |p|) * ‖b‖) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = (1 + |p|) * ‖b‖ := Real.sqrt_sq (by positivity)

theorem graphEnd_reverse {M H : Set E3} (h : HasC1GraphEnd M H) (ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℝ, ∀ y ∈ H, R ≤ ‖y‖ → ∃ x ∈ M, dist x y < ε := by
  obtain ⟨U, p, hp, rfl, K, W, u, -, -, -, hWc, -, ⟨e, he⟩, ht⟩ := h
  obtain ⟨R1, hR1⟩ := graph_decay_radius ht ε hε
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ)).mp hWc.isBounded
  have hR2 : ∀ b : ℝ × ℝ, r < ‖b‖ → b ∈ W := by
    intro b hb
    by_contra hbW
    have := hr hbW
    rw [Metric.mem_closedBall, dist_zero_right] at this
    linarith
  refine ⟨‖U 0‖ + (1 + |p|) * (max R1 r + 1), ?_⟩
  rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩ hy
  have hU : ‖U (helicoidMap p b)‖ ≤ ‖helicoidMap p b‖ + ‖U 0‖ := by
    have := U.dist_eq (helicoidMap p b) 0
    rw [dist_eq_norm, dist_eq_norm, sub_zero] at this
    calc ‖U (helicoidMap p b)‖ = ‖(U (helicoidMap p b) - U 0) + U 0‖ := by rw [sub_add_cancel]
      _ ≤ ‖U (helicoidMap p b) - U 0‖ + ‖U 0‖ := norm_add_le _ _
      _ = _ := by rw [this]
  have hH := helicoidMap_norm_upper p b
  have hb : max R1 r < ‖b‖ := by
    by_contra hb
    have hb' := not_lt.mp hb
    have : (1 + |p|) * ‖b‖ ≤ (1 + |p|) * max R1 r :=
      mul_le_mul_of_nonneg_left hb' (by positivity)
    nlinarith [abs_nonneg p]
  have hbW : b ∈ W := hR2 b (lt_of_le_of_lt (le_max_right _ _) hb)
  have hub := hR1 b hbW (lt_of_le_of_lt (le_max_left _ _) hb)
  obtain ⟨⟨m, hm, hme⟩, -⟩ := (e ⟨b, hbW⟩).2
  refine ⟨U (e ⟨b, hbW⟩), ?_, ?_⟩
  · rw [← hme, U.apply_symm_apply]
    exact hm
  · rw [U.dist_eq, he, dist_eq_norm, add_sub_cancel_left, norm_smul,
      norm_helicoidNormal p hp, mul_one, Real.norm_eq_abs]
    exact hub

/-! ### Similarities between surfaces in standard position -/

theorem mem_x1Axis_iff (x : E3) : x ∈ x1Axis ↔ WithLp.ofLp x 1 = 0 ∧ WithLp.ofLp x 2 = 0 := by
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    refine ⟨WithLp.ofLp x 0, ?_⟩
    rw [← coord_ofLp x]
    apply congrArg coordinateToEuclidean
    ext j
    fin_cases j <;> simp [h1, h2]

theorem x1Axis_smul (c : ℝ) (hc : 0 < c) : (fun x => c • x) '' x1Axis = x1Axis := by
  ext x
  constructor
  · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
    refine ⟨c * s, ?_⟩
    dsimp only
    rw [← map_smul]
    apply congrArg coordinateToEuclidean
    ext j; fin_cases j <;> simp
  · rintro ⟨s, rfl⟩
    refine ⟨coordinateToEuclidean ![s / c, 0, 0], ⟨s / c, rfl⟩, ?_⟩
    dsimp only
    rw [← map_smul]
    apply congrArg coordinateToEuclidean
    ext j; fin_cases j <;> simp; field_simp

theorem abs_comp_le (v : Fin 3 → ℝ) (i : Fin 3) : |v i| ≤ ‖coordinateToEuclidean v‖ :=
  (Real.norm_eq_abs (v i) ▸ norm_le_pi_norm v i).trans (norm_le_norm_coord v)

/-- A linear isometry in coordinates: `V(v) = v₁ C₁ + v₂ C₂ + v₃ C₃` with `(Cᵢ)` orthonormal. -/
theorem isometry_columns (V : E3 ≃ᵢ E3) (h0 : V 0 = 0) :
    ∃ C₁ C₂ C₃ : Fin 3 → ℝ, C₁ ⬝ᵥ C₁ = 1 ∧ C₂ ⬝ᵥ C₂ = 1 ∧ C₃ ⬝ᵥ C₃ = 1 ∧ C₁ ⬝ᵥ C₂ = 0 ∧
      C₁ ⬝ᵥ C₃ = 0 ∧ C₂ ⬝ᵥ C₃ = 0 ∧
      WithLp.ofLp (V (coordinateToEuclidean ![1, 0, 0])) = C₁ ∧
      WithLp.ofLp (V (coordinateToEuclidean ![0, 0, 1])) = C₃ ∧
      ∀ v, WithLp.ofLp (V (coordinateToEuclidean v)) = v 0 • C₁ + v 1 • C₂ + v 2 • C₃ := by
  obtain ⟨T, b, hT, hV'⟩ := isometry_affine_coefficients V
  have hb : b = 0 := by
    have := hV' 0
    rw [map_zero, h0, map_zero, add_zero] at this
    exact this.symm.trans rfl
  have dot (u w : Fin 3 → ℝ) : u ⬝ᵥ w = u 0 * w 0 + u 1 * w 1 + u 2 * w 2 := by
    simp [dotProduct, Fin.sum_univ_three]
  refine ⟨T ![1, 0, 0], T ![0, 1, 0], T ![0, 0, 1], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun v => ?_⟩
  · rw [hT, dot]; simp
  · rw [hT, dot]; simp
  · rw [hT, dot]; simp
  · rw [hT, dot]; simp
  · rw [hT, dot]; simp
  · rw [hT, dot]; simp
  · rw [hV', hb, zero_add]
  · rw [hV', hb, zero_add]
  · rw [hV', hb, zero_add]
    have hv' : v = v 0 • ![1, 0, 0] + v 1 • ![0, 1, 0] + v 2 • ![0, 0, 1] := by
      ext j; fin_cases j <;> simp
    conv_lhs => rw [hv']
    rw [map_add, map_add, map_smul, map_smul, map_smul]

theorem isometry_diag (V : E3 ≃ᵢ E3) (h0 : V 0 = 0) (h3 : V '' x3Axis = x3Axis)
    (h1 : V '' x1Axis = x1Axis) :
    ∃ s₁ s₂ s₃ : ℝ, s₁ * s₁ = 1 ∧ s₂ * s₂ = 1 ∧ s₃ * s₃ = 1 ∧ ∀ v,
      WithLp.ofLp (V (coordinateToEuclidean v)) = ![s₁ * v 0, s₂ * v 1, s₃ * v 2] := by
  obtain ⟨C₁, C₂, C₃, n1, n2, n3, o12, o13, o23, e1, e3, hV⟩ := isometry_columns V h0
  have m1 : V (coordinateToEuclidean ![1, 0, 0]) ∈ x1Axis := h1 ▸ mem_image_of_mem V ⟨1, rfl⟩
  have m3 : V (coordinateToEuclidean ![0, 0, 1]) ∈ x3Axis := h3 ▸ mem_image_of_mem V ⟨1, rfl⟩
  rw [mem_x1Axis_iff, e1] at m1
  rw [mem_x3Axis_iff, e3] at m3
  have dot (u w : Fin 3 → ℝ) : u ⬝ᵥ w = u 0 * w 0 + u 1 * w 1 + u 2 * w 2 := by
    simp [dotProduct, Fin.sum_univ_three]
  rw [dot] at n1 n2 n3 o12 o13 o23
  rw [m1.1, m1.2] at n1 o12 o13
  rw [m3.1, m3.2] at n3 o13 o23
  have a1 : C₁ 0 * C₁ 0 = 1 := by linarith
  have a3 : C₃ 2 * C₃ 2 = 1 := by linarith
  have z20 : C₂ 0 = 0 := by
    have : C₁ 0 * C₂ 0 = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · rw [h] at a1; norm_num at a1
    · exact h
  have z22 : C₂ 2 = 0 := by
    have : C₂ 2 * C₃ 2 = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · rw [h] at a3; norm_num at a3
  refine ⟨C₁ 0, C₂ 1, C₃ 2, a1, by rw [z20, z22] at n2; linarith, a3, fun v => ?_⟩
  rw [hV]
  ext j
  fin_cases j
  · simp [m3.1, z20]; ring
  · simp [m1.1, m3.2]; ring
  · simp [m1.2, z22]; ring

theorem isometry_swap (V : E3 ≃ᵢ E3) (h0 : V 0 = 0) (h3 : V '' x3Axis = x1Axis)
    (h1 : V '' x1Axis = x3Axis) :
    ∃ s₁ s₂ s₃ : ℝ, s₁ * s₁ = 1 ∧ s₂ * s₂ = 1 ∧ s₃ * s₃ = 1 ∧ ∀ v,
      WithLp.ofLp (V (coordinateToEuclidean v)) = ![s₃ * v 2, s₂ * v 1, s₁ * v 0] := by
  obtain ⟨C₁, C₂, C₃, n1, n2, n3, o12, o13, o23, e1, e3, hV⟩ := isometry_columns V h0
  have m1 : V (coordinateToEuclidean ![1, 0, 0]) ∈ x3Axis := h1 ▸ mem_image_of_mem V ⟨1, rfl⟩
  have m3 : V (coordinateToEuclidean ![0, 0, 1]) ∈ x1Axis := h3 ▸ mem_image_of_mem V ⟨1, rfl⟩
  rw [mem_x3Axis_iff, e1] at m1
  rw [mem_x1Axis_iff, e3] at m3
  have dot (u w : Fin 3 → ℝ) : u ⬝ᵥ w = u 0 * w 0 + u 1 * w 1 + u 2 * w 2 := by
    simp [dotProduct, Fin.sum_univ_three]
  rw [dot] at n1 n2 n3 o12 o13 o23
  rw [m1.1, m1.2] at n1 o12 o13
  rw [m3.1, m3.2] at n3 o13 o23
  have a1 : C₁ 2 * C₁ 2 = 1 := by linarith
  have a3 : C₃ 0 * C₃ 0 = 1 := by linarith
  have z22 : C₂ 2 = 0 := by
    have : C₁ 2 * C₂ 2 = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · rw [h] at a1; norm_num at a1
    · exact h
  have z20 : C₂ 0 = 0 := by
    have : C₂ 0 * C₃ 0 = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · rw [h] at a3; norm_num at a3
  refine ⟨C₁ 2, C₂ 1, C₃ 0, a1, by rw [z20, z22] at n2; linarith, a3, fun v => ?_⟩
  rw [hV]
  ext j
  fin_cases j
  · simp [m1.1, z20]; ring
  · simp [m1.2, m3.1]; ring
  · simp [m3.2, z22]; ring

/-- `M₀` is invariant under `(x₁,x₂,x₃) ↦ (e₁x₁, e₁e₃x₂, e₃x₃)`, `e₁, e₃ = ±1`
(the half-turns about the `x₁`-, `x₃`- and `x₂`-axes, Proposition `prop:standard`(5)). -/
theorem model_symmetric (e₁ e₃ : ℝ) (h₁ : e₁ = 1 ∨ e₁ = -1) (h₃ : e₃ = 1 ∨ e₃ = -1) :
    (fun x : E3 => coordinateToEuclidean
      ![e₁ * WithLp.ofLp x 0, e₁ * e₃ * WithLp.ofLp x 1, e₃ * WithLp.ofLp x 2]) '' paperM0 =
      paperM0 := by
  obtain ⟨σ, hσ, h0, h1⟩ := model_opah
  have hX := opah_halfTurnX σ h0 h1
  have hZ := opah_halfTurnZ σ
  have hR : paperM0 = coordinateToEuclidean '' range σ.position := by
    rw [← hσ]; exact range_comp _ _
  have key (F : (Fin 3 → ℝ) → Fin 3 → ℝ) (hF : F '' range σ.position = range σ.position)
      (hFe : ∀ v, F v = ![e₁ * v 0, e₁ * e₃ * v 1, e₃ * v 2]) :
      (fun x : E3 => coordinateToEuclidean
        ![e₁ * WithLp.ofLp x 0, e₁ * e₃ * WithLp.ofLp x 1, e₃ * WithLp.ofLp x 2]) '' paperM0 =
        paperM0 := by
    rw [hR, image_image]
    conv_rhs => rw [← hF]
    rw [image_image]
    congr 1
    funext v
    rw [hFe]
    rfl
  rcases h₁ with rfl | rfl <;> rcases h₃ with rfl | rfl
  · apply key id (image_id _)
    intro v; ext j; fin_cases j <;> simp
  · apply key halfTurnX hX
    intro v; ext j; fin_cases j <;> simp [halfTurnX]
  · apply key halfTurnZ hZ
    intro v; ext j; fin_cases j <;> simp [halfTurnZ]
  · apply key (halfTurnX ∘ halfTurnZ) (by rw [image_comp, hZ, hX])
    intro v; ext j; fin_cases j <;> simp [halfTurnX, halfTurnZ]

theorem no_swap {M : Set E3} {p q0 k s₁ s₂ s₃ : ℝ} (hq0 : q0 ≠ 0) (hk : 0 < k)
    (hs₁ : s₁ * s₁ = 1) (hs₂ : s₂ * s₂ = 1) (hs₃ : s₃ * s₃ = 1)
    (hg : HasC1GraphEnd M (helicoidSurface p))
    (hd : DistTendsToZero M (range fun b : ℝ × ℝ => coordinateToEuclidean
      ![k * (s₃ * (q0 * b.2)), k * (s₂ * (b.1 * Real.sin b.2)), k * (s₁ * (b.1 * Real.cos b.2))])) :
    False := by
  have abs1 (s : ℝ) (hs : s * s = 1) : |s| = 1 := by
    rcases mul_self_eq_one_iff.mp hs with rfl | rfl <;> simp
  have hkq : 0 < k * |q0| := mul_pos hk (abs_pos.mpr hq0)
  obtain ⟨ε, hε, hε1, hε2⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧ ε ≤ k * |q0| / 4 :=
    ⟨min (1 / 4) (k * |q0| / 4), lt_min (by norm_num) (by positivity), min_le_left _ _,
      min_le_right _ _⟩
  obtain ⟨R1, hR1⟩ := graphEnd_reverse hg ε hε
  obtain ⟨R2, hR2⟩ := hd ε hε
  set r : ℝ := max (max R1 (R2 + 1)) 0 + 2 * |p| + 2 with hr
  have m0 := le_max_left (max R1 (R2 + 1)) 0
  have m1 := le_max_right (max R1 (R2 + 1)) 0
  have m2 := le_max_left R1 (R2 + 1)
  have m3 := le_max_right R1 (R2 + 1)
  have hp0 := abs_nonneg p
  have hrR1 : R1 ≤ r := by linarith
  have hrR2 : R2 + 1 ≤ r := by linarith
  have hrp : 2 * |p| + 2 ≤ r := by linarith
  have hy : helicoidMap p (r, Real.pi / 2) = coordinateToEuclidean ![0, r, p * (Real.pi / 2)] := by
    simp [helicoidMap, Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hyn : r ≤ ‖helicoidMap p (r, Real.pi / 2)‖ := by
    rw [hy]
    have := abs_comp_le ![0, r, p * (Real.pi / 2)] 1
    simp at this
    exact (le_abs_self r).trans this
  obtain ⟨x, hxM, hxy⟩ := hR1 _ ⟨_, rfl⟩ (hrR1.trans hyn)
  have hxn : R2 ≤ ‖x‖ := by
    have h1 : ‖helicoidMap p (r, Real.pi / 2)‖ ≤ ‖x‖ + dist x (helicoidMap p (r, Real.pi / 2)) := by
      rw [dist_comm, dist_eq_norm]
      calc _ = ‖x + (helicoidMap p (r, Real.pi / 2) - x)‖ := by rw [add_sub_cancel]
        _ ≤ _ := norm_add_le _ _
    linarith
  have hne : (range fun b : ℝ × ℝ => coordinateToEuclidean
      ![k * (s₃ * (q0 * b.2)), k * (s₂ * (b.1 * Real.sin b.2)), k * (s₁ * (b.1 * Real.cos b.2))]).Nonempty :=
    Set.range_nonempty _
  obtain ⟨_, ⟨⟨ρ, φ⟩, rfl⟩, hxz⟩ := (Metric.infDist_lt_iff hne).mp (hR2 x hxM hxn)
  have hzy := (dist_triangle_left _ _ x).trans_lt (add_lt_add hxz hxy)
  rw [hy, dist_eq_norm, ← map_sub] at hzy
  have c0 := (abs_comp_le _ 0).trans_lt hzy
  have c1 := (abs_comp_le _ 1).trans_lt hzy
  have c2 := (abs_comp_le _ 2).trans_lt hzy
  simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, sub_zero] at c0 c1 c2
  -- `|φ| ≤ 1/2`
  have hφ : |φ| ≤ 1 / 2 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hk, abs1 s₃ hs₃, one_mul] at c0
    have : k * |q0| * |φ| < k * |q0| * (1 / 2) := by nlinarith
    exact (lt_of_mul_lt_mul_left this hkq.le).le
  have hsin : |Real.sin φ| ≤ 1 / 2 := (Real.abs_sin_le_abs).trans hφ
  have hcos : 7 / 8 ≤ Real.cos φ := by
    have := Real.one_sub_sq_div_two_le_cos (x := φ)
    have : φ ^ 2 ≤ 1 / 4 := by
      rw [← sq_abs]; nlinarith [abs_nonneg φ]
    linarith
  set X : ℝ := k * |ρ| with hX
  have hX0 : 0 ≤ X := mul_nonneg hk.le (abs_nonneg ρ)
  have F1 : r - 2 * ε < X * |Real.sin φ| := by
    have e : |k * (s₂ * (ρ * Real.sin φ))| = X * |Real.sin φ| := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hk, abs1 s₂ hs₂, hX]; ring
    have := (abs_sub_lt_iff.mp c1).2
    have := le_abs_self (k * (s₂ * (ρ * Real.sin φ)))
    linarith
  have F4 : X * Real.cos φ < |p| * (Real.pi / 2) + 2 * ε := by
    have e : |k * (s₁ * (ρ * Real.cos φ))| = X * Real.cos φ := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hk, abs1 s₁ hs₁,
        abs_of_pos (show (0 : ℝ) < Real.cos φ by linarith), hX]; ring
    have h := abs_sub_abs_le_abs_sub (k * (s₁ * (ρ * Real.cos φ))) (p * (Real.pi / 2))
    rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 2)] at h
    linarith
  have G1 : X * |Real.sin φ| ≤ X * (1 / 2) := mul_le_mul_of_nonneg_left hsin hX0
  have G2 : X * (7 / 8) ≤ X * Real.cos φ := mul_le_mul_of_nonneg_left hcos hX0
  have G3 : |p| * (Real.pi / 2) ≤ |p| * 2 :=
    mul_le_mul_of_nonneg_left (by linarith [Real.pi_le_four]) (abs_nonneg p)
  linarith

/-- Surfaces of `𝓒` in standard position are dilations `κ M₀`, `κ ≠ 0`, of the model surface. -/
theorem standard_eq_scaled_model {M : Set E3} {p : ℝ} (h : InStandardPosition M p) :
    ∃ κ : ℝ, κ ≠ 0 ∧ M = (fun x => κ • x) '' paperM0 := by
  obtain ⟨σ1, hσ1, h10, h11⟩ := std_opah h
  obtain ⟨σ0, hσ0, h00, h01⟩ := model_opah
  have hC0 : InClassC paperM0 := theorem_1_5_part_1.1
  obtain ⟨c, U', hc, hM⟩ := classC_similar hC0 h.1
  have ax0 := opah_axes σ0 h00 h01
  rw [hσ0] at ax0
  have img (S : Set E3) : (fun x => c • U' x) '' S = (fun x => c • x) '' (U' '' S) := by
    rw [image_image]
  have line (ℓ : Set E3) (v : E3) (hℓ : IsLineWithDirection ℓ v) (hs : ℓ ⊆ paperM0) :
      (fun x => c • U' x) '' ℓ = x3Axis ∨ (fun x => c • U' x) '' ℓ = x1Axis := by
    have hl := line_smul hc (line_isometry U' hℓ)
    rw [← img] at hl
    refine opah_lines σ1 h10 h11 hl ?_
    rw [hσ1, hM]
    exact image_mono hs
  have L3 := line x3Axis e3 x3Axis_vertical ax0.1
  have L1 := line x1Axis _ x1Axis_line ax0.2
  have hinj : Injective (fun x : E3 => c • U' x) := fun x y hxy =>
    U'.injective (smul_right_injective E3 hc.ne' hxy)
  have hne : x3Axis ≠ x1Axis := by
    intro h
    have hm : coordinateToEuclidean ![0, 0, 1] ∈ x1Axis := h ▸ mem_x3Axis 1
    rw [mem_x1Axis_iff] at hm
    norm_num at hm
  have h00' : U' 0 = 0 := by
    have hm3 : c • U' 0 ∈ (fun x => c • U' x) '' x3Axis := ⟨0, by
      have : (0 : E3) = coordinateToEuclidean ![0, 0, 0] := by rw [← map_zero coordinateToEuclidean]; congr 1; ext j; fin_cases j <;> rfl
      rw [this]; exact mem_x3Axis 0, rfl⟩
    have hm1 : c • U' 0 ∈ (fun x => c • U' x) '' x1Axis := ⟨0, by
      have : (0 : E3) = coordinateToEuclidean ![0, 0, 0] := by rw [← map_zero coordinateToEuclidean]; congr 1; ext j; fin_cases j <;> rfl
      rw [this]; exact ⟨0, by simp⟩, rfl⟩
    have both : c • U' 0 ∈ x3Axis ∧ c • U' 0 ∈ x1Axis := by
      rcases L3 with e | e <;> rcases L1 with f | f
      · exact absurd (hinj.image_injective (e.trans f.symm)) hne
      · exact ⟨e ▸ hm3, f ▸ hm1⟩
      · exact ⟨f ▸ hm1, e ▸ hm3⟩
      · exact absurd (hinj.image_injective (e.trans f.symm)) hne
    rw [mem_x3Axis_iff] at both
    rw [mem_x1Axis_iff] at both
    have hz : c • U' 0 = 0 := by
      rw [← coord_ofLp (c • U' 0)]
      have : WithLp.ofLp (c • U' 0) = 0 := by
        ext j; fin_cases j
        · exact both.1.1
        · exact both.1.2
        · exact both.2.2
      rw [this, map_zero]
    exact (smul_eq_zero.mp hz).resolve_left hc.ne'
  have unscale (S : Set E3) (hS : (fun x => c • x) '' S = S) : (fun x => c⁻¹ • x) '' S = S := by
    conv_lhs => rw [← hS]
    rw [image_image]
    simp [smul_smul, inv_mul_cancel₀ hc.ne']
  have toU (ℓ T : Set E3) (hT : (fun x => c • x) '' T = T) (e : (fun x => c • U' x) '' ℓ = T) :
      U' '' ℓ = T := by
    rw [img] at e
    have := congrArg (fun S => (fun x => c⁻¹ • x) '' S) e
    simp only [image_image, smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at this
    rw [this, unscale T hT]
  rcases L3 with e3' | e3' <;> rcases L1 with e1' | e1'
  · exact absurd (hinj.image_injective (e3'.trans e1'.symm)) hne
  · -- the diagonal case
    obtain ⟨s₁, s₂, s₃, hs₁, hs₂, hs₃, hU⟩ := isometry_diag U' h00'
      (toU _ _ (x3Axis_smul c hc) e3') (toU _ _ (x1Axis_smul c hc) e1')
    set τ := s₁ * s₂ * s₃
    have hτ : τ * τ = 1 := by
      have : τ * τ = (s₁ * s₁) * (s₂ * s₂) * (s₃ * s₃) := by ring
      rw [this, hs₁, hs₂, hs₃]; ring
    have pm (s : ℝ) (hs : s * s = 1) : s = 1 ∨ s = -1 := mul_self_eq_one_iff.mp hs
    have hτ1 : τ * s₁ = 1 ∨ τ * s₁ = -1 := pm _ (by
      have : τ * s₁ * (τ * s₁) = (τ * τ) * (s₁ * s₁) := by ring
      rw [this, hτ, hs₁]; ring)
    have hτ3 : τ * s₃ = 1 ∨ τ * s₃ = -1 := pm _ (by
      have : τ * s₃ * (τ * s₃) = (τ * τ) * (s₃ * s₃) := by ring
      rw [this, hτ, hs₃]; ring)
    have hτ0 : τ ≠ 0 := fun h0 => by rw [h0] at hτ; norm_num at hτ
    refine ⟨c * τ, mul_ne_zero hc.ne' hτ0, ?_⟩
    have hU' (x : E3) : WithLp.ofLp (U' x) =
        ![s₁ * WithLp.ofLp x 0, s₂ * WithLp.ofLp x 1, s₃ * WithLp.ofLp x 2] := hU (WithLp.ofLp x)
    rw [hM]
    conv_rhs => rw [← model_symmetric (τ * s₁) (τ * s₃) hτ1 hτ3]
    rw [image_image]
    congr 1
    funext x
    rw [← coord_ofLp (U' x), hU' x, ← map_smul, ← map_smul]
    apply congrArg coordinateToEuclidean
    ext j
    fin_cases j
    · simp; linear_combination (-(c * s₁ * WithLp.ofLp x 0)) * hτ
    · simp
      have : τ * s₁ * (τ * s₃) * τ = s₂ := by
        have : τ * s₁ * (τ * s₃) * τ = (τ * τ) * (s₁ * s₁) * s₂ * (s₃ * s₃) := by ring
        rw [this, hτ, hs₁, hs₃]; ring
      linear_combination (-(c * WithLp.ofLp x 1)) * this
    · simp; linear_combination (-(c * s₃ * WithLp.ofLp x 2)) * hτ
  · -- the swapped case is impossible
    exfalso
    obtain ⟨s₁, s₂, s₃, hs₁, hs₂, hs₃, hU⟩ := isometry_swap U' h00'
      (toU _ _ (x1Axis_smul c hc) e3') (toU _ _ (x3Axis_smul c hc) e1')
    have hd0 := opah_dist σ0
    rw [hσ0] at hd0
    have hT : (U' '' helicoidSurface σ0.axes.pitch⁻¹).Nonempty :=
      (Set.range_nonempty (helicoidMap σ0.axes.pitch⁻¹)).image U'
    have hd := dist_smul_image hc hT (dist_isometry_image' U' hd0)
    rw [← img, ← img, ← hM] at hd
    have hK : (fun x => c • U' x) '' helicoidSurface σ0.axes.pitch⁻¹ =
        range fun b : ℝ × ℝ => coordinateToEuclidean
          ![c * (s₃ * (σ0.axes.pitch⁻¹ * b.2)), c * (s₂ * (b.1 * Real.sin b.2)),
            c * (s₁ * (b.1 * Real.cos b.2))] := by
      rw [helicoidSurface, ← range_comp]
      congr 1
      funext b
      simp only [Function.comp, helicoidMap]
      rw [← coord_ofLp (U' _), hU, ← map_smul]
      apply congrArg coordinateToEuclidean
      ext j; fin_cases j <;> simp
    rw [hK] at hd
    obtain ⟨-, hp, hg, -, -⟩ := h
    exact no_swap (inv_ne_zero σ0.axes.pitch_ne) hc hs₁ hs₂ hs₃ (graphEnd_of_standard hp hg) hd
  · exact absurd (hinj.image_injective (e3'.trans e1'.symm)) hne

/-- The Euclidean isometry `x ↦ R_{c̄}(x - P)`: it carries the horizontal line through `P` with
unit direction `(Re c, Im c, 0)` onto the `x₁`-axis. -/
def lineFrame (c : ℂ) (hc : ‖c‖ = 1) (P : Fin 3 → ℝ) : E3 ≃ᵢ E3 where
  toFun x := coordinateToEuclidean (lineAxisCoordinates c hc P (WithLp.ofLp x))
  invFun y := coordinateToEuclidean ((lineAxisCoordinates c hc P).symm (WithLp.ofLp y))
  left_inv x := by
    change coordinateToEuclidean ((lineAxisCoordinates c hc P).symm
      (lineAxisCoordinates c hc P (WithLp.ofLp x))) = x
    rw [Homeomorph.symm_apply_apply]; rfl
  right_inv y := by
    change coordinateToEuclidean (lineAxisCoordinates c hc P
      ((lineAxisCoordinates c hc P).symm (WithLp.ofLp y))) = y
    rw [Homeomorph.apply_symm_apply]; rfl
  isometry_toFun := Isometry.of_dist_eq fun x y => by
    rw [dist_eq_norm, dist_eq_norm]
    have e : coordinateToEuclidean (lineAxisCoordinates c hc P (WithLp.ofLp x)) -
        coordinateToEuclidean (lineAxisCoordinates c hc P (WithLp.ofLp y)) =
        coordinateToEuclidean (verticalRotation (conj c) (WithLp.ofLp x - WithLp.ofLp y)) := by
      rw [← map_sub]
      apply congrArg coordinateToEuclidean
      change verticalRotation (conj c) (WithLp.ofLp x - P) -
        verticalRotation (conj c) (WithLp.ofLp y - P) = _
      rw [← map_sub]
      congr 1
      abel
    have e2 : x - y = coordinateToEuclidean (WithLp.ofLp x - WithLp.ofLp y) := by
      rw [map_sub]; rfl
    rw [e, e2]
    have hs := verticalRotation_preserves_squared_length (c := conj c) (by simpa using hc)
      (WithLp.ofLp x - WithLp.ofLp y)
    simp only [Fin.sum_univ_three] at hs
    have h1 := norm_coord_sq (verticalRotation (conj c) (WithLp.ofLp x - WithLp.ofLp y))
    have h2 := norm_coord_sq (WithLp.ofLp x - WithLp.ofLp y)
    have hsq : ‖coordinateToEuclidean (verticalRotation (conj c) (WithLp.ofLp x - WithLp.ofLp y))‖ ^ 2
        = ‖coordinateToEuclidean (WithLp.ofLp x - WithLp.ofLp y)‖ ^ 2 := by
      rw [h1, h2]; linarith
    calc _ = Real.sqrt (‖coordinateToEuclidean
          (verticalRotation (conj c) (WithLp.ofLp x - WithLp.ofLp y))‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ = Real.sqrt (‖coordinateToEuclidean (WithLp.ofLp x - WithLp.ofLp y)‖ ^ 2) := by rw [hsq]
      _ = _ := Real.sqrt_sq (norm_nonneg _)

theorem lineFrame_coord (c : ℂ) (hc : ‖c‖ = 1) (P v : Fin 3 → ℝ) :
    lineFrame c hc P (coordinateToEuclidean v) =
      coordinateToEuclidean (lineAxisCoordinates c hc P v) := rfl

/-- The parenthetical claim of Theorem 1.5 (`thm:class`)(2) (Proposition `prop:standard`(3), first
sentence): for `M ∈ 𝓒` with `H`, its axis `Z`, and `ℓ` as in Definition `defn:class`, there is a
Euclidean isometry `U` with `U(Z) = x₃`-axis and `U(ℓ) = x₁`-axis. -/
theorem exists_standard_isometry {M H Z ℓ : Set E3} (hM : InClassC M)
    (hd : IsClassCData M H Z ℓ) : ∃ U : E3 ≃ᵢ E3, U '' Z = x3Axis ∧ U '' ℓ = x1Axis := by
  obtain ⟨w, v, ⟨W, q, hq, rfl, rfl⟩, hg, hZM, hZw, hℓv, hℓM, hvw⟩ := hd
  have hWW (S : Set E3) : W.symm '' (W '' S) = S := by rw [image_image]; simp
  have hC' := classC_isometry W.symm hM
  obtain ⟨s, hs⟩ := hC'.1
  have hg' : HasC1GraphEnd (W.symm '' M) (helicoidSurface q) := by
    have := graphEnd_isometry W.symm hg
    rwa [hWW] at this
  have hd' := graphEnd_dist' hC'.1 hg'
  rw [← hs] at hd'
  have ha : ApproachesSetAtInfinity (range s.position)
      (coordinateToEuclidean ⁻¹' helicoidSurface q) :=
    approaches_of_dist s (Set.range_nonempty (helicoidMap q)) hd'
  rw [helicoid_preimage q hq] at ha
  have h3 : ∀ z : ℝ, (![0, 0, z] : Fin 3 → ℝ) ∈ range s.position := by
    intro z
    have hm0 : coordinateToEuclidean ![0, 0, z] ∈ W.symm '' (W '' x3Axis) := by
      rw [hWW]; exact mem_x3Axis z
    have hm : coordinateToEuclidean ![0, 0, z] ∈ W.symm '' M := image_mono hZM hm0
    rw [← hs] at hm
    obtain ⟨p, hp⟩ := hm
    exact ⟨p, congrArg WithLp.ofLp hp⟩
  -- the direction of `W⁻¹(Z)` is vertical, that of `W⁻¹(ℓ)` horizontal
  set L := W.symm.toRealAffineIsometryEquiv.linearIsometryEquiv
  have hz' := line_isometry W.symm hZw
  rw [hWW] at hz'
  obtain ⟨hLw0, a3, ha3⟩ := hz'
  have m0 : a3 ∈ x3Axis := by rw [ha3]; exact ⟨0, by simp⟩
  have m1 : a3 + L w ∈ x3Axis := by rw [ha3]; exact ⟨1, by simp [L]⟩
  rw [mem_x3Axis_iff] at m0 m1
  simp only [WithLp.ofLp_add, Pi.add_apply, m0.1, m0.2, zero_add] at m1
  have hw2 : WithLp.ofLp (L w) 2 ≠ 0 := by
    intro h2
    apply hLw0
    rw [← coord_ofLp (L w)]
    have : WithLp.ofLp (L w) = 0 := by ext j; fin_cases j <;> simp [m1.1, m1.2, h2]
    rw [this, map_zero]
  have hLv : ⟪L v, L w⟫ = 0 := by rw [LinearIsometryEquiv.inner_map_map]; exact hvw
  rw [inner_eq_dot] at hLv
  simp only [dotProduct, Fin.sum_univ_three, m1.1, m1.2, mul_zero, zero_add] at hLv
  have hv2 : WithLp.ofLp (L v) 2 = 0 := (mul_eq_zero.mp hLv).resolve_right hw2
  obtain ⟨hLv0, a, ha'⟩ := line_isometry W.symm hℓv
  set A := WithLp.ofLp a
  set V := WithLp.ofLp (L v)
  have hlin : ∀ t : ℝ, A + t • V ∈ range s.position :=
    line_coords' s (by rw [hs, ← ha']; exact image_mono hℓM)
  -- unit horizontal direction
  have hV01 : V 0 ^ 2 + V 1 ^ 2 ≠ 0 := by
    intro h0
    have e0 : V 0 = 0 := by nlinarith [sq_nonneg (V 0), sq_nonneg (V 1)]
    have e1 : V 1 = 0 := by nlinarith [sq_nonneg (V 0), sq_nonneg (V 1)]
    apply hLv0
    rw [← coord_ofLp (L v)]
    have : WithLp.ofLp (L v) = 0 := by ext j; fin_cases j <;> simp [V, e0, e1, hv2] at *
    rw [this, map_zero]
  set n := Real.sqrt (V 0 ^ 2 + V 1 ^ 2)
  have hn : 0 < n := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm hV01))
  set c : ℂ := ⟨V 0 / n, V 1 / n⟩
  have hc : ‖c‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk, Real.sqrt_eq_one]
    have hn2 : n ^ 2 = V 0 ^ 2 + V 1 ^ 2 := Real.sq_sqrt (by positivity)
    field_simp
    linarith
  have hVn : V = n • ![c.re, c.im, 0] := by
    ext j; fin_cases j <;> simp [c, hv2] <;> field_simp
  have hline : ∀ r : ℝ, A + r • ![c.re, c.im, 0] ∈ range s.position := by
    intro r
    have := hlin (r / n)
    rwa [hVn, smul_smul, div_mul_cancel₀ r hn.ne'] at this
  have hSym : MapsTo (horizontalLineHalfTurn A ![c.re, c.im, 0]) (range s.position)
      (range s.position) := by
    intro x hx
    rw [← halfTurn_preserves s A c hc hline]
    exact mem_image_of_mem _ hx
  obtain ⟨t₀, ht₀⟩ := horizontal_half_turn_line_intersects_vertical_axis (inv_ne_zero hq) ha h3
    A ![c.re, c.im, 0] (by simp) hSym
  set P₀ : Fin 3 → ℝ := ![0, 0, A 2]
  refine ⟨W.symm.trans (lineFrame c hc P₀), ?_, ?_⟩
  · have e : ⇑(W.symm.trans (lineFrame c hc P₀)) = lineFrame c hc P₀ ∘ W.symm := rfl
    rw [e, image_comp, hWW]
    have key (z : ℝ) : lineFrame c hc P₀ (coordinateToEuclidean ![0, 0, z]) =
        coordinateToEuclidean ![0, 0, z - A 2] := by
      rw [lineFrame_coord]
      apply congrArg coordinateToEuclidean
      change verticalRotation (conj c) (![0, 0, z] - P₀) = _
      ext j; fin_cases j <;> simp [P₀]
    ext x
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      exact ⟨z - A 2, (key z).symm⟩
    · rintro ⟨z, rfl⟩
      refine ⟨coordinateToEuclidean ![0, 0, z + A 2], mem_x3Axis _, ?_⟩
      rw [key]; congr 2; ring_nf
  · have e : ⇑(W.symm.trans (lineFrame c hc P₀)) = lineFrame c hc P₀ ∘ W.symm := rfl
    rw [e, image_comp, ha']
    have pt (t : ℝ) : a + t • L v = coordinateToEuclidean (P₀ + (t * n - t₀) • ![c.re, c.im, 0]) := by
      rw [← coord_ofLp a, ← coord_ofLp (L v), ← map_smul, ← map_add]
      apply congrArg coordinateToEuclidean
      change A + t • V = _
      rw [hVn, ← ht₀, smul_smul, add_assoc, ← add_smul]
      congr 2; ring_nf
    ext x
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      refine ⟨t * n - t₀, ?_⟩
      dsimp only
      rw [pt, lineFrame_coord, lineAxisCoordinates_line]
    · rintro ⟨r, rfl⟩
      refine ⟨a + ((r + t₀) / n) • L v, ⟨(r + t₀) / n, rfl⟩, ?_⟩
      rw [pt, lineFrame_coord]
      have : (r + t₀) / n * n - t₀ = r := by field_simp; ring
      rw [this, lineAxisCoordinates_line]

theorem puncturedTorus_chart_symm {L : PeriodPair} {c : OpenPartialHomeomorph (PuncturedPeriodTorus L) ℂ}
    (hc : c ∈ atlas ℂ (PuncturedPeriodTorus L)) {w : ℂ} (hw : w ∈ c.target) :
    ((c.symm w : PuncturedPeriodTorus L) : PeriodTorus L) = periodTorusProjection L w := by
  change c ∈ atlas ℂ (puncturedPeriodTorusOpen L) at hc
  obtain ⟨x, hx⟩ := mem_iUnion.mp hc
  have hx' : c = (chartAt ℂ x.1).subtypeRestr ⟨x⟩ := hx
  subst hx'
  have e := (chartAt ℂ x.1).subtypeRestr_symm_eqOn ⟨x⟩ hw
  simp only [Function.comp] at e
  change (((chartAt ℂ x.1).subtypeRestr ⟨x⟩).symm w : PeriodTorus L) = _
  rw [← e]
  exact congrFun (periodTorus_chart_symm_eq_projection L x.1) w

theorem complexMarking_of_modelMarking {M : Set E3} (h : HasModelMarking M) :
    HasComplexMarking M := by
  obtain ⟨N, Xg, X, hNc, hN1, hemb, hrange, hXg, hD, h0, hG, -⟩ := h
  let X' : PuncturedPeriodTorus certifiedPeriodPair ≃ₜ M :=
    hemb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hrange)
  have hX' (q : PuncturedPeriodTorus certifiedPeriodPair) : ((X' q : M) : E3) = X q := rfl
  let U : M ≃ₜ PuncturedPeriodTorus certifiedPeriodPair := X'.symm
  have hloc : IsLocalHomeomorph U := U.isOpenEmbedding.isLocalHomeomorph
  let S : ChartedSpace ℂ M := holomorphicCoverAtlas hloc
  let _ := S
  have hman : IsManifold 𝓘(ℂ, ℂ) ω M := holomorphicCoverAtlas_isManifold hloc
  have hld := holomorphicCoverAtlas_localDiffeomorph hloc
  have hUc : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω U := hld.contMDiff
  let Dm := hld.diffeomorphOfBijective U.bijective
  have hDm : (Dm.symm : PuncturedPeriodTorus certifiedPeriodPair → M) = X' := by
    funext q
    apply U.injective
    exact (Dm.apply_symm_apply q).trans (U.apply_symm_apply q).symm
  have hXc : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω X' := hDm ▸ Dm.symm.contMDiff
  obtain ⟨T, hT, H, hH0, hHc, hHi, hsome, hHx⟩ := punctured_biholomorphic_identification_fills U hUc
  have hproj (z : ℂ) (hz : periodTorusProjection certifiedPeriodPair z ≠ 0) :
      z ∉ certifiedPeriodPair.lattice := fun hl =>
    hz ((periodTorusProjection_eq_zero certifiedPeriodPair z).mpr hl)
  have charts : ∀ φ ∈ atlas ℂ M, ∀ w ∈ φ.target, ∃ D : ℂ →L[ℝ] E3,
      HasFDerivAt (fun w => ((φ.symm w : M) : E3)) D w ∧ D 1 ≠ 0 ∧ ⟪D 1, D I⟫ = 0 ∧
        ‖D 1‖ = ‖D I‖ ∧ ∃ c : ℝ, 0 < c ∧ cross3 (D 1) (D I) = c • N (φ.symm w) := by
    rintro _ ⟨d, c, hd, hc, rfl⟩
    have key : ∀ w ∈ (d.trans c).target, ∃ hw : w ∉ certifiedPeriodPair.lattice,
        (((d.trans c).symm w : M) : E3) = Xg w := by
      intro w hw
      have hw1 : w ∈ c.target := hw.1
      have hw2 : c.symm w ∈ d.target := hw.2
      have hcw := puncturedTorus_chart_symm hc hw1
      have hnz : w ∉ certifiedPeriodPair.lattice := hproj w (hcw ▸ (c.symm w).2)
      refine ⟨hnz, ?_⟩
      have e1 : d.symm (c.symm w) = X' (c.symm w) := by
        apply U.injective
        rw [show U (d.symm (c.symm w)) = d (d.symm (c.symm w)) from congrFun hd _,
          d.right_inv hw2]
        exact (U.apply_symm_apply _).symm
      have e2 : c.symm w = torusPoint w hnz := Subtype.ext hcw
      change ((d.symm (c.symm w) : M) : E3) = Xg w
      rw [e1, hX', e2, hXg]
    intro w hw
    obtain ⟨hnz, hkw⟩ := key w hw
    obtain ⟨D, hDf, hD1, hDo, hDn, c', hc', hcr⟩ := hD w hnz
    refine ⟨D, hDf.congr_of_eventuallyEq ?_, hD1, hDo, hDn, c', hc', by rw [hkw]; exact hcr⟩
    filter_upwards [(d.trans c).open_target.mem_nhds hw] with v hv
    exact (key v hv).2
  refine ⟨N, S, hNc, hN1, ⟨hman, charts⟩, X', hXc, hUc, by rw [hX']; exact h0, fun z hz => ?_,
    T, hT, hsome, H.symm, hHi, hHc, ?_, fun q => ?_⟩
  · rw [hX', hXg]
    exact hG z hz
  · rw [← hH0, H.symm_apply_apply]
  · apply H.injective
    rw [H.apply_symm_apply, hHx]
    exact congrArg Subtype.val (X'.symm_apply_apply q).symm

/-- Theorem 1.5 (`thm:class`)(2). -/
theorem theorem_1_5_part_2 : Theorem15Part2 := by
  intro M H Z ℓ hM hd
  refine ⟨exists_standard_isometry hM hd, fun U hZ hℓ => ?_⟩
  obtain ⟨p, hstd, -⟩ := standard_position hM hd U hZ hℓ
  obtain ⟨κ, hκ, hMκ⟩ := standard_eq_scaled_model hstd
  refine ⟨⟨p, hstd⟩, ?_⟩
  rw [hMκ]
  exact complexMarking_of_modelMarking (model_marking κ hκ)

/-- Corollary 1.3 (`cor:whw`), last sentence. -/
theorem corollary_1_3_hw08 : Corollary13HW08 :=
  fun _ _ h h' => corollary_1_3_whw_hw h ⟨h'.1, h'.2.2⟩

end TwoAxisHelicoid.Paper
