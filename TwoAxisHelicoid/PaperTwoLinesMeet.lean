import TwoAxisHelicoid.PaperTwoLinesGeometry
import TwoAxisHelicoid.OrientedSpatialPoleFrame
import TwoAxisHelicoid.SpatialGramFrames

/-!
The two straight lines meet before any asymptotic end theorem is used.
The proof combines actual Schwarz symmetries and the topological exclusion
of height-translating symmetries with an ambient orthogonal frame change.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid.Paper
open Complex Set Function Matrix
open scoped Topology ContDiff Manifold

private theorem horizontal_orthogonal_lines_meet (s : PaperSurface)
    (P Q : Fin 3 → ℝ) (c d : ℂ) (hc : ‖c‖ = 1) (hd : ‖d‖ = 1)
    (orth : c.re * d.re + c.im * d.im = 0)
    (lc : ∀ r : ℝ, P + r • ![c.re, c.im, 0] ∈ range s.position)
    (ld : ∀ r : ℝ, Q + r • ![d.re, d.im, 0] ∈ range s.position) :
    ∃ r t : ℝ, P + r • ![c.re, c.im, 0] = Q + t • ![d.re, d.im, 0] := by
  have height := horizontal_lines_same_height s P Q c d hc hd lc ld
  have cunit : c.re ^ 2 + c.im ^ 2 = 1 := by
    have h := Complex.normSq_eq_norm_sq c
    rw [Complex.normSq_apply, hc] at h
    nlinarith
  have dunit : d.re ^ 2 + d.im ^ 2 = 1 := by
    have h := Complex.normSq_eq_norm_sq d
    rw [Complex.normSq_apply, hd] at h
    nlinarith
  let Δ := c.re * d.im - c.im * d.re
  have det_sq : Δ ^ 2 = 1 := by
    calc
      Δ ^ 2 = (c.re ^ 2 + c.im ^ 2) * (d.re ^ 2 + d.im ^ 2) -
          (c.re * d.re + c.im * d.im) ^ 2 := by dsimp [Δ]; ring
      _ = 1 := by rw [cunit, dunit, orth]; norm_num
  have det_ne : Δ ≠ 0 := by intro zero; rw [zero] at det_sq; norm_num at det_sq
  refine ⟨((Q 0 - P 0) * d.im - (Q 1 - P 1) * d.re) / Δ,
    ((Q 0 - P 0) * c.im - (Q 1 - P 1) * c.re) / Δ, ?_⟩
  ext j
  fin_cases j
  · change P 0 + _ * c.re = Q 0 + _ * d.re
    field_simp [det_ne]
    dsimp [Δ]
    ring
  · change P 1 + _ * c.im = Q 1 + _ * d.im
    field_simp [det_ne]
    dsimp [Δ]
    ring
  · simpa using height

/-- Lemma `lem:lines-meet`: two complete straight lines with orthogonal
directions on an actual paper surface intersect. No positional or C¹
helicoid asymptotic hypothesis occurs. -/
theorem PaperSurface.orthogonal_lines_meet (s : PaperSurface)
    (P Q V W : Fin 3 → ℝ) (vne : V ≠ 0) (wne : W ≠ 0)
    (orth : V ⬝ᵥ W = 0)
    (lv : ∀ r : ℝ, P + r • V ∈ range s.position)
    (lw : ∀ r : ℝ, Q + r • W ∈ range s.position) :
    ∃ r t : ℝ, P + r • V = Q + t • W := by
  let A := spatialUnitVector V
  let B := spatialUnitVector W
  have aa : A ⬝ᵥ A = 1 := spatialUnitVector_unit vne
  have bb : B ⬝ᵥ B = 1 := spatialUnitVector_unit wne
  have ab : A ⬝ᵥ B = 0 := by
    dsimp [A, B, spatialUnitVector]
    rw [smul_dotProduct, dotProduct_smul, orth, smul_zero, smul_zero]
  have la (r : ℝ) : P + r • A ∈ range s.position := by
    simpa only [A, spatialUnitVector, smul_smul] using
      lv (r * (Real.sqrt (V ⬝ᵥ V))⁻¹)
  have lb (r : ℝ) : Q + r • B ∈ range s.position := by
    simpa only [B, spatialUnitVector, smul_smul] using
      lw (r * (Real.sqrt (W ⬝ᵥ W))⁻¹)
  obtain ⟨T, ortho, _, third⟩ := oriented_frame_with_last_normal A B aa bb ab
  have ta : T A 2 = 0 := by rw [third, dotProduct_comm]; exact dot_self_cross A B
  have tb : T B 2 = 0 := by rw [third, dotProduct_comm]; exact dot_cross_self A B
  have tan : T A ≠ 0 := by
    intro zero
    have az : A = 0 := T.injective (zero.trans T.map_zero.symm)
    rw [az, zero_dotProduct] at aa
    norm_num at aa
  have tbn : T B ≠ 0 := by
    intro zero
    have bz : B = 0 := T.injective (zero.trans T.map_zero.symm)
    rw [bz, zero_dotProduct] at bb
    norm_num at bb
  obtain ⟨c, a, hc, ha, hA⟩ := horizontal_unit_direction (T A) tan ta
  obtain ⟨d, b, hd, hb, hB⟩ := horizontal_unit_direction (T B) tbn tb
  have cd : c.re * d.re + c.im * d.im = 0 := by
    have product : a * (b * (c.re * d.re + c.im * d.im)) = 0 := by
      have h := (ortho A B).trans ab
      rw [hA, hB, smul_dotProduct, dotProduct_smul] at h
      simpa only [smul_eq_mul, dotProduct, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, zero_mul, add_zero] using h
    exact (mul_eq_zero.mp ((mul_eq_zero.mp product).resolve_left ha.ne')).resolve_left hb.ne'
  let F : HelicoidSpatialFrame := ⟨T, ortho, 0⟩
  let s' := s.transport F
  have imageA (r : ℝ) : T P + r • T A ∈ range s'.position := by
    obtain ⟨q, hq⟩ := la r
    refine ⟨q, ?_⟩
    change 0 + T (s.position q) = T P + r • T A
    rw [hq, map_add, map_smul, zero_add]
  have imageB (r : ℝ) : T Q + r • T B ∈ range s'.position := by
    obtain ⟨q, hq⟩ := lb r
    refine ⟨q, ?_⟩
    change 0 + T (s.position q) = T Q + r • T B
    rw [hq, map_add, map_smul, zero_add]
  have lc (r : ℝ) : T P + r • ![c.re, c.im, 0] ∈ range s'.position := by
    have h := imageA (r / a)
    rwa [hA, smul_smul, div_mul_cancel₀ _ ha.ne'] at h
  have ld (r : ℝ) : T Q + r • ![d.re, d.im, 0] ∈ range s'.position := by
    have h := imageB (r / b)
    rwa [hB, smul_smul, div_mul_cancel₀ _ hb.ne'] at h
  obtain ⟨r, t, hit⟩ := horizontal_orthogonal_lines_meet s' (T P) (T Q) c d hc hd cd lc ld
  have same : P + (r / a) • A = Q + (t / b) • B := by
    apply T.injective
    simpa only [map_add, map_smul, hA, hB, smul_smul,
      div_mul_cancel₀ _ ha.ne', div_mul_cancel₀ _ hb.ne'] using hit
  exact ⟨(r / a) * (Real.sqrt (V ⬝ᵥ V))⁻¹,
    (t / b) * (Real.sqrt (W ⬝ᵥ W))⁻¹,
    by simpa only [A, B, spatialUnitVector, smul_smul] using same⟩

end TwoAxisHelicoid.Paper

#print axioms TwoAxisHelicoid.Paper.PaperSurface.orthogonal_lines_meet
