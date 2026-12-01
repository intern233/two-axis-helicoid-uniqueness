import TwoAxisHelicoid.PaperTwoLinesMeet
import TwoAxisHelicoid.OneSidedDiskRigidFrame

/-!
Normalize the actual two straight lines without an end theorem.

The `pitch` field of `OriginalHelicoidAxes` is only a nonzero label at
this stage: the theorem works for every nonzero value and makes no
asymptotic assertion about it. Identifying the actual asymptotic helicoid
still requires the separate end theorem.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid.Paper
open Complex Set Function Matrix
open scoped Topology ContDiff Manifold

/-- Turn a paper surface with actual axes into the original smooth
candidate. No positional or differential asymptotic condition is added. -/
def PaperSurface.toSmooth (s : PaperSurface)
    (axes : OriginalHelicoidAxes (range s.position)) : OriginalSmoothHelicoid where
  carrier := s.carrier
  modelTorus := s.modelTorus
  topologicalType := s.topologicalType
  position := s.position
  closedEmbedding := s.closedEmbedding
  smooth := s.smooth
  immersion := s.immersion
  minimal := s.minimal
  axes := axes

/-- An actual orthogonal frame sends a prescribed unit vector to the
positive vertical unit vector. -/
private theorem orthogonal_frame_vertical_vector
    (T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ))
    (orth : ∀ u v, T u ⬝ᵥ T v = u ⬝ᵥ v)
    (B : Fin 3 → ℝ) (unit : B ⬝ᵥ B = 1) (third : T B 2 = 1) :
    T B = ![0, 0, 1] := by
  have sum : (T B 0) ^ 2 + (T B 1) ^ 2 + 1 = 1 := by
    have eq := (orth B B).trans unit
    simp [dotProduct, Fin.sum_univ_succ, third] at eq
    nlinarith
  have first : T B 0 = 0 := by nlinarith [sq_nonneg (T B 1)]
  have second : T B 1 = 0 := by nlinarith [sq_nonneg (T B 0)]
  ext j
  fin_cases j
  · exact first
  · exact second
  · exact third

/-- Two complete orthogonal lines can be made into a horizontal line
through zero and the entire vertical axis in one actual Euclidean frame.
The chosen frame is independent of the arbitrary nonzero pitch label.
No helicoidal asymptotics are asserted. -/
theorem PaperSurface.orthogonal_lines_axes_frame (s : PaperSurface)
    (P Q V W : Fin 3 → ℝ) (vne : V ≠ 0) (wne : W ≠ 0)
    (orth : V ⬝ᵥ W = 0)
    (lv : ∀ r : ℝ, P + r • V ∈ range s.position)
    (lw : ∀ r : ℝ, Q + r • W ∈ range s.position) :
    ∃ F : HelicoidSpatialFrame, ∀ pitch : ℝ, pitch ≠ 0 →
      ∃ axes : OriginalHelicoidAxes (range (s.transport F).position),
        axes.horizontalPoint = 0 ∧ axes.pitch = pitch := by
  obtain ⟨r, t, hit⟩ := s.orthogonal_lines_meet P Q V W vne wne orth lv lw
  let C := P + r • V
  let A := spatialUnitVector V
  let B := spatialUnitVector W
  have aa : A ⬝ᵥ A = 1 := spatialUnitVector_unit vne
  have bb : B ⬝ᵥ B = 1 := spatialUnitVector_unit wne
  have ab : A ⬝ᵥ B = 0 := by
    dsimp [A, B, spatialUnitVector]
    rw [smul_dotProduct, dotProduct_smul, orth, smul_zero, smul_zero]
  have la (x : ℝ) : C + x • A ∈ range s.position := by
    have eq : C + x • A = P + (r + x * (Real.sqrt (V ⬝ᵥ V))⁻¹) • V := by
      dsimp only [C, A, spatialUnitVector]
      rw [smul_smul, add_smul]
      abel
    rw [eq]
    exact lv _
  have lb (x : ℝ) : C + x • B ∈ range s.position := by
    have eq : C + x • B = Q + (t + x * (Real.sqrt (W ⬝ᵥ W))⁻¹) • W := by
      change (P + r • V) + x • spatialUnitVector W = _
      rw [hit]
      dsimp only [spatialUnitVector]
      rw [smul_smul, add_smul]
      abel
    rw [eq]
    exact lw _
  let D := B ⨯₃ A
  have ba : B ⬝ᵥ A = 0 := (dotProduct_comm B A).trans ab
  have dd : D ⬝ᵥ D = 1 := by
    dsimp only [D]
    rw [cross_dot_cross, bb, aa, ba, ab]
    norm_num
  have ad : A ⬝ᵥ D = 0 := dot_cross_self B A
  have normal : A ⨯₃ D = B := by
    dsimp only [D]
    rw [cross_cross_eq_smul_sub_smul', aa, ba, one_smul, zero_smul, sub_zero]
  obtain ⟨T, ortho, _, last⟩ := oriented_frame_with_last_normal A D aa dd ad
  have ta : T A 2 = 0 := by rw [last, normal, ba]
  have tb : T B = ![0, 0, 1] :=
    orthogonal_frame_vertical_vector T ortho B bb (by rw [last, normal, bb])
  have tan : T A ≠ 0 := by
    intro zero
    have az : A = 0 := T.injective (zero.trans T.map_zero.symm)
    rw [az, zero_dotProduct] at aa
    norm_num at aa
  obtain ⟨c, a, hc, ha, hA⟩ := horizontal_unit_direction (T A) tan ta
  let F : HelicoidSpatialFrame := ⟨T, ortho, -T C⟩
  have imageA (x : ℝ) : x • T A ∈ range (s.transport F).position := by
    obtain ⟨q, hq⟩ := la x
    refine ⟨q, ?_⟩
    change -T C + T (s.position q) = x • T A
    rw [hq, T.map_add C (x • A), T.map_smul x A]
    abel
  have imageB (x : ℝ) : (![0, 0, x] : Fin 3 → ℝ) ∈
      range (s.transport F).position := by
    obtain ⟨q, hq⟩ := lb x
    refine ⟨q, ?_⟩
    change -T C + T (s.position q) = ![0, 0, x]
    rw [hq, T.map_add C (x • B), T.map_smul x B, tb, neg_add_cancel_left]
    ext j
    fin_cases j <;> simp
  refine ⟨F, fun pitch nonzero => ?_⟩
  refine ⟨{
    horizontalDirection := c
    unit := hc
    horizontalPoint := 0
    horizontal := ?_
    vertical := imageB
    pitch := pitch
    pitch_ne := nonzero }, rfl, rfl⟩
  intro x
  simpa only [hA, smul_smul, div_mul_cancel₀ _ ha.ne', zero_add] using imageA (x / a)

end TwoAxisHelicoid.Paper

#print axioms TwoAxisHelicoid.Paper.PaperSurface.orthogonal_lines_axes_frame
