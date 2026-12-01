import TwoAxisHelicoid.PaperStatements
import Mathlib.Analysis.Normed.Affine.MazurUlam
import TwoAxisHelicoid.OriginalUniqueStraightAxes
import TwoAxisHelicoid.OriginalSurfaceSchwarz
import TwoAxisHelicoid.OriginalSurfaceNonperiodicity
import TwoAxisHelicoid.HelicoidAsymptoticLines
import TwoAxisHelicoid.AsymptoticHorizontalRuling
import TwoAxisHelicoid.PuncturedTorusRealOrientation
import TwoAxisHelicoid.HorizontalLineSchwarz
import TwoAxisHelicoid.OpenPuncturedCoreConnectivity
import TwoAxisHelicoid.AxisHelicoidGauge
import TwoAxisHelicoid.SpatialSimilarityClasses
import TwoAxisHelicoid.PlacedHelicoidFrame

/-!
# Geometry of two orthogonal lines (Lemmas `lem:lines-meet`, `lem:line`, Proposition `prop:membership`)
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Metric Topology
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- Lean's weak positional class, built from a surface with the two axes. -/
def PaperSurface.toPositional (s : PaperSurface) (axes : OriginalHelicoidAxes (range s.position))
    (h : ApproachesSetAtInfinity (range s.position) (range (axisRuledHelicoid I axes.pitch 0))) :
    OriginalPositionallyAsymptoticHelicoid where
  carrier := s.carrier
  modelTorus := s.modelTorus
  topologicalType := s.topologicalType
  position := s.position
  closedEmbedding := s.closedEmbedding
  smooth := s.smooth
  immersion := s.immersion
  minimal := s.minimal
  axes := axes
  approaches := h

theorem horizontalLineHalfTurn_involutive (A U : Fin 3 → ℝ) (hU : U ⬝ᵥ U = 1) (x : Fin 3 → ℝ) :
    horizontalLineHalfTurn A U (horizontalLineHalfTurn A U x) = x := by
  unfold horizontalLineHalfTurn
  set k := (x - A) ⬝ᵥ U
  have hy : (A + (2*k) • U - (x - A) - A) ⬝ᵥ U = k := by
    have e : A + (2*k) • U - (x - A) - A = (2*k) • U - (x - A) := by abel
    rw [e, sub_dotProduct, smul_dotProduct, hU, smul_eq_mul]
    ring
  rw [hy]
  abel

theorem horizontalLineHalfTurn_height (A U x : Fin 3 → ℝ) (hU : U 2 = 0) :
    horizontalLineHalfTurn A U x 2 = 2 * A 2 - x 2 := by
  simp only [horizontalLineHalfTurn, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hU]
  ring

theorem continuous_horizontalLineHalfTurn (A U : Fin 3 → ℝ) :
    Continuous (horizontalLineHalfTurn A U) := by
  have hd : Continuous fun x : Fin 3 → ℝ => (x - A) ⬝ᵥ U := by
    simp only [dotProduct]
    exact continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).sub continuous_const).mul continuous_const
  unfold horizontalLineHalfTurn
  exact (continuous_const.add ((continuous_const.mul hd).smul continuous_const)).sub
    (continuous_id.sub continuous_const)

/-- The half-turn about a line, as a homeomorphism of `ℝ³`. -/
def halfTurnHomeomorph (A U : Fin 3 → ℝ) (hU : U ⬝ᵥ U = 1) : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ) where
  toFun := horizontalLineHalfTurn A U
  invFun := horizontalLineHalfTurn A U
  left_inv := horizontalLineHalfTurn_involutive A U hU
  right_inv := horizontalLineHalfTurn_involutive A U hU
  continuous_toFun := continuous_horizontalLineHalfTurn A U
  continuous_invFun := continuous_horizontalLineHalfTurn A U

theorem unit_horizontal_dot (c : ℂ) (hc : ‖c‖ = 1) :
    (![c.re, c.im, 0] : Fin 3 → ℝ) ⬝ᵥ ![c.re, c.im, 0] = 1 := by
  have h : c.re * c.re + c.im * c.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hc]; norm_num
  simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  linarith

/-- Lemma `lem:lines-meet`(1) for a horizontal line: the half-turn about a
straight line contained in the surface maps the surface onto itself
(Schwarz reflection and unique continuation). -/
theorem halfTurn_preserves (s : PaperSurface) (P : Fin 3 → ℝ) (c : ℂ) (hc : ‖c‖ = 1)
    (line : ∀ r : ℝ, P + r • ![c.re, c.im, 0] ∈ range s.position) :
    horizontalLineHalfTurn P ![c.re, c.im, 0] '' range s.position = range s.position := by
  let _ := punctured_torus_is_path_connected s.modelTorus
  let _ : ConnectedSpace s.carrier :=
    s.topologicalType.symm.surjective.connectedSpace s.topologicalType.symm.continuous
  obtain ⟨S, man, charts⟩ :=
    punctured_torus_minimal_induced_harmonic_atlas s.topologicalType s.smooth s.immersion s.minimal
  let _ := S
  let _ := man
  let R := lineAxisCoordinates c hc P
  have hline (t : ℝ) : (![t, 0, 0] : Fin 3 → ℝ) ∈ range (R ∘ s.position) := by
    obtain ⟨q, hq⟩ := line t
    exact ⟨q, (congrArg R hq).trans (lineAxisCoordinates_line c hc P t)⟩
  have pcharts : ∀ d ∈ atlas ℂ s.carrier, HarmonicImmersionChart (R ∘ s.position) d := by
    intro d hd z hz
    obtain ⟨h, k, i⟩ := charts d hd z hz
    exact lineAxisCoordinates_harmonic_chart c hc P h k i
  obtain ⟨f, _, _, move⟩ :=
    horizontal_schwarz_on_original_surface (R.isClosedEmbedding.comp s.closedEmbedding) pcharts hline
  have key (q : s.carrier) :
      s.position (f q) = horizontalLineHalfTurn P ![c.re, c.im, 0] (s.position q) :=
    R.injective ((move q).trans (lineAxisCoordinates_half_turn c hc P (s.position q)).symm)
  apply Subset.antisymm
  · rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
    exact ⟨f q, key q⟩
  · rintro _ ⟨q, rfl⟩
    refine ⟨s.position (f q), ⟨f q, rfl⟩, ?_⟩
    rw [key, horizontalLineHalfTurn_involutive _ _ (unit_horizontal_dot c hc)]

/-- Two horizontal lines of the surface lie at the same height: otherwise the
square of the product of the two half-turns is a nonzero vertical translation
preserving a surface homeomorphic to a torus with one point removed. -/
theorem horizontal_lines_same_height (s : PaperSurface) (P Q : Fin 3 → ℝ) (c d : ℂ)
    (hc : ‖c‖ = 1) (hd : ‖d‖ = 1)
    (lc : ∀ r : ℝ, P + r • ![c.re, c.im, 0] ∈ range s.position)
    (ld : ∀ r : ℝ, Q + r • ![d.re, d.im, 0] ∈ range s.position) : P 2 = Q 2 := by
  by_contra hne
  let R₁ := halfTurnHomeomorph P ![c.re, c.im, 0] (unit_horizontal_dot c hc)
  let R₂ := halfTurnHomeomorph Q ![d.re, d.im, 0] (unit_horizontal_dot d hd)
  let T := (R₁.trans R₂).trans (R₁.trans R₂)
  have h₁ := halfTurn_preserves s P c hc lc
  have h₂ := halfTurn_preserves s Q d hd ld
  have himage : T '' range s.position = range s.position := by
    change (fun x => horizontalLineHalfTurn Q ![d.re, d.im, 0] (horizontalLineHalfTurn P ![c.re, c.im, 0]
      (horizontalLineHalfTurn Q ![d.re, d.im, 0] (horizontalLineHalfTurn P ![c.re, c.im, 0] x)))) ''
        range s.position = _
    rw [show (fun x => horizontalLineHalfTurn Q ![d.re, d.im, 0] (horizontalLineHalfTurn P ![c.re, c.im, 0]
      (horizontalLineHalfTurn Q ![d.re, d.im, 0] (horizontalLineHalfTurn P ![c.re, c.im, 0] x)))) =
        horizontalLineHalfTurn Q ![d.re, d.im, 0] ∘ horizontalLineHalfTurn P ![c.re, c.im, 0] ∘
          horizontalLineHalfTurn Q ![d.re, d.im, 0] ∘ horizontalLineHalfTurn P ![c.re, c.im, 0] from rfl,
      image_comp, image_comp, image_comp, h₁, h₂, h₁, h₂]
  have hz : ∀ x, T x 2 = x 2 + 4 * (Q 2 - P 2) := by
    intro x
    change horizontalLineHalfTurn Q ![d.re, d.im, 0] (horizontalLineHalfTurn P ![c.re, c.im, 0]
      (horizontalLineHalfTurn Q ![d.re, d.im, 0] (horizontalLineHalfTurn P ![c.re, c.im, 0] x))) 2 = _
    simp only [horizontalLineHalfTurn_height _ _ _ (rfl : (![d.re, d.im, 0] : Fin 3 → ℝ) 2 = 0),
      horizontalLineHalfTurn_height _ _ _ (rfl : (![c.re, c.im, 0] : Fin 3 → ℝ) 2 = 0)]
    ring
  have hd0 : 4 * (Q 2 - P 2) ≠ 0 := by
    intro h; apply hne; linarith
  exact topological_torus_image_no_drift s.modelTorus s.topologicalType s.position
    s.closedEmbedding.isEmbedding T (fun p => p 2) (continuous_apply 2) hd0 hz himage

/-- Two unit vectors of the plane, both parallel to `(cos θ, sin θ)`, are not orthogonal. -/
theorem not_orthogonal_of_parallel (c d : ℂ) (hc : ‖c‖ = 1) (hd : ‖d‖ = 1) (θ : ℝ)
    (h₁ : c.re * Real.sin θ = c.im * Real.cos θ) (h₂ : d.re * Real.sin θ = d.im * Real.cos θ)
    (horth : c.re * d.re + c.im * d.im = 0) : False := by
  have hc' : c.re ^ 2 + c.im ^ 2 = 1 := by
    have := Complex.normSq_eq_norm_sq c
    rw [Complex.normSq_apply, hc] at this; nlinarith
  have hd' : d.re ^ 2 + d.im ^ 2 = 1 := by
    have := Complex.normSq_eq_norm_sq d
    rw [Complex.normSq_apply, hd] at this; nlinarith
  have hθ := Real.sin_sq_add_cos_sq θ
  set s_ := Real.sin θ
  set k := Real.cos θ
  have hu : (c.re * k + c.im * s_) ^ 2 = 1 := by
    linear_combination (k ^ 2 + s_ ^ 2) * hc' + hθ - (c.re * s_ - c.im * k) * h₁
  have hw : (d.re * k + d.im * s_) ^ 2 = 1 := by
    linear_combination (k ^ 2 + s_ ^ 2) * hd' + hθ - (d.re * s_ - d.im * k) * h₂
  have huw : (c.re * k + c.im * s_) * (d.re * k + d.im * s_) = 0 := by
    linear_combination (k ^ 2 + s_ ^ 2) * horth - (d.re * s_ - d.im * k) * h₁
  have := congrArg (· ^ 2) huw
  simp only [mul_pow, hu, hw] at this
  norm_num at this

/-- A nonzero horizontal vector, normalized to a unit complex direction. -/
theorem horizontal_unit_direction (V : Fin 3 → ℝ) (hV : V ≠ 0) (h2 : V 2 = 0) :
    ∃ (c : ℂ) (n : ℝ), ‖c‖ = 1 ∧ 0 < n ∧ V = n • ![c.re, c.im, 0] := by
  set n := Real.sqrt (V 0 ^ 2 + V 1 ^ 2)
  have hpos : 0 < V 0 ^ 2 + V 1 ^ 2 := by
    by_contra hle
    have h0 : V 0 = 0 := by nlinarith [sq_nonneg (V 0), sq_nonneg (V 1)]
    have h1 : V 1 = 0 := by nlinarith [sq_nonneg (V 0), sq_nonneg (V 1)]
    apply hV; funext j; fin_cases j <;> simp [h0, h1, h2]
  have hn : 0 < n := Real.sqrt_pos.mpr hpos
  have hn2 : n ^ 2 = V 0 ^ 2 + V 1 ^ 2 := Real.sq_sqrt hpos.le
  refine ⟨⟨V 0 / n, V 1 / n⟩, n, ?_, hn, ?_⟩
  · have hsq : ‖(⟨V 0 / n, V 1 / n⟩ : ℂ)‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      field_simp
      linarith
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp (by rw [hsq, one_pow])
  · funext j
    fin_cases j <;> simp [h2] <;> field_simp

/-- A vertical line of the surface, approaching the normalized helicoid, is its axis. -/
theorem vertical_line_is_axis (s : PaperSurface) {α : ℝ} (hα : α ≠ 0)
    (h : ApproachesSetAtInfinity (range s.position) (range (axisRuledHelicoid I α 0)))
    (A V : Fin 3 → ℝ) (hV : V ≠ 0) (h0 : V 0 = 0) (h1 : V 1 = 0)
    (l : ∀ t : ℝ, A + t • V ∈ range s.position) : ∀ z : ℝ, (![0, 0, z] : Fin 3 → ℝ) ∈ range s.position := by
  have h2 : V 2 ≠ 0 := by
    intro h2; apply hV; funext j; fin_cases j <;> simp [h0, h1, h2]
  have hall (z : ℝ) : (![A 0, A 1, z] : Fin 3 → ℝ) ∈ range s.position := by
    convert l ((z - A 2) / V 2) using 1
    funext j
    fin_cases j <;> simp [h0, h1, div_mul_cancel₀ _ h2]
  obtain ⟨ha0, ha1⟩ := vertical_line_in_helicoid_end_is_central hα h (A 0) (A 1) hall
  intro z
  simpa [ha0, ha1] using hall z

/-- Axes of Lean's weak positional class from a vertical and a horizontal line. -/
theorem axes_of_vertical_and_line (s : PaperSurface) {α : ℝ} (hα : α ≠ 0)
    (h : ApproachesSetAtInfinity (range s.position) (range (axisRuledHelicoid I α 0)))
    (A₁ V₁ A₂ V₂ : Fin 3 → ℝ) (hV₁ : V₁ ≠ 0) (hV₂ : V₂ ≠ 0) (horth : V₁ ⬝ᵥ V₂ = 0)
    (h0 : V₁ 0 = 0) (h1 : V₁ 1 = 0)
    (l₁ : ∀ t : ℝ, A₁ + t • V₁ ∈ range s.position) (l₂ : ∀ t : ℝ, A₂ + t • V₂ ∈ range s.position) :
    ∃ axes : OriginalHelicoidAxes (range s.position), axes.pitch = α := by
  have vert := vertical_line_is_axis s hα h A₁ V₁ hV₁ h0 h1 l₁
  have h12 : V₁ 2 ≠ 0 := by
    intro h2; apply hV₁; funext j; fin_cases j <;> simp [h0, h1, h2]
  have hV₂2 : V₂ 2 = 0 := by
    simp only [dotProduct, Fin.sum_univ_three, h0, h1, zero_mul, zero_add] at horth
    exact (mul_eq_zero.mp horth).resolve_left h12
  obtain ⟨c, n, hc, hn, hVc⟩ := horizontal_unit_direction V₂ hV₂ hV₂2
  have hor (r : ℝ) : A₂ + r • ![c.re, c.im, 0] ∈ range s.position := by
    convert l₂ (r / n) using 1
    rw [hVc, smul_smul, div_mul_cancel₀ r hn.ne']
  exact ⟨⟨c, hc, A₂, hor, vert, α, hα⟩, rfl⟩

/-- Lemma `lem:line`(2) combined with Lemma `lem:lines-meet`, in the frame of the
helicoid: if a surface homeomorphic to a torus with one point removed approaches
the normalized helicoid and contains two straight lines with orthogonal
directions, then one of them is the axis and the other is horizontal, so the
surface is in Lean's weak positional class. -/
theorem axes_of_orthogonal_lines (s : PaperSurface) {α : ℝ} (hα : α ≠ 0)
    (h : ApproachesSetAtInfinity (range s.position) (range (axisRuledHelicoid I α 0)))
    (A₁ V₁ A₂ V₂ : Fin 3 → ℝ) (hV₁ : V₁ ≠ 0) (hV₂ : V₂ ≠ 0) (horth : V₁ ⬝ᵥ V₂ = 0)
    (l₁ : ∀ t : ℝ, A₁ + t • V₁ ∈ range s.position) (l₂ : ∀ t : ℝ, A₂ + t • V₂ ∈ range s.position) :
    ∃ axes : OriginalHelicoidAxes (range s.position), axes.pitch = α := by
  rcases line_approaching_helicoid_horizontal_or_vertical hα h A₁ V₁ l₁ with hz₁ | ⟨v0, v1⟩
  · rcases line_approaching_helicoid_horizontal_or_vertical hα h A₂ V₂ l₂ with hz₂ | ⟨w0, w1⟩
    · exfalso
      obtain ⟨c, n, hc, hn, hVc⟩ := horizontal_unit_direction V₁ hV₁ hz₁
      obtain ⟨d, m, hd, hm, hVd⟩ := horizontal_unit_direction V₂ hV₂ hz₂
      have lc (r : ℝ) : A₁ + r • ![c.re, c.im, 0] ∈ range s.position := by
        convert l₁ (r / n) using 1
        rw [hVc, smul_smul, div_mul_cancel₀ r hn.ne']
      have ld (r : ℝ) : A₂ + r • ![d.re, d.im, 0] ∈ range s.position := by
        convert l₂ (r / m) using 1
        rw [hVd, smul_smul, div_mul_cancel₀ r hm.ne']
      have same := horizontal_lines_same_height s A₁ A₂ c d hc hd lc ld
      have t₁ := horizontal_line_tangent_to_ruling h A₁ c hc lc
      have t₂ := horizontal_line_tangent_to_ruling h A₂ d hd ld
      rw [← same] at t₂
      have hcd : c.re * d.re + c.im * d.im = 0 := by
        rw [hVc, hVd] at horth
        simp only [dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at horth
        have hnm : n * m ≠ 0 := mul_ne_zero hn.ne' hm.ne'
        have : n * m * (c.re * d.re + c.im * d.im) = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left hnm
      exact not_orthogonal_of_parallel c d hc hd (α * A₁ 2) t₁ t₂ hcd
    · have horth' : V₂ ⬝ᵥ V₁ = 0 := by rw [dotProduct_comm]; exact horth
      exact axes_of_vertical_and_line s hα h A₂ V₂ A₁ V₁ hV₂ hV₁ horth' w0 w1 l₂ l₁
  · exact axes_of_vertical_and_line s hα h A₁ V₁ A₂ V₂ hV₁ hV₂ horth v0 v1 l₁ l₂

/-! ### Coordinates -/

theorem inner_coord (v w : Fin 3 → ℝ) :
    ⟪coordinateToEuclidean v, coordinateToEuclidean w⟫ = v ⬝ᵥ w := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; rfl

theorem coord_ofLp (x : E3) : coordinateToEuclidean (WithLp.ofLp x) = x := rfl

theorem ofLp_coord (v : Fin 3 → ℝ) : WithLp.ofLp (coordinateToEuclidean v) = v := rfl

theorem norm_coord_sq (v : Fin 3 → ℝ) : ‖coordinateToEuclidean v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [Fin.sum_univ_three]

theorem norm_le_norm_coord (v : Fin 3 → ℝ) : ‖v‖ ≤ ‖coordinateToEuclidean v‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  have h := norm_coord_sq v
  have hi : v i ^ 2 ≤ ‖coordinateToEuclidean v‖ ^ 2 := by
    rw [h]
    fin_cases i <;> simp <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  rw [Real.norm_eq_abs]
  exact abs_le.mpr (abs_le_of_sq_le_sq' hi (norm_nonneg _))

theorem norm_coord_le (v : Fin 3 → ℝ) : ‖coordinateToEuclidean v‖ ≤ 2 * ‖v‖ := by
  have h := norm_coord_sq v
  have hi (i : Fin 3) : v i ^ 2 ≤ ‖v‖ ^ 2 := by
    have := norm_le_pi_norm v i
    rw [Real.norm_eq_abs] at this
    nlinarith [abs_nonneg (v i), sq_abs (v i), norm_nonneg v]
  have hsq : ‖coordinateToEuclidean v‖ ^ 2 ≤ (2 * ‖v‖) ^ 2 := by
    nlinarith [hi 0, hi 1, hi 2, norm_nonneg v]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

theorem helicoid_preimage (p : ℝ) (hp : p ≠ 0) :
    coordinateToEuclidean ⁻¹' helicoidSurface p = range (axisRuledHelicoid I p⁻¹ 0) := by
  ext v
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨⟨b.1, p * b.2⟩, ?_⟩
    have hv : v = ![b.1 * Real.cos b.2, b.1 * Real.sin b.2, p * b.2] :=
      (congrArg WithLp.ofLp hb).symm
    rw [axisRuledHelicoid_standard_ruling, hv]
    simp only [inv_mul_cancel_left₀ hp]
  · rintro ⟨w, rfl⟩
    refine ⟨⟨w.re, p⁻¹ * w.im⟩, ?_⟩
    rw [axisRuledHelicoid_standard_ruling]
    simp only [helicoidMap]
    congr 1
    funext j
    fin_cases j <;> simp [mul_inv_cancel_left₀ hp]

theorem helicoid_image (α : ℝ) (hα : α ≠ 0) :
    coordinateToEuclidean '' range (axisRuledHelicoid I α 0) = helicoidSurface α⁻¹ := by
  have e := helicoid_preimage α⁻¹ (inv_ne_zero hα)
  rw [inv_inv] at e
  rw [← e]
  exact image_preimage_eq _ fun x => ⟨WithLp.ofLp x, rfl⟩

/-! ### Frames, transport and the main theorems -/

theorem isometry_affine_coefficients (E : E3 ≃ᵢ E3) :
    ∃ (T : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (b : Fin 3 → ℝ), (∀ v w, T v ⬝ᵥ T w = v ⬝ᵥ w) ∧
      ∀ v, WithLp.ofLp (E (coordinateToEuclidean v)) = b + T v := by
  let A := E.toRealAffineIsometryEquiv
  let C := WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)
  let T := (C.symm.trans A.linearIsometryEquiv.toLinearEquiv).trans C
  have dot (v w : EuclideanSpace ℝ (Fin 3)) : ⟪v, w⟫ = C v ⬝ᵥ C w := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; rfl
  refine ⟨T, C (E 0), ?_, ?_⟩
  · intro v w
    change C (A.linearIsometryEquiv (C.symm v)) ⬝ᵥ C (A.linearIsometryEquiv (C.symm w)) = _
    rw [← dot, A.linearIsometryEquiv.inner_map_map, dot, C.apply_symm_apply, C.apply_symm_apply]
  · intro v
    have he := A.map_vadd (0 : EuclideanSpace ℝ (Fin 3)) (C.symm v)
    change A (C.symm v + 0) = A.linearIsometryEquiv (C.symm v) + A 0 at he
    rw [add_zero] at he
    exact (congrArg C he).trans (add_comm _ _)

/-- The frame in which `U⁻¹` is read in coordinates. -/
theorem frame_of_isometry (U : E3 ≃ᵢ E3) : ∃ F : HelicoidSpatialFrame,
    ∀ v, coordinateToEuclidean (F.homeo v) = U.symm (coordinateToEuclidean v) := by
  obtain ⟨T, b, orth, hT⟩ := isometry_affine_coefficients U.symm
  refine ⟨⟨T.toContinuousLinearEquiv, orth, b⟩, fun v => ?_⟩
  change coordinateToEuclidean (b + T v) = _
  rw [← hT]
  rfl

/-- The image of a surface under a Euclidean frame. -/
def PaperSurface.transport (s : PaperSurface) (F : HelicoidSpatialFrame) : PaperSurface := by
  let f := F.homeo
  have sm : ContMDiff 𝓘(ℝ,Fin 3 → ℝ) 𝓘(ℝ,Fin 3 → ℝ) ∞ f :=
    contMDiff_const.add F.linear.toContinuousLinearMap.contMDiff
  have fd (y : Fin 3 → ℝ) : fderiv ℝ f y = F.linear.toContinuousLinearMap := by
    change fderiv ℝ (fun v : Fin 3 → ℝ => F.offset + F.linear v) y = _
    rw [fderiv_const_add]
    exact F.linear.toContinuousLinearMap.hasFDerivAt.fderiv
  exact
    { carrier := s.carrier
      modelTorus := s.modelTorus
      topologicalType := s.topologicalType
      position := f ∘ s.position
      closedEmbedding := f.isClosedEmbedding.comp s.closedEmbedding
      smooth := sm.comp s.smooth
      immersion := fun x => by
        rw [mfderiv_comp x (sm.mdifferentiable (by simp) _) (s.smooth.mdifferentiable (by simp) _),
          mfderiv_eq_fderiv, fd]
        exact F.linear.injective.comp (s.immersion x)
      minimal := fun x => coordinate_minimal_orthogonal_affine F.linear F.orthogonal F.offset (s.minimal x) }

theorem approaches_of_dist (s : PaperSurface) {H : Set E3} (hH : H.Nonempty)
    (hd : DistTendsToZero s.image H) :
    ApproachesSetAtInfinity (range s.position) (coordinateToEuclidean ⁻¹' H) := by
  intro ε hε
  obtain ⟨R, hR⟩ := hd ε hε
  refine ⟨R, ?_⟩
  rintro _ ⟨q, rfl⟩ hq
  have hx : coordinateToEuclidean (s.position q) ∈ s.image := ⟨q, rfl⟩
  have h1 := hR _ hx (hq.trans (norm_le_norm_coord _))
  obtain ⟨y, hy, hdy⟩ := (infDist_lt_iff hH).mp h1
  refine ⟨WithLp.ofLp y, show coordinateToEuclidean (WithLp.ofLp y) ∈ H from hy, ?_⟩
  calc dist (s.position q) (WithLp.ofLp y) = ‖s.position q - WithLp.ofLp y‖ := dist_eq_norm _ _
    _ ≤ ‖coordinateToEuclidean (s.position q - WithLp.ofLp y)‖ := norm_le_norm_coord _
    _ = dist (coordinateToEuclidean (s.position q)) y := by
      rw [map_sub, dist_eq_norm]; rfl
    _ < ε := hdy

theorem dist_of_approaches (s : PaperSurface) (T : Set (Fin 3 → ℝ))
    (h : ApproachesSetAtInfinity (range s.position) T) :
    DistTendsToZero s.image (coordinateToEuclidean '' T) := by
  intro ε hε
  obtain ⟨R, hR⟩ := h (ε / 2) (by positivity)
  refine ⟨2 * max R 0, ?_⟩
  rintro _ ⟨q, rfl⟩ hq
  have hq' : R ≤ ‖s.position q‖ := by
    have h1 := norm_coord_le (s.position q)
    have h2 : 2 * max R 0 ≤ ‖coordinateToEuclidean (s.position q)‖ := hq
    linarith [le_max_left R 0]
  obtain ⟨y, hy, hdy⟩ := hR _ ⟨q, rfl⟩ hq'
  calc infDist ((coordinateToEuclidean ∘ s.position) q) (coordinateToEuclidean '' T)
      ≤ dist ((coordinateToEuclidean ∘ s.position) q) (coordinateToEuclidean y) :=
        infDist_le_dist_of_mem ⟨y, hy, rfl⟩
    _ = ‖coordinateToEuclidean (s.position q - y)‖ := by
        rw [dist_eq_norm, map_sub]; rfl
    _ ≤ 2 * ‖s.position q - y‖ := norm_coord_le _
    _ = 2 * dist (s.position q) y := by rw [dist_eq_norm]
    _ < ε := by linarith

theorem line_coords (s : PaperSurface) {ℓ : Set E3} {v : E3} (h : IsLineWithDirection ℓ v)
    (hs : ℓ ⊆ s.image) : ∃ A : Fin 3 → ℝ, ∀ t : ℝ, A + t • WithLp.ofLp v ∈ range s.position := by
  obtain ⟨_, a, rfl⟩ := h
  refine ⟨WithLp.ofLp a, fun t => ?_⟩
  obtain ⟨q, hq⟩ := hs ⟨t, rfl⟩
  refine ⟨q, ?_⟩
  have := congrArg WithLp.ofLp hq
  simpa using this

theorem ofLp_ne_zero {v : E3} (hv : v ≠ 0) : WithLp.ofLp v ≠ 0 := by
  intro h
  apply hv
  rw [← coord_ofLp v, h, map_zero]

theorem inner_eq_dot (v w : E3) : ⟪v, w⟫ = WithLp.ofLp v ⬝ᵥ WithLp.ofLp w := by
  rw [← inner_coord]; rfl

/-- The core of Proposition `prop:membership` (with the asymptotic helicoid given):
a surface homeomorphic to a torus with one point removed, approaching a helicoid
at infinity and containing two straight lines with orthogonal directions, is
isometric to a surface of Lean's weak positional class (axis of the helicoid in
the surface and a line orthogonal to it). -/
theorem positional_model (s : PaperSurface) {H : Set E3} (hH : IsHelicoid H)
    (hd : DistTendsToZero s.image H) (hl : ContainsOrthogonalLines s.image) :
    ∃ (σ : OriginalPositionallyAsymptoticHelicoid) (U : E3 ≃ᵢ E3), σ.image = U '' s.image := by
  obtain ⟨Z, U, p, hp, rfl, -⟩ := hH
  obtain ⟨F, hF⟩ := frame_of_isometry U
  let s' := s.transport F
  have hne : (U '' helicoidSurface p).Nonempty := (Set.range_nonempty (helicoidMap p)).image U
  have h1 := (approaches_of_dist s hne hd).affine_image F.linear.toContinuousLinearMap F.offset
  have himg : (fun x => F.offset + F.linear.toContinuousLinearMap x) '' range s.position =
      range s'.position := by
    rw [← range_comp]; rfl
  have hhel : (fun x => F.offset + F.linear.toContinuousLinearMap x) ''
      (coordinateToEuclidean ⁻¹' (U '' helicoidSurface p)) = range (axisRuledHelicoid I p⁻¹ 0) := by
    rw [← helicoid_preimage p hp]
    ext v
    constructor
    · rintro ⟨w, ⟨y, hy, hyw⟩, rfl⟩
      change coordinateToEuclidean (F.homeo w) ∈ helicoidSurface p
      rw [hF, ← hyw, U.symm_apply_apply]
      exact hy
    · intro hv
      refine ⟨F.homeo.symm v, ?_, F.homeo.apply_symm_apply v⟩
      have e := hF (F.homeo.symm v)
      rw [F.homeo.apply_symm_apply] at e
      refine ⟨coordinateToEuclidean v, hv, ?_⟩
      rw [e, U.apply_symm_apply]
  rw [himg, hhel] at h1
  obtain ⟨ℓ₁, ℓ₂, v₁, v₂, hl₁, hl₂, horth, hs₁, hs₂⟩ := hl
  obtain ⟨A₁, l₁⟩ := line_coords s hl₁ hs₁
  obtain ⟨A₂, l₂⟩ := line_coords s hl₂ hs₂
  have tl (A V : Fin 3 → ℝ) (l : ∀ t : ℝ, A + t • V ∈ range s.position) :
      ∀ t : ℝ, (F.offset + F.linear A) + t • F.linear V ∈ range s'.position := by
    intro t
    obtain ⟨q, hq⟩ := l t
    refine ⟨q, ?_⟩
    change F.offset + F.linear (s.position q) = _
    rw [hq, map_add, map_smul, add_assoc]
  have hz (v : E3) (hv : v ≠ 0) : F.linear (WithLp.ofLp v) ≠ 0 := fun h =>
    ofLp_ne_zero hv (F.linear.injective (h.trans (map_zero _).symm))
  have horth' : F.linear (WithLp.ofLp v₁) ⬝ᵥ F.linear (WithLp.ofLp v₂) = 0 := by
    rw [F.orthogonal, ← inner_eq_dot]; exact horth
  obtain ⟨axes, hpitch⟩ := axes_of_orthogonal_lines s' (inv_ne_zero hp) h1 _ _ _ _
    (hz v₁ hl₁.1) (hz v₂ hl₂.1) horth' (tl _ _ l₁) (tl _ _ l₂)
  have h2 : ApproachesSetAtInfinity (range s'.position) (range (axisRuledHelicoid I axes.pitch 0)) := by
    rw [hpitch]; exact h1
  refine ⟨s'.toPositional axes h2, U.symm, ?_⟩
  change range (coordinateToEuclidean ∘ (F.homeo ∘ s.position)) =
    U.symm '' range (coordinateToEuclidean ∘ s.position)
  rw [← range_comp]
  congr 1
  funext q
  exact hF (s.position q)

theorem isometric_rel (S : Set E3) (U : E3 ≃ᵢ E3) : (spatialSimilaritySetoid E3).r S (U '' S) :=
  ⟨U.toDilationEquiv, rfl⟩

theorem isSimilar_of_rel {S T : Set E3} (h : (spatialSimilaritySetoid E3).r S T) : IsSimilar S T := by
  obtain ⟨k, f, hk, e⟩ := (spatial_similarity_iff_positive_scale_isometry S T).mp h
  exact ⟨k, f, hk, e.symm⟩

theorem e3_coords : WithLp.ofLp e3 = ![0, 0, 1] := rfl

theorem inner_e3 (v : E3) : ⟪v, e3⟫ = WithLp.ofLp v 2 := by
  rw [inner_eq_dot, e3_coords]
  simp [dotProduct, Fin.sum_univ_three]

theorem orthogonal_lines_of_he1 {M : Set E3}
    (hv : ∃ ℓ : Set E3, IsVerticalLine ℓ ∧ ℓ ⊆ M) (hh : ∃ ℓ : Set E3, IsHorizontalLine ℓ ∧ ℓ ⊆ M) :
    ContainsOrthogonalLines M := by
  obtain ⟨ℓ₁, h₁, s₁⟩ := hv
  obtain ⟨ℓ₂, ⟨v, h₂, hv2⟩, s₂⟩ := hh
  exact ⟨ℓ₁, ℓ₂, e3, v, h₁, h₂, by rw [real_inner_comm]; exact hv2, s₁, s₂⟩

theorem he1_of_axis_reading {M : Set E3} (h : IsEmbeddedHe1AxisReading M) : IsEmbeddedHe1 M := by
  obtain ⟨hs, ⟨H, Z, hHZ, hd, -, -⟩, hv, hh⟩ := h
  exact ⟨hs, ⟨H, ⟨Z, hHZ⟩, hd⟩, hv, hh⟩

/-! ### Existence: the certified surface is an embedded `𝓗e₁` -/

/-- The underlying surface of a member of Lean's weak positional class. -/
def ofPositional (σ : OriginalPositionallyAsymptoticHelicoid) : PaperSurface where
  carrier := σ.carrier
  modelTorus := σ.modelTorus
  topologicalType := σ.topologicalType
  position := σ.position
  closedEmbedding := σ.closedEmbedding
  smooth := σ.smooth
  immersion := σ.immersion
  minimal := σ.minimal

theorem line_coords' (s : PaperSurface) {a v : E3} (hs : (range fun t : ℝ => a + t • v) ⊆ s.image) :
    ∀ t : ℝ, WithLp.ofLp a + t • WithLp.ofLp v ∈ range s.position := by
  intro t
  obtain ⟨q, hq⟩ := hs ⟨t, rfl⟩
  refine ⟨q, ?_⟩
  have := congrArg WithLp.ofLp hq
  simpa using this

theorem e3_ne_zero : e3 ≠ 0 := by
  intro h
  have h2 : WithLp.ofLp e3 2 = 1 := by rw [e3_coords]; simp
  rw [h] at h2
  simp at h2

theorem range_line_coord (A V : Fin 3 → ℝ) :
    (range fun t : ℝ => coordinateToEuclidean A + t • coordinateToEuclidean V) =
      coordinateToEuclidean '' range (fun t : ℝ => A + t • V) := by
  rw [← range_comp]
  congr 1

theorem range_line_reparam (a w : E3) (n : ℝ) (hn : n ≠ 0) :
    (range fun t : ℝ => a + t • (n • w)) = range fun t : ℝ => a + t • w := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t * n, show a + (t * n) • w = a + t • (n • w) by rw [smul_smul]⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t / n, show a + (t / n) • (n • w) = a + t • w by rw [smul_smul, div_mul_cancel₀ t hn]⟩

theorem x3Axis_vertical : IsVerticalLine x3Axis := by
  refine ⟨e3_ne_zero, 0, ?_⟩
  unfold x3Axis
  congr 1
  funext t
  rw [zero_add, e3, ← map_smul]
  congr 1
  funext j
  fin_cases j <;> simp

/-- The axis is the single vertical line of the surface. -/
theorem vertical_unique (σ : OriginalPositionallyAsymptoticHelicoid) (ℓ : Set E3)
    (hℓ : IsVerticalLine ℓ) (hs : ℓ ⊆ σ.image) : ℓ = x3Axis := by
  obtain ⟨-, a, rfl⟩ := hℓ
  have l : ∀ t : ℝ, WithLp.ofLp a + t • WithLp.ofLp e3 ∈ range σ.position :=
    line_coords' (ofPositional σ) hs
  rw [e3_coords] at l
  have hall (z : ℝ) : (![WithLp.ofLp a 0, WithLp.ofLp a 1, z] : Fin 3 → ℝ) ∈ range σ.position := by
    have e : (![WithLp.ofLp a 0, WithLp.ofLp a 1, z] : Fin 3 → ℝ) =
        WithLp.ofLp a + (z - WithLp.ofLp a 2) • ![0, 0, 1] := by
      funext j
      fin_cases j <;> simp
    rw [e]
    exact l _
  obtain ⟨h0, h1⟩ := original_vertical_axis_unique σ _ _ hall
  have key (t : ℝ) : a + t • e3 = coordinateToEuclidean ![0, 0, WithLp.ofLp a 2 + t] := by
    rw [← coord_ofLp (a + t • e3)]
    congr 1
    funext j
    fin_cases j <;> simp [e3_coords, h0, h1]
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨WithLp.ofLp a 2 + t, (key t).symm⟩
  · rintro ⟨z, rfl⟩
    refine ⟨z - WithLp.ofLp a 2, ?_⟩
    show a + (z - WithLp.ofLp a 2) • e3 = coordinateToEuclidean ![0, 0, z]
    rw [key, show WithLp.ofLp a 2 + (z - WithLp.ofLp a 2) = z by ring]

/-- The line of the axes structure is the single horizontal line of the surface. -/
theorem horizontal_unique (σ : OriginalPositionallyAsymptoticHelicoid) (ℓ : Set E3)
    (hℓ : IsHorizontalLine ℓ) (hs : ℓ ⊆ σ.image) :
    ℓ = range fun t : ℝ => coordinateToEuclidean σ.axes.horizontalPoint +
      t • coordinateToEuclidean ![σ.axes.horizontalDirection.re, σ.axes.horizontalDirection.im, 0] := by
  obtain ⟨v, ⟨hv, a, rfl⟩, hv2⟩ := hℓ
  have l : ∀ t : ℝ, WithLp.ofLp a + t • WithLp.ofLp v ∈ range σ.position :=
    line_coords' (ofPositional σ) hs
  have hv2' : WithLp.ofLp v 2 = 0 := by rw [← inner_e3]; exact hv2
  obtain ⟨c, n, hc, hn, hvc⟩ := horizontal_unit_direction (WithLp.ofLp v) (ofLp_ne_zero hv) hv2'
  have lc (r : ℝ) : WithLp.ofLp a + r • ![c.re, c.im, 0] ∈ range σ.position := by
    convert l (r / n) using 1
    rw [hvc, smul_smul, div_mul_cancel₀ r hn.ne']
  have e := original_horizontal_axis_unique σ c hc (WithLp.ofLp a) lc
  have hv' : v = n • coordinateToEuclidean ![c.re, c.im, 0] := by
    rw [← coord_ofLp v, hvc, map_smul]
  rw [range_line_coord, ← e, ← range_line_coord, coord_ofLp, hv', range_line_reparam _ _ n hn.ne']

/-- Lean's certified surface (indeed every member of the weak positional class) is an
embedded `𝓗e₁` with the axis reading. -/
theorem positional_he1 (σ : OriginalPositionallyAsymptoticHelicoid) : IsEmbeddedHe1AxisReading σ.image := by
  have hd : DistTendsToZero σ.image (helicoidSurface σ.axes.pitch⁻¹) := by
    have := dist_of_approaches (ofPositional σ) _ σ.approaches
    rwa [helicoid_image _ σ.axes.pitch_ne] at this
  have hZ : x3Axis ⊆ σ.image := by
    rintro _ ⟨t, rfl⟩
    obtain ⟨q, hq⟩ := σ.axes.vertical t
    exact ⟨q, congrArg coordinateToEuclidean hq⟩
  set P := σ.axes.horizontalPoint
  set d := σ.axes.horizontalDirection
  have hD : coordinateToEuclidean ![d.re, d.im, 0] ≠ 0 := by
    intro h
    have h0 := congrArg (fun x : E3 => WithLp.ofLp x 0) h
    have h1 := congrArg (fun x : E3 => WithLp.ofLp x 1) h
    simp at h0 h1
    have hd0 : d = 0 := Complex.ext h0 h1
    have u : ‖d‖ = 1 := σ.axes.unit
    rw [hd0, norm_zero] at u
    exact zero_ne_one u
  have hor : IsHorizontalLine (range fun t : ℝ => coordinateToEuclidean P +
      t • coordinateToEuclidean ![d.re, d.im, 0]) :=
    ⟨_, ⟨hD, _, rfl⟩, by rw [inner_e3]; simp⟩
  have hsub : (range fun t : ℝ => coordinateToEuclidean P +
      t • coordinateToEuclidean ![d.re, d.im, 0]) ⊆ σ.image := by
    rintro _ ⟨t, rfl⟩
    obtain ⟨q, hq⟩ := σ.axes.horizontal t
    refine ⟨q, ?_⟩
    change coordinateToEuclidean (σ.position q) = _
    rw [hq, map_add, map_smul]
  refine ⟨⟨ofPositional σ, rfl⟩, ⟨helicoidSurface σ.axes.pitch⁻¹, x3Axis, ⟨IsometryEquiv.refl E3,
    σ.axes.pitch⁻¹, inv_ne_zero σ.axes.pitch_ne, (image_id _).symm,
    (image_id _).symm⟩, hd, x3Axis_vertical, hZ⟩,
    ⟨x3Axis, ⟨x3Axis_vertical, hZ⟩, fun ℓ hℓ => vertical_unique σ ℓ hℓ.1 hℓ.2⟩,
    ⟨_, ⟨hor, hsub⟩, fun ℓ hℓ => horizontal_unique σ ℓ hℓ.1 hℓ.2⟩⟩

theorem x1Axis_line : IsLineWithDirection x1Axis (coordinateToEuclidean ![1, 0, 0]) := by
  refine ⟨?_, 0, ?_⟩
  · intro h
    have h0 := congrArg (fun x : E3 => WithLp.ofLp x 0) h
    simp at h0
  · unfold x1Axis
    congr 1
    funext t
    rw [zero_add, ← map_smul]
    congr 1
    funext j
    fin_cases j <;> simp

end TwoAxisHelicoid.Paper
