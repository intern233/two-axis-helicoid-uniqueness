import TwoAxisHelicoid.CM1SpacerCorII31Walls

/-!
# Node H5 Global Tilted-Wall Logarithm & Preconnected Lift Uniqueness (`CM1SpacerCorII31LogLift`)

Provides the lift uniqueness and global complex-logarithm engine for `CM1SpacerCorII31Band`:

1. `cm1_lift_eqOn_of_preconnected_log`: uniqueness of continuous horizontal lifts on any
   preconnected set against a horizontal `AlmostFlatMultigraph`.
2. `cm1_tilted_wall_global_log_lift`: explicit global continuous logarithm `L : ℂ → ℂ` of
   `w ↦ Π(F(Ψ_w w))` on a tilted 2-valued wall with tilt `≤ 1 / 1000` and linear height bound
   `|u_w w| ≤ 4 * exp w.re`, handling both orientation-preserving and orientation-reversing
   orthogonal frames `T` with `|(L w).im - (L w₀).im| ≤ 5 π` and
   `Real.exp (L w).re ∈ [(9/10) exp w.re, (11/10) exp w.re]`.
3. `cm1_almostFlatLogRegion_convex`: convexity of `almostFlatLogRegion r₁ r₂ α N`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Function Filter MeasureTheory Metric Topology Manifold Bundle InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
  DifferentialGeometry.Topology Riemannian
open scoped ContDiff Topology Manifold TwoAxisHelicoid.PlateauOperators RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ## 1. Uniqueness of continuous horizontal lifts on a preconnected set -/

/-- If `φ : ℂ → barrierRegularLocus Q` and `w_lift : ℂ → ℂ` are continuous on a preconnected
set `S`, `w_lift` maps `S` into `almostFlatLogRegion r₂ R₂ α m₀`, `Π(F(φ z)) = exp (w_lift z)`
on `S`, and `φ z₀ = Ψ_g (w_lift z₀)` at one point `z₀ ∈ S`, then `φ = Ψ_g ∘ w_lift` on `S`. -/
theorem cm1_lift_eqOn_of_preconnected_log
    {U : TopologicalSpace.Opens 𝔼} {q : C(closedDisk, U)} {Q : ℂ → U}
    (hQ : SmoothDiskExtension (E := 𝔼) q Q)
    {Ψ_g : ℂ → barrierRegularLocus Q} {u_g : ℂ → ℝ} {r₂ R₂ α τ₁ : ℝ} {m₀ : ℕ}
    (mg_g : AlmostFlatMultigraph (regularLocusCartesian Q)
      (surfaceCurvatureScale (regularLocusCartesian Q))
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_g u_g r₂ R₂ α m₀ τ₁)
    {S : Set ℂ} (hconn : IsPreconnected S) {z₀ : ℂ} (hz₀ : z₀ ∈ S)
    {φ : ℂ → barrierRegularLocus Q} {w_lift : ℂ → ℂ}
    (hφ_cont : ContinuousOn φ S) (hw_cont : ContinuousOn w_lift S)
    (hw_maps : MapsTo w_lift S (almostFlatLogRegion r₂ R₂ α m₀))
    (hproj : ∀ z ∈ S, spatialGraphProjection 0 1 (regularLocusCartesian Q (φ z)) =
      Complex.exp (w_lift z))
    (hstart : φ z₀ = Ψ_g (w_lift z₀)) :
    EqOn φ (Ψ_g ∘ w_lift) S := by
  let A : Set ℂ := {z ∈ S | φ z = Ψ_g (w_lift z)}
  let B : Set ℂ := {z ∈ S | φ z ≠ Ψ_g (w_lift z)}
  have hΨw_cont : ContinuousOn (Ψ_g ∘ w_lift) S := mg_g.continuous.comp hw_cont hw_maps
  have hA_nhds : ∀ z ∈ A, ∃ U_z : Set ℂ, IsOpen U_z ∧ z ∈ U_z ∧ U_z ∩ S ⊆ A := by
    intro z ⟨hzS, hzeq⟩
    obtain ⟨O, hO_nhds, hO_inj⟩ :=
      cm1_regularLocus_proj_locally_injective_of_multigraph hQ mg_g (hw_maps hzS)
    have h1 : ∀ᶠ z' in 𝓝[S] z, (φ z' : ℂ) ∈ O :=
      (continuous_subtype_val.continuousAt.comp_continuousWithinAt (hφ_cont z hzS)).eventually
        (by change O ∈ 𝓝 (φ z : ℂ); rwa [hzeq])
    have h2 : ∀ᶠ z' in 𝓝[S] z, (Ψ_g (w_lift z') : ℂ) ∈ O :=
      (continuous_subtype_val.continuousAt.comp_continuousWithinAt (hΨw_cont z hzS)).eventually
        hO_nhds
    obtain ⟨U_z, hUz_open, hz_Uz, hUz_sub⟩ := mem_nhdsWithin.mp (h1.and h2)
    refine ⟨U_z, hUz_open, hz_Uz, fun z' ⟨hz'U, hz'S⟩ => ⟨hz'S, ?_⟩⟩
    obtain ⟨hφO, hΨO⟩ := hUz_sub ⟨hz'U, hz'S⟩
    have hpg : spatialGraphProjection 0 1 (regularLocusCartesian Q (Ψ_g (w_lift z'))) =
        Complex.exp (w_lift z') := by
      have hg : regularLocusCartesian Q (Ψ_g (w_lift z')) = logarithmicGraph u_g (w_lift z') := by
        simpa using mg_g.graph (w_lift z') (hw_maps hz'S)
      rw [hg]; apply Complex.ext <;> simp [spatialGraphProjection, logarithmicGraph]
    have hval : (φ z' : ℂ) = (Ψ_g (w_lift z') : ℂ) :=
      hO_inj hφO hΨO ((hproj z' hz'S).trans hpg.symm)
    exact Subtype.ext hval
  have hB_nhds : ∀ z ∈ B, ∃ V_z : Set ℂ, IsOpen V_z ∧ z ∈ V_z ∧ V_z ∩ S ⊆ B := by
    intro z ⟨hzS, hzne⟩
    obtain ⟨W₁, W₂, hW₁, hW₂, h1, h2, hdisj⟩ := t2_separation hzne
    have hev : ∀ᶠ z' in 𝓝[S] z, φ z' ∈ W₁ ∧ Ψ_g (w_lift z') ∈ W₂ :=
      ((hφ_cont z hzS).eventually (hW₁.mem_nhds h1)).and
        ((hΨw_cont z hzS).eventually (hW₂.mem_nhds h2))
    obtain ⟨V_z, hVz_open, hz_Vz, hVz_sub⟩ := mem_nhdsWithin.mp hev
    refine ⟨V_z, hVz_open, hz_Vz, fun z' ⟨hz'V, hz'S⟩ => ⟨hz'S, fun heq => ?_⟩⟩
    obtain ⟨hφ1, hΨ2⟩ := hVz_sub ⟨hz'V, hz'S⟩
    exact Set.disjoint_left.mp hdisj hφ1 (heq ▸ hΨ2)
  let U_set : Set ℂ := ⋃ z : A, Classical.choose (hA_nhds z.1 z.2)
  let V_set : Set ℂ := ⋃ z : B, Classical.choose (hB_nhds z.1 z.2)
  have hU_open : IsOpen U_set := isOpen_iUnion fun z => (Classical.choose_spec (hA_nhds z.1 z.2)).1
  have hV_open : IsOpen V_set := isOpen_iUnion fun z => (Classical.choose_spec (hB_nhds z.1 z.2)).1
  have hU_sub : U_set ∩ S ⊆ A := by
    rintro z ⟨hzU, hzS⟩
    obtain ⟨a, hzUa⟩ := mem_iUnion.mp hzU
    exact (Classical.choose_spec (hA_nhds a.1 a.2)).2.2 ⟨hzUa, hzS⟩
  have hV_sub : V_set ∩ S ⊆ B := by
    rintro z ⟨hzV, hzS⟩
    obtain ⟨b, hzVb⟩ := mem_iUnion.mp hzV
    exact (Classical.choose_spec (hB_nhds b.1 b.2)).2.2 ⟨hzVb, hzS⟩
  have hcov : S ⊆ U_set ∪ V_set := by
    intro z hzS
    by_cases h : φ z = Ψ_g (w_lift z)
    · exact Or.inl (mem_iUnion.mpr ⟨⟨z, hzS, h⟩, (Classical.choose_spec (hA_nhds z ⟨hzS, h⟩)).2.1⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨z, hzS, h⟩, (Classical.choose_spec (hB_nhds z ⟨hzS, h⟩)).2.1⟩)
  have hneU : (S ∩ U_set).Nonempty :=
    ⟨z₀, hz₀, mem_iUnion.mpr ⟨⟨z₀, hz₀, hstart⟩,
      (Classical.choose_spec (hA_nhds z₀ ⟨hz₀, hstart⟩)).2.1⟩⟩
  intro z hzS
  by_contra hne
  have hneV : (S ∩ V_set).Nonempty :=
    ⟨z, hzS, mem_iUnion.mpr ⟨⟨z, hzS, hne⟩,
      (Classical.choose_spec (hB_nhds z ⟨hzS, hne⟩)).2.1⟩⟩
  obtain ⟨w, hwS, hwU, hwV⟩ := hconn U_set V_set hU_open hV_open hcov hneU hneV
  exact (hV_sub ⟨hwV, hwS⟩).2 (hU_sub ⟨hwU, hwS⟩).2

/-! ## 2. Global explicit complex logarithm of a slightly tilted 2-valued wall -/

/-- Explicit continuous global logarithm `L : ℂ → ℂ` of `w ↦ Π(X(Ψ_w w))` on a slightly tilted
2-valued `AlmostFlatMultigraph` (`htilt ≤ η ≤ 1 / 1000`, `|u_w w| ≤ 4 * exp w.re`), handling
both orientation-preserving and orientation-reversing orthogonal frames `T`. -/
theorem cm1_tilted_wall_global_log_lift
    {P : Type*} [TopologicalSpace P] {X : P → Fin 3 → ℝ} {κ : P → ℝ}
    {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} {Ψ_w : ℂ → P} {u_w : ℂ → ℝ}
    {ρ₁ ρ₂ α_w ε_w η : ℝ}
    (mg_w : AlmostFlatMultigraph X κ T Ψ_w u_w ρ₁ ρ₂ α_w 2 ε_w)
    (hη0 : 0 ≤ η) (hη : η ≤ 1 / 1000)
    (htilt : Real.sqrt ((T ![0, 0, 1] 0) ^ 2 + (T ![0, 0, 1] 1) ^ 2) ≤ η)
    (hheight : ∀ w ∈ almostFlatLogRegion ρ₁ ρ₂ α_w 2, |u_w w| ≤ 4 * Real.exp w.re)
    {w₀ w_g0 : ℂ} (hw₀ : w₀ ∈ almostFlatLogRegion ρ₁ ρ₂ α_w 2)
    (hstart : Complex.exp w_g0 = spatialGraphProjection 0 1 (X (Ψ_w w₀))) :
    ∃ L : ℂ → ℂ,
      ContinuousOn L (almostFlatLogRegion ρ₁ ρ₂ α_w 2) ∧
      L w₀ = w_g0 ∧
      (∀ w ∈ almostFlatLogRegion ρ₁ ρ₂ α_w 2,
        Complex.exp (L w) = spatialGraphProjection 0 1 (X (Ψ_w w))) ∧
      (∀ w ∈ almostFlatLogRegion ρ₁ ρ₂ α_w 2,
        (9 / 10 : ℝ) * Real.exp w.re ≤ Real.exp (L w).re ∧
        Real.exp (L w).re ≤ (11 / 10 : ℝ) * Real.exp w.re) ∧
      (∀ w ∈ almostFlatLogRegion ρ₁ ρ₂ α_w 2,
        |(L w).im - w_g0.im| ≤ 5 * Real.pi) := by
  let Ω := almostFlatLogRegion ρ₁ ρ₂ α_w 2
  let e1 : Fin 3 → ℝ := T.symm ![1, 0, 0]
  let e2 : Fin 3 → ℝ := T.symm ![0, 1, 0]
  let e3 : Fin 3 → ℝ := T.symm ![0, 0, 1]
  have hsymm_orth := orthogonal_symm mg_w.orthogonal
  have hdot_e : ∀ u v : Fin 3 → ℝ, dotProduct (T.symm u) (T.symm v) = dotProduct u v := hsymm_orth
  have h11 : e1 0 ^ 2 + e1 1 ^ 2 + e1 2 ^ 2 = 1 := by
    have h := hdot_e ![1, 0, 0] ![1, 0, 0]
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h
    change e1 0 * e1 0 + e1 1 * e1 1 + e1 2 * e1 2 = 1 * 1 + 0 * 0 + 0 * 0 at h
    nlinarith only [h]
  have h22 : e2 0 ^ 2 + e2 1 ^ 2 + e2 2 ^ 2 = 1 := by
    have h := hdot_e ![0, 1, 0] ![0, 1, 0]
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h
    change e2 0 * e2 0 + e2 1 * e2 1 + e2 2 * e2 2 = 0 * 0 + 1 * 1 + 0 * 0 at h
    nlinarith only [h]
  have h33 : e3 0 ^ 2 + e3 1 ^ 2 + e3 2 ^ 2 = 1 := by
    have h := hdot_e ![0, 0, 1] ![0, 0, 1]
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h
    change e3 0 * e3 0 + e3 1 * e3 1 + e3 2 * e3 2 = 0 * 0 + 0 * 0 + 1 * 1 at h
    nlinarith only [h]
  have h12 : e1 0 * e2 0 + e1 1 * e2 1 + e1 2 * e2 2 = 0 := by
    have h := hdot_e ![1, 0, 0] ![0, 1, 0]
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h
    change e1 0 * e2 0 + e1 1 * e2 1 + e1 2 * e2 2 = 1 * 0 + 0 * 1 + 0 * 0 at h
    linarith only [h]
  have hTe3_unit : T ![0, 0, 1] 0 ^ 2 + T ![0, 0, 1] 1 ^ 2 + T ![0, 0, 1] 2 ^ 2 = 1 := by
    have h := mg_w.orthogonal ![0, 0, 1] ![0, 0, 1]
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h
    nlinarith only [h]
  have he_coord2 : e1 2 = T ![0, 0, 1] 0 ∧ e2 2 = T ![0, 0, 1] 1 ∧ e3 2 = T ![0, 0, 1] 2 := by
    have hrow : ∀ u : Fin 3 → ℝ, T.symm u 2 = dotProduct u (T ![0, 0, 1]) := fun u => by
      have h := mg_w.orthogonal (T.symm u) ![0, 0, 1]
      rw [T.apply_symm_apply] at h
      simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h ⊢
      linarith only [h]
    refine ⟨?_, ?_, ?_⟩
    · have h := hrow ![1, 0, 0]
      simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h
      change e1 2 = _ at h; linarith only [h]
    · have h := hrow ![0, 1, 0]
      simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h
      change e2 2 = _ at h; linarith only [h]
    · have h := hrow ![0, 0, 1]
      simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h
      change e3 2 = _ at h; linarith only [h]
  have hη_sq : T ![0, 0, 1] 0 ^ 2 + T ![0, 0, 1] 1 ^ 2 ≤ η ^ 2 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) htilt 2
    rwa [Real.sq_sqrt (by positivity)] at h
  let a1 : ℂ := ⟨e1 0, e1 1⟩
  let a2 : ℂ := ⟨e2 0, e2 1⟩
  let a3 : ℂ := ⟨e3 0, e3 1⟩
  have ha1_sq : 1 - η ^ 2 ≤ ‖a1‖ ^ 2 ∧ ‖a1‖ ^ 2 ≤ 1 := by
    have hsq : ‖a1‖ ^ 2 = e1 0 ^ 2 + e1 1 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [a1]; ring
    rw [hsq]; rw [he_coord2.1] at h11
    exact ⟨by nlinarith only [h11, hη_sq, sq_nonneg (T ![0, 0, 1] 1)],
      by nlinarith only [h11, sq_nonneg (T ![0, 0, 1] 0)]⟩
  have ha2_sq : 1 - η ^ 2 ≤ ‖a2‖ ^ 2 ∧ ‖a2‖ ^ 2 ≤ 1 := by
    have hsq : ‖a2‖ ^ 2 = e2 0 ^ 2 + e2 1 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [a2]; ring
    rw [hsq]; rw [he_coord2.2.1] at h22
    exact ⟨by nlinarith only [h22, hη_sq, sq_nonneg (T ![0, 0, 1] 0)],
      by nlinarith only [h22, sq_nonneg (T ![0, 0, 1] 1)]⟩
  have ha3_norm : ‖a3‖ ≤ η := by
    have hsq : ‖a3‖ ^ 2 = e3 0 ^ 2 + e3 1 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [a3]; ring
    have hle : ‖a3‖ ^ 2 ≤ η ^ 2 := by
      rw [hsq]; rw [he_coord2.2.2] at h33
      nlinarith only [h33, hTe3_unit, hη_sq]
    exact le_of_sq_le_sq hle hη0
  have ha1_lo : (99 / 100 : ℝ) ≤ ‖a1‖ := by
    have h1 : (99 / 100 : ℝ) ^ 2 ≤ ‖a1‖ ^ 2 := by nlinarith only [ha1_sq.1, hη0, hη]
    exact le_of_sq_le_sq h1 (norm_nonneg a1)
  have ha1_ne : a1 ≠ 0 := by intro h0; rw [h0, norm_zero] at ha1_lo; linarith
  let D : ℝ := a1.re * a2.im - a1.im * a2.re
  have hD_sq : 1 - 2 * η ^ 2 ≤ D ^ 2 := by
    have hlag : (a1.re * a2.re + a1.im * a2.im) ^ 2 + D ^ 2 = ‖a1‖ ^ 2 * ‖a2‖ ^ 2 := by
      have hn1 : ‖a1‖ ^ 2 = a1.re ^ 2 + a1.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have hn2 : ‖a2‖ ^ 2 = a2.re ^ 2 + a2.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [hn1, hn2]; dsimp [D]; ring
    have hdot_le : (a1.re * a2.re + a1.im * a2.im) ^ 2 ≤ η ^ 4 := by
      have h1 : a1.re * a2.re + a1.im * a2.im = -(e1 2 * e2 2) := by
        dsimp [a1, a2]; linarith only [h12]
      rw [h1, neg_sq, mul_pow, he_coord2.1, he_coord2.2.1]
      nlinarith only [hη_sq, sq_nonneg (T ![0, 0, 1] 0), sq_nonneg (T ![0, 0, 1] 1),
        sq_nonneg (T ![0, 0, 1] 0 ^ 2 - T ![0, 0, 1] 1 ^ 2)]
    have hprod : (1 - η ^ 2) ^ 2 ≤ ‖a1‖ ^ 2 * ‖a2‖ ^ 2 := by
      have hnn : 0 ≤ 1 - η ^ 2 := by nlinarith only [hη0, hη]
      nlinarith only [ha1_sq.1, ha2_sq.1, hnn]
    nlinarith only [hlag, hdot_le, hprod]
  have hD_abs : 1 - 2 * η ^ 2 ≤ |D| := by
    have h1 : (1 - 2 * η ^ 2) ^ 2 ≤ |D| ^ 2 := by
      rw [sq_abs]
      have hη2_le : η ^ 2 ≤ 1 / 4 := by nlinarith only [hη0, hη]
      nlinarith only [hD_sq, hη2_le, sq_nonneg η]
    exact le_of_sq_le_sq h1 (abs_nonneg D)
  let s_det : ℝ := if 0 < D then 1 else -1
  have hs_det_mul : s_det * D = |D| := by
    dsimp [s_det]
    split_ifs with hpos
    · rw [one_mul, abs_of_pos hpos]
    · have hle : D ≤ 0 := not_lt.mp hpos
      rw [neg_one_mul, abs_of_nonpos hle]
  let b2 : ℂ := (s_det : ℂ) * I * a1
  have ha2_b2_norm : ‖a2 - b2‖ ≤ 2 * η := by
    have hsq : ‖a2 - b2‖ ^ 2 = ‖a2‖ ^ 2 + ‖a1‖ ^ 2 - 2 * (s_det * D) := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
        Complex.normSq_apply, Complex.normSq_apply]
      have hs2 : s_det ^ 2 = 1 := by dsimp [s_det]; split_ifs <;> norm_num
      simp only [sub_re, sub_im, b2, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im,
        mul_zero, mul_one, zero_mul, sub_zero, zero_sub, add_zero, zero_add]
      dsimp [D]
      nlinarith only [hs2]
    have hle : ‖a2 - b2‖ ^ 2 ≤ (2 * η) ^ 2 := by
      rw [hsq, hs_det_mul]
      nlinarith only [ha1_sq.2, ha2_sq.2, hD_abs]
    exact le_of_sq_le_sq hle (by positivity)
  let P_fn : ℂ → ℂ := fun w => spatialGraphProjection 0 1 (X (Ψ_w w))
  let v₀ : ℂ → ℂ := fun w => a1 * Complex.exp (if 0 < D then w else starRingEnd ℂ w)
  have hP_decomp : ∀ w ∈ Ω,
      P_fn w = ((Complex.exp w).re : ℂ) * a1 + ((Complex.exp w).im : ℂ) * a2 + (u_w w : ℂ) * a3 := by
    intro w hw
    have hX : X (Ψ_w w) = T.symm (logarithmicGraph u_w w) := by
      have := congrArg T.symm (mg_w.graph w hw); simpa using this
    have hvec : logarithmicGraph u_w w =
        (Complex.exp w).re • ![1, 0, 0] + (Complex.exp w).im • ![0, 1, 0] + u_w w • ![0, 0, 1] := by
      ext i; fin_cases i <;> simp [logarithmicGraph]
    have hTsymm : T.symm (logarithmicGraph u_w w) =
        (Complex.exp w).re • e1 + (Complex.exp w).im • e2 + u_w w • e3 := by
      rw [hvec, map_add, map_add, map_smul, map_smul, map_smul]
    dsimp only [P_fn]; rw [hX, hTsymm]
    apply Complex.ext <;> simp [spatialGraphProjection, a1, a2, a3]
  have hv₀_decomp : ∀ w : ℂ,
      v₀ w = ((Complex.exp w).re : ℂ) * a1 + ((Complex.exp w).im : ℂ) * b2 := by
    intro w
    dsimp only [v₀, b2, s_det]
    split_ifs with hpos
    · have h1 : Complex.exp w = ((Complex.exp w).re : ℂ) + ((Complex.exp w).im : ℂ) * I :=
        (Complex.re_add_im _).symm
      conv_lhs => rw [h1]
      push_cast; ring
    · have h1 : Complex.exp (starRingEnd ℂ w) = ((Complex.exp w).re : ℂ) - ((Complex.exp w).im : ℂ) * I := by
        rw [Complex.exp_conj]; apply Complex.ext <;> simp
      rw [h1]; push_cast; ring
  have hv₀_norm : ∀ w : ℂ, ‖v₀ w‖ = ‖a1‖ * Real.exp w.re := fun w => by
    dsimp only [v₀]; rw [norm_mul, Complex.norm_exp]
    split_ifs <;> simp
  have hv₀_ne : ∀ w : ℂ, v₀ w ≠ 0 := fun w h0 => by
    have h := hv₀_norm w; rw [h0, norm_zero] at h
    have : 0 < ‖a1‖ * Real.exp w.re := mul_pos (by linarith) (Real.exp_pos w.re)
    linarith
  have hratio_close : ∀ w ∈ Ω, ‖P_fn w / v₀ w - 1‖ ≤ 1 / 100 := by
    intro w hw
    have hdiff : P_fn w - v₀ w = ((Complex.exp w).im : ℂ) * (a2 - b2) + (u_w w : ℂ) * a3 := by
      rw [hP_decomp w hw, hv₀_decomp w]; ring
    have him_le : |(Complex.exp w).im| ≤ Real.exp w.re := by
      rw [← Complex.norm_exp]; exact Complex.abs_im_le_norm _
    have hnum : ‖P_fn w - v₀ w‖ ≤ 6 * η * Real.exp w.re := by
      rw [hdiff]
      calc ‖((Complex.exp w).im : ℂ) * (a2 - b2) + (u_w w : ℂ) * a3‖
          ≤ ‖((Complex.exp w).im : ℂ) * (a2 - b2)‖ + ‖(u_w w : ℂ) * a3‖ := norm_add_le _ _
        _ = |(Complex.exp w).im| * ‖a2 - b2‖ + |u_w w| * ‖a3‖ := by
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ Real.exp w.re * (2 * η) + (4 * Real.exp w.re) * η :=
            add_le_add (mul_le_mul him_le ha2_b2_norm (norm_nonneg _) (Real.exp_pos w.re).le)
              (mul_le_mul (hheight w hw) ha3_norm (norm_nonneg _) (by positivity))
        _ = 6 * η * Real.exp w.re := by ring
    have hdiv_eq : P_fn w / v₀ w - 1 = (P_fn w - v₀ w) / v₀ w := by
      rw [sub_div, div_self (hv₀_ne w)]
    rw [hdiv_eq, norm_div, hv₀_norm w, div_le_iff₀ (mul_pos (by linarith) (Real.exp_pos w.re))]
    have h1 : 6 * η * Real.exp w.re ≤ (1 / 100 : ℝ) * ((99 / 100 : ℝ) * Real.exp w.re) := by
      nlinarith only [hη0, hη, Real.exp_pos w.re]
    have h2 : (1 / 100 : ℝ) * ((99 / 100 : ℝ) * Real.exp w.re) ≤ (1 / 100 : ℝ) * (‖a1‖ * Real.exp w.re) := by
      nlinarith only [ha1_lo, Real.exp_pos w.re]
    linarith only [hnum, h1, h2]
  have hratio_slit : ∀ w ∈ Ω, P_fn w / v₀ w ∈ Complex.slitPlane := fun w hw => by
    rw [Complex.mem_slitPlane_iff]; left
    have hre := (abs_le.mp ((Complex.abs_re_le_norm _).trans (hratio_close w hw))).1
    simp only [sub_re, one_re] at hre; linarith
  let L_raw : ℂ → ℂ := fun w =>
    Complex.log (P_fn w / v₀ w) + (if 0 < D then w else starRingEnd ℂ w) + Complex.log a1
  have hLraw_exp : ∀ w ∈ Ω, Complex.exp (L_raw w) = P_fn w := fun w hw => by
    have hne : P_fn w / v₀ w ≠ 0 := Complex.slitPlane_ne_zero (hratio_slit w hw)
    dsimp only [L_raw]
    rw [Complex.exp_add, Complex.exp_add, Complex.exp_log hne, Complex.exp_log ha1_ne]
    dsimp only [v₀]
    have hmul_ne : a1 * Complex.exp (if 0 < D then w else starRingEnd ℂ w) ≠ 0 := hv₀_ne w
    field_simp [hmul_ne]
  have h0_eq : Complex.exp w_g0 = Complex.exp (L_raw w₀) := hstart.trans (hLraw_exp w₀ hw₀).symm
  obtain ⟨k_sh, hk_sh⟩ := Complex.exp_eq_exp_iff_exists_int.mp h0_eq
  let L : ℂ → ℂ := fun w => L_raw w + (k_sh : ℂ) * (2 * Real.pi * I)
  have hP_cont : ContinuousOn P_fn Ω := fun w hw => by
    have h1 : P_fn =ᶠ[𝓝 w] fun z => ((Complex.exp z).re : ℂ) * a1 +
        ((Complex.exp z).im : ℂ) * a2 + (u_w z : ℂ) * a3 := by
      filter_upwards [(isOpen_almostFlatLogRegion ρ₁ ρ₂ α_w 2).mem_nhds hw] with z hz
      exact hP_decomp z hz
    have hcont_rhs : ContinuousAt (fun z : ℂ => ((Complex.exp z).re : ℂ) * a1 +
        ((Complex.exp z).im : ℂ) * a2 + (u_w z : ℂ) * a3) w :=
      (((Complex.continuous_ofReal.comp (Complex.continuous_re.comp Complex.continuous_exp)).mul
          continuous_const).add
        ((Complex.continuous_ofReal.comp (Complex.continuous_im.comp Complex.continuous_exp)).mul
          continuous_const)).continuousAt.add
        ((Complex.continuous_ofReal.continuousAt.comp (mg_w.smooth w hw).continuousAt).mul
          continuousAt_const)
    exact (hcont_rhs.congr h1.symm).continuousWithinAt
  have hv₀_cont : Continuous v₀ := by
    dsimp only [v₀]
    split_ifs
    · exact continuous_const.mul Complex.continuous_exp
    · exact continuous_const.mul (Complex.continuous_exp.comp Complex.continuous_conj)
  refine ⟨L, ?_, ?_, ?_, ?_, ?_⟩
  · -- ContinuousOn L Ω
    intro w hw
    have hdiv_cont : ContinuousWithinAt (fun z => P_fn z / v₀ z) Ω w :=
      (hP_cont w hw).div hv₀_cont.continuousAt.continuousWithinAt (hv₀_ne w)
    have hclog : ContinuousAt Complex.log (P_fn w / v₀ w) :=
      ((analyticAt_id (𝕜 := ℂ) (z := P_fn w / v₀ w)).clog (hratio_slit w hw)).continuousAt
    have hlog_cont : ContinuousWithinAt (fun z => Complex.log (P_fn z / v₀ z)) Ω w :=
      hclog.comp_continuousWithinAt (f := fun z => P_fn z / v₀ z) hdiv_cont
    have hlin_cont : Continuous (fun z : ℂ => if 0 < D then z else starRingEnd ℂ z) := by
      split_ifs
      · exact continuous_id
      · exact Complex.continuous_conj
    exact (((hlog_cont.add hlin_cont.continuousAt.continuousWithinAt).add continuousWithinAt_const).add
      continuousWithinAt_const)
  · -- L w₀ = w_g0
    exact hk_sh.symm
  · -- exp (L w) = P_fn w
    intro w hw
    dsimp only [L]
    rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, hLraw_exp w hw]
  · -- norm bounds: `Real.exp (L w).re = ‖P_fn w‖ ∈ [(9/10) exp w.re, (11/10) exp w.re]`
    intro w hw
    have hnorm_eq : Real.exp (L w).re = ‖P_fn w‖ := by
      rw [← Complex.norm_exp, show Complex.exp (L w) = P_fn w by
        dsimp only [L]; rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, hLraw_exp w hw]]
    rw [hnorm_eq]
    have hratio_norm := hratio_close w hw
    have h1 := norm_sub_norm_le (P_fn w / v₀ w) 1
    have h2 := norm_sub_norm_le 1 (P_fn w / v₀ w)
    rw [norm_one] at h1 h2
    rw [norm_sub_rev] at h2
    have hr_lo : (99 / 100 : ℝ) ≤ ‖P_fn w / v₀ w‖ := by linarith
    have hr_hi : ‖P_fn w / v₀ w‖ ≤ (101 / 100 : ℝ) := by linarith
    rw [norm_div, hv₀_norm w] at hr_lo hr_hi
    have hpos : 0 < ‖a1‖ * Real.exp w.re := mul_pos (by linarith) (Real.exp_pos w.re)
    have ha1_le1 : ‖a1‖ ≤ 1 := le_of_sq_le_sq (by simpa using ha1_sq.2) zero_le_one
    rw [le_div_iff₀ hpos] at hr_lo
    rw [div_le_iff₀ hpos] at hr_hi
    exact ⟨by nlinarith only [hr_lo, ha1_lo, Real.exp_pos w.re],
      by nlinarith only [hr_hi, ha1_le1, Real.exp_pos w.re]⟩
  · -- angular variation `|(L w).im - w_g0.im| ≤ 5 π`
    intro w hw
    have him_eq : (L w).im - w_g0.im =
        (Complex.arg (P_fn w / v₀ w) - Complex.arg (P_fn w₀ / v₀ w₀)) +
        ((if 0 < D then w else starRingEnd ℂ w).im - (if 0 < D then w₀ else starRingEnd ℂ w₀).im) := by
      rw [← show L w₀ = w_g0 from hk_sh.symm]
      dsimp only [L, L_raw]
      simp only [add_im, Complex.log_im]
      ring
    have harg_w : |Complex.arg (P_fn w / v₀ w)| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by
        have hre := (abs_le.mp ((Complex.abs_re_le_norm _).trans (hratio_close w hw))).1
        simp only [sub_re, one_re] at hre; linarith))
    have harg_w0 : |Complex.arg (P_fn w₀ / v₀ w₀)| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by
        have hre := (abs_le.mp ((Complex.abs_re_le_norm _).trans (hratio_close w₀ hw₀))).1
        simp only [sub_re, one_re] at hre; linarith))
    have hw_im_diff : |w.im - w₀.im| ≤ 4 * Real.pi := by
      have h1 := hw.2.2.1; have h2 := hw.2.2.2; have h3 := hw₀.2.2.1; have h4 := hw₀.2.2.2
      norm_num at h2 h4
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hconj_diff : |(if 0 < D then w else starRingEnd ℂ w).im -
        (if 0 < D then w₀ else starRingEnd ℂ w₀).im| ≤ 4 * Real.pi := by
      split_ifs
      · exact hw_im_diff
      · simp only [conj_im, sub_neg_eq_add]
        rw [show -w.im + w₀.im = -(w.im - w₀.im) by ring, abs_neg]
        exact hw_im_diff
    rw [him_eq]
    have htri := abs_add_le (Complex.arg (P_fn w / v₀ w) - Complex.arg (P_fn w₀ / v₀ w₀))
      ((if 0 < D then w else starRingEnd ℂ w).im - (if 0 < D then w₀ else starRingEnd ℂ w₀).im)
    have htri2 := abs_sub (Complex.arg (P_fn w / v₀ w)) (Complex.arg (P_fn w₀ / v₀ w₀))
    linarith [htri, htri2, harg_w, harg_w0, hconj_diff]

/-! ## 3. Convexity of `almostFlatLogRegion` -/

theorem cm1_almostFlatLogRegion_convex (r₁ r₂ α : ℝ) (N : ℕ) :
    Convex ℝ (almostFlatLogRegion r₁ r₂ α N) := by
  intro x hx y hy a b ha hb hab
  have hre : (a • x + b • y).re = a * x.re + b * y.re := by simp
  have him : (a • x + b • y).im = a * x.im + b * y.im := by simp
  have hlt : ∀ {c₀ u v : ℝ}, c₀ < u → c₀ < v → c₀ < a * u + b * v := fun {c₀ u v} hu hv => by
    by_cases ha0 : a = 0
    · subst ha0
      have hb1 : b = 1 := by linarith
      rw [hb1]; linarith
    · have := mul_lt_mul_of_pos_left hu (lt_of_le_of_ne ha (Ne.symm ha0))
      have := mul_le_mul_of_nonneg_left hv.le hb
      nlinarith only [‹a * c₀ < a * u›, ‹b * c₀ ≤ b * v›, show a * c₀ + b * c₀ = c₀ by linear_combination c₀ * hab]
  have hgt : ∀ {c₀ u v : ℝ}, u < c₀ → v < c₀ → a * u + b * v < c₀ := fun {c₀ u v} hu hv => by
    by_cases ha0 : a = 0
    · subst ha0
      have hb1 : b = 1 := by linarith
      rw [hb1]; linarith
    · have := mul_lt_mul_of_pos_left hu (lt_of_le_of_ne ha (Ne.symm ha0))
      have := mul_le_mul_of_nonneg_left hv.le hb
      nlinarith only [‹a * u < a * c₀›, ‹b * v ≤ b * c₀›, show a * c₀ + b * c₀ = c₀ by linear_combination c₀ * hab]
  exact ⟨by rw [hre]; exact hlt hx.1 hy.1, by rw [hre]; exact hgt hx.2.1 hy.2.1,
    by rw [him]; exact hlt hx.2.2.1 hy.2.2.1, by rw [him]; exact hgt hx.2.2.2 hy.2.2.2⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm1_lift_eqOn_of_preconnected_log
#print axioms TwoAxisHelicoid.cm1_tilted_wall_global_log_lift
#print axioms TwoAxisHelicoid.cm1_almostFlatLogRegion_convex
