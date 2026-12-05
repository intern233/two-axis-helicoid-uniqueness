import TwoAxisHelicoid.TwoAxisQuadraticDecayDichotomy
import TwoAxisHelicoid.PaperRawBlowdownAxisSelection
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Filter Topology
open scoped RealInnerProductSpace Manifold ContDiff
/-- Compactness detects failure of curvature decay over any prescribed closed set of physical directions. -/
theorem closed_directions_have_uniform_decay_or_a_raw_unit_singularity (s : PaperSurface) (K : Set E3) (closed : IsClosed K) :
    (∃ C > 0, ∃ R₀ > 0, ∀ q : s.carrier,
      R₀ ≤ ‖coordinateToEuclidean (s.position q)‖ →
      (‖coordinateToEuclidean (s.position q)‖)⁻¹ • coordinateToEuclidean (s.position q) ∈ K →
        ‖coordinateToEuclidean (s.position q)‖ * surfaceCurvatureScale s.position q ≤ C) ∨
    (∃ (a : ℕ → ℝ) (S L : Set E3) (l : Ultrafilter ℕ),
      (∀ n, 0 < a n) ∧ Tendsto a atTop (𝓝 0) ∧ IsClosed S ∧ IsClosed L ∧
      (0 : E3) ∈ S ∧ S ⊆ L ∧ (l : Filter ℕ) ≤ atTop ∧
      (∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ B : ℝ, ∀ᶠ n in atTop, ∃ q : s.carrier,
        a n • coordinateToEuclidean (s.position q) ∈ V ∧
          B < surfaceCurvatureScale (fun w => a n • s.position w) q) ∧
      (∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
        a n • coordinateToEuclidean (s.position q) ∈ V →
          surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B) ∧
      (∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
        a n • coordinateToEuclidean (s.position q) ∈ V) ∧
      (∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
        a n • coordinateToEuclidean (s.position q) ∉ V) ∧
      Nonempty (BlowdownRegularAtlas s a l S L) ∧
      (∃ x₀ ∈ S, x₀ ∈ K ∧ ‖x₀‖ = 1)) := by
  by_cases hquad : ∃ C > 0, ∃ R₀ > 0, ∀ q : s.carrier,
      R₀ ≤ ‖coordinateToEuclidean (s.position q)‖ →
      (‖coordinateToEuclidean (s.position q)‖)⁻¹ • coordinateToEuclidean (s.position q) ∈ K →
        ‖coordinateToEuclidean (s.position q)‖ * surfaceCurvatureScale s.position q ≤ C
  · exact Or.inl hquad
  · right
    push Not at hquad
    have hex : ∀ n : ℕ, ∃ q : s.carrier,
        ((n : ℝ) + 1) ≤ ‖coordinateToEuclidean (s.position q)‖ ∧
        (‖coordinateToEuclidean (s.position q)‖)⁻¹ • coordinateToEuclidean (s.position q) ∈ K ∧
        ((n : ℝ) + 1) < ‖coordinateToEuclidean (s.position q)‖ * surfaceCurvatureScale s.position q :=
      fun n => hquad ((n : ℝ) + 1) (by positivity) ((n : ℝ) + 1) (by positivity)
    choose q hq_rad hq_dir hq_curv using hex
    let a₀ : ℕ → ℝ := fun n => (‖coordinateToEuclidean (s.position (q n))‖)⁻¹
    have ha₀_pos : ∀ n, 0 < a₀ n := fun n => inv_pos.mpr (lt_of_lt_of_le (by positivity) (hq_rad n))
    have ha₀_shrink : Tendsto a₀ atTop (𝓝 0) := by
      refine squeeze_zero (fun n => (ha₀_pos n).le) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
      dsimp only [a₀]
      rw [one_div]
      exact inv_anti₀ (by positivity) (hq_rad n)
    obtain ⟨φ, S, L, l, hmono, hclosedS, hclosedL, h0S, hSL, hfiner,
      hblowup, hregular, hhits, houtside, hA, _⟩ :=
      paper_raw_blowdown_regular_atlas s a₀ ha₀_pos ha₀_shrink
    let y : ℕ → E3 := fun n => a₀ (φ n) • coordinateToEuclidean (s.position (q (φ n)))
    have hy_sphere : ∀ n, y n ∈ sphere (0 : E3) 1 := fun n => by
      rw [mem_sphere_zero_iff_norm]
      dsimp only [y, a₀]
      have hr_pos : 0 < ‖coordinateToEuclidean (s.position (q (φ n)))‖ :=
        lt_of_lt_of_le (by positivity) (hq_rad (φ n))
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos), inv_mul_cancel₀ hr_pos.ne']
    obtain ⟨x₀, hx₀_sph, ψ, hψ_mono, hψ_lim⟩ :=
      (isCompact_sphere (0 : E3) 1).tendsto_subseq hy_sphere
    have hx₀_S : x₀ ∈ S := by
      by_contra hx₀_notS
      obtain ⟨V, hV_nhds, B, hB_ev⟩ := hregular x₀ hx₀_notS
      have hphi_large : ∀ᶠ k in atTop, B < ((φ (ψ k) : ℝ) + 1) := by
        obtain ⟨N, hN⟩ := exists_nat_gt B
        refine Filter.eventually_atTop.mpr ⟨N, fun k hk => ?_⟩
        have hle : (N : ℝ) ≤ (φ (ψ k) : ℝ) := by
          exact_mod_cast hk.trans ((hψ_mono.id_le k).trans (hmono.id_le (ψ k)))
        linarith
      have hB_ev' : ∀ᶠ k in atTop,
          ∀ p : s.carrier, a₀ (φ (ψ k)) • coordinateToEuclidean (s.position p) ∈ V →
            surfaceCurvatureScale (fun w => a₀ (φ (ψ k)) • s.position w) p ≤ B :=
        hψ_mono.tendsto_atTop.eventually hB_ev
      have hy_ev : ∀ᶠ k in atTop, y (ψ k) ∈ V := hψ_lim.eventually hV_nhds
      obtain ⟨k, hyV, hBk, hφB⟩ := (hy_ev.and (hB_ev'.and hphi_large)).exists
      have hleB : surfaceCurvatureScale (fun w => a₀ (φ (ψ k)) • s.position w) (q (φ (ψ k))) ≤ B :=
        hBk (q (φ (ψ k))) hyV
      rw [surface_curvature_under_raw_dilation s (ha₀_pos (φ (ψ k))) (q (φ (ψ k)))] at hleB
      dsimp only [a₀] at hleB
      rw [div_inv_eq_mul, mul_comm] at hleB
      linarith [hq_curv (φ (ψ k))]
    refine ⟨a₀ ∘ φ, S, L, l, fun n => ha₀_pos (φ n), ha₀_shrink.comp hmono.tendsto_atTop,
      hclosedS, hclosedL, h0S, hSL, hfiner, hblowup, hregular, hhits, houtside, hA,
      x₀, hx₀_S, closed.mem_of_tendsto hψ_lim (Eventually.of_forall (fun k => hq_dir (φ (ψ k)))), mem_sphere_zero_iff_norm.mp hx₀_sph⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.closed_directions_have_uniform_decay_or_a_raw_unit_singularity
