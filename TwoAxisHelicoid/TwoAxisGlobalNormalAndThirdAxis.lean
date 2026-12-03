import TwoAxisHelicoid.PaperRawThirdAxisCurvature
import TwoAxisHelicoid.PaperOriginalRawEndComplexCoordinates

/-!
# Global Continuous Unit Normal & Unconditional Blowdown Third-Axis Regularity

Strict-memory (`-M16384`) standalone Track A2 module exporting (pure `[propext, Classical.choice, Quot.sound]`):
1. `paper_surface_exists_continuous_unit_normal`:
   every `PaperSurface` admits a global continuous Euclidean unit normal field `N : s.carrier → E3`
   orthogonal to every original chart tangent vector.
2. `paper_blowdown_third_axis_regular`:
   every blowdown of a normalized two-axis `PaperSurface` avoids `x2Axis \ {0}` in its singular set `S`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

namespace TwoAxisHelicoid.Paper
open TwoAxisHelicoid
open Complex Set Function Metric Filter Topology Module InnerProductSpace Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace

local notation "E3" => SurfaceEuclideanSpace

/-! ### Part 1: Global Continuous Unit Normal & Third-Axis Blowdown Regularity -/

/-- Every `PaperSurface` admits a global continuous Euclidean unit normal field `N : s.carrier → E3`
orthogonal to every original chart tangent vector. -/
theorem paper_surface_exists_continuous_unit_normal (s : PaperSurface) :
    ∃ N : s.carrier → E3,
      Continuous N ∧
      (∀ q : s.carrier, ‖N q‖ = 1) ∧
      (∀ q : s.carrier, ∀ v : ℂ,
        ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0) := by
  let origChart : s.carrier → OpenPartialHomeomorph s.carrier ℂ := fun q => chartAt ℂ q
  have horig_src : ∀ q, q ∈ (origChart q).source := fun q => mem_chart_source ℂ q
  have horig_reg : ∀ q, RegularImmersionChart s.position (origChart q) := fun q => s.regular_charts q
  obtain ⟨_, S_cs, _, N_raw, hN_cont, hN_dot, hN_formula, hN_harm, _⟩ :=
    s.raw_oriented_end_single_valued_complex_coordinates
  refine ⟨fun q => coordinateToEuclidean (N_raw q),
    coordinateToEuclidean.continuous.comp hN_cont, ?_, ?_⟩
  · intro q
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← real_inner_self_eq_norm_sq, inner_eq_dot]
    simpa [coordinateToEuclidean] using hN_dot q
  · intro q v
    let e_orig : OpenPartialHomeomorph s.carrier ℂ := origChart q
    let e_harm : OpenPartialHomeomorph s.carrier ℂ := S_cs.chartAt q
    have hq_orig : q ∈ e_orig.source := horig_src q
    have hq_harm : q ∈ e_harm.source := S_cs.mem_chart_source q
    have he_harm_mem : e_harm ∈ S_cs.atlas := S_cs.chart_mem_atlas q
    have hreg_orig : RegularImmersionChart s.position e_orig := horig_reg q
    have hharm_chart : HarmonicImmersionChart s.position e_harm := hN_harm e_harm he_harm_mem
    have hreg_harm : RegularImmersionChart s.position e_harm := fun z hz =>
      ⟨contDiffAt_pi.mpr fun j => (_root_.HarmonicAt.analyticAt ((hharm_chart z hz).1 j)).contDiffAt,
       (hharm_chart z hz).2.2⟩
    let k := e_orig.symm.trans e_harm
    let z₀ : ℂ := e_orig q
    have hz₀_src : z₀ ∈ k.source :=
      ⟨e_orig.map_source hq_orig, by change e_orig.symm (e_orig q) ∈ e_harm.source; rwa [e_orig.left_inv hq_orig]⟩
    have hkz₀ : k z₀ = e_harm q := congrArg e_harm (e_orig.left_inv hq_orig)
    have hgerm : (s.position ∘ e_orig.symm) =ᶠ[𝓝 z₀] (s.position ∘ e_harm.symm) ∘ k := by
      filter_upwards [k.open_source.mem_nhds hz₀_src] with w hw
      exact congrArg s.position (e_harm.left_inv hw.2).symm
    have hdk : DifferentiableAt ℝ k z₀ :=
      (regularImmersionChart_transition hreg_orig hreg_harm hz₀_src).differentiableAt (by simp)
    have hdh : DifferentiableAt ℝ (s.position ∘ e_harm.symm) (k z₀) := by
      rw [hkz₀]
      exact (hreg_harm (e_harm q) (e_harm.map_source hq_harm)).1.differentiableAt (by simp)
    have hchain : HasFDerivAt ((s.position ∘ e_harm.symm) ∘ k)
        ((fderiv ℝ (s.position ∘ e_harm.symm) (k z₀)).comp (fderiv ℝ k z₀)) z₀ :=
      hdh.hasFDerivAt.comp z₀ hdk.hasFDerivAt
    have hfd_eq : fderiv ℝ (s.position ∘ e_orig.symm) z₀ =
        (fderiv ℝ (s.position ∘ e_harm.symm) (e_harm q)).comp (fderiv ℝ k z₀) := by
      rw [← hkz₀]
      exact (hchain.congr_of_eventuallyEq hgerm).fderiv
    let w : ℂ := fderiv ℝ k z₀ v
    have hN_eq : N_raw q = harmonicChartNormal (s.position ∘ e_harm.symm) (e_harm q) := by
      have h1 := hN_formula e_harm he_harm_mem (e_harm q) (e_harm.map_source hq_harm)
      rwa [e_harm.left_inv hq_harm] at h1
    have hdata := hharm_chart (e_harm q) (e_harm.map_source hq_harm)
    have hnd := harmonicChartNormal_data
      (analyticAt_pi_iff.mpr fun j => _root_.HarmonicAt.analyticAt (hdata.1 j)) hdata.2.1 hdata.2.2
    have hN_dot1 : N_raw q ⬝ᵥ fderiv ℝ (s.position ∘ e_harm.symm) (e_harm q) 1 = 0 := by
      rw [hN_eq]; exact hnd.2.2.2.2.2.2.1
    have hN_dotI : N_raw q ⬝ᵥ fderiv ℝ (s.position ∘ e_harm.symm) (e_harm q) I = 0 := by
      rw [hN_eq]; exact hnd.2.2.2.2.2.2.2
    have hw_decomp : w = w.re • (1 : ℂ) + w.im • I := by
      apply Complex.ext <;> simp
    have hvec_eq : fderiv ℝ (s.position ∘ e_orig.symm) z₀ v =
        w.re • fderiv ℝ (s.position ∘ e_harm.symm) (e_harm q) 1 +
        w.im • fderiv ℝ (s.position ∘ e_harm.symm) (e_harm q) I := by
      calc fderiv ℝ (s.position ∘ e_orig.symm) z₀ v
          = fderiv ℝ (s.position ∘ e_harm.symm) (e_harm q) w :=
              congrArg (fun L : ℂ →L[ℝ] (Fin 3 → ℝ) => L v) hfd_eq
        _ = fderiv ℝ (s.position ∘ e_harm.symm) (e_harm q) (w.re • (1 : ℂ) + w.im • I) :=
              congrArg (fderiv ℝ (s.position ∘ e_harm.symm) (e_harm q)) hw_decomp
        _ = w.re • fderiv ℝ (s.position ∘ e_harm.symm) (e_harm q) 1 +
              w.im • fderiv ℝ (s.position ∘ e_harm.symm) (e_harm q) I := by
              rw [map_add, map_smul, map_smul]
    dsimp only
    rw [inner_eq_dot, dotProduct_comm]
    have hof (u : Fin 3 → ℝ) : (coordinateToEuclidean u).ofLp = u := rfl
    rw [hof, hof]
    change N_raw q ⬝ᵥ fderiv ℝ (s.position ∘ e_orig.symm) z₀ v = 0
    rw [hvec_eq, dotProduct_add, dotProduct_smul, dotProduct_smul, hN_dot1, hN_dotI]
    simp

/-- Every blowdown of a normalized two-axis `PaperSurface` avoids `x2Axis \ {0}` in its
curvature singular set `S` (direct scaling corollary of `PaperRawThirdAxisCurvature`). -/
theorem paper_blowdown_third_axis_regular (s : PaperSurface)
    (horizontal : ∀ t : ℝ, (![t, 0, 0] : Fin 3 → ℝ) ∈ range s.position)
    (vertical : ∀ t : ℝ, (![0, 0, t] : Fin 3 → ℝ) ∈ range s.position)
    {a : ℕ → ℝ} (hpos : ∀ n, 0 < a n) (shrinks : Tendsto a atTop (𝓝 0))
    {S : Set E3}
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ B : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        B < surfaceCurvatureScale (fun q => a n • s.position q) p) :
    ∀ t : ℝ, t ≠ 0 → coordinateToEuclidean ![0, t, 0] ∉ S := by
  obtain ⟨D, C, k, hD_pos, hC_gt1, hk_pos, hest⟩ :=
    raw_third_axis_near_center_curvature s horizontal vertical
  have hC_pos : 0 < C := lt_trans zero_lt_one hC_gt1
  intro t ht htS
  have ht_pos : 0 < |t| := abs_pos.mpr ht
  let r_ball : ℝ := k * |t| / (2 * C)
  have hr_pos : 0 < r_ball := by dsimp [r_ball]; positivity
  have hsmall_ev : ∀ᶠ n in atTop, a n < |t| / (2 * D) :=
    shrinks.eventually (eventually_lt_nhds (by positivity))
  have hbl_ev := blowup (coordinateToEuclidean ![0, t, 0]) htS
    (ball (coordinateToEuclidean ![0, t, 0]) r_ball) (ball_mem_nhds _ hr_pos) (2 * C / |t|)
  obtain ⟨n, han_lt, p, hp_ball, hp_hi⟩ := (hsmall_ev.and hbl_ev).exists
  have han_pos : 0 < a n := hpos n
  let t₀ : ℝ := t / a n
  let r₀ : ℝ := |t| / (2 * C * a n)
  have hr₀_pos : 0 < r₀ := by dsimp [r₀]; positivity
  have ht₀_abs : |t₀| = |t| / a n := by
    dsimp [t₀]; rw [abs_div, abs_of_pos han_pos]
  have hfar : D + C * r₀ ≤ |t₀| := by
    rw [ht₀_abs]
    have hD_le : D < |t| / (2 * a n) := by
      have h1 := (lt_div_iff₀ (show (0 : ℝ) < 2 * D by positivity)).mp han_lt
      rw [lt_div_iff₀ (show (0 : ℝ) < 2 * a n by positivity)]
      linarith
    have hCr : C * r₀ = |t| / (2 * a n) := by
      dsimp [r₀]; field_simp [hC_pos.ne', han_pos.ne']
    have hhalf : |t| / (2 * a n) + |t| / (2 * a n) = |t| / a n := by ring
    linarith
  have hdist_orig : dist (coordinateToEuclidean (s.position p)) (coordinateToEuclidean ![0, t₀, 0]) < k * r₀ := by
    have hscale : a n • coordinateToEuclidean ![0, t₀, 0] = coordinateToEuclidean ![0, t, 0] := by
      apply PiLp.ext; intro j
      fin_cases j
      · change a n * 0 = 0; ring
      · change a n * (t / a n) = t; field_simp [han_pos.ne']
      · change a n * 0 = 0; ring
    have hdist_eq : dist (a n • coordinateToEuclidean (s.position p)) (coordinateToEuclidean ![0, t, 0]) =
        a n * dist (coordinateToEuclidean (s.position p)) (coordinateToEuclidean ![0, t₀, 0]) := by
      rw [← hscale, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos han_pos, dist_eq_norm]
    have h1 : a n * dist (coordinateToEuclidean (s.position p)) (coordinateToEuclidean ![0, t₀, 0]) < r_ball := by
      rw [← hdist_eq]; exact mem_ball.mp hp_ball
    have h2 : a n * (k * r₀) = r_ball := by
      dsimp [r₀, r_ball]; field_simp [hC_pos.ne', han_pos.ne']
    rw [← h2] at h1
    exact lt_of_mul_lt_mul_left h1 han_pos.le
  have hcurv_orig : surfaceCurvatureScale s.position p ≤ r₀⁻¹ :=
    hest t₀ r₀ hr₀_pos hfar p hdist_orig
  have hcurv_dil : surfaceCurvatureScale (fun q => a n • s.position q) p ≤ 2 * C / |t| := by
    have hscale : surfaceCurvatureScale (fun q => a n • s.position q) p =
        (a n)⁻¹ * surfaceCurvatureScale s.position p := by
      have hfun : (fun q => a n • s.position q) = fun q => a n • (s.position q - 0) := by
        funext q; simp
      have hmem : (chartAt ℂ p) p ∈ (chartAt ℂ p).target :=
        (chartAt ℂ p).map_source (mem_chart_source ℂ p)
      have h1 := minimal_chart_curvature_scale_positive_dilation (s.regular_charts p) hmem
        (s.minimal p) han_pos 0
      simpa only [surfaceCurvatureScale, hfun, div_eq_inv_mul] using h1
    rw [hscale]
    have h1 := mul_le_mul_of_nonneg_left hcurv_orig (inv_nonneg.mpr han_pos.le)
    have h2 : (a n)⁻¹ * r₀⁻¹ = 2 * C / |t| := by
      dsimp [r₀]; field_simp [hC_pos.ne', han_pos.ne', ht_pos.ne']
    linarith
  exact hp_hi.not_ge hcurv_dil

end TwoAxisHelicoid.Paper
