import TwoAxisHelicoid.SurfaceHarmonicSandwich
import TwoAxisHelicoid.PerronGreenPotential
import Mathlib.Analysis.Complex.Schwarz

/-! Perron Green function dichotomy (hyperbolic vs parabolic) on arbitrary connected,
noncompact, Hausdorff complex-analytic Riemann surfaces `IsManifold 𝓘(ℂ, ℂ) ω M`.

Provides:
1. Elementary disk Harnack inequality (`harmonic_disk_harnack`) via Cayley transform + Schwarz lemma.
2. Connectedness of complements of closed discrete subsets (`compl_closed_discrete_isConnected`),
   in particular of `openSurfacePuncture p`.
3. Punctured-disk subharmonic maximum principle (`punctured_disk_subharmonic_max`) and global
   subharmonic nonpositivity with compact support and discrete poles
   (`subharmonic_nonpos_of_compact_support_and_discrete_poles`).
4. The compact-support Perron Green class `PerronGreenClass M p`, the sharp dichotomy
   `HasPerronGreenFunction M p ∨ IsParabolicSurface M p`, and harmonicity / positivity /
   logarithmic pole asymptotics / vanishing infimum of `perronGreenFn`. -/

noncomputable section
namespace TwoAxisHelicoid.Paper

open Complex Set Metric Filter Function Topology TopologicalSpace InnerProductSpace
open scoped Topology ContDiff Manifold Classical

/-! ### 1. Elementary Disk Harnack Inequality via Cayley Transform + Schwarz Lemma -/

theorem harmonic_disk_harnack {h : ℂ → ℝ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hh : HarmonicOnNhd h (ball c (2 * r))) (hnn : ∀ z ∈ ball c (2 * r), 0 ≤ h z) :
    ∀ z ∈ ball c r, h z ≤ 3 * h c ∧ h c ≤ 3 * h z := by
  have hstep : ∀ ε > 0, ∀ z ∈ ball c r, h z + ε ≤ 3 * (h c + ε) ∧ h c + ε ≤ 3 * (h z + ε) := by
    intro ε hε z hz
    have hhε : HarmonicOnNhd (fun w => h w + ε) (ball c (2 * r)) :=
      fun w hw => (hh w hw).add (harmonicAt_const (c := ε))
    obtain ⟨g, hg_an, hg_re⟩ := hhε.exists_analyticOnNhd_ball_re_eq
    let a : ℂ := g c
    have ha_re : a.re = h c + ε := hg_re (mem_ball_self (by linarith))
    have hpos : ∀ w ∈ ball c (2 * r), 0 < (g w).re := fun w hw => by
      have hgw : (g w).re = h w + ε := hg_re hw
      rw [hgw]; linarith [hnn w hw]
    have ha_pos : 0 < a.re := by linarith [hnn c (mem_ball_self (by linarith)), ha_re]
    let f : ℂ → ℂ := fun w => (g w - a) / (g w + star a)
    have hden_ne : ∀ w ∈ ball c (2 * r), g w + star a ≠ 0 := fun w hw h0 => by
      have hre : (g w + star a).re = 0 := by rw [h0]; simp
      simp only [Complex.add_re, Complex.star_def, Complex.conj_re] at hre
      linarith [hpos w hw, ha_pos]
    have hdiff : DifferentiableOn ℂ f (ball c (2 * r)) := fun w hw =>
      (((hg_an w hw).differentiableAt.sub (differentiableAt_const a)).div
        ((hg_an w hw).differentiableAt.add (differentiableAt_const (star a)))
        (hden_ne w hw)).differentiableWithinAt
    have hfc : f c = 0 := by simp [f, a]
    have hmaps : MapsTo f (ball c (2 * r)) (closedBall (f c) 1) := by
      intro w hw
      rw [hfc, mem_closedBall_zero_iff]
      change ‖(g w - a) / (g w + star a)‖ ≤ 1
      rw [norm_div, div_le_one (norm_pos_iff.mpr (hden_ne w hw))]
      have hsq : Complex.normSq (g w - a) ≤ Complex.normSq (g w + star a) := by
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
          Complex.add_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
        nlinarith [hpos w hw, ha_pos]
      have h1 : ‖g w - a‖ ^ 2 ≤ ‖g w + star a‖ ^ 2 := by
        simpa only [Complex.sq_norm] using hsq
      nlinarith [norm_nonneg (g w - a), norm_nonneg (g w + star a)]
    have hz2 : z ∈ ball c (2 * r) := (ball_subset_ball (by linarith)) hz
    have hsch := Complex.dist_le_div_mul_dist_of_mapsTo_ball hdiff hmaps hz2
    rw [hfc, dist_zero_right] at hsch
    have hdist : dist z c < r := mem_ball.mp hz
    have hfz_le : ‖f z‖ ≤ 1 / 2 := by
      have h1 : 1 / (2 * r) * dist z c ≤ 1 / (2 * r) * r :=
        mul_le_mul_of_nonneg_left hdist.le (by positivity)
      have h2 : 1 / (2 * r) * r = 1 / 2 := by field_simp [hr.ne']
      linarith
    have hnorm : ‖g z - a‖ ≤ (1 / 2) * ‖g z + star a‖ := by
      change ‖(g z - a) / (g z + star a)‖ ≤ 1 / 2 at hfz_le
      rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (hden_ne z hz2))] at hfz_le
      linarith
    have hsq2 : ‖g z - a‖ ^ 2 ≤ (1 / 4) * ‖g z + star a‖ ^ 2 := by
      nlinarith [hnorm, norm_nonneg (g z - a), norm_nonneg (g z + star a)]
    rw [Complex.sq_norm, Complex.sq_norm] at hsq2
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.star_def, Complex.conj_re, Complex.conj_im] at hsq2
    have hre_z : (g z).re = h z + ε := hg_re hz2
    have him : 0 ≤ ((g z).im - a.im) * ((g z).im - a.im) := mul_self_nonneg _
    have hmain : ((g z).re - a.re) * ((g z).re - a.re) ≤
        (1 / 4) * (((g z).re + a.re) * ((g z).re + a.re)) := by
      nlinarith
    rw [hre_z, ha_re] at hmain
    constructor <;> nlinarith [hnn z hz2, hnn c (mem_ball_self (by linarith))]
  intro z hz
  constructor
  · by_contra! hgt
    have hε : 0 < (h z - 3 * h c) / 4 := by linarith
    have := (hstep _ hε z hz).1
    linarith
  · by_contra! hgt
    have hε : 0 < (h c - 3 * h z) / 4 := by linarith
    have := (hstep _ hε z hz).2
    linarith

/-! ### 2. Subharmonic Helper Combinators -/

theorem surface_subharmonic_max {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {x : M} {u v : M → ℝ} (hu : SurfaceSubharmonicAt u x) (hv : SurfaceSubharmonicAt v x) :
    SurfaceSubharmonicAt (fun y => max (u y) (v y)) x := by
  have hcont : ContinuousAt (fun y => max (u y) (v y)) x := hu.1.max hv.1
  rcases le_total (u x) (v x) with hle | hle
  · exact surface_subharmonic_of_touch_below hv hcont (fun y => le_max_right _ _) (max_eq_right hle)
  · exact surface_subharmonic_of_touch_below hu hcont (fun y => le_max_left _ _) (max_eq_left hle)

theorem surface_subharmonic_sub_harmonic {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ, ℂ) ω M]
    {x : M} {u h : M → ℝ} (hu : SurfaceSubharmonicAt u x) (hh : SurfaceHarmonicGerm h x) :
    SurfaceSubharmonicAt (fun y => u y - h y) x := by
  refine ⟨hu.1.sub hh.subharmonicAt.1, ?_⟩
  intro g hg hmax
  obtain ⟨F, hF, hFeq⟩ := hh
  obtain ⟨G, hG, hGeq⟩ := hg
  have hsum : SurfaceHarmonicGerm (fun y => h y + g y) x :=
    ⟨fun y => F y + G y, hF.add hG, by
      filter_upwards [hFeq, hGeq] with y hy1 hy2
      simp only [Complex.add_re, hy1, hy2]⟩
  have hmax' : IsLocalMax (fun y => u y - (h y + g y)) x := by
    filter_upwards [hmax] with y hy
    change u y - h y - g y ≤ u x - h x - g x at hy
    change u y - (h y + g y) ≤ u x - (h x + g x)
    linarith
  filter_upwards [hu.2 _ hsum hmax'] with y hy
  change u y - (h y + g y) = u x - (h x + g x) at hy
  linarith

theorem surface_subharmonic_const_mul {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ, ℂ) ω M]
    {x : M} {u : M → ℝ} {c : ℝ} (hc : 0 ≤ c) (hu : SurfaceSubharmonicAt u x) :
    SurfaceSubharmonicAt (fun y => c * u y) x := by
  rcases eq_or_lt_of_le hc with rfl | hpos
  · simpa using (surface_harmonic_const 0 x).subharmonicAt
  · refine ⟨continuousAt_const.mul hu.1, ?_⟩
    intro g hg hmax
    obtain ⟨G, hG, hGeq⟩ := hg
    have hg_div : SurfaceHarmonicGerm (fun y => c⁻¹ * g y) x :=
      ⟨fun y => ((c⁻¹ : ℝ) : ℂ) * G y, contMDiffAt_const.mul hG, by
        filter_upwards [hGeq] with y hy
        simp [Complex.mul_re, hy]⟩
    have hmax' : IsLocalMax (fun y => u y - c⁻¹ * g y) x := by
      filter_upwards [hmax] with y hy
      change c * u y - g y ≤ c * u x - g x at hy
      change u y - c⁻¹ * g y ≤ u x - c⁻¹ * g x
      have h1 : c * (u y - c⁻¹ * g y) ≤ c * (u x - c⁻¹ * g x) := by
        have e1 : c * (u y - c⁻¹ * g y) = c * u y - g y := by field_simp [hpos.ne']
        have e2 : c * (u x - c⁻¹ * g x) = c * u x - g x := by field_simp [hpos.ne']
        linarith
      exact le_of_mul_le_mul_left h1 hpos
    filter_upwards [hu.2 _ hg_div hmax'] with y hy
    change u y - c⁻¹ * g y = u x - c⁻¹ * g x at hy
    have h2 := congrArg (c * ·) hy
    have e1 : c * (u y - c⁻¹ * g y) = c * u y - g y := by field_simp [hpos.ne']
    have e2 : c * (u x - c⁻¹ * g x) = c * u x - g x := by field_simp [hpos.ne']
    linarith

theorem surface_subharmonic_congr_nhds {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {x : M} {u v : M → ℝ} (huv : u =ᶠ[𝓝 x] v) (hu : SurfaceSubharmonicAt u x) :
    SurfaceSubharmonicAt v x := by
  refine ⟨hu.1.congr huv, ?_⟩
  intro g hg hmax
  have hmax' : IsLocalMax (fun y => u y - g y) x := by
    filter_upwards [hmax, huv] with y hy heq
    change v y - g y ≤ v x - g x at hy
    change u y - g y ≤ u x - g x
    rw [heq, huv.self_of_nhds]; exact hy
  filter_upwards [hu.2 g hg hmax', huv] with y hy heq
  change u y - g y = u x - g x at hy
  rw [← heq, ← huv.self_of_nhds]; exact hy

/-! ### 3. Connectedness of Complements of Closed Discrete Sets -/

theorem punctured_ball_isConnected (c : ℂ) {r : ℝ} (hr : 0 < r) :
    IsConnected (ball c r \ {c}) := by
  have hmem : c + (r / 2 : ℝ) ∈ ball c r \ {c} := by
    refine ⟨?_, ?_⟩
    · simp only [mem_ball, dist_self_add_left, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ r / 2)]
      linarith
    · intro h
      have h' : c + ((r / 2 : ℝ) : ℂ) = c := h
      have h0 : ((r / 2 : ℝ) : ℂ) = 0 := by linear_combination h'
      have : r / 2 = 0 := Complex.ofReal_eq_zero.mp h0
      linarith
  refine IsPathConnected.isConnected ⟨c + (r / 2 : ℝ), hmem, ?_⟩
  intro z hz
  have hzc : z - c ≠ 0 := sub_ne_zero.mpr hz.2
  let ρ₁ : ℝ := r / 2
  let ρ₂ : ℝ := ‖z - c‖
  have hρ₁_pos : 0 < ρ₁ := by positivity
  have hρ₁_lt : ρ₁ < r := by dsimp [ρ₁]; linarith
  have hρ₂_pos : 0 < ρ₂ := norm_pos_iff.mpr hzc
  have hρ₂_lt : ρ₂ < r := by simpa [ρ₂, mem_ball, dist_eq_norm] using hz.1
  let θ₂ : ℝ := Complex.arg (z - c)
  let γ : Path (c + (r / 2 : ℝ)) z := {
    toFun := fun t => c + (((1 - (t : ℝ)) * ρ₁ + (t : ℝ) * ρ₂ : ℝ) : ℂ) * Complex.exp ((((t : ℝ) * θ₂ : ℝ) : ℂ) * I)
    continuous_toFun := continuous_const.add
      ((Complex.continuous_ofReal.comp (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
        (continuous_subtype_val.mul continuous_const))).mul
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_subtype_val.mul continuous_const)).mul continuous_const)))
    source' := by simp [ρ₁]
    target' := by
      simp only [Set.Icc.coe_one, sub_self, zero_mul, zero_add, one_mul]
      rw [Complex.norm_mul_exp_arg_mul_I (z - c)]
      ring
  }
  refine ⟨γ, fun t => ?_⟩
  have hrt_pos : 0 < (1 - (t : ℝ)) * ρ₁ + (t : ℝ) * ρ₂ := by
    rcases eq_or_lt_of_le t.2.1 with h0 | hpos
    · rw [← h0]; linarith
    · nlinarith [t.2.2]
  have hrt_lt : (1 - (t : ℝ)) * ρ₁ + (t : ℝ) * ρ₂ < r := by
    rcases eq_or_lt_of_le t.2.1 with h0 | hpos
    · rw [← h0]; linarith
    · nlinarith [t.2.2, hρ₁_lt, hρ₂_lt]
  have hnorm : ‖γ t - c‖ = (1 - (t : ℝ)) * ρ₁ + (t : ℝ) * ρ₂ := by
    have hsub : γ t - c = (((1 - (t : ℝ)) * ρ₁ + (t : ℝ) * ρ₂ : ℝ) : ℂ) * Complex.exp ((((t : ℝ) * θ₂ : ℝ) : ℂ) * I) := by
      simp [γ]
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrt_pos.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  refine ⟨?_, ?_⟩
  · rw [mem_ball, dist_eq_norm, hnorm]; exact hrt_lt
  · intro heq
    rw [heq, sub_self, norm_zero] at hnorm
    linarith

/-- Removing a closed discrete subset `E` from a connected complex Riemann surface leaves a
connected open subset. -/
theorem compl_closed_discrete_isConnected {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M] [ConnectedSpace M]
    {E : Set M} (hclosed : IsClosed E) (hdisc : ∀ q ∈ E, ∃ U ∈ 𝓝 q, U ∩ E = {q}) :
    IsConnected (Eᶜ : Set M) := by
  have hball_at : ∀ q : M, ∀ V : Set M, IsOpen V → q ∈ V →
      ∃ r > 0, ball (chartAt ℂ q q) r ⊆ (chartAt ℂ q).target ∧
        (chartAt ℂ q).symm '' ball (chartAt ℂ q q) r ⊆ V := by
    intro q V hV hqV
    let e := chartAt ℂ q
    have hqs : q ∈ e.source := mem_chart_source ℂ q
    have hop : IsOpen (e.target ∩ e.symm ⁻¹' V) := e.isOpen_inter_preimage_symm hV
    have hmem : e q ∈ e.target ∩ e.symm ⁻¹' V := ⟨e.map_source hqs, by simpa [e.left_inv hqs] using hqV⟩
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hop (e q) hmem
    exact ⟨r, hr, fun z hz => (hsub hz).1, by rintro _ ⟨z, hz, rfl⟩; exact (hsub hz).2⟩
  have hne : (Eᶜ : Set M).Nonempty := by
    obtain ⟨q₀⟩ := (inferInstance : Nonempty M)
    by_cases hq₀ : q₀ ∈ E
    · obtain ⟨U, hU, hUE⟩ := hdisc q₀ hq₀
      obtain ⟨V, hVU, hVopen, hqV⟩ := mem_nhds_iff.mp hU
      obtain ⟨r, hr, hsub, hinc⟩ := hball_at q₀ V hVopen hqV
      let e := chartAt ℂ q₀
      let z := e q₀ + (r / 2 : ℝ)
      have hz_ball : z ∈ ball (e q₀) r := by
        simp only [z, mem_ball, dist_self_add_left, Complex.norm_real,
          Real.norm_of_nonneg (by positivity : 0 ≤ r / 2)]
        linarith
      have hz_ne : z ≠ e q₀ := fun h => by
        have h0 : ((r / 2 : ℝ) : ℂ) = 0 := by linear_combination h
        linarith [Complex.ofReal_eq_zero.mp h0]
      refine ⟨e.symm z, fun hmem => hz_ne ?_⟩
      have hVmem : e.symm z ∈ V := hinc ⟨z, hz_ball, rfl⟩
      have heq : e.symm z = q₀ := by
        have : e.symm z ∈ U ∩ E := ⟨hVU hVmem, hmem⟩
        rw [hUE] at this; exact this
      rw [← e.right_inv (hsub hz_ball), heq]
    · exact ⟨q₀, hq₀⟩
  refine ⟨hne, ?_⟩
  intro U V hU hV hcov hneU hneV
  by_contra! hdisj
  have hpunct : ∀ q ∈ E, ∃ r > 0, ∃ (_ : ball (chartAt ℂ q q) r ⊆ (chartAt ℂ q).target),
      (chartAt ℂ q).symm '' (ball (chartAt ℂ q q) r \ {chartAt ℂ q q}) ⊆ U ∨
      (chartAt ℂ q).symm '' (ball (chartAt ℂ q q) r \ {chartAt ℂ q q}) ⊆ V := by
    intro q hq
    obtain ⟨W, hW, hWE⟩ := hdisc q hq
    obtain ⟨W₀, hW₀W, hW₀open, hqW₀⟩ := mem_nhds_iff.mp hW
    obtain ⟨r, hr, hsub, hinc⟩ := hball_at q W₀ hW₀open hqW₀
    let e := chartAt ℂ q
    have hD_compl : e.symm '' (ball (e q) r \ {e q}) ⊆ Eᶜ := by
      rintro _ ⟨z, ⟨hzb, hzne⟩, rfl⟩ hE
      have hWmem : e.symm z ∈ W ∩ E := ⟨hW₀W (hinc ⟨z, hzb, rfl⟩), hE⟩
      rw [hWE] at hWmem
      exact hzne ((e.right_inv (hsub hzb)).symm.trans (congrArg e hWmem))
    have hD_conn : IsConnected (e.symm '' (ball (e q) r \ {e q})) :=
      (punctured_ball_isConnected (e q) hr).image e.symm
        (e.symm.continuousOn.mono (fun z hz => hsub hz.1))
    have hD_cov : e.symm '' (ball (e q) r \ {e q}) ⊆ U ∪ V := hD_compl.trans hcov
    have hD_disj : (e.symm '' (ball (e q) r \ {e q}) ∩ (U ∩ V)) = ∅ := by
      ext y; simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
      rintro ⟨hyD, hyU, hyV⟩
      have : y ∈ Eᶜ ∩ (U ∩ V) := ⟨hD_compl hyD, hyU, hyV⟩
      rw [hdisj] at this; exact this
    by_cases hDU : (e.symm '' (ball (e q) r \ {e q}) ∩ U).Nonempty
    · refine ⟨r, hr, hsub, Or.inl fun y hy => ?_⟩
      rcases hD_cov hy with hyU | hyV
      · exact hyU
      · exfalso
        have hDV : (e.symm '' (ball (e q) r \ {e q}) ∩ V).Nonempty := ⟨y, hy, hyV⟩
        have hmeet := hD_conn.isPreconnected U V hU hV hD_cov hDU hDV
        rw [hD_disj] at hmeet; exact hmeet.ne_empty rfl
    · refine ⟨r, hr, hsub, Or.inr fun y hy => ?_⟩
      rcases hD_cov hy with hyU | hyV
      · exact (hDU ⟨y, hy, hyU⟩).elim
      · exact hyV
  let EU : Set M := { q ∈ E | ∃ r > 0, ball (chartAt ℂ q q) r ⊆ (chartAt ℂ q).target ∧
    (chartAt ℂ q).symm '' (ball (chartAt ℂ q q) r \ {chartAt ℂ q q}) ⊆ U }
  let EV : Set M := { q ∈ E | ∃ r > 0, ball (chartAt ℂ q q) r ⊆ (chartAt ℂ q).target ∧
    (chartAt ℂ q).symm '' (ball (chartAt ℂ q q) r \ {chartAt ℂ q q}) ⊆ V }
  let U' : Set M := (U ∩ Eᶜ) ∪ EU
  let V' : Set M := (V ∩ Eᶜ) ∪ EV
  have hU'_open : IsOpen U' := by
    rw [isOpen_iff_forall_mem_open]
    rintro y (⟨hyU, hyE⟩ | ⟨hyE, r, hr, hsub, hsubU⟩)
    · exact ⟨U ∩ Eᶜ, subset_union_left, hU.inter hclosed.isOpen_compl, ⟨hyU, hyE⟩⟩
    · let e := chartAt ℂ y
      obtain ⟨W, hW, hWE⟩ := hdisc y hyE
      obtain ⟨W₀, hW₀W, hW₀open, hyW₀⟩ := mem_nhds_iff.mp hW
      let D := e.symm '' ball (e y) r ∩ W₀
      have hD_open : IsOpen D := (e.symm.isOpen_image_of_subset_source isOpen_ball hsub).inter hW₀open
      refine ⟨D, ?_, hD_open, ⟨⟨e y, mem_ball_self hr, e.left_inv (mem_chart_source ℂ y)⟩, hyW₀⟩⟩
      rintro w ⟨⟨z, hz, rfl⟩, hwW₀⟩
      by_cases hze : z = e y
      · rw [hze, e.left_inv (mem_chart_source ℂ y)]
        exact Or.inr ⟨hyE, r, hr, hsub, hsubU⟩
      · left
        refine ⟨hsubU ⟨z, ⟨hz, hze⟩, rfl⟩, fun hwE => hze ?_⟩
        have hw1 : e.symm z ∈ W ∩ E := ⟨hW₀W hwW₀, hwE⟩
        rw [hWE] at hw1
        exact (e.right_inv (hsub hz)).symm.trans (congrArg e hw1)
  have hV'_open : IsOpen V' := by
    rw [isOpen_iff_forall_mem_open]
    rintro y (⟨hyV, hyE⟩ | ⟨hyE, r, hr, hsub, hsubV⟩)
    · exact ⟨V ∩ Eᶜ, subset_union_left, hV.inter hclosed.isOpen_compl, ⟨hyV, hyE⟩⟩
    · let e := chartAt ℂ y
      obtain ⟨W, hW, hWE⟩ := hdisc y hyE
      obtain ⟨W₀, hW₀W, hW₀open, hyW₀⟩ := mem_nhds_iff.mp hW
      let D := e.symm '' ball (e y) r ∩ W₀
      have hD_open : IsOpen D := (e.symm.isOpen_image_of_subset_source isOpen_ball hsub).inter hW₀open
      refine ⟨D, ?_, hD_open, ⟨⟨e y, mem_ball_self hr, e.left_inv (mem_chart_source ℂ y)⟩, hyW₀⟩⟩
      rintro w ⟨⟨z, hz, rfl⟩, hwW₀⟩
      by_cases hze : z = e y
      · rw [hze, e.left_inv (mem_chart_source ℂ y)]
        exact Or.inr ⟨hyE, r, hr, hsub, hsubV⟩
      · left
        refine ⟨hsubV ⟨z, ⟨hz, hze⟩, rfl⟩, fun hwE => hze ?_⟩
        have hw1 : e.symm z ∈ W ∩ E := ⟨hW₀W hwW₀, hwE⟩
        rw [hWE] at hw1
        exact (e.right_inv (hsub hz)).symm.trans (congrArg e hw1)
  have hcov' : (univ : Set M) ⊆ U' ∪ V' := by
    intro y _
    by_cases hyE : y ∈ E
    · obtain ⟨r, hr, hsub, hUorV⟩ := hpunct y hyE
      rcases hUorV with h1 | h1
      · exact Or.inl (Or.inr ⟨hyE, r, hr, hsub, h1⟩)
      · exact Or.inr (Or.inr ⟨hyE, r, hr, hsub, h1⟩)
    · rcases hcov hyE with hyU | hyV
      · exact Or.inl (Or.inl ⟨hyU, hyE⟩)
      · exact Or.inr (Or.inl ⟨hyV, hyE⟩)
  have hneU' : (univ ∩ U').Nonempty := hneU.imp fun y hy => ⟨mem_univ y, Or.inl ⟨hy.2, hy.1⟩⟩
  have hneV' : (univ ∩ V').Nonempty := hneV.imp fun y hy => ⟨mem_univ y, Or.inl ⟨hy.2, hy.1⟩⟩
  obtain ⟨y, _, hyU', hyV'⟩ := isPreconnected_univ U' V' hU'_open hV'_open hcov' hneU' hneV'
  rcases hyU' with ⟨hyU, hyE⟩ | ⟨hyE, r₁, hr₁, hsub₁, hsubU⟩
  · rcases hyV' with ⟨hyV, _⟩ | ⟨hyE', _⟩
    · have : y ∈ Eᶜ ∩ (U ∩ V) := ⟨hyE, hyU, hyV⟩
      rw [hdisj] at this; exact this
    · exact hyE hyE'
  · rcases hyV' with ⟨_, hyE'⟩ | ⟨_, r₂, hr₂, hsub₂, hsubV⟩
    · exact hyE' hyE
    · let e := chartAt ℂ y
      obtain ⟨W, hW, hWE⟩ := hdisc y hyE
      obtain ⟨W₀, hW₀W, hW₀open, hyW₀⟩ := mem_nhds_iff.mp hW
      obtain ⟨r₃, hr₃, hsub₃, hinc₃⟩ := hball_at y W₀ hW₀open hyW₀
      let r := min (min r₁ r₂) r₃
      have hr : 0 < r := lt_min (lt_min hr₁ hr₂) hr₃
      let z := e y + (r / 2 : ℝ)
      have hz_ball : z ∈ ball (e y) r := by
        simp only [z, mem_ball, dist_self_add_left, Complex.norm_real,
          Real.norm_of_nonneg (by positivity : 0 ≤ r / 2)]
        linarith
      have hz_ne : z ≠ e y := fun h => by
        have h0 : ((r / 2 : ℝ) : ℂ) = 0 := by linear_combination h
        linarith [Complex.ofReal_eq_zero.mp h0]
      have hz1 : z ∈ ball (e y) r₁ := (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))) hz_ball
      have hz2 : z ∈ ball (e y) r₂ := (ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))) hz_ball
      have hz3 : z ∈ ball (e y) r₃ := (ball_subset_ball (min_le_right _ _)) hz_ball
      have hwU : e.symm z ∈ U := hsubU ⟨z, ⟨hz1, hz_ne⟩, rfl⟩
      have hwV : e.symm z ∈ V := hsubV ⟨z, ⟨hz2, hz_ne⟩, rfl⟩
      have hwE : e.symm z ∈ Eᶜ := fun hE => hz_ne (by
        have h1 : e.symm z ∈ W ∩ E := ⟨hW₀W (hinc₃ ⟨z, hz3, rfl⟩), hE⟩
        rw [hWE] at h1
        exact (e.right_inv (hsub₃ hz3)).symm.trans (congrArg e h1))
      have : e.symm z ∈ Eᶜ ∩ (U ∩ V) := ⟨hwE, hwU, hwV⟩
      rw [hdisj] at this; exact this

theorem openSurfacePuncture_connected {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M] [ConnectedSpace M] (p : M) :
    ConnectedSpace (openSurfacePuncture p) := by
  have hconn : IsConnected (({p} : Set M)ᶜ) :=
    compl_closed_discrete_isConnected isClosed_singleton (fun q hq => ⟨univ, univ_mem, by rw [univ_inter, mem_singleton_iff.mp hq]⟩)
  exact isConnected_iff_connectedSpace.mp hconn

theorem openSurfacePuncture_noncompact {M : Type*} [TopologicalSpace M] [T2Space M]
    [NoncompactSpace M] (p : M) :
    NoncompactSpace (openSurfacePuncture p) := by
  rw [← not_compactSpace_iff]
  intro hcomp
  have h1 : IsCompact (({p} : Set M)ᶜ) := isCompact_iff_compactSpace.mpr hcomp
  have hall : IsCompact (univ : Set M) := by
    have : (univ : Set M) = ({p} : Set M)ᶜ ∪ {p} := by ext x; simp [em]
    rw [this]; exact h1.union isCompact_singleton
  exact (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace M)) ⟨hall⟩

/-! ### 4. Punctured-Disk & Global Subharmonic Maximum Principles -/

theorem punctured_disk_subharmonic_max {u : ℂ → ℝ} {c : ℂ} {r C M_bd : ℝ} (hr : 0 < r)
    (hcont : ContinuousOn u (closedBall c r \ {c}))
    (hsub : ∀ z ∈ ball c r \ {c}, SurfaceSubharmonicAt u z)
    (hbound : ∀ z ∈ closedBall c r \ {c}, u z ≤ C)
    (hedge : ∀ z ∈ sphere c r, u z ≤ M_bd) :
    ∀ z ∈ closedBall c r \ {c}, u z ≤ M_bd := by
  intro z₀ hz₀
  by_contra! hgt
  have hdist₀ : 0 < ‖z₀ - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz₀.2)
  have hdist₀_le : ‖z₀ - c‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hz₀.1
  have hlog₀ : Real.log (‖z₀ - c‖ / r) ≤ 0 :=
    Real.log_nonpos (by positivity) ((div_le_one hr).mpr hdist₀_le)
  let ε : ℝ := (u z₀ - M_bd) / (2 * (1 - Real.log (‖z₀ - c‖ / r)))
  have hε_pos : 0 < ε := div_pos (by linarith) (by linarith)
  let w : ℂ → ℝ := fun z => u z + ε * Real.log (‖z - c‖ / r) - M_bd
  have hw₀_pos : 0 < w z₀ := by
    dsimp only [w]
    have h1 : ε * (-Real.log (‖z₀ - c‖ / r)) ≤ (u z₀ - M_bd) / 2 := by
      dsimp only [ε]
      have hden : 0 < 1 - Real.log (‖z₀ - c‖ / r) := by linarith
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) (by norm_num)]
      nlinarith
    linarith
  let δ : ℝ := min (‖z₀ - c‖ / 2) (r * Real.exp (-((max (C - M_bd) 0 + 1) / ε)))
  have hδ_pos : 0 < δ := lt_min (by positivity) (mul_pos hr (Real.exp_pos _))
  have hδ_lt_r : δ < r := (min_le_left _ _).trans_lt (by linarith)
  have hδ_lt_z₀ : δ < ‖z₀ - c‖ := (min_le_left _ _).trans_lt (by linarith)
  have hw_inner : ∀ z ∈ closedBall c δ \ {c}, w z ≤ 0 := by
    intro z hz
    have hz_ball : z ∈ closedBall c r \ {c} := ⟨(closedBall_subset_closedBall hδ_lt_r.le) hz.1, hz.2⟩
    have hnz : 0 < ‖z - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz.2)
    have hz_le : ‖z - c‖ ≤ r * Real.exp (-((max (C - M_bd) 0 + 1) / ε)) :=
      (by simpa [mem_closedBall, dist_eq_norm] using hz.1 : ‖z - c‖ ≤ δ).trans (min_le_right _ _)
    have hdiv : ‖z - c‖ / r ≤ Real.exp (-((max (C - M_bd) 0 + 1) / ε)) := (div_le_iff₀ hr).mpr (by linarith)
    have hlog : Real.log (‖z - c‖ / r) ≤ -((max (C - M_bd) 0 + 1) / ε) := by
      calc Real.log (‖z - c‖ / r)
          ≤ Real.log (Real.exp (-((max (C - M_bd) 0 + 1) / ε))) := Real.log_le_log (by positivity) hdiv
        _ = -((max (C - M_bd) 0 + 1) / ε) := Real.log_exp _
    have hmul : ε * Real.log (‖z - c‖ / r) ≤ -(max (C - M_bd) 0 + 1) := by
      have := mul_le_mul_of_nonneg_left hlog hε_pos.le
      have hsimp : ε * -((max (C - M_bd) 0 + 1) / ε) = -(max (C - M_bd) 0 + 1) := by field_simp [hε_pos.ne']
      linarith
    dsimp only [w]
    linarith [hbound z hz_ball, le_max_left (C - M_bd) 0]
  have hw_outer : ∀ z ∈ sphere c r, w z ≤ 0 := by
    intro z hz
    have hnorm : ‖z - c‖ = r := by simpa [mem_sphere, dist_eq_norm] using hz
    dsimp only [w]
    rw [hnorm, div_self hr.ne', Real.log_one, mul_zero, add_zero]
    linarith [hedge z hz]
  let A : Set ℂ := closedBall c r \ ball c δ
  have hA_comp : IsCompact A := (isCompact_closedBall c r).diff isOpen_ball
  have hA_sub : A ⊆ closedBall c r \ {c} := fun z hz =>
    ⟨hz.1, fun heq => hz.2 (by rw [heq]; exact mem_ball_self hδ_pos)⟩
  have hw_cont : ContinuousOn w A := by
    refine ((hcont.mono hA_sub).add (continuousOn_const.mul ?_)).sub continuousOn_const
    refine ContinuousOn.log (((continuous_id.sub continuous_const).norm.div_const r).continuousOn) ?_
    intro z hz
    exact div_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hA_sub hz).2)) hr.ne'
  have hz₀_A : z₀ ∈ A := ⟨hz₀.1, by simp only [mem_ball, dist_eq_norm, not_lt]; exact hδ_lt_z₀.le⟩
  obtain ⟨z₁, hz₁_A, hz₁_max⟩ := hA_comp.exists_isMaxOn ⟨z₀, hz₀_A⟩ hw_cont
  have hw₁_pos : 0 < w z₁ := hw₀_pos.trans_le (hz₁_max hz₀_A)
  have hz₁_int : z₁ ∈ ball c r \ closedBall c δ := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball]
      refine lt_of_le_of_ne (mem_closedBall.mp hz₁_A.1) (fun heq => ?_)
      linarith [hw_outer z₁ (mem_sphere.mpr heq)]
    · intro hcl
      have hz₁_ne : z₁ ≠ c := (hA_sub hz₁_A).2
      linarith [hw_inner z₁ ⟨hcl, hz₁_ne⟩]
  have hw_le_all : ∀ z ∈ ball c r \ {c}, w z ≤ w z₁ := by
    intro z hz
    by_cases hzb : z ∈ ball c δ
    · exact (hw_inner z ⟨ball_subset_closedBall hzb, hz.2⟩).trans hw₁_pos.le
    · exact hz₁_max ⟨ball_subset_closedBall hz.1, hzb⟩
  let D := ball c r \ {c}
  let S : Set D := { z : D | w z.1 = w z₁ }
  have hw_contD : Continuous (fun z : D => w z.1) := by
    have hD_sub : D ⊆ closedBall c r \ {c} := fun z hz => ⟨ball_subset_closedBall hz.1, hz.2⟩
    have hcD : ContinuousOn w D := by
      refine ((hcont.mono hD_sub).add (continuousOn_const.mul ?_)).sub continuousOn_const
      refine ContinuousOn.log (((continuous_id.sub continuous_const).norm.div_const r).continuousOn) ?_
      intro z hz
      exact div_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz.2)) hr.ne'
    exact hcD.comp_continuous continuous_subtype_val (fun z => z.2)
  have hS_closed : IsClosed S := isClosed_singleton.preimage hw_contD
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    have hzw : w z.1 = w z₁ := hz
    have hlog_harm : SurfaceHarmonicGerm (fun y => M_bd - ε * Real.log (‖y - c‖ / r)) z.1 := by
      have h1 : HarmonicAt (fun y : ℂ => Real.log ‖y - c‖) z.1 :=
        (analyticAt_id.sub (analyticAt_const (v := c))).harmonicAt_log_norm (sub_ne_zero.mpr z.2.2)
      have h2 : HarmonicAt (fun y : ℂ => M_bd - ε * (Real.log ‖y - c‖ - Real.log r)) z.1 :=
        (harmonicAt_const (c := M_bd)).sub (HarmonicAt.const_smul (c := ε) (h1.sub (harmonicAt_const (c := Real.log r))))
      have h3 : HarmonicAt (fun y : ℂ => M_bd - ε * Real.log (‖y - c‖ / r)) z.1 := by
        refine (harmonicAt_congr_nhds ?_).mp h2
        filter_upwards [(isOpen_ne (x := c)).mem_nhds z.2.2] with y hy
        rw [Real.log_div (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy)) hr.ne']
      obtain ⟨r', hr', hsub'⟩ := Metric.isOpen_iff.mp (isOpen_setOfPred_harmonicAt _) z.1 h3
      obtain ⟨F, hF_an, hF_re⟩ := HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq
        (f := fun y => M_bd - ε * Real.log (‖y - c‖ / r)) (z := z.1) (R := r') (fun _ hy => hsub' hy)
      refine ⟨F, (hF_an z.1 (mem_ball_self hr')).contDiffAt.contMDiffAt, ?_⟩
      filter_upwards [ball_mem_nhds z.1 hr'] with y hy using (hF_re hy).symm
    have hmax_loc : IsLocalMax (fun y => u y - (M_bd - ε * Real.log (‖y - c‖ / r))) z.1 := by
      filter_upwards [(isOpen_ball.sdiff isClosed_singleton).mem_nhds z.2] with y hy
      have hle := hw_le_all y hy
      change w y ≤ w z₁ at hle
      change u y - (M_bd - ε * Real.log (‖y - c‖ / r)) ≤ u z.1 - (M_bd - ε * Real.log (‖z.1 - c‖ / r))
      dsimp only [w] at hle hzw
      linarith
    have hev := (hsub z.1 z.2).2 _ hlog_harm hmax_loc
    rw [nhds_subtype_eq_comap]
    refine Filter.mem_comap.mpr ⟨{ y | u y - (M_bd - ε * Real.log (‖y - c‖ / r)) = u z.1 - (M_bd - ε * Real.log (‖z.1 - c‖ / r)) }, hev, ?_⟩
    intro y hy
    change w y.1 = w z₁
    change u y.1 - (M_bd - ε * Real.log (‖y.1 - c‖ / r)) = u z.1 - (M_bd - ε * Real.log (‖z.1 - c‖ / r)) at hy
    dsimp only [w] at hzw ⊢
    linarith
  have _ : ConnectedSpace D := isConnected_iff_connectedSpace.mp (punctured_ball_isConnected c hr)
  have hS_ne : S.Nonempty := ⟨⟨z₁, ⟨hz₁_int.1, (hA_sub hz₁_A).2⟩⟩, rfl⟩
  have hS_univ : S = univ := (isClopen_iff.mp ⟨hS_closed, hS_open⟩).resolve_left hS_ne.ne_empty
  let z₂ : ℂ := c + (δ / 2 : ℝ)
  have hz₂_ball : z₂ ∈ ball c δ := by
    simp only [z₂, mem_ball, dist_self_add_left, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ δ / 2)]
    linarith
  have hz₂_ne : z₂ ≠ c := fun h => by
    have h0 : ((δ / 2 : ℝ) : ℂ) = 0 := by linear_combination h
    linarith [Complex.ofReal_eq_zero.mp h0]
  have hz₂_D : z₂ ∈ D := ⟨(ball_subset_ball hδ_lt_r.le) hz₂_ball, hz₂_ne⟩
  have hmem : (⟨z₂, hz₂_D⟩ : D) ∈ S := by rw [hS_univ]; exact mem_univ _
  have hw₂_eq : w z₂ = w z₁ := hmem
  linarith [hw_inner z₂ ⟨ball_subset_closedBall hz₂_ball, hz₂_ne⟩]

/-- Global maximum principle for subharmonic functions on a connected noncompact Riemann surface
that are nonpositive outside a compact set `K` and bounded above near a closed discrete set `E`
of isolated poles. -/
theorem subharmonic_nonpos_of_compact_support_and_discrete_poles
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ, ℂ) ω M] [ConnectedSpace M] [NoncompactSpace M]
    {E : Set M} (hE_closed : IsClosed E) (hE_disc : ∀ q ∈ E, ∃ U ∈ 𝓝 q, U ∩ E = {q})
    {v : M → ℝ} (hsub : ∀ x ∉ E, SurfaceSubharmonicAt v x)
    {K : Set M} (hK : IsCompact K) (houter : ∀ x ∉ K, x ∉ E → v x ≤ 0)
    (hpole : ∀ q ∈ E, ∃ C : ℝ, ∀ᶠ x in 𝓝[≠] q, v x ≤ C) :
    ∀ x ∉ E, v x ≤ 0 := by
  have hKE_fin : (K ∩ E).Finite := by
    have hKE_comp : IsCompact (K ∩ E) := hK.inter_right hE_closed
    have hcov : ∀ q ∈ K ∩ E, ∃ U : Set M, IsOpen U ∧ q ∈ U ∧ U ∩ E = {q} := by
      intro q hq
      obtain ⟨W, hW, hWE⟩ := hE_disc q hq.2
      obtain ⟨U, hUW, hUopen, hqU⟩ := mem_nhds_iff.mp hW
      refine ⟨U, hUopen, hqU, subset_antisymm (fun y hy => hWE ▸ ⟨hUW hy.1, hy.2⟩) (by rintro _ rfl; exact ⟨hqU, hq.2⟩)⟩
    choose U hUopen hqU hUE using hcov
    let f : M → Set M := fun q => if h : q ∈ K ∩ E then U q h else ∅
    have hf_open : ∀ q, IsOpen (f q) := fun q => by dsimp only [f]; split_ifs with h; exact hUopen q h; exact isOpen_empty
    have hf_cov : K ∩ E ⊆ ⋃ q ∈ K ∩ E, f q := fun q hq =>
      mem_biUnion hq (by dsimp only [f]; simp only [hq, ↓reduceDIte]; exact hqU q hq)
    obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := hKE_comp.elim_finite_subcover_image (fun q _ => hf_open q) hf_cov
    refine ht_fin.subset ?_
    intro q hq
    obtain ⟨q', hq't, hqq'⟩ := mem_iUnion₂.mp (ht_cov hq)
    have hq'KE : q' ∈ K ∩ E := ht_sub hq't
    dsimp only [f] at hqq'
    simp only [hq'KE, ↓reduceDIte] at hqq'
    have hq_eq : q = q' := by
      have : q ∈ U q' hq'KE ∩ E := ⟨hqq', hq.2⟩
      rw [hUE q' hq'KE] at this; exact this
    rwa [hq_eq]
  have hdisk_pole : ∀ q ∈ K ∩ E, ∃ r > 0, ∃ C : ℝ,
      closedBall (chartAt ℂ q q) r ⊆ (chartAt ℂ q).target ∧
      ((chartAt ℂ q).symm '' closedBall (chartAt ℂ q q) r) ∩ E = {q} ∧
      ∀ z ∈ closedBall (chartAt ℂ q q) r \ {chartAt ℂ q q}, v ((chartAt ℂ q).symm z) ≤ C := by
    intro q hq
    obtain ⟨W₁, hW₁, hW₁E⟩ := hE_disc q hq.2
    obtain ⟨C, hC⟩ := hpole q hq.2
    obtain ⟨W₂, hW₂, hCsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hC
    obtain ⟨V, hVsub, hVopen, hqV⟩ := mem_nhds_iff.mp (inter_mem hW₁ hW₂)
    let e := chartAt ℂ q
    have hqs : q ∈ e.source := mem_chart_source ℂ q
    have hop : IsOpen (e.target ∩ e.symm ⁻¹' V) := e.isOpen_inter_preimage_symm hVopen
    have hmem : e q ∈ e.target ∩ e.symm ⁻¹' V := ⟨e.map_source hqs, by simpa [e.left_inv hqs] using hqV⟩
    obtain ⟨R, hR, hRsub⟩ := Metric.isOpen_iff.mp hop (e q) hmem
    refine ⟨R / 2, by positivity, C,
      (closedBall_subset_ball (by linarith)).trans (fun z hz => (hRsub hz).1), ?_, ?_⟩
    · refine subset_antisymm ?_ (by rintro y hy; rw [mem_singleton_iff.mp hy]; exact ⟨⟨e q, mem_closedBall_self (by positivity), e.left_inv hqs⟩, hq.2⟩)
      rintro _ ⟨⟨z, hz, rfl⟩, hE⟩
      have hzR : z ∈ ball (e q) R := closedBall_subset_ball (by linarith) hz
      have : e.symm z ∈ W₁ ∩ E := ⟨(hVsub (hRsub hzR).2).1, hE⟩
      rw [hW₁E] at this; exact this
    · intro z hz
      have hzR : z ∈ ball (e q) R := closedBall_subset_ball (by linarith) hz.1
      have hne : e.symm z ≠ q := fun heq => hz.2 ((e.right_inv (hRsub hzR).1).symm.trans (congrArg e heq))
      exact hCsub ⟨(hVsub (hRsub hzR).2).2, hne⟩
  choose rp hrp Cp hsub_p hE_p hbd_p using hdisk_pole
  let F : Finset M := hKE_fin.toFinset
  let Dopen (q : M) : Set M :=
    if h : q ∈ K ∩ E then (chartAt ℂ q).symm '' ball (chartAt ℂ q q) (rp q h) else ∅
  let Sbdry (q : M) : Set M :=
    if h : q ∈ K ∩ E then (chartAt ℂ q).symm '' sphere (chartAt ℂ q q) (rp q h) else ∅
  have hDopen_isOpen : ∀ q, IsOpen (Dopen q) := fun q => by
    dsimp only [Dopen]; split_ifs with h
    · exact (chartAt ℂ q).symm.isOpen_image_of_subset_source isOpen_ball
        (ball_subset_closedBall.trans (hsub_p q h))
    · exact isOpen_empty
  have hSbdry_comp : ∀ q, IsCompact (Sbdry q) := fun q => by
    dsimp only [Sbdry]; split_ifs with h
    · exact (isCompact_sphere _ _).image_of_continuousOn
        ((chartAt ℂ q).symm.continuousOn.mono (sphere_subset_closedBall.trans (hsub_p q h)))
    · exact isCompact_empty
  have hSbdry_compl : ∀ q, Sbdry q ⊆ Eᶜ := fun q => by
    dsimp only [Sbdry]; split_ifs with h
    · rintro _ ⟨z, hz, rfl⟩ hE
      have h1 : (chartAt ℂ q).symm z ∈ ((chartAt ℂ q).symm '' closedBall (chartAt ℂ q q) (rp q h)) ∩ E :=
        ⟨⟨z, sphere_subset_closedBall hz, rfl⟩, hE⟩
      rw [hE_p q h] at h1
      have hze : z = chartAt ℂ q q :=
        ((chartAt ℂ q).right_inv (hsub_p q h (sphere_subset_closedBall hz))).symm.trans (congrArg (chartAt ℂ q) h1)
      have hdist : dist z (chartAt ℂ q q) = rp q h := mem_sphere.mp hz
      rw [hze, dist_self] at hdist
      linarith [hrp q h]
    · exact empty_subset _
  let Uopen : Set M := ⋃ q ∈ F, Dopen q
  have hUopen : IsOpen Uopen := isOpen_biUnion fun q _ => hDopen_isOpen q
  let K' : Set M := (K \ Uopen) ∪ ⋃ q ∈ F, Sbdry q
  have hK'_comp : IsCompact K' :=
    (hK.diff hUopen).union (F.isCompact_biUnion fun q _ => hSbdry_comp q)
  have hK'_compl : K' ⊆ Eᶜ := by
    rintro x (⟨hxK, hxU⟩ | hxS)
    · intro hxE
      have hqF : x ∈ F := hKE_fin.mem_toFinset.mpr ⟨hxK, hxE⟩
      apply hxU
      refine mem_biUnion hqF ?_
      dsimp only [Dopen]; simp only [hxK, hxE, mem_inter_iff, and_self, ↓reduceDIte]
      exact ⟨chartAt ℂ x x, mem_ball_self (hrp x ⟨hxK, hxE⟩), (chartAt ℂ x).left_inv (mem_chart_source ℂ x)⟩
    · obtain ⟨q, _, hxq⟩ := mem_iUnion₂.mp hxS
      exact hSbdry_compl q hxq
  have hv_cont_compl : ContinuousOn v Eᶜ :=
    fun x hx => (hsub x hx).1.continuousWithinAt
  have hex_max : ∃ m : ℝ, 0 ≤ m ∧ (∀ y ∈ K', v y ≤ m) ∧ (0 < m → ∃ x₀ ∈ K', v x₀ = m) := by
    by_cases hne : K'.Nonempty
    · obtain ⟨x₀, hx₀, hmax⟩ := hK'_comp.exists_isMaxOn hne (hv_cont_compl.mono hK'_compl)
      refine ⟨max (v x₀) 0, le_max_right _ _, fun y hy => (hmax hy).trans (le_max_left _ _), fun hpos => ?_⟩
      have hvx : v x₀ = max (v x₀) 0 := by
        rcases le_or_gt (v x₀) 0 with hle | hgt
        · exfalso; rw [max_eq_right hle] at hpos; linarith
        · exact (max_eq_left hgt.le).symm
      exact ⟨x₀, hx₀, hvx⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨0, le_refl 0, by simp [hne], fun h => (lt_irrefl 0 h).elim⟩
  obtain ⟨m, hm_nn, hm_K', hm_att⟩ := hex_max
  have hv_le_m : ∀ x ∉ E, v x ≤ m := by
    intro x hxE
    by_cases hxK : x ∈ K
    · by_cases hxU : x ∈ Uopen
      · obtain ⟨q, hqF, hxq⟩ := mem_iUnion₂.mp hxU
        have hqKE : q ∈ K ∩ E := hKE_fin.mem_toFinset.mp hqF
        dsimp only [Dopen] at hxq
        simp only [hqKE, ↓reduceDIte] at hxq
        rcases hxq with ⟨z, hz, rfl⟩
        let e := chartAt ℂ q
        have hze : z ≠ e q := fun heq => hxE (by rw [heq, e.left_inv (mem_chart_source ℂ q)]; exact hqKE.2)
        have hsub_u : ∀ w ∈ ball (e q) (rp q hqKE) \ {e q}, SurfaceSubharmonicAt (v ∘ e.symm) w := by
          intro w hw
          have hw_tgt : w ∈ e.target := hsub_p q hqKE (ball_subset_closedBall hw.1)
          have hw_notE : e.symm w ∉ E := fun hE => hw.2 (by
            have h1 : e.symm w ∈ (e.symm '' closedBall (e q) (rp q hqKE)) ∩ E :=
              ⟨⟨w, ball_subset_closedBall hw.1, rfl⟩, hE⟩
            rw [hE_p q hqKE] at h1
            exact (e.right_inv hw_tgt).symm.trans (congrArg e h1))
          have hve := hsub (e.symm w) hw_notE
          have hback : Tendsto e.symm (𝓝 w) (𝓝 (e.symm w)) := (e.symm.continuousAt hw_tgt).tendsto
          refine ⟨hve.1.comp (e.symm.continuousAt hw_tgt), ?_⟩
          intro g hg hmax
          obtain ⟨G, hG, hGeq⟩ := hg
          have hG_at : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω G (e (e.symm w)) := by
            simpa only [e.right_inv hw_tgt] using hG
          have hG_m : SurfaceHarmonicGerm (fun y => (G (e y)).re) (e.symm w) := by
            have hcm : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (G ∘ e) (e.symm w) :=
              hG_at.comp (e.symm w)
                (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, ℂ)) q) (e.map_target hw_tgt))
            exact ⟨G ∘ e, hcm, .of_forall fun _ => rfl⟩
          have hmax_m : IsLocalMax (fun y => v y - (G (e y)).re) (e.symm w) := by
            have he_cont : Tendsto e (𝓝 (e.symm w)) (𝓝 w) := by
              simpa only [e.right_inv hw_tgt] using (e.continuousAt (e.map_target hw_tgt)).tendsto
            filter_upwards [he_cont.eventually (hmax.and hGeq), e.open_source.mem_nhds (e.map_target hw_tgt)] with y ⟨hmy, hgy⟩ hys
            change v (e.symm (e y)) - g (e y) ≤ v (e.symm w) - g w at hmy
            rw [e.left_inv hys, hgy, hGeq.self_of_nhds] at hmy
            change v y - (G (e y)).re ≤ v (e.symm w) - (G (e (e.symm w))).re
            rwa [e.right_inv hw_tgt]
          filter_upwards [hback.eventually (hve.2 _ hG_m hmax_m), hGeq, e.open_target.mem_nhds hw_tgt] with y hy hgy hyt
          change v (e.symm y) - (G (e (e.symm y))).re = v (e.symm w) - (G (e (e.symm w))).re at hy
          rw [e.right_inv hyt, e.right_inv hw_tgt, ← hgy, ← hGeq.self_of_nhds] at hy
          exact hy
        have hcont_u : ContinuousOn (v ∘ e.symm) (closedBall (e q) (rp q hqKE) \ {e q}) := by
          refine hv_cont_compl.comp (e.symm.continuousOn.mono (fun w hw => hsub_p q hqKE hw.1)) ?_
          intro w hw hE
          have h1 : e.symm w ∈ (e.symm '' closedBall (e q) (rp q hqKE)) ∩ E := ⟨⟨w, hw.1, rfl⟩, hE⟩
          rw [hE_p q hqKE] at h1
          exact hw.2 ((e.right_inv (hsub_p q hqKE hw.1)).symm.trans (congrArg e h1))
        have hedge_u : ∀ w ∈ sphere (e q) (rp q hqKE), (v ∘ e.symm) w ≤ m := fun w hw =>
          hm_K' (e.symm w) (Or.inr (mem_biUnion hqF (by
            dsimp only [Sbdry]; simp only [hqKE, ↓reduceDIte]; exact ⟨w, hw, rfl⟩)))
        exact punctured_disk_subharmonic_max (hrp q hqKE) hcont_u hsub_u (hbd_p q hqKE) hedge_u z ⟨ball_subset_closedBall hz, hze⟩
      · exact hm_K' x (Or.inl ⟨hxK, hxU⟩)
    · exact (houter x hxK hxE).trans hm_nn
  by_cases hm_pos : 0 < m
  · exfalso
    obtain ⟨x₀, hx₀_K', hvx₀⟩ := hm_att hm_pos
    have _ : ConnectedSpace (Eᶜ : Set M) :=
      isConnected_iff_connectedSpace.mp (compl_closed_discrete_isConnected hE_closed hE_disc)
    let S : Set (Eᶜ : Set M) := { y : (Eᶜ : Set M) | v y.1 = m }
    have hS_closed : IsClosed S :=
      isClosed_singleton.preimage (hv_cont_compl.comp_continuous continuous_subtype_val (fun y => y.2))
    have hS_open : IsOpen S := by
      rw [isOpen_iff_mem_nhds]
      intro y hy
      have hyv : v y.1 = m := hy
      have hmax_loc : IsLocalMax (fun z => v z - m) y.1 := by
        filter_upwards [hE_closed.isOpen_compl.mem_nhds y.2] with z hz
        change v z - m ≤ v y.1 - m
        rw [hyv]; linarith [hv_le_m z hz]
      have hev := (hsub y.1 y.2).2 (fun _ => m) (surface_harmonic_const m y.1) hmax_loc
      rw [nhds_subtype_eq_comap]
      refine Filter.mem_comap.mpr ⟨{ z | v z - m = v y.1 - m }, hev, fun z hz => ?_⟩
      change v z.1 = m
      change v z.1 - m = v y.1 - m at hz
      linarith
    have hS_ne : S.Nonempty := ⟨⟨x₀, hK'_compl hx₀_K'⟩, hvx₀⟩
    have hS_univ : S = univ := (isClopen_iff.mp ⟨hS_closed, hS_open⟩).resolve_left hS_ne.ne_empty
    have hex_out : ∃ x₁ : M, x₁ ∉ K ∧ x₁ ∉ E := by
      by_contra! hall
      have hKc : IsOpen (Kᶜ) := hK.isClosed.isOpen_compl
      have hne_Kc : (Kᶜ : Set M).Nonempty := by
        by_contra h
        rw [Set.not_nonempty_iff_eq_empty, compl_empty_iff] at h
        have hcompM : CompactSpace M := ⟨h ▸ hK⟩
        exact (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace M)) hcompM
      obtain ⟨q, hqKc⟩ := hne_Kc
      have hqE : q ∈ E := hall q hqKc
      obtain ⟨W, hW, hWE⟩ := hE_disc q hqE
      obtain ⟨W₀, hW₀W, hW₀open, hqW₀⟩ := mem_nhds_iff.mp hW
      let e := chartAt ℂ q
      have hqs : q ∈ e.source := mem_chart_source ℂ q
      have hop : IsOpen (e.target ∩ e.symm ⁻¹' (W₀ ∩ Kᶜ)) := e.isOpen_inter_preimage_symm (hW₀open.inter hKc)
      have hmem : e q ∈ e.target ∩ e.symm ⁻¹' (W₀ ∩ Kᶜ) :=
        ⟨e.map_source hqs, by simpa [e.left_inv hqs] using And.intro hqW₀ hqKc⟩
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hop (e q) hmem
      let z := e q + (r / 2 : ℝ)
      have hz_ball : z ∈ ball (e q) r := by
        simp only [z, mem_ball, dist_self_add_left, Complex.norm_real,
          Real.norm_of_nonneg (by positivity : 0 ≤ r / 2)]
        linarith
      have hz_ne : z ≠ e q := fun h => by
        have h0 : ((r / 2 : ℝ) : ℂ) = 0 := by linear_combination h
        linarith [Complex.ofReal_eq_zero.mp h0]
      have hzK : e.symm z ∉ K := (hsub hz_ball).2.2
      have hzE : e.symm z ∈ E := hall (e.symm z) hzK
      have h1 : e.symm z ∈ W ∩ E := ⟨hW₀W (hsub hz_ball).2.1, hzE⟩
      rw [hWE] at h1
      exact hz_ne ((e.right_inv (hsub hz_ball).1).symm.trans (congrArg e h1))
    obtain ⟨x₁, hx₁K, hx₁E⟩ := hex_out
    have hm_eq : v x₁ = m := by
      have : (⟨x₁, hx₁E⟩ : (Eᶜ : Set M)) ∈ S := by rw [hS_univ]; exact mem_univ _
      exact this
    linarith [houter x₁ hx₁K hx₁E]
  · intro x hxE
    exact (hv_le_m x hxE).trans (le_of_not_gt hm_pos)

/-! ### 5. Compact-Support Perron Green Class & Hyperbolic/Parabolic Dichotomy -/

def PerronGreenClass (M : Type*) [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] (p : M) :
    Set (openSurfacePuncture p → ℝ) :=
  { u | (∀ x, SurfaceSubharmonicAt u x) ∧
        (∃ K : Set M, IsCompact K ∧ ∀ x : openSurfacePuncture p, x.1 ∉ K → u x ≤ 0) ∧
        (∃ C : ℝ, ∀ᶠ z in 𝓝[≠] (chartAt ℂ p p),
          openSetExtension (openSurfacePuncture p) u ((chartAt ℂ p).symm z) ≤
            -Real.log ‖z - chartAt ℂ p p‖ + C) }

def HasPerronGreenFunction (M : Type*) [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] (p : M) : Prop :=
  ∀ x : openSurfacePuncture p, BddAbove ((fun u : PerronGreenClass M p => u.1 x) '' univ)

def IsParabolicSurface (M : Type*) [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] (p : M) : Prop :=
  ∀ x : openSurfacePuncture p, ∀ B : ℝ, ∃ u ∈ PerronGreenClass M p, B < u x

def perronGreenFn {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] (p : M)
    (x : openSurfacePuncture p) : ℝ :=
  ⨆ u : PerronGreenClass M p, u.1 x

theorem perronGreenClass_zero {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ, ℂ) ω M] (p : M) :
    (fun _ : openSurfacePuncture p => (0 : ℝ)) ∈ PerronGreenClass M p := by
  refine ⟨fun x => (surface_harmonic_const 0 x).subharmonicAt, ⟨∅, isCompact_empty, fun _ _ => le_refl 0⟩, ?_⟩
  refine ⟨0, ?_⟩
  let e := chartAt ℂ p
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (e p) one_pos)] with z hne hball
  have h0 : openSetExtension (openSurfacePuncture p) (fun _ => (0 : ℝ)) (e.symm z) = 0 := by
    by_cases h : e.symm z ∈ (openSurfacePuncture p : Set M)
    · exact openSetExtension_val _ _ ⟨e.symm z, h⟩
    · simp [openSetExtension]
  rw [h0, add_zero]
  have hnorm : ‖z - e p‖ ≤ 1 := by simpa only [dist_eq_norm] using (mem_ball.mp hball).le
  have hlog : Real.log ‖z - e p‖ ≤ 0 := Real.log_nonpos (norm_nonneg _) hnorm
  linarith

theorem perronGreenClass_max {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] (p : M)
    {u v : openSurfacePuncture p → ℝ} (hu : u ∈ PerronGreenClass M p) (hv : v ∈ PerronGreenClass M p) :
    (fun x => max (u x) (v x)) ∈ PerronGreenClass M p := by
  rcases hu with ⟨hsu, ⟨Ku, hKu, houtu⟩, ⟨Cu, hpu⟩⟩
  rcases hv with ⟨hsv, ⟨Kv, hKv, houtv⟩, ⟨Cv, hpv⟩⟩
  refine ⟨fun x => surface_subharmonic_max (hsu x) (hsv x),
    ⟨Ku ∪ Kv, hKu.union hKv, fun x hx => max_le (houtu x fun h => hx (Or.inl h)) (houtv x fun h => hx (Or.inr h))⟩,
    ⟨max Cu Cv, ?_⟩⟩
  let e := chartAt ℂ p
  have ps : p ∈ e.source := mem_chart_source ℂ p
  filter_upwards [hpu, hpv, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (e.open_target.mem_nhds (e.map_source ps))] with z hzu hzv hne ht
  have hnz : e.symm z ≠ p := fun eq => hne ((e.right_inv ht).symm.trans (congrArg e eq))
  let w : openSurfacePuncture p := ⟨e.symm z, hnz⟩
  have h1 : openSetExtension (openSurfacePuncture p) (fun x => max (u x) (v x)) (e.symm z) = max (u w) (v w) :=
    openSetExtension_val _ _ w
  have huw : openSetExtension (openSurfacePuncture p) u (e.symm z) = u w := openSetExtension_val _ _ w
  have hvw : openSetExtension (openSurfacePuncture p) v (e.symm z) = v w := openSetExtension_val _ _ w
  rw [huw] at hzu; rw [hvw] at hzv; rw [h1]
  exact max_le (hzu.trans (by linarith [le_max_left Cu Cv])) (hzv.trans (by linarith [le_max_right Cu Cv]))

theorem perronGreenClass_exists_local_pole {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M] (p : M) :
    ∃ r > 0, ∃ (_ : closedBall (chartAt ℂ p p) r ⊆ (chartAt ℂ p).target),
    ∃ u₀ ∈ PerronGreenClass M p,
      (∀ x, 0 ≤ u₀ x) ∧
      (∀ z ∈ closedBall (chartAt ℂ p p) r \ {chartAt ℂ p p},
        openSetExtension (openSurfacePuncture p) u₀ ((chartAt ℂ p).symm z) =
          -Real.log (‖z - chartAt ℂ p p‖ / r)) ∧
      (∃ x : openSurfacePuncture p, 0 < u₀ x) := by
  let e := chartAt ℂ p
  have ps : p ∈ e.source := mem_chart_source ℂ p
  obtain ⟨R, hR, hRsub⟩ := Metric.isOpen_iff.mp e.open_target (e p) (e.map_source ps)
  let r : ℝ := R / 2
  have hr : 0 < r := by positivity
  have hcl : closedBall (e p) r ⊆ e.target := (closedBall_subset_ball (by dsimp [r]; linarith)).trans hRsub
  let K : Set M := e.symm '' closedBall (e p) r
  have hK_comp : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn (e.symm.continuousOn.mono hcl)
  let u₀ : openSurfacePuncture p → ℝ := fun x =>
    if x.1 ∈ K then max (-Real.log (‖e x.1 - e p‖ / r)) 0 else 0
  have hu₀_nn : ∀ x, 0 ≤ u₀ x := fun x => by dsimp only [u₀]; split_ifs; exact le_max_right _ _; exact le_refl 0
  have hu₀_eq_ball : ∀ z ∈ closedBall (e p) r \ {e p},
      openSetExtension (openSurfacePuncture p) u₀ (e.symm z) = -Real.log (‖z - e p‖ / r) := by
    intro z hz
    have hne : e.symm z ≠ p := fun eq => hz.2 ((e.right_inv (hcl hz.1)).symm.trans (congrArg e eq))
    let w : openSurfacePuncture p := ⟨e.symm z, hne⟩
    rw [openSetExtension_val _ _ w]
    have hwK : e.symm z ∈ K := ⟨z, hz.1, rfl⟩
    dsimp only [u₀, w]
    simp only [hwK, ↓reduceIte, e.right_inv (hcl hz.1)]
    have hle : ‖z - e p‖ / r ≤ 1 := (div_le_one hr).mpr (by simpa [mem_closedBall, dist_eq_norm] using hz.1)
    have hlog : Real.log (‖z - e p‖ / r) ≤ 0 := Real.log_nonpos (by positivity) hle
    exact max_eq_left (by linarith)
  have hu₀_sub : ∀ x : openSurfacePuncture p, SurfaceSubharmonicAt u₀ x := by
    intro x
    by_cases hxD : x.1 ∈ e.symm '' ball (e p) R
    · have hxe : x.1 ∈ e.source := by rcases hxD with ⟨z, hz, hzx⟩; rw [← hzx]; exact e.map_target (hRsub hz)
      have hne_ep : e x.1 ≠ e p := fun heq => x.2 ((e.left_inv hxe).symm.trans (congrArg e.symm heq |>.trans (e.left_inv ps)))
      let g : openSurfacePuncture p → ℝ := fun y => -Real.log (‖e y.1 - e p‖ / r)
      have hg_harm : SurfaceHarmonicGerm g x := by
        have h1 : HarmonicAt (fun z : ℂ => Real.log ‖z - e p‖) (e x.1) :=
          (analyticAt_id.sub (analyticAt_const (v := e p))).harmonicAt_log_norm (sub_ne_zero.mpr hne_ep)
        have h2 : HarmonicAt (fun z : ℂ => -(Real.log ‖z - e p‖ - Real.log r)) (e x.1) :=
          (h1.sub (harmonicAt_const (c := Real.log r))).neg
        have h3 : HarmonicAt (fun z : ℂ => -Real.log (‖z - e p‖ / r)) (e x.1) := by
          refine (harmonicAt_congr_nhds ?_).mp h2
          filter_upwards [(isOpen_ne (x := e p)).mem_nhds hne_ep] with z hz
          rw [Real.log_div (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz)) hr.ne']
        obtain ⟨ρ, hρ, hsubρ⟩ := Metric.isOpen_iff.mp (isOpen_setOfPred_harmonicAt _) (e x.1) h3
        obtain ⟨F, hF_an, hF_re⟩ := HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq
          (f := fun z => -Real.log (‖z - e p‖ / r)) (z := e x.1) (R := ρ) (fun _ hz => hsubρ hz)
        have hcm : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun y : openSurfacePuncture p => F (e y.1)) x :=
          ((hF_an (e x.1) (mem_ball_self hρ)).contDiffAt.contMDiffAt.comp x.1
            (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, ℂ)) p) hxe)).comp x
            (contMDiff_subtype_val (I := 𝓘(ℂ, ℂ)) (U := openSurfacePuncture p)).contMDiffAt
        refine ⟨fun y => F (e y.1), hcm, ?_⟩
        have hcont_e : ContinuousAt (fun y : openSurfacePuncture p => e y.1) x :=
          (e.continuousAt hxe).comp continuous_subtype_val.continuousAt
        filter_upwards [hcont_e.eventually (ball_mem_nhds (e x.1) hρ)] with y hy using (hF_re hy).symm
      have hev : (fun y : openSurfacePuncture p => max (g y) 0) =ᶠ[𝓝 x] u₀ := by
        have hopD : IsOpen (e.symm '' ball (e p) R) := e.symm.isOpen_image_of_subset_source isOpen_ball hRsub
        filter_upwards [(hopD.preimage continuous_subtype_val).mem_nhds hxD] with y hy
        rcases hy with ⟨z, hzR, hzy⟩
        have hy_e : e y.1 = z := by rw [← hzy, e.right_inv (hRsub hzR)]
        dsimp only [u₀, g]
        by_cases hzcl : z ∈ closedBall (e p) r
        · have hyK : y.1 ∈ K := ⟨z, hzcl, hzy⟩
          simp only [hyK, ↓reduceIte]
        · have hyK : y.1 ∉ K := by
            rintro ⟨z', hz', hz'y⟩
            have hzz' : z = z' := by rw [← hy_e, ← hz'y, e.right_inv (hcl hz')]
            exact hzcl (hzz' ▸ hz')
          simp only [hyK, ↓reduceIte, hy_e]
          have hgt : r < ‖z - e p‖ := by simpa [mem_closedBall, dist_eq_norm, not_le] using hzcl
          have hlog : 0 ≤ Real.log (‖z - e p‖ / r) := Real.log_nonneg ((one_le_div hr).mpr hgt.le)
          exact max_eq_right (by linarith)
      exact surface_subharmonic_congr_nhds hev (surface_subharmonic_max hg_harm.subharmonicAt (surface_harmonic_const 0 x).subharmonicAt)
    · have hK_sub : K ⊆ e.symm '' ball (e p) R := image_mono (closedBall_subset_ball (by dsimp [r]; linarith))
      have hxKc : x.1 ∈ Kᶜ := fun h => hxD (hK_sub h)
      have hev : (fun _ : openSurfacePuncture p => (0 : ℝ)) =ᶠ[𝓝 x] u₀ := by
        filter_upwards [(hK_comp.isClosed.isOpen_compl.preimage continuous_subtype_val).mem_nhds hxKc] with y hy
        have hyK : y.1 ∉ K := hy
        dsimp only [u₀]; simp only [hyK, ↓reduceIte]
      exact surface_subharmonic_congr_nhds hev (surface_harmonic_const 0 x).subharmonicAt
  have hu₀_mem : u₀ ∈ PerronGreenClass M p := by
    refine ⟨hu₀_sub, ⟨K, hK_comp, fun x hx => by dsimp only [u₀]; simp only [hx, ↓reduceIte, le_refl]⟩, ⟨Real.log r, ?_⟩⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds (e p) hr)] with z hne hz
    rw [hu₀_eq_ball z ⟨hz, hne⟩, Real.log_div (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)) hr.ne']
    linarith
  let z₁ : ℂ := e p + (r / 2 : ℝ)
  have hz₁_cl : z₁ ∈ closedBall (e p) r := by
    simp only [z₁, mem_closedBall, dist_self_add_left, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ r / 2)]
    linarith
  have hz₁_ne : z₁ ≠ e p := fun h => by
    have h0 : ((r / 2 : ℝ) : ℂ) = 0 := by linear_combination h
    linarith [Complex.ofReal_eq_zero.mp h0]
  have hx₁_ne : e.symm z₁ ≠ p := fun eq => hz₁_ne ((e.right_inv (hcl hz₁_cl)).symm.trans (congrArg e eq))
  have hx₁_pos : 0 < u₀ ⟨e.symm z₁, hx₁_ne⟩ := by
    have h1 := hu₀_eq_ball z₁ ⟨hz₁_cl, hz₁_ne⟩
    have h2 : openSetExtension (openSurfacePuncture p) u₀ (⟨e.symm z₁, hx₁_ne⟩ : openSurfacePuncture p).1 =
        u₀ ⟨e.symm z₁, hx₁_ne⟩ := openSetExtension_val _ _ _
    rw [← h2, h1]
    have hnorm : ‖z₁ - e p‖ = r / 2 := by
      simp [z₁, Complex.norm_real, abs_of_pos hr]
    rw [hnorm]
    have hdiv : (r / 2) / r = 1 / 2 := by field_simp [hr.ne']
    rw [hdiv]
    have : Real.log (1 / 2) < 0 := Real.log_neg (by norm_num) (by norm_num)
    linarith
  exact ⟨r, hr, hcl, u₀, hu₀_mem, hu₀_nn, hu₀_eq_ball, ⟨⟨e.symm z₁, hx₁_ne⟩, hx₁_pos⟩⟩

theorem perronGreenClass_harmonic_replacement {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M] [ConnectedSpace M] [NoncompactSpace M] (p : M)
    {e : OpenPartialHomeomorph (openSurfacePuncture p) ℂ}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ) ω (openSurfacePuncture p))
    {c : ℂ} {r : ℝ} (hr : 0 < r) (hdom : closedBall c r ⊆ e.target)
    {u : openSurfacePuncture p → ℝ} (hu : u ∈ PerronGreenClass M p) :
    ∃ v ∈ PerronGreenClass M p, u ≤ v ∧ HarmonicOnNhd (v ∘ e.symm) (ball c r) := by
  have _ : ConnectedSpace (openSurfacePuncture p) := openSurfacePuncture_connected p
  have _ : NoncompactSpace (openSurfacePuncture p) := openSurfacePuncture_noncompact p
  obtain ⟨v, hsv, huv, hout, hharm⟩ := harmonic_replacement_on_chart_disk he hr hdom hu.1
  rcases hu with ⟨_, ⟨K, hK, hKout⟩, ⟨C, hCp⟩⟩
  let K_disk : Set M := Subtype.val '' (e.symm '' closedBall c r)
  have hK_disk_comp : IsCompact K_disk :=
    ((isCompact_closedBall c r).image_of_continuousOn (e.symm.continuousOn.mono hdom)).image continuous_subtype_val
  have hv_mem : v ∈ PerronGreenClass M p := by
    refine ⟨hsv, ⟨K ∪ K_disk, hK.union hK_disk_comp, fun x hx => ?_⟩, ⟨C, ?_⟩⟩
    · have hx_not_ball : x ∉ e.symm '' ball c r := by
        rintro ⟨z, hz, rfl⟩
        exact hx (Or.inr ⟨e.symm z, ⟨z, ball_subset_closedBall hz, rfl⟩, rfl⟩)
      rw [hout hx_not_ball]
      exact hKout x (fun h => hx (Or.inl h))
    · have hp_not_disk : p ∉ K_disk := by
        rintro ⟨w, _, hw⟩; exact w.2 hw
      let a := chartAt ℂ p
      have ps : p ∈ a.source := mem_chart_source ℂ p
      have hback : Tendsto a.symm (𝓝 (a p)) (𝓝 p) := by
        simpa only [a.left_inv ps] using (a.symm.continuousAt (a.map_source ps)).tendsto
      filter_upwards [hCp, self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (a.open_target.mem_nhds (a.map_source ps)),
        mem_nhdsWithin_of_mem_nhds (hback.eventually (hK_disk_comp.isClosed.isOpen_compl.mem_nhds hp_not_disk))] with z hz hne ht hnotD
      have hnz : a.symm z ≠ p := fun eq => hne ((a.right_inv ht).symm.trans (congrArg a eq))
      let w : openSurfacePuncture p := ⟨a.symm z, hnz⟩
      have hw_not_ball : w ∉ e.symm '' ball c r := by
        rintro ⟨ζ, hζ, hζw⟩
        exact hnotD ⟨w, ⟨ζ, ball_subset_closedBall hζ, hζw⟩, rfl⟩
      rw [openSetExtension_val _ _ w, hout hw_not_ball]
      rw [openSetExtension_val _ _ w] at hz
      exact hz
  exact ⟨v, hv_mem, huv, hharm⟩

theorem perron_green_dichotomy {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ, ℂ) ω M] [ConnectedSpace M] [NoncompactSpace M] (p : M) :
    HasPerronGreenFunction M p ∨ IsParabolicSurface M p := by
  have _ : ConnectedSpace (openSurfacePuncture p) := openSurfacePuncture_connected p
  let S : Set (openSurfacePuncture p) :=
    { x | BddAbove ((fun u : PerronGreenClass M p => u.1 x) '' univ) }
  have hlocal : ∀ x₀ : openSurfacePuncture p, ∃ U : Set (openSurfacePuncture p),
      IsOpen U ∧ x₀ ∈ U ∧
      (∀ y ∈ U, ∀ u ∈ PerronGreenClass M p, ∃ v ∈ PerronGreenClass M p,
        u y ≤ v y ∧ v y ≤ 3 * v x₀ ∧ v x₀ ≤ 3 * v y ∧ u x₀ ≤ v x₀) := by
    intro x₀
    let e := chartAt ℂ x₀
    have hxs : x₀ ∈ e.source := mem_chart_source ℂ x₀
    obtain ⟨R, hR, hRsub⟩ := Metric.isOpen_iff.mp e.open_target (e x₀) (e.map_source hxs)
    let r : ℝ := R / 4
    have hr : 0 < r := by positivity
    have hdom : closedBall (e x₀) (2 * r) ⊆ e.target :=
      (closedBall_subset_ball (by dsimp [r]; linarith)).trans hRsub
    let U := e.symm '' ball (e x₀) r
    have hU_open : IsOpen U := e.symm.isOpen_image_of_subset_source isOpen_ball
      ((ball_subset_ball (by linarith)).trans (ball_subset_closedBall.trans hdom))
    refine ⟨U, hU_open, ⟨e x₀, mem_ball_self hr, e.left_inv hxs⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩ u hu
    let u₁ : openSurfacePuncture p → ℝ := fun w => max (u w) 0
    have hu₁ : u₁ ∈ PerronGreenClass M p := perronGreenClass_max p hu (perronGreenClass_zero p)
    obtain ⟨v, hv, hu₁v, hharm⟩ := perronGreenClass_harmonic_replacement p
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, ℂ)) x₀) (by positivity : 0 < 2 * r) hdom hu₁
    have hv_nn : ∀ w ∈ ball (e x₀) (2 * r), 0 ≤ (v ∘ e.symm) w := fun w _ =>
      (le_max_right (u (e.symm w)) 0).trans (hu₁v (e.symm w))
    have hhar := harmonic_disk_harnack hr hharm hv_nn z hz
    have hvx₀ : (v ∘ e.symm) (e x₀) = v x₀ := congrArg v (e.left_inv hxs)
    rw [hvx₀] at hhar
    exact ⟨v, hv, (le_max_left _ _).trans (hu₁v (e.symm z)), hhar.1, hhar.2, (le_max_left _ _).trans (hu₁v x₀)⟩
  have hS_open : IsOpen S := by
    rw [isOpen_iff_forall_mem_open]
    intro x₀ hx₀
    obtain ⟨C, hC⟩ := hx₀
    obtain ⟨U, hUopen, hx₀U, hU⟩ := hlocal x₀
    refine ⟨U, ?_, hUopen, hx₀U⟩
    intro y hyU
    refine ⟨3 * max C 0, ?_⟩
    rintro _ ⟨⟨u, hu⟩, _, rfl⟩
    obtain ⟨v, hv, huy, hvy, _, _⟩ := hU y hyU u hu
    have hvC : v x₀ ≤ C := hC ⟨⟨v, hv⟩, mem_univ _, rfl⟩
    linarith [le_max_left C 0]
  have hS_closed : IsClosed S := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro x₀ hx₀
    obtain ⟨U, hUopen, hx₀U, hU⟩ := hlocal x₀
    refine ⟨U, ?_, hUopen, hx₀U⟩
    intro y hyU hyS
    obtain ⟨C, hC⟩ := hyS
    apply hx₀
    refine ⟨3 * max C 0, ?_⟩
    rintro _ ⟨⟨u, hu⟩, _, rfl⟩
    obtain ⟨v, hv, _, _, hvx, hux⟩ := hU y hyU u hu
    have hvyC : v y ≤ C := hC ⟨⟨v, hv⟩, mem_univ _, rfl⟩
    linarith [le_max_left C 0]
  rcases isClopen_iff.mp ⟨hS_closed, hS_open⟩ with hEmpty | hUniv
  · right
    intro x B
    have hx_not : x ∉ S := by rw [hEmpty]; exact notMem_empty x
    by_contra! hall
    exact hx_not ⟨B, by rintro _ ⟨⟨u, hu⟩, _, rfl⟩; exact hall u hu⟩
  · left
    intro x
    have : x ∈ S := by rw [hUniv]; exact mem_univ x
    exact this

theorem perronGreenFn_properties {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ, ℂ) ω M] [ConnectedSpace M] [NoncompactSpace M] (p : M)
    (hhyp : HasPerronGreenFunction M p) :
    (∀ x, SurfaceHarmonicGerm (perronGreenFn p) x) ∧
    (∀ x, 0 < perronGreenFn p x) ∧
    (∃ C : ℝ, ∀ᶠ z in 𝓝[≠] (chartAt ℂ p p),
      |openSetExtension (openSurfacePuncture p) (perronGreenFn p) ((chartAt ℂ p).symm z) -
        (-Real.log ‖z - chartAt ℂ p p‖)| ≤ C) ∧
    (∀ δ > 0, ∃ x : openSurfacePuncture p, perronGreenFn p x < δ) := by
  have _ : ConnectedSpace (openSurfacePuncture p) := openSurfacePuncture_connected p
  have _ : NoncompactSpace (openSurfacePuncture p) := openSurfacePuncture_noncompact p
  have hclass_ne : (PerronGreenClass M p).Nonempty := ⟨_, perronGreenClass_zero p⟩
  have hdir : ∀ f ∈ PerronGreenClass M p, ∀ g ∈ PerronGreenClass M p,
      ∃ h ∈ PerronGreenClass M p, f ≤ h ∧ g ≤ h := fun f hf g hg =>
    ⟨fun x => max (f x) (g x), perronGreenClass_max p hf hg, fun _ => le_max_left _ _, fun _ => le_max_right _ _⟩
  have hharm : ∀ x : openSurfacePuncture p, SurfaceHarmonicGerm (perronGreenFn p) x := by
    intro x₀
    let e := chartAt ℂ x₀
    have hxs : x₀ ∈ e.source := mem_chart_source ℂ x₀
    obtain ⟨R, hR, hRsub⟩ := Metric.isOpen_iff.mp e.open_target (e x₀) (e.map_source hxs)
    let r : ℝ := R / 4
    have hr : 0 < r := by positivity
    have hdom2 : closedBall (e x₀) (2 * r) ⊆ e.target :=
      (closedBall_subset_ball (by dsimp [r]; linarith)).trans hRsub
    have hdom1 : closedBall (e x₀) r ⊆ e.target :=
      (closedBall_subset_closedBall (by linarith)).trans hdom2
    obtain ⟨C, hC⟩ := hhyp x₀
    have hbd : ∀ f ∈ PerronGreenClass M p, ∀ z ∈ ball (e x₀) r, f (e.symm z) ≤ 3 * max C 0 := by
      intro f hf z hz
      let f₁ := fun w => max (f w) 0
      have hf₁ : f₁ ∈ PerronGreenClass M p := perronGreenClass_max p hf (perronGreenClass_zero p)
      obtain ⟨v, hv, hf₁v, hhv⟩ := perronGreenClass_harmonic_replacement p
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, ℂ)) x₀) (by positivity : 0 < 2 * r) hdom2 hf₁
      have hv_nn : ∀ w ∈ ball (e x₀) (2 * r), 0 ≤ (v ∘ e.symm) w := fun w _ =>
        (le_max_right (f (e.symm w)) 0).trans (hf₁v (e.symm w))
      have hhar := harmonic_disk_harnack hr hhv hv_nn z hz
      have hvx₀ : (v ∘ e.symm) (e x₀) = v x₀ := congrArg v (e.left_inv hxs)
      rw [hvx₀] at hhar
      have hvC : v x₀ ≤ C := hC ⟨⟨v, hv⟩, mem_univ _, rfl⟩
      have hvz : v (e.symm z) ≤ 3 * v x₀ := hhar.1
      exact ((le_max_left _ _).trans (hf₁v (e.symm z))).trans (by linarith [hvz, le_max_left C 0, hvC])
    have hlift : ∀ f ∈ PerronGreenClass M p, ∃ g ∈ PerronGreenClass M p,
        f ≤ g ∧ HarmonicOnNhd (g ∘ e.symm) (ball (e x₀) r) := fun f hf =>
      perronGreenClass_harmonic_replacement p
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, ℂ)) x₀) hr hdom1 hf
    have hharm_ball : HarmonicOnNhd (perronGreenFn p ∘ e.symm) (ball (e x₀) r) :=
      directed_harmonic_perron_envelope hclass_ne hdir e.symm hbd hlift
    exact (surface_harmonic_germ_in_chart (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, ℂ)) x₀) hxs).mpr
      (hharm_ball (e x₀) (mem_ball_self hr))
  obtain ⟨r₀, hr₀, hcl₀, u₀, hu₀_mem, hu₀_nn, hu₀_eq, ⟨x_pos, hx_pos⟩⟩ :=
    perronGreenClass_exists_local_pole p
  have hle_G : ∀ u ∈ PerronGreenClass M p, ∀ x, u x ≤ perronGreenFn p x := fun u hu x => by
    have hbdd : BddAbove (range (fun f : PerronGreenClass M p => f.1 x)) := by
      simpa only [image_univ] using hhyp x
    exact le_ciSup hbdd ⟨u, hu⟩
  have hG_nn : ∀ x, 0 ≤ perronGreenFn p x := fun x =>
    (hu₀_nn x).trans (hle_G u₀ hu₀_mem x)
  have hG_pos_some : ∃ x, 0 < perronGreenFn p x := ⟨x_pos, hx_pos.trans_le (hle_G u₀ hu₀_mem x_pos)⟩
  have hG_pos : ∀ x, 0 < perronGreenFn p x := by
    have hneg := harmonic_negative_of_one_negative (fun x => (hharm x).neg)
      (fun x => by linarith [hG_nn x]) (hG_pos_some.imp fun x hx => by linarith)
    intro x; linarith [hneg x]
  have hpole_asymp : ∃ C : ℝ, ∀ᶠ z in 𝓝[≠] (chartAt ℂ p p),
      |openSetExtension (openSurfacePuncture p) (perronGreenFn p) ((chartAt ℂ p).symm z) -
        (-Real.log ‖z - chartAt ℂ p p‖)| ≤ C := by
    let e := chartAt ℂ p
    have hD_notp : ∀ z ∈ closedBall (e p) r₀ \ {e p}, e.symm z ≠ p := fun z hz heq =>
      hz.2 ((e.right_inv (hcl₀ hz.1)).symm.trans (congrArg e heq))
    have hcont_ext : ∀ f : openSurfacePuncture p → ℝ, (∀ x, ContinuousAt f x) →
        ContinuousOn (fun z => openSetExtension (openSurfacePuncture p) f (e.symm z))
          (closedBall (e p) r₀ \ {e p}) := by
      intro f hf z hz
      have hne_p := hD_notp z hz
      let w : openSurfacePuncture p := ⟨e.symm z, hne_p⟩
      have hemb := (openSurfacePuncture p).isOpen.isOpenEmbedding_subtypeVal
      have hf_at : ContinuousAt (openSetExtension (openSurfacePuncture p) f) (e.symm z) := by
        rw [← hemb.continuousAt_iff (x := w)]
        exact (hf w).congr (.of_forall fun y => (openSetExtension_val _ _ y).symm)
      exact (hf_at.comp (e.symm.continuousAt (hcl₀ hz.1))).continuousWithinAt
    have hG_cont_S : ContinuousOn (fun z => openSetExtension (openSurfacePuncture p) (perronGreenFn p) (e.symm z))
        (sphere (e p) r₀) :=
      (hcont_ext (perronGreenFn p) (fun x => (hharm x).subharmonicAt.1)).mono
        (fun z hz => ⟨sphere_subset_closedBall hz, fun h => by
          have h1 : dist z (e p) = r₀ := mem_sphere.mp hz
          rw [h, dist_self] at h1; linarith⟩)
    have hS_ne : (sphere (e p) r₀).Nonempty := ⟨e p + (r₀ : ℂ), by
      simp [Complex.norm_real, Real.norm_of_nonneg hr₀.le]⟩
    obtain ⟨z_max, hz_max, hM_max⟩ := (isCompact_sphere (e p) r₀).exists_isMaxOn hS_ne hG_cont_S
    let M_bd : ℝ := max (openSetExtension (openSurfacePuncture p) (perronGreenFn p) (e.symm z_max)) 0
    have hu_upper : ∀ u ∈ PerronGreenClass M p, ∀ z ∈ closedBall (e p) r₀ \ {e p},
        openSetExtension (openSurfacePuncture p) u (e.symm z) ≤ -Real.log (‖z - e p‖ / r₀) + M_bd := by
      intro u hu z hz
      rcases hu with ⟨hsu, hK_u, ⟨Cu, hCu⟩⟩
      let w : ℂ → ℝ := fun ζ => openSetExtension (openSurfacePuncture p) u (e.symm ζ) + Real.log (‖ζ - e p‖ / r₀)
      have hw_cont : ContinuousOn w (closedBall (e p) r₀ \ {e p}) := by
        refine (hcont_ext u (fun x => (hsu x).1)).add ?_
        refine ContinuousOn.log (((continuous_id.sub continuous_const).norm.div_const r₀).continuousOn) ?_
        intro ζ hζ; exact div_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hζ.2)) hr₀.ne'
      have hw_sub : ∀ ζ ∈ ball (e p) r₀ \ {e p}, SurfaceSubharmonicAt w ζ := by
        intro ζ hζ
        have hζ_tgt : ζ ∈ e.target := hcl₀ (ball_subset_closedBall hζ.1)
        have hζ_ne : e.symm ζ ≠ p := hD_notp ζ ⟨ball_subset_closedBall hζ.1, hζ.2⟩
        let xζ : openSurfacePuncture p := ⟨e.symm ζ, hζ_ne⟩
        have hlog_harm : SurfaceHarmonicGerm (fun y : ℂ => -Real.log (‖y - e p‖ / r₀)) ζ := by
          have h1 : HarmonicAt (fun y : ℂ => Real.log ‖y - e p‖) ζ :=
            (analyticAt_id.sub (analyticAt_const (v := e p))).harmonicAt_log_norm (sub_ne_zero.mpr hζ.2)
          have h2 : HarmonicAt (fun y : ℂ => -(Real.log ‖y - e p‖ - Real.log r₀)) ζ :=
            (h1.sub (harmonicAt_const (c := Real.log r₀))).neg
          have h3 : HarmonicAt (fun y : ℂ => -Real.log (‖y - e p‖ / r₀)) ζ := by
            refine (harmonicAt_congr_nhds ?_).mp h2
            filter_upwards [(isOpen_ne (x := e p)).mem_nhds hζ.2] with y hy
            rw [Real.log_div (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy)) hr₀.ne']
          obtain ⟨ρ, hρ, hsubρ⟩ := Metric.isOpen_iff.mp (isOpen_setOfPred_harmonicAt _) ζ h3
          obtain ⟨F, hF_an, hF_re⟩ := HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq
            (f := fun y => -Real.log (‖y - e p‖ / r₀)) (z := ζ) (R := ρ) (fun _ hy => hsubρ hy)
          refine ⟨F, (hF_an ζ (mem_ball_self hρ)).contDiffAt.contMDiffAt, ?_⟩
          filter_upwards [ball_mem_nhds ζ hρ] with y hy using (hF_re hy).symm
        have hu_sub_ζ : SurfaceSubharmonicAt (fun y => openSetExtension (openSurfacePuncture p) u (e.symm y)) ζ := by
          have hemb := (openSurfacePuncture p).isOpen.isOpenEmbedding_subtypeVal
          have hcont_ext_u : ContinuousAt (openSetExtension (openSurfacePuncture p) u) (e.symm ζ) := by
            rw [← hemb.continuousAt_iff (x := xζ)]
            exact (hsu xζ).1.congr (.of_forall fun y => (openSetExtension_val _ _ y).symm)
          refine ⟨hcont_ext_u.comp (e.symm.continuousAt hζ_tgt), ?_⟩
          intro g hg hmax
          obtain ⟨G, hG, hGeq⟩ := hg
          have hG_at : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω G (e (e.symm ζ)) := by
            simpa only [e.right_inv hζ_tgt] using hG
          have hG_m : SurfaceHarmonicGerm (fun y : openSurfacePuncture p => (G (e y.1)).re) xζ := by
            have hcm : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun y : openSurfacePuncture p => G (e y.1)) xζ :=
              (hG_at.comp xζ.1
                (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, ℂ)) p)
                  (e.map_target hζ_tgt))).comp xζ (contMDiff_subtype_val (I := 𝓘(ℂ, ℂ)) (U := openSurfacePuncture p)).contMDiffAt
            exact ⟨fun y => G (e y.1), hcm, .of_forall fun _ => rfl⟩
          have hmax_m : IsLocalMax (fun y : openSurfacePuncture p => u y - (G (e y.1)).re) xζ := by
            have he_cont : Tendsto (fun y : openSurfacePuncture p => e y.1) (𝓝 xζ) (𝓝 ζ) := by
              have h1 := (e.continuousAt (e.map_target hζ_tgt)).tendsto.comp
                ((continuous_subtype_val (p := fun y => y ∈ (openSurfacePuncture p : Set M))).continuousAt (x := xζ)).tendsto
              simpa only [Function.comp_def, xζ, e.right_inv hζ_tgt] using h1
            filter_upwards [he_cont.eventually (hmax.and hGeq),
              (e.open_source.preimage continuous_subtype_val).mem_nhds (e.map_target hζ_tgt)] with y ⟨hmy, hgy⟩ hys
            change openSetExtension (openSurfacePuncture p) u (e.symm (e y.1)) - g (e y.1) ≤
              openSetExtension (openSurfacePuncture p) u (e.symm ζ) - g ζ at hmy
            rw [e.left_inv hys, openSetExtension_val _ _ y, openSetExtension_val _ _ xζ, hgy, hGeq.self_of_nhds] at hmy
            change u y - (G (e y.1)).re ≤ u xζ - (G (e (e.symm ζ))).re
            rwa [e.right_inv hζ_tgt]
          have hev_m := (hsu xζ).2 _ hG_m hmax_m
          have hback : Tendsto e.symm (𝓝 ζ) (𝓝 (e.symm ζ)) := (e.symm.continuousAt hζ_tgt).tendsto
          have hev_M : ∀ᶠ y in 𝓝 (e.symm ζ),
              openSetExtension (openSurfacePuncture p) u y - (G (e y)).re =
              openSetExtension (openSurfacePuncture p) u (e.symm ζ) - (G (e (e.symm ζ))).re := by
            refine (eventually_open_subtype_val (openSurfacePuncture p) xζ _).mpr ?_
            filter_upwards [hev_m] with y hy
            rw [openSetExtension_val _ _ y, openSetExtension_val _ _ xζ]
            exact hy
          filter_upwards [hback.eventually hev_M, hGeq, e.open_target.mem_nhds hζ_tgt] with y hy hgy hyt
          rw [e.right_inv hyt, e.right_inv hζ_tgt, ← hgy, ← hGeq.self_of_nhds] at hy
          exact hy
        have hsub_w := surface_subharmonic_sub_harmonic hu_sub_ζ hlog_harm
        exact surface_subharmonic_congr_nhds (.of_forall fun y => by dsimp only [w]; ring) hsub_w
      have hw_bdd : ∃ Cw : ℝ, ∀ ζ ∈ closedBall (e p) r₀ \ {e p}, w ζ ≤ Cw := by
        obtain ⟨s, hs_nhds, hs_sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hCu
        obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp hs_nhds
        let δ' := min δ r₀
        have hδ'_pos : 0 < δ' := lt_min hδ hr₀
        let Ann := closedBall (e p) r₀ \ ball (e p) δ'
        have hAnn_comp : IsCompact Ann := (isCompact_closedBall _ _).diff isOpen_ball
        have hAnn_sub : Ann ⊆ closedBall (e p) r₀ \ {e p} := fun ζ hζ =>
          ⟨hζ.1, fun h => hζ.2 (by rw [h]; exact mem_ball_self hδ'_pos)⟩
        have hex_A : ∃ CA : ℝ, ∀ ζ ∈ Ann, w ζ ≤ CA := by
          by_cases hneA : Ann.Nonempty
          · obtain ⟨ζ₀, _, hmaxA⟩ := hAnn_comp.exists_isMaxOn hneA (hw_cont.mono hAnn_sub)
            exact ⟨w ζ₀, fun ζ hζ => hmaxA hζ⟩
          · rw [Set.not_nonempty_iff_eq_empty] at hneA
            exact ⟨0, by simp [hneA]⟩
        obtain ⟨CA, hCA⟩ := hex_A
        refine ⟨max CA (Cu - Real.log r₀), fun ζ hζ => ?_⟩
        by_cases hball : ζ ∈ ball (e p) δ'
        · have h1 : openSetExtension (openSurfacePuncture p) u (e.symm ζ) ≤ -Real.log ‖ζ - e p‖ + Cu :=
            hs_sub ⟨hδ_sub ((ball_subset_ball (min_le_left _ _)) hball), hζ.2⟩
          dsimp only [w]
          rw [Real.log_div (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hζ.2)) hr₀.ne']
          linarith [le_max_right CA (Cu - Real.log r₀)]
        · exact (hCA ζ ⟨hζ.1, hball⟩).trans (le_max_left CA (Cu - Real.log r₀))
      obtain ⟨Cw, hCw⟩ := hw_bdd
      have hw_edge : ∀ ζ ∈ sphere (e p) r₀, w ζ ≤ M_bd := by
        intro ζ hζ
        have hnorm : ‖ζ - e p‖ = r₀ := by simpa [mem_sphere, dist_eq_norm] using hζ
        have hζ_ne : ζ ≠ e p := fun h => by rw [h, sub_self, norm_zero] at hnorm; linarith
        have hne_p : e.symm ζ ≠ p := hD_notp ζ ⟨sphere_subset_closedBall hζ, hζ_ne⟩
        dsimp only [w]
        rw [hnorm, div_self hr₀.ne', Real.log_one, add_zero]
        have hle1 : openSetExtension (openSurfacePuncture p) u (e.symm ζ) ≤
            openSetExtension (openSurfacePuncture p) (perronGreenFn p) (e.symm ζ) := by
          let xζ : openSurfacePuncture p := ⟨e.symm ζ, hne_p⟩
          rw [openSetExtension_val _ _ xζ, openSetExtension_val _ _ xζ]
          exact hle_G u ⟨hsu, hK_u, ⟨Cu, hCu⟩⟩ xζ
        exact hle1.trans ((hM_max hζ).trans (le_max_left _ _))
      have hres := punctured_disk_subharmonic_max hr₀ hw_cont hw_sub hCw hw_edge z hz
      dsimp only [w] at hres
      linarith
    refine ⟨M_bd + |Real.log r₀|, ?_⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds (e p) hr₀)] with z hne hzcl
    have hne_p : e.symm z ≠ p := hD_notp z ⟨hzcl, hne⟩
    let xz : openSurfacePuncture p := ⟨e.symm z, hne_p⟩
    have hlo : -Real.log (‖z - e p‖ / r₀) ≤ openSetExtension (openSurfacePuncture p) (perronGreenFn p) (e.symm z) := by
      rw [← hu₀_eq z ⟨hzcl, hne⟩, openSetExtension_val _ _ xz, openSetExtension_val _ _ xz]
      exact hle_G u₀ hu₀_mem xz
    have hup : openSetExtension (openSurfacePuncture p) (perronGreenFn p) (e.symm z) ≤
        -Real.log (‖z - e p‖ / r₀) + M_bd := by
      rw [openSetExtension_val _ _ xz]
      have _ : Nonempty (PerronGreenClass M p) := hclass_ne.to_subtype
      refine ciSup_le fun f => ?_
      have h1 := hu_upper f.1 f.2 z ⟨hzcl, hne⟩
      rwa [openSetExtension_val _ _ xz] at h1
    rw [Real.log_div (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)) hr₀.ne'] at hlo hup
    rw [abs_le]
    have hM_nn : 0 ≤ M_bd := le_max_right _ _
    have habs := neg_abs_le (Real.log r₀)
    have habs2 := le_abs_self (Real.log r₀)
    constructor <;> linarith
  have hinf : ∀ δ > 0, ∃ x : openSurfacePuncture p, perronGreenFn p x < δ := by
    intro δ hδ
    by_contra! hge
    have hshift : ∀ u ∈ PerronGreenClass M p, ∀ x, u x ≤ perronGreenFn p x - δ := by
      intro u hu
      let v : M → ℝ := fun y =>
        if hy : y ≠ p then u ⟨y, hy⟩ - (perronGreenFn p ⟨y, hy⟩ - δ) else 0
      have hv_nonpos : ∀ x ∉ ({p} : Set M), v x ≤ 0 := by
        rcases hu with ⟨hsu, ⟨K, hK, hKout⟩, ⟨Cu, hCu⟩⟩
        obtain ⟨CG, hCG⟩ := hpole_asymp
        apply subharmonic_nonpos_of_compact_support_and_discrete_poles isClosed_singleton
          (fun q hq => ⟨univ, univ_mem, by rw [univ_inter, mem_singleton_iff.mp hq]⟩)
        · intro x hx
          have hne_p : x ≠ p := hx
          let w : openSurfacePuncture p := ⟨x, hne_p⟩
          have hsub_w : SurfaceSubharmonicAt (fun y : openSurfacePuncture p => u y - (perronGreenFn p y - δ)) w :=
            surface_subharmonic_sub_harmonic (hsu w) ((hharm w).sub (surface_harmonic_const δ w))
          have hveq : ∀ y : openSurfacePuncture p, v y.1 = u y - (perronGreenFn p y - δ) := fun y => by
            dsimp only [v]; split_ifs with h; rfl; exact (h y.2).elim
          refine ⟨?_, ?_⟩
          · have hc : ContinuousAt (fun y : openSurfacePuncture p => v y.1) w :=
              hsub_w.1.congr (.of_forall fun y => (hveq y).symm)
            exact ((openSurfacePuncture p).isOpen.isOpenEmbedding_subtypeVal.continuousAt_iff (x := w)).mp hc
          · intro g hg hmax
            have hgw : SurfaceHarmonicGerm (fun y : openSurfacePuncture p => g y.1) w :=
              (surface_harmonic_germ_open_subtype (openSurfacePuncture p) w g).mp hg
            have hmax1 : ∀ᶠ y : openSurfacePuncture p in 𝓝 w, v y.1 - g y.1 ≤ v w.1 - g w.1 :=
              (eventually_open_subtype_val (openSurfacePuncture p) w (fun z => v z - g z ≤ v x - g x)).mp hmax
            have hmaxw : IsLocalMax (fun y : openSurfacePuncture p => (u y - (perronGreenFn p y - δ)) - g y.1) w := by
              filter_upwards [hmax1] with y hy
              rwa [hveq y, hveq w] at hy
            have hevw := hsub_w.2 _ hgw hmaxw
            refine (eventually_open_subtype_val (openSurfacePuncture p) w (fun z => v z - g z = v x - g x)).mpr ?_
            filter_upwards [hevw] with y hy
            rwa [hveq y, hveq w]
        · exact hK
        · intro x hxK hxE
          have hne_p : x ≠ p := hxE
          dsimp only [v]; split_ifs
          linarith [hKout ⟨x, hne_p⟩ hxK, hge ⟨x, hne_p⟩]
        · intro q hq
          rcases mem_singleton_iff.mp hq with rfl
          refine ⟨Cu + CG + δ, ?_⟩
          let e := chartAt ℂ q
          have ps : q ∈ e.source := mem_chart_source ℂ q
          have hcont_e : Tendsto e (𝓝[≠] q) (𝓝[≠] (e q)) := by
            rw [tendsto_nhdsWithin_iff]
            refine ⟨(e.continuousAt ps).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
            filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (e.open_source.mem_nhds ps)] with y hne hys
            exact fun heq => hne ((e.left_inv hys).symm.trans (congrArg e.symm heq |>.trans (e.left_inv ps)))
          filter_upwards [hcont_e.eventually (hCu.and hCG), self_mem_nhdsWithin,
            mem_nhdsWithin_of_mem_nhds (e.open_source.mem_nhds ps)] with y ⟨hyu, hyG⟩ hne hys
          rw [e.left_inv hys] at hyu hyG
          let w : openSurfacePuncture q := ⟨y, hne⟩
          rw [openSetExtension_val _ _ w] at hyu hyG
          dsimp only [v]; split_ifs with h
          · linarith [(abs_le.mp hyG).1]
          · exact (h hne).elim
      intro x
      have h1 := hv_nonpos x.1 x.2
      dsimp only [v] at h1
      split_ifs at h1 with h
      · linarith
      · exact (h x.2).elim
    obtain ⟨x₀⟩ := (inferInstance : Nonempty (openSurfacePuncture p))
    have hsup_le : perronGreenFn p x₀ ≤ perronGreenFn p x₀ - δ := by
      have _ : Nonempty (PerronGreenClass M p) := hclass_ne.to_subtype
      exact ciSup_le fun f => hshift f.1 f.2 x₀
    linarith
  exact ⟨hharm, hG_pos, hpole_asymp, hinf⟩

end TwoAxisHelicoid.Paper
end
