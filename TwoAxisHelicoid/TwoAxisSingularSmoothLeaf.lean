import TwoAxisHelicoid.BersRemovableSingularity
import TwoAxisHelicoid.TwoAxisSingularLimitLeaf
import TwoAxisHelicoid.PaperBlowdownLaminationLeaves

/-!
# Track A2-3c: Smooth Minimal Leaf Extension Across Nonzero Blowdown Singular Points

Building on:
- `TwoAxisSingularLimitLeaf.paper_singular_blowdown_punctured_limit_graph_with_sheets`,
- `BersRemovableSingularity.bers_lewy_removable_singularity`, and
- `PaperBlowdownLaminationLeaves.BlowdownRegularAtlas`,

this module proves **`paper_singular_blowdown_smooth_extended_leaf`**: at EVERY nonzero
blowdown singular point `x₀ ∈ S \ {0}` of a `PaperSurface`, the punctured limit graph
`u_lim` on `ball 0 r₀ \ {0}` is:
1. `C^∞` and satisfies `MinimalGraphEquation` on `ball 0 r₀ \ {0}` with `‖fderiv ℝ u_lim z‖ ≤ 1/100`,
2. contained in ONE single blowdown lamination leaf `Λ(x₀) := A.leaf y₀ ⊆ L \ S`,
3. extends `C^∞` and minimally across `0` (`u_ext 0 = 0`, `ContDiffAt ℝ ∞ u_ext 0`,
   `MinimalGraphEquation u_ext 0`) via the Bers–Lewy removable singularity theorem, and
4. is approached at every punctured point `z ∈ ball 0 r₀ \ {0}` by two strictly ordered
   disjoint smooth minimal graph sheets `h₁ n < h₂ n` of `a n • s`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology InnerProductSpace Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-! ### Part 1: Self-Contained Topological & Graph-Openness Helpers -/

private lemma isPreconnected_ball_diff_zero_aux {r : ℝ} (hr : 0 < r) :
    IsPreconnected (ball (0 : ℂ) r \ {(0 : ℂ)}) := by
  let S₁ : Set ℂ := {z ∈ ball (0 : ℂ) r | 0 < z.re}
  let S₂ : Set ℂ := {z ∈ ball (0 : ℂ) r | 0 < z.im}
  let S₃ : Set ℂ := {z ∈ ball (0 : ℂ) r | z.re < 0}
  let S₄ : Set ℂ := {z ∈ ball (0 : ℂ) r | z.im < 0}
  have hS₁ : IsPreconnected S₁ :=
    ((convex_ball (0 : ℂ) r).inter (convex_halfSpace_re_gt 0)).isPreconnected
  have hS₂ : IsPreconnected S₂ :=
    ((convex_ball (0 : ℂ) r).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hS₃ : IsPreconnected S₃ :=
    ((convex_ball (0 : ℂ) r).inter (convex_halfSpace_re_lt 0)).isPreconnected
  have hS₄ : IsPreconnected S₄ :=
    ((convex_ball (0 : ℂ) r).inter (convex_halfSpace_im_lt 0)).isPreconnected
  have hunion : ball (0 : ℂ) r \ {(0 : ℂ)} = ((S₁ ∪ S₂) ∪ S₃) ∪ S₄ := by
    ext z
    simp only [Set.mem_sdiff, mem_singleton_iff, mem_union, S₁, S₂, S₃, S₄, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hzb, hzne⟩
      by_cases hre : z.re ≠ 0
      · rcases lt_or_gt_of_ne hre with h | h
        · left; right; exact ⟨hzb, h⟩
        · left; left; left; exact ⟨hzb, h⟩
      · push Not at hre
        have him : z.im ≠ 0 := fun h => hzne (Complex.ext hre h)
        rcases lt_or_gt_of_ne him with h | h
        · right; exact ⟨hzb, h⟩
        · left; left; right; exact ⟨hzb, h⟩
    · rintro (((⟨hzb, h⟩ | ⟨hzb, h⟩) | ⟨hzb, h⟩) | ⟨hzb, h⟩)
      · exact ⟨hzb, fun h0 => by simp [h0] at h⟩
      · exact ⟨hzb, fun h0 => by simp [h0] at h⟩
      · exact ⟨hzb, fun h0 => by simp [h0] at h⟩
      · exact ⟨hzb, fun h0 => by simp [h0] at h⟩
  rw [hunion]
  have h12 : (S₁ ∩ S₂).Nonempty := ⟨⟨r / 4, r / 4⟩, by
    have hnorm : ‖(⟨r / 4, r / 4⟩ : ℂ)‖ < r := by
      have hsq : ‖(⟨r / 4, r / 4⟩ : ℂ)‖ ^ 2 = (r / 4) ^ 2 + (r / 4) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      nlinarith [norm_nonneg (⟨r / 4, r / 4⟩ : ℂ)]
    exact ⟨⟨by simpa [mem_ball, dist_zero_right] using hnorm, by linarith⟩,
           ⟨by simpa [mem_ball, dist_zero_right] using hnorm, by linarith⟩⟩⟩
  have h23 : ((S₁ ∪ S₂) ∩ S₃).Nonempty := ⟨⟨-r / 4, r / 4⟩, by
    have hnorm : ‖(⟨-r / 4, r / 4⟩ : ℂ)‖ < r := by
      have hsq : ‖(⟨-r / 4, r / 4⟩ : ℂ)‖ ^ 2 = (-r / 4) ^ 2 + (r / 4) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      nlinarith [norm_nonneg (⟨-r / 4, r / 4⟩ : ℂ)]
    exact ⟨Or.inr ⟨by simpa [mem_ball, dist_zero_right] using hnorm, by linarith⟩,
           ⟨by simpa [mem_ball, dist_zero_right] using hnorm, by linarith⟩⟩⟩
  have h34 : (((S₁ ∪ S₂) ∪ S₃) ∩ S₄).Nonempty := ⟨⟨-r / 4, -r / 4⟩, by
    have hnorm : ‖(⟨-r / 4, -r / 4⟩ : ℂ)‖ < r := by
      have hsq : ‖(⟨-r / 4, -r / 4⟩ : ℂ)‖ ^ 2 = (-r / 4) ^ 2 + (-r / 4) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      nlinarith [norm_nonneg (⟨-r / 4, -r / 4⟩ : ℂ)]
    exact ⟨Or.inr ⟨by simpa [mem_ball, dist_zero_right] using hnorm, by linarith⟩,
           ⟨by simpa [mem_ball, dist_zero_right] using hnorm, by linarith⟩⟩⟩
  exact ((hS₁.union' h12 hS₂).union' h23 hS₃).union' h34 hS₄

private theorem smooth_rotated_graph_isOpen_aux {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ, ℂ) ∞ M] {Y : M → Fin 3 → ℝ}
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ))
    {U : Set ℂ} (hU : IsOpen U) {Φ : ℂ → M} {g : ℂ → ℝ}
    (hcont : ContinuousOn Φ U) (hsm : ∀ w ∈ U, ContDiffAt ℝ ∞ g w)
    (hgraph : ∀ w ∈ U, T (Y (Φ w)) = ![w.re, w.im, g w]) :
    IsOpen (Φ '' U) := by
  rw [isOpen_iff_forall_mem_open]
  rintro p ⟨w₀, hw₀, rfl⟩
  let e := chartAt ℂ (Φ w₀)
  have hp_src : Φ w₀ ∈ e.source := mem_chart_source ℂ (Φ w₀)
  set z₀ : ℂ := e (Φ w₀)
  have hz₀_tgt : z₀ ∈ e.target := e.map_source hp_src
  obtain ⟨hf_sm0, hf_inj0⟩ := regular (Φ w₀) z₀ hz₀_tgt
  let f : ℂ → Fin 3 → ℝ := (T ∘ Y) ∘ e.symm
  have hf_sm : ContDiffAt ℝ ∞ f z₀ := T.contDiff.contDiffAt.comp z₀ hf_sm0
  have hf_inj : Injective (fderiv ℝ f z₀) := by
    have hfd : fderiv ℝ f z₀ = T.toContinuousLinearMap.comp (fderiv ℝ (Y ∘ e.symm) z₀) :=
      (T.hasFDerivAt.comp z₀ (hf_sm0.differentiableAt (by simp)).hasFDerivAt).fderiv
    rw [hfd]; exact T.injective.comp hf_inj0
  let ψ : ℂ → ℂ := e ∘ Φ
  have hΦ_cont : ContinuousAt Φ w₀ := hcont.continuousAt (hU.mem_nhds hw₀)
  have hψ_cont : ContinuousAt ψ w₀ := (e.continuousAt hp_src).comp hΦ_cont
  have hfψ_eq : f ∘ ψ =ᶠ[𝓝 w₀] euclideanGraph g := by
    filter_upwards [hU.mem_nhds hw₀, hΦ_cont.eventually (e.open_source.mem_nhds hp_src)] with w hwU hwsrc
    change T (Y (e.symm (e (Φ w)))) = euclideanGraph g w
    rw [e.left_inv hwsrc, hgraph w hwU]; rfl
  have hfψ_sm : ContDiffAt ℝ ∞ (f ∘ ψ) w₀ :=
    (euclideanGraph_contDiffAt (hsm w₀ hw₀)).congr_of_eventuallyEq hfψ_eq
  have hψ_sm : ContDiffAt ℝ ∞ ψ w₀ :=
    contDiffAt_of_comp_immersion hf_sm hf_inj hψ_cont hfψ_sm
  let F : ℂ → ℂ := spatialGraphProjection 0 1 ∘ f
  have hF_sm : ContDiffAt ℝ ∞ F z₀ := (spatialGraphProjection 0 1).contDiff.contDiffAt.comp z₀ hf_sm
  have hFψ_eq : F ∘ ψ =ᶠ[𝓝 w₀] id := by
    filter_upwards [hfψ_eq] with w hw
    change spatialGraphProjection 0 1 ((f ∘ ψ) w) = w
    rw [hw]; apply Complex.ext <;> simp [spatialGraphProjection, euclideanGraph]
  have hcomp_deriv : (fderiv ℝ F z₀).comp (fderiv ℝ ψ w₀) = ContinuousLinearMap.id ℝ ℂ := by
    have h1 := ((hF_sm.differentiableAt (by simp)).hasFDerivAt.comp w₀
      (hψ_sm.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq hFψ_eq.symm
    exact h1.unique (hasFDerivAt_id w₀)
  have hψ_inj : Injective (fderiv ℝ ψ w₀) := fun u v huv => by
    have h1 := congrArg (fun L : ℂ →L[ℝ] ℂ => L u) hcomp_deriv
    have h2 := congrArg (fun L : ℂ →L[ℝ] ℂ => L v) hcomp_deriv
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
    rw [← h1, ← h2, huv]
  have hψ_bij : Bijective (fderiv ℝ ψ w₀) :=
    ⟨hψ_inj, LinearMap.surjective_of_injective (f := (fderiv ℝ ψ w₀).toLinearMap) hψ_inj⟩
  let eL : ℂ ≃L[ℝ] ℂ :=
    (LinearEquiv.ofBijective (fderiv ℝ ψ w₀).toLinearMap hψ_bij).toContinuousLinearEquiv
  have hStrict : HasStrictFDerivAt ψ eL.toContinuousLinearMap w₀ :=
    hψ_sm.hasStrictFDerivAt (by simp)
  have hopen_ψ := hStrict.map_nhds_eq_of_equiv
  have hU_nb : U ∩ Φ ⁻¹' e.source ∈ 𝓝 w₀ :=
    inter_mem (hU.mem_nhds hw₀) (hΦ_cont.eventually (e.open_source.mem_nhds hp_src))
  have himg_nb : ψ '' (U ∩ Φ ⁻¹' e.source) ∈ 𝓝 z₀ := by
    change ψ '' (U ∩ Φ ⁻¹' e.source) ∈ 𝓝 (ψ w₀)
    rw [← hopen_ψ]; exact Filter.image_mem_map hU_nb
  obtain ⟨W, hW_sub, hWo, hz₀W⟩ := _root_.mem_nhds_iff.mp himg_nb
  let O := e.source ∩ e ⁻¹' W
  refine ⟨O, ?_, e.continuousOn.isOpen_inter_preimage e.open_source hWo, ⟨hp_src, hz₀W⟩⟩
  rintro q ⟨hq_src, hqW⟩
  obtain ⟨w, ⟨hwU, hw_src⟩, hψw⟩ := hW_sub hqW
  have heq : Φ w = q := e.injOn hw_src hq_src hψw
  exact ⟨w, hwU, heq⟩

/-! ### Part 2: Regular Limit Patch Centered at a Prescribed `l`-Converging Sequence -/

/-- Variant of `paper_regular_limit_patch_along` for a sequence `p : ℕ → s.carrier` converging
to a regular limit point `x ∈ L \ S` along the ultrafilter `l`, explicitly preserving
`∀ᶠ n in l, Q.parameter n 0 = p n` and `∀ n, ContinuousOn (Q.parameter n) (ball 0 (1/4096))`. -/
theorem paper_regular_limit_patch_along_ultrafilter (s : PaperSurface)
    (l : Ultrafilter ℕ) (finer : (l : Filter ℕ) ≤ atTop)
    (a : ℕ → ℝ) (positive : ∀ n, 0 < a n) (p : ℕ → s.carrier) {x : E3}
    (converges : Tendsto (fun n => a n • coordinateToEuclidean (s.position (p n))) (l : Filter ℕ) (𝓝 x))
    {V : Set E3} (near : V ∈ 𝓝 x) (B : ℝ)
    (bounded : ∀ᶠ n in atTop, ∀ q : s.carrier, a n • coordinateToEuclidean (s.position q) ∈ V →
      surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ U ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ U)
    {L : Set E3}
    (outside : ∀ y ∉ L, ∃ U ∈ 𝓝 y, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ U) :
    ∃ Q : ActualRegularLimitPatch s a l L x,
      (∀ᶠ n in (l : Filter ℕ), Q.parameter n 0 = p n) ∧
      (∀ n, ContinuousOn (Q.parameter n) (ball (0 : ℂ) (1 / 4096))) := by
  classical
  obtain ⟨R, Rp, ballV⟩ := Metric.mem_nhds_iff.mp near
  let μ := max 1 (max B (4 / R))
  have μone : 1 ≤ μ := le_max_left _ _
  have μp : 0 < μ := zero_lt_one.trans_le μone
  have μB : B ≤ μ := (le_max_left B (4 / R)).trans (le_max_right _ _)
  have μR : 4 ≤ μ * R := (div_le_iff₀ Rp).mp ((le_max_right B (4 / R)).trans (le_max_right 1 _))
  have hhit_ball : ∀ᶠ n in atTop, ∃ q : s.carrier,
      dist (a n • coordinateToEuclidean (s.position q)) x < R / 4 := by
    filter_upwards [hits (ball x (R / 4)) (ball_mem_nhds x (by positivity))] with n ⟨q, hq⟩
    exact ⟨q, mem_ball.mp hq⟩
  obtain ⟨N, tail⟩ := eventually_atTop.mp (bounded.and hhit_ball)
  let p' : ℕ → s.carrier := fun n =>
    if dist (a n • coordinateToEuclidean (s.position (p n))) x < R / 4 then p n
    else if h : ∃ q : s.carrier, dist (a n • coordinateToEuclidean (s.position q)) x < R / 4
      then h.choose else p n
  have hp'_eq_l : ∀ᶠ n in (l : Filter ℕ), p' n = p n := by
    filter_upwards [Metric.tendsto_nhds.mp converges (R / 4) (by positivity)] with n hn
    simp only [p', hn, ↓reduceIte]
  have hp'_near : ∀ n ≥ N, dist (a n • coordinateToEuclidean (s.position (p' n))) x < R / 4 := by
    intro n hn
    by_cases h : dist (a n • coordinateToEuclidean (s.position (p n))) x < R / 4
    · simp only [p', h, ↓reduceIte]
    · have hex := (tail n hn).2
      simp only [p', h, ↓reduceIte, hex, ↓reduceDIte]
      exact hex.choose_spec
  let τ : ℕ → ℕ := fun n => n + N
  let b : ℕ → ℝ := fun n => μ * a (τ n)
  let q : ℕ → s.carrier := fun n => p' (τ n)
  have bp (n : ℕ) : 0 < b n := mul_pos μp (positive (τ n))
  have normalized (n : ℕ) (w : s.carrier)
      (hw : ‖coordinateToEuclidean (centeredCurvatureDilation s.position (q n) (b n) w)‖ ≤ 1) :
      surfaceCurvatureScale (centeredCurvatureDilation s.position (q n) (b n)) w ≤ 2 := by
    have length : ‖coordinateToEuclidean (centeredCurvatureDilation s.position (q n) (b n) w)‖ =
        μ * dist (a (τ n) • coordinateToEuclidean (s.position w))
          (a (τ n) • coordinateToEuclidean (s.position (q n))) := by
      simp only [centeredCurvatureDilation, map_smul, map_sub, norm_smul, Real.norm_eq_abs,
        abs_of_pos (bp n), dist_eq_norm, ← smul_sub, abs_of_pos (positive (τ n))]
      change (μ * a (τ n)) * _ = μ * (a (τ n) * _)
      ring
    rw [length] at hw
    have close : dist (a (τ n) • coordinateToEuclidean (s.position w))
        (a (τ n) • coordinateToEuclidean (s.position (q n))) ≤ R / 4 := by
      apply (mul_le_mul_iff_right₀ μp).mp
      nlinarith
    have inside : a (τ n) • coordinateToEuclidean (s.position w) ∈ V := by
      apply ballV
      have triangle := dist_triangle (a (τ n) • coordinateToEuclidean (s.position w))
        (a (τ n) • coordinateToEuclidean (s.position (q n))) x
      have hq_near := hp'_near (τ n) (Nat.le_add_left N n)
      exact mem_ball.mpr (by linarith)
    have old := (tail (τ n) (Nat.le_add_left N n)).1 w inside
    have scale := positive_surface_dilation_curvature s.regular_charts s.minimal (positive (τ n)) 0 w
    simp only [sub_zero] at scale
    rw [scale] at old
    rw [centeredCurvatureDilation_curvature s.regular_charts s.minimal (q n) w (bp n)]
    apply (div_le_iff₀ (bp n)).mpr
    have bound := (div_le_iff₀ (positive (τ n))).mp old
    change surfaceCurvatureScale s.position w ≤ 2 * (μ * a (τ n))
    nlinarith [mul_le_mul_of_nonneg_right μB (positive (τ n)).le, mul_pos μp (positive (τ n))]
  obtain ⟨φ, G, g, X, jets, zero, _, analytic, harmonic, derivative, limit, dlimit⟩ :=
    paper_normalized_bounded_dilations_minimal_limit_along s (l.map (fun n => n - N)) b bp q normalized
  have center : Tendsto (fun n => a n • s.position (p' n)) (l : Filter ℕ) (𝓝 (surfaceCartesianEquiv x)) := by
    have h1 : Tendsto (fun n => a n • s.position (p n)) (l : Filter ℕ) (𝓝 (surfaceCartesianEquiv x)) := by
      convert (surfaceCartesianEquiv.continuous.tendsto x).comp converges using 1
      funext n
      simp only [Function.comp_apply, map_smul, surfaceCartesian_toEuclidean]
    exact h1.congr' (hp'_eq_l.mono fun n hn => by dsimp only; rw [hn])
  let Z : ℕ → s.carrier → Fin 3 → ℝ := fun n => centeredCurvatureDilation s.position (p' (n + N)) (μ * a (n + N))
  let ψ : ℕ → ℂ → s.carrier := fun n => if N ≤ n then φ (n - N) else fun _ => p' 0
  have good : ∀ᶠ n in (l : Filter ℕ), N ≤ n := finer (eventually_ge_atTop N)
  have same (n : ℕ) (hn : N ≤ n) :
      (fun z => a n • s.position (ψ n z)) = (fun z => a n • s.position (p' n) + μ⁻¹ • Z (n - N) (φ (n - N) z)) := by
    funext z
    simp only [ψ, hn, ↓reduceIte, Z, centeredCurvatureDilation, Nat.sub_add_cancel hn, smul_smul]
    rw [← mul_assoc, inv_mul_cancel₀ μp.ne', one_mul, smul_sub]
    abel
  have dZ (n : ℕ) (z : ℂ) (hz : z ∈ ball (0 : ℂ) (1 / 4096)) :
      DifferentiableAt ℝ (fun w => Z n (φ n w)) z := ((jets n).2.2.2 z hz).2.differentiableAt
  have dψ (n : ℕ) (z : ℂ) (hz : z ∈ ball (0 : ℂ) (1 / 4096)) :
      DifferentiableAt ℝ (fun w => a n • s.position (ψ n w)) z := by
    by_cases hn : N ≤ n
    · rw [same n hn]
      exact (differentiableAt_const _).add ((dZ (n - N) z hz).const_smul μ⁻¹)
    · simp only [ψ, hn, ↓reduceIte]
      exact differentiableAt_const _
  have deriv_ψ (n : ℕ) (hn : N ≤ n) (z : ℂ) (hz : z ∈ ball (0 : ℂ) (1 / 4096)) :
      fderiv ℝ (fun w => a n • s.position (ψ n w)) z = μ⁻¹ • fderiv ℝ (fun w => Z (n - N) (φ (n - N) w)) z := by
    rw [same n hn]
    exact (((dZ (n - N) z hz).hasFDerivAt.const_smul μ⁻¹).const_add (a n • s.position (p' n))).fderiv
  let P : ℂ → Fin 3 → ℝ := fun z => surfaceCartesianEquiv x + μ⁻¹ • X z
  have hP_deriv (z : ℂ) (hz : z ∈ ball (0 : ℂ) (1 / 4096)) :
      HasFDerivAt P (μ⁻¹ • fderiv ℝ X z) z :=
    (((analytic z hz).differentiableAt.hasFDerivAt).const_smul μ⁻¹).const_add _
  have hP_an : AnalyticOnNhd ℝ P (ball (0 : ℂ) (1 / 4096)) := fun z hz => by
    convert! analyticAt_const.add ((analytic z hz).const_smul (c := (μ⁻¹ : ℝ))) using 1
  have hP_harm : HarmonicOnNhd P (ball (0 : ℂ) (1 / 4096)) := fun z hz =>
    (harmonicAt_const _).add ((harmonic z hz).const_smul (c := μ⁻¹))
  have hP_conf (z : ℂ) (hz : z ∈ ball (0 : ℂ) (1 / 4096)) : ConformalCoordinateDerivatives P z := by
    have nz : finiteGaussTriple (g z) 1 ≠ 0 := by
      intro eq
      have h := finiteGaussTriple_horizontal (g z) 1
      rw [eq] at h
      norm_num [nullHorizontalMinus] at h
    obtain ⟨_, aa, bb, ab⟩ := nullRealDerivative_conformal (finiteGaussTriple_null (g z) 1) nz
    have hX_conf : ConformalCoordinateDerivatives X z := by
      rw [conformalCoordinateDerivatives_iff_dot (derivative z hz).1.differentiableAt,
        (derivative z hz).1.fderiv]
      exact ⟨by simpa only [dotProduct, pow_two] using aa.trans bb.symm, by simpa only [dotProduct] using ab⟩
    rw [conformalCoordinateDerivatives_iff_dot (hP_deriv z hz).differentiableAt, (hP_deriv z hz).fderiv]
    obtain ⟨eq, orth⟩ := (conformalCoordinateDerivatives_iff_dot (analytic z hz).differentiableAt).mp hX_conf
    simp only [_root_.smul_apply, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    exact ⟨by rw [eq], by rw [orth, mul_zero, mul_zero]⟩
  have hP_reg (z : ℂ) (hz : z ∈ ball (0 : ℂ) (1 / 4096)) : Injective (fderiv ℝ P z) := by
    rw [(hP_deriv z hz).fderiv]
    intro u v h
    exact (derivative z hz).2.1 ((smul_right_injective _ (inv_ne_zero μp.ne')) h)
  have hvalues : TendstoLocallyUniformlyOn (fun n z => a n • s.position (ψ n z)) P
      (l : Filter ℕ) (ball (0 : ℂ) (1 / 4096)) := by
    have scaled := locally_uniform_on_index_pullback limit Filter.tendsto_map
    let Llin : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := μ⁻¹ • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)
    have normlimit := Llin.uniformContinuous.comp_tendstoLocallyUniformlyOn scaled
    have physical := (center.tendstoUniformlyOn_const (ball (0 : ℂ) (1 / 4096))).tendstoLocallyUniformlyOn.add normlimit
    refine physical.congr_inseparable ?_
    filter_upwards [good] with n hn z _
    exact Inseparable.of_eq ((congrFun (same n hn) z).symm)
  have hderivs : TendstoLocallyUniformlyOn (fun n => fderiv ℝ (fun z => a n • s.position (ψ n z)))
      (fderiv ℝ P) (l : Filter ℕ) (ball (0 : ℂ) (1 / 4096)) := by
    have dlimit' : TendstoLocallyUniformlyOn (fun n => fderiv ℝ (fun z => Z n (φ n z)))
        (fderiv ℝ X) ((l.map (fun n => n - N)) : Filter ℕ) (ball (0 : ℂ) (1 / 4096)) :=
      (dlimit.congr (fun n z hz => ((jets n).2.2.2 z hz).2.fderiv.symm)).congr_right
        (fun z hz => (derivative z hz).1.fderiv.symm)
    have dscaled := locally_uniform_on_index_pullback dlimit' Filter.tendsto_map
    let Alin : (ℂ →L[ℝ] (Fin 3 → ℝ)) →L[ℝ] (ℂ →L[ℝ] (Fin 3 → ℝ)) :=
      μ⁻¹ • ContinuousLinearMap.id ℝ (ℂ →L[ℝ] (Fin 3 → ℝ))
    have dphysical := Alin.uniformContinuous.comp_tendstoLocallyUniformlyOn dscaled
    refine (dphysical.congr_inseparable ?_).congr_right (fun z hz => (hP_deriv z hz).fderiv.symm)
    filter_upwards [good] with n hn z hz
    exact Inseparable.of_eq (deriv_ψ n hn z hz).symm
  have hP_in_L (z : ℂ) (hz : z ∈ ball (0 : ℂ) (1 / 4096)) : coordinateToEuclidean (P z) ∈ L := by
    by_contra hnotL
    obtain ⟨U, nu, miss⟩ := outside _ hnotL
    have hcv : Tendsto (fun n => a n • coordinateToEuclidean (s.position (ψ n z))) (l : Filter ℕ)
        (𝓝 (coordinateToEuclidean (P z))) := by
      convert (coordinateToEuclidean.continuous.tendsto (P z)).comp (hvalues.tendsto_at hz) using 1
      funext n
      exact (map_smul coordinateToEuclidean (a n) (s.position (ψ n z))).symm
    have hev : ∀ᶠ n in (l : Filter ℕ), False := by
      filter_upwards [hcv.eventually nu, finer miss] with n h1 h2
      exact h2 (ψ n z) h1
    exact hev.exists.choose_spec
  let Q : ActualRegularLimitPatch s a l L x :=
    { parameter := ψ
      position := P
      center := by simp only [P, zero, smul_zero, add_zero, surfaceEuclidean_toCartesian]
      analytic := hP_an
      harmonic := hP_harm
      conformal := hP_conf
      regular := hP_reg
      in_limit := hP_in_L
      differentiable := dψ
      values := hvalues
      derivatives := hderivs }
  refine ⟨Q, ?_, ?_⟩
  · filter_upwards [good, hp'_eq_l] with n hn hpeq
    change ψ n 0 = p n
    simp only [ψ, hn, ↓reduceIte, (jets (n - N)).1, q, τ, Nat.sub_add_cancel hn, hpeq]
  · intro n
    have hemb : IsEmbedding (fun w : s.carrier => a n • s.position w) :=
      (Homeomorph.smulOfNeZero (a n) (positive n).ne').isEmbedding.comp s.closedEmbedding.isEmbedding
    rw [hemb.isInducing.continuousOn_iff]
    intro z hz
    exact (dψ n z hz).continuousAt.continuousWithinAt

/-! ### Part 3: Pointwise Smoothness, Minimality & Local Leaf Membership on the Punctured Disk -/

private lemma opNorm_le_of_lipschitz_ball {u : ℂ → ℝ} {z : ℂ} {r L : ℝ}
    (hr : 0 < r) (hL : 0 ≤ L)
    (hdiff : DifferentiableAt ℝ u z)
    (hlip : ∀ w₁ ∈ ball z r, ∀ w₂ ∈ ball z r, |u w₁ - u w₂| ≤ L * dist w₁ w₂) :
    ‖fderiv ℝ u z‖ ≤ L := by
  refine ContinuousLinearMap.opNorm_le_bound _ hL (fun v => ?_)
  by_cases hv : v = 0
  · subst hv; simp
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hline : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add z
    have hcomp : HasDerivAt (fun t : ℝ => u (z + t • v)) (fderiv ℝ u z v) 0 := by
      have hdiff' : HasFDerivAt u (fderiv ℝ u z) (z + (0 : ℝ) • v) := by
        simpa only [zero_smul, add_zero] using hdiff.hasFDerivAt
      exact hdiff'.comp_hasDerivAt (0 : ℝ) hline
    have hslope := hcomp.tendsto_slope_zero_right.abs
    have hbound : ∀ᶠ t : ℝ in 𝓝[>] 0, |t⁻¹ • (u (z + (0 + t) • v) - u (z + (0 : ℝ) • v))| ≤ L * ‖v‖ := by
      filter_upwards [Ioo_mem_nhdsGT (div_pos hr hv_pos)] with t ht
      have htz : z + t • v ∈ ball z r := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
        exact (lt_div_iff₀ hv_pos).mp ht.2
      have hl := hlip (z + t • v) htz z (mem_ball_self hr)
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1] at hl
      rw [zero_add, zero_smul, add_zero, smul_eq_mul, abs_mul, abs_inv, abs_of_pos ht.1,
        inv_mul_le_iff₀ ht.1]
      linarith
    have hle := le_of_tendsto hslope hbound
    simpa only [Real.norm_eq_abs] using hle

set_option maxHeartbeats 1200000 in
/-- At any single punctured-disk point `z ∈ ball 0 r₀ \ {0}`, matching the regular limit patch
`Q` centered at `Φ₁ n z` against the open-and-closed graph sheet `Φ₁ n '' ball z δ` proves:
- `ContDiffAt ℝ ∞ u_lim z`,
- `MinimalGraphEquation u_lim z`,
- `‖fderiv ℝ u_lim z‖ ≤ 1 / 100`, and
- `y(w) ∈ A.leaf (y z)` for all `w` in an open ball around `z`. -/
private lemma singular_limit_graph_smooth_minimal_and_leaf_at
    {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) (hfiner : (l : Filter ℕ) ≤ atTop)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {x₀ : E3} {r₀ : ℝ} {T_lim : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} {u_lim : ℂ → ℝ}
    {T_n : ℕ → (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} {p_n : ℕ → s.carrier}
    (hT_lim_orth : ∀ u v, T_lim u ⬝ᵥ T_lim v = u ⬝ᵥ v)
    (hT_orth_all : ∀ n u v, T_n n u ⬝ᵥ T_n n v = u ⬝ᵥ v)
    (hT_norm_lim : Tendsto (fun n => (T_n n).toContinuousLinearMap) (l : Filter ℕ) (𝓝 T_lim.toContinuousLinearMap))
    (hp_lim : Tendsto (fun n => a n • coordinateToEuclidean (s.position (p_n n))) (l : Filter ℕ) (𝓝 x₀))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) r₀ \ {(0 : ℂ)})
    (hlip : ∀ w₁ ∈ ball z (‖z‖ / 3), ∀ w₂ ∈ ball z (‖z‖ / 3),
      |u_lim w₁ - u_lim w₂| ≤ (1 / 100 : ℝ) * dist w₁ w₂)
    (hy_reg : x₀ + coordinateToEuclidean (T_lim.symm ![z.re, z.im, u_lim z]) ∈ L \ S)
    {Φ₁ : ℕ → ℂ → s.carrier} {h₁ : ℕ → ℂ → ℝ}
    (hsheet : ∀ᶠ n in atTop,
      ContinuousOn (Φ₁ n) (ball z (‖z‖ / 3)) ∧
      ∀ w ∈ ball z (‖z‖ / 3),
        ContDiffAt ℝ ∞ (h₁ n) w ∧
        T_n n (a n • s.position (Φ₁ n w) - a n • s.position (p_n n)) = ![w.re, w.im, h₁ n w])
    (hunif : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in (l : Filter ℕ), ∀ w ∈ closedBall z (‖z‖ / 3),
      |h₁ n w - u_lim w| < δ) :
    ContDiffAt ℝ ∞ u_lim z ∧
    MinimalGraphEquation u_lim z ∧
    ‖fderiv ℝ u_lim z‖ ≤ 1 / 100 ∧
    ∃ r_leaf : ℝ, 0 < r_leaf ∧
      ∀ w ∈ ball z r_leaf,
        w ∈ ball (0 : ℂ) r₀ \ {(0 : ℂ)} ∧
        x₀ + coordinateToEuclidean (T_lim.symm ![w.re, w.im, u_lim w]) ∈
          A.leaf (x₀ + coordinateToEuclidean (T_lim.symm ![z.re, z.im, u_lim z])) := by
  classical
  let y_z : E3 := x₀ + coordinateToEuclidean (T_lim.symm ![z.re, z.im, u_lim z])
  have hz_ne : z ≠ 0 := hz.2
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
  let δ : ℝ := ‖z‖ / 6
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ_sub : closedBall z δ ⊆ ball z (‖z‖ / 3) := closedBall_subset_ball (by dsimp [δ]; linarith)
  have hT_sub_norm : Tendsto (fun n => ‖(T_n n).toContinuousLinearMap - T_lim.toContinuousLinearMap‖)
      (l : Filter ℕ) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp
      (by simpa [sub_self] using hT_norm_lim.sub (tendsto_const_nhds (x := T_lim.toContinuousLinearMap)))
  -- Operator-norm bound `‖(T_n n).symm - T_lim.symm‖ → 0` along `l`.
  have hT_inv_op (B : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (hB : ∀ u v, B u ⬝ᵥ B v = u ⬝ᵥ v) :
      ‖B.symm.toContinuousLinearMap‖ ≤ 3 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun v => ?_)
    have hdot : B.symm v ⬝ᵥ B.symm v = v ⬝ᵥ v := by
      have := hB (B.symm v) (B.symm v)
      rw [B.apply_symm_apply] at this; exact this.symm
    have hv_sq : v ⬝ᵥ v ≤ 3 * ‖v‖ ^ 2 := by
      simp only [dotProduct, Fin.sum_univ_three]
      have h0 : |v 0| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v 0
      have h1 : |v 1| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v 1
      have h2 : |v 2| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v 2
      nlinarith [sq_abs (v 0), sq_abs (v 1), sq_abs (v 2),
        pow_le_pow_left₀ (abs_nonneg _) h0 2, pow_le_pow_left₀ (abs_nonneg _) h1 2,
        pow_le_pow_left₀ (abs_nonneg _) h2 2]
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have hi : (B.symm v i) ^ 2 ≤ B.symm v ⬝ᵥ B.symm v := by
      calc (B.symm v i) ^ 2 ≤ ∑ j : Fin 3, (B.symm v j) ^ 2 :=
            Finset.single_le_sum (fun j _ => sq_nonneg (B.symm v j)) (Finset.mem_univ i)
        _ = B.symm v ⬝ᵥ B.symm v := by simp [dotProduct, sq]
    rw [Real.norm_eq_abs]
    apply abs_le_of_sq_le_sq _ (by positivity)
    change (B.symm v i) ^ 2 ≤ (3 * ‖v‖) ^ 2
    nlinarith [hi, hdot, hv_sq, sq_nonneg ‖v‖]
  have hT_inv_lim : Tendsto (fun n => ‖(T_n n).symm.toContinuousLinearMap - T_lim.symm.toContinuousLinearMap‖)
      (l : Filter ℕ) (𝓝 0) := by
    have hbd : ∀ n, ‖(T_n n).symm.toContinuousLinearMap - T_lim.symm.toContinuousLinearMap‖ ≤
        9 * ‖(T_n n).toContinuousLinearMap - T_lim.toContinuousLinearMap‖ := fun n => by
      have hfac : (T_n n).symm.toContinuousLinearMap - T_lim.symm.toContinuousLinearMap =
          (T_n n).symm.toContinuousLinearMap.comp
            ((T_lim.toContinuousLinearMap - (T_n n).toContinuousLinearMap).comp
              T_lim.symm.toContinuousLinearMap) := by ext v; simp
      rw [hfac]
      calc _ ≤ ‖(T_n n).symm.toContinuousLinearMap‖ *
                (‖T_lim.toContinuousLinearMap - (T_n n).toContinuousLinearMap‖ * ‖T_lim.symm.toContinuousLinearMap‖) :=
              (ContinuousLinearMap.opNorm_comp_le _ _).trans
                (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
        _ ≤ 3 * (‖(T_n n).toContinuousLinearMap - T_lim.toContinuousLinearMap‖ * 3) := by
              rw [norm_sub_rev]
              exact mul_le_mul (hT_inv_op (T_n n) (hT_orth_all n))
                (mul_le_mul_of_nonneg_left (hT_inv_op T_lim hT_lim_orth) (norm_nonneg _))
                (by positivity) (by norm_num)
        _ = 9 * ‖(T_n n).toContinuousLinearMap - T_lim.toContinuousLinearMap‖ := by ring
    exact squeeze_zero (fun _ => norm_nonneg _) hbd (by simpa using hT_sub_norm.const_mul 9)
  -- Show `a n • X (Φ₁ n z) → y_z` along `l`.
  have hΦ₁z_lim : Tendsto (fun n => a n • coordinateToEuclidean (s.position (Φ₁ n z)))
      (l : Filter ℕ) (𝓝 y_z) := by
    have hh1_z : Tendsto (fun n => h₁ n z) (l : Filter ℕ) (𝓝 (u_lim z)) := by
      rw [Metric.tendsto_nhds]
      intro γ hγ
      filter_upwards [hunif γ hγ] with n hn
      rw [Real.dist_eq]
      exact hn z (mem_closedBall_self (by positivity))
    have hvec_lim : Tendsto (fun n => ![z.re, z.im, h₁ n z]) (l : Filter ℕ) (𝓝 ![z.re, z.im, u_lim z]) := by
      rw [tendsto_pi_nhds]; intro i; fin_cases i
      · exact tendsto_const_nhds
      · exact tendsto_const_nhds
      · exact hh1_z
    have hTinv_vec : Tendsto (fun n => (T_n n).symm ![z.re, z.im, h₁ n z]) (l : Filter ℕ)
        (𝓝 (T_lim.symm ![z.re, z.im, u_lim z])) := by
      have h1 := T_lim.symm.continuous.continuousAt.tendsto.comp hvec_lim
      have h2 : Tendsto (fun n => ((T_n n).symm.toContinuousLinearMap - T_lim.symm.toContinuousLinearMap)
          ![z.re, z.im, h₁ n z]) (l : Filter ℕ) (𝓝 0) := by
        have hbdd : ∀ᶠ n in (l : Filter ℕ), ‖(![z.re, z.im, h₁ n z] : Fin 3 → ℝ)‖ ≤ ‖z‖ + |u_lim z| + 1 := by
          filter_upwards [hunif 1 zero_lt_one] with n hn
          rw [pi_norm_le_iff_of_nonneg (by positivity)]
          intro i; fin_cases i
          · change ‖z.re‖ ≤ ‖z‖ + |u_lim z| + 1
            rw [Real.norm_eq_abs]; linarith [Complex.abs_re_le_norm z, abs_nonneg (u_lim z)]
          · change ‖z.im‖ ≤ ‖z‖ + |u_lim z| + 1
            rw [Real.norm_eq_abs]; linarith [Complex.abs_im_le_norm z, abs_nonneg (u_lim z)]
          · change ‖h₁ n z‖ ≤ ‖z‖ + |u_lim z| + 1
            rw [Real.norm_eq_abs]
            have hz1 := hn z (mem_closedBall_self (by positivity))
            linarith [abs_sub_abs_le_abs_sub (h₁ n z) (u_lim z), norm_nonneg z]
        refine tendsto_zero_iff_norm_tendsto_zero.mpr
          (squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
            (by simpa using hT_inv_lim.mul_const (‖z‖ + |u_lim z| + 1)))
        filter_upwards [hbdd] with n hn
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_left hn (norm_nonneg ((T_n n).symm.toContinuousLinearMap - T_lim.symm.toContinuousLinearMap)))
      simpa [sub_add_cancel] using h2.add h1
    refine (hp_lim.add (coordinateToEuclidean.continuous.continuousAt.tendsto.comp hTinv_vec)).congr' ?_
    filter_upwards [hfiner hsheet] with n hn
    have hgr := (hn.2 z (mem_ball_self (by positivity))).2
    have hdiff : a n • s.position (Φ₁ n z) - a n • s.position (p_n n) = (T_n n).symm ![z.re, z.im, h₁ n z] := by
      have := congrArg (T_n n).symm hgr
      simpa using this
    have heq := eq_add_of_sub_eq' hdiff
    change a n • coordinateToEuclidean (s.position (p_n n)) +
        coordinateToEuclidean ((T_n n).symm ![z.re, z.im, h₁ n z]) =
        a n • coordinateToEuclidean (s.position (Φ₁ n z))
    rw [← map_smul, ← map_add, ← heq, map_smul]
  -- Build the regular limit patch `Q` centered at `Φ₁ n z`.
  obtain ⟨V, hV_nhds, B, hB_bound⟩ := regular y_z hy_reg.2
  obtain ⟨Q, hQ0, hQcont⟩ := paper_regular_limit_patch_along_ultrafilter s l hfiner a A.positive
    (fun n => Φ₁ n z) hΦ₁z_lim hV_nhds B hB_bound (hits y_z hy_reg.1) outside
  -- Choose `ρ ∈ (0, 1/4096)` so `f(ζ) := π (T_lim (Q.position ζ - x₀)) ∈ ball z (δ / 2)` on `closedBall 0 ρ`.
  let f : ℂ → ℂ := fun ζ => spatialGraphProjection 0 1 (T_lim (Q.position ζ - WithLp.ofLp x₀))
  have hf0 : f 0 = z := by
    have hQ0_pos : Q.position 0 - WithLp.ofLp x₀ = T_lim.symm ![z.re, z.im, u_lim z] := by
      have h1 : coordinateToEuclidean (Q.position 0) = y_z := Q.center
      have h2 : Q.position 0 = WithLp.ofLp y_z := congrArg WithLp.ofLp h1
      rw [h2]; ext i; simp [y_z, coordinateToEuclidean]
    dsimp [f]; rw [hQ0_pos, T_lim.apply_symm_apply]
    apply Complex.ext <;> simp [spatialGraphProjection]
  have hf_sm0 : ContDiffAt ℝ ∞ f 0 := by
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (1 / 4096) := mem_ball_self (by norm_num)
    exact (spatialGraphProjection 0 1).contDiff.contDiffAt.comp _
      (T_lim.contDiff.contDiffAt.comp _ ((Q.analytic 0 h0).contDiffAt.sub contDiffAt_const))
  have hf_cont0 : ContinuousAt f 0 := hf_sm0.continuousAt
  obtain ⟨ρ₁, hρ₁_pos, hρ₁_sub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4096)))
      (hf_cont0.preimage_mem_nhds (by rw [hf0]; exact ball_mem_nhds z (half_pos hδ_pos))))
  let ρ : ℝ := ρ₁ / 2
  have hρ_pos : 0 < ρ := half_pos hρ₁_pos
  have hρ_ball : closedBall (0 : ℂ) ρ ⊆ ball (0 : ℂ) (1 / 4096) :=
    fun ζ hζ => (hρ₁_sub (closedBall_subset_ball (by dsimp [ρ]; linarith) hζ)).1
  have hρ_f : ∀ ζ ∈ closedBall (0 : ℂ) ρ, f ζ ∈ ball z (δ / 2) :=
    fun ζ hζ => (hρ₁_sub (closedBall_subset_ball (by dsimp [ρ]; linarith) hζ)).2
  -- Uniform convergence `T_n (Y_n (Q.parameter n ζ) - Y_n (p_n n)) → T_lim (Q.position ζ - x₀)` on `closedBall 0 ρ`!
  have hpos_unif : ∀ η : ℝ, 0 < η → ∀ᶠ n in (l : Filter ℕ), ∀ ζ ∈ closedBall (0 : ℂ) ρ,
      ‖T_n n (a n • s.position (Q.parameter n ζ) - a n • s.position (p_n n)) -
        T_lim (Q.position ζ - WithLp.ofLp x₀)‖ < η := by
    intro η hη
    have hQ_unif := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp Q.values
      (closedBall (0 : ℂ) ρ) hρ_ball (isCompact_closedBall (0 : ℂ) ρ)
    rw [Metric.tendstoUniformlyOn_iff] at hQ_unif
    have hM_ex : ∃ M : ℝ, 0 < M ∧ ∀ ζ ∈ closedBall (0 : ℂ) ρ, ‖Q.position ζ - WithLp.ofLp x₀‖ ≤ M := by
      have hcont : ContinuousOn (fun ζ => ‖Q.position ζ - WithLp.ofLp x₀‖) (closedBall (0 : ℂ) ρ) :=
        fun ζ hζ => ((Q.analytic ζ (hρ_ball hζ)).continuousAt.sub continuousAt_const).norm.continuousWithinAt
      obtain ⟨M₀, hM₀⟩ := ((isCompact_closedBall (0 : ℂ) ρ).image_of_continuousOn hcont).bddAbove
      exact ⟨max M₀ 1, by positivity, fun ζ hζ => (hM₀ ⟨ζ, hζ, rfl⟩).trans (le_max_left _ _)⟩
    obtain ⟨M, hM_pos, hM_bd⟩ := hM_ex
    have hp_cart : Tendsto (fun n => a n • s.position (p_n n)) (l : Filter ℕ) (𝓝 (WithLp.ofLp x₀)) :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).continuous.continuousAt.tendsto.comp hp_lim
    have h1 := hQ_unif (η / 24) (by positivity)
    have h2 := Metric.tendsto_nhds.mp hp_cart (η / 24) (by positivity)
    have h3 := Metric.tendsto_nhds.mp hT_sub_norm (η / (3 * M + 3)) (by positivity)
    have hT_op (n : ℕ) : ‖(T_n n).toContinuousLinearMap‖ ≤ 3 := by
      have := hT_inv_op (T_n n).symm (fun u v => by
        have h := hT_orth_all n ((T_n n).symm u) ((T_n n).symm v)
        rw [(T_n n).apply_symm_apply, (T_n n).apply_symm_apply] at h; exact h.symm)
      simpa using this
    filter_upwards [h1, h2, h3] with n hQn hpn hTn ζ hζ
    set v_n := a n • s.position (Q.parameter n ζ) - a n • s.position (p_n n)
    set v_0 := Q.position ζ - WithLp.ofLp x₀
    have hdv : ‖v_n - v_0‖ < η / 12 := by
      have hq_d : ‖a n • s.position (Q.parameter n ζ) - Q.position ζ‖ < η / 24 := by
        simpa [dist_eq_norm, norm_sub_rev] using hQn ζ hζ
      have hp_d : ‖a n • s.position (p_n n) - WithLp.ofLp x₀‖ < η / 24 := by
        simpa [dist_eq_norm] using hpn
      have hsplit : v_n - v_0 = (a n • s.position (Q.parameter n ζ) - Q.position ζ) -
          (a n • s.position (p_n n) - WithLp.ofLp x₀) := by dsimp [v_n, v_0]; abel
      rw [hsplit]
      exact (norm_sub_le _ _).trans_lt (by linarith)
    have hsplit_T : T_n n v_n - T_lim v_0 =
        T_n n (v_n - v_0) + ((T_n n).toContinuousLinearMap - T_lim.toContinuousLinearMap) v_0 := by
      simp [map_sub]
    rw [hsplit_T]
    have hA : ‖T_n n (v_n - v_0)‖ ≤ 3 * ‖v_n - v_0‖ :=
      (ContinuousLinearMap.le_opNorm (T_n n).toContinuousLinearMap _).trans
        (mul_le_mul_of_nonneg_right (hT_op n) (norm_nonneg _))
    have hB : ‖((T_n n).toContinuousLinearMap - T_lim.toContinuousLinearMap) v_0‖ ≤
        ‖(T_n n).toContinuousLinearMap - T_lim.toContinuousLinearMap‖ * M :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left (hM_bd ζ hζ) (norm_nonneg _))
    have hTn' : ‖(T_n n).toContinuousLinearMap - T_lim.toContinuousLinearMap‖ < η / (3 * M + 3) := by
      simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hTn
    have hBM : ‖(T_n n).toContinuousLinearMap - T_lim.toContinuousLinearMap‖ * M < η / 3 := by
      have hmul : ‖(T_n n).toContinuousLinearMap - T_lim.toContinuousLinearMap‖ * (3 * M + 3) < η :=
        (lt_div_iff₀ (by positivity)).mp hTn'
      nlinarith [norm_nonneg ((T_n n).toContinuousLinearMap - T_lim.toContinuousLinearMap), hM_pos]
    exact (norm_add_le _ _).trans_lt (by linarith)
  -- Clopen matching on `ball 0 ρ`: for `∀ᶠ n in l` and ALL `ζ ∈ ball 0 ρ`, `Q.parameter n ζ ∈ Φ₁ n '' ball z δ`!
  have hQ_eq_u : ∀ ζ ∈ ball (0 : ℂ) ρ,
      T_lim (Q.position ζ - WithLp.ofLp x₀) = ![(f ζ).re, (f ζ).im, u_lim (f ζ)] := by
    let w_n (n : ℕ) (ζ : ℂ) : ℂ :=
      spatialGraphProjection 0 1 (T_n n (a n • s.position (Q.parameter n ζ) - a n • s.position (p_n n)))
    have hπ_norm (v : Fin 3 → ℝ) : ‖spatialGraphProjection 0 1 v‖ ≤ 2 * ‖v‖ := by
      have h1 : ‖spatialGraphProjection 0 1 v‖ ≤ |v 0| + |v 1| := by
        simpa [spatialGraphProjection] using Complex.norm_le_abs_re_add_abs_im (spatialGraphProjection 0 1 v)
      have h0 : |v 0| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v 0
      have h2 : |v 1| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v 1
      linarith
    have hclopen_ev : ∀ᶠ n in (l : Filter ℕ), ∀ ζ ∈ ball (0 : ℂ) ρ,
        w_n n ζ ∈ ball z δ ∧
        T_n n (a n • s.position (Q.parameter n ζ) - a n • s.position (p_n n)) =
          ![(w_n n ζ).re, (w_n n ζ).im, h₁ n (w_n n ζ)] := by
      filter_upwards [hfiner hsheet, hQ0, hpos_unif (δ / 4) (by positivity)] with n hsh hQ0n hposn
      have hw_in : ∀ ζ ∈ ball (0 : ℂ) ρ, w_n n ζ ∈ ball z δ := by
        intro ζ hζ
        have hζc : ζ ∈ closedBall (0 : ℂ) ρ := ball_subset_closedBall hζ
        have hdw : dist (w_n n ζ) (f ζ) < δ / 2 := by
          rw [dist_eq_norm]
          have hsub : w_n n ζ - f ζ = spatialGraphProjection 0 1
              (T_n n (a n • s.position (Q.parameter n ζ) - a n • s.position (p_n n)) -
                T_lim (Q.position ζ - WithLp.ofLp x₀)) :=
            (map_sub (spatialGraphProjection 0 1) _ _).symm
          rw [hsub]
          exact (hπ_norm _).trans_lt (by linarith [hposn ζ hζc])
        have htri := dist_triangle (w_n n ζ) (f ζ) z
        have hf_d : dist (f ζ) z < δ / 2 := mem_ball.mp (hρ_f ζ hζc)
        exact mem_ball.mpr (by linarith)
      let O_n : Set s.carrier := Φ₁ n '' ball z δ
      let K_n : Set s.carrier := Φ₁ n '' closedBall z δ
      have hO_open : IsOpen O_n := by
        let _ : T2Space s.carrier := s.closedEmbedding.isEmbedding.t2Space
        let Y_n : s.carrier → Fin 3 → ℝ := fun q => a n • s.position q - a n • s.position (p_n n)
        have hreg_n : ∀ q, RegularImmersionChart Y_n (chartAt ℂ q) := fun q => by
          have hY_eq : Y_n = fun w => a n • (s.position w - s.position (p_n n)) := by
            ext w i; simp [Y_n]; ring
          rw [hY_eq]
          exact regular_chart_positive_dilation (s.regular_charts q) (A.positive n) (s.position (p_n n))
        exact smooth_rotated_graph_isOpen_aux hreg_n (T_n n) isOpen_ball
          (hsh.1.mono (ball_subset_closedBall.trans hδ_sub))
          (fun w hw => (hsh.2 w (hδ_sub (ball_subset_closedBall hw))).1)
          (fun w hw => (hsh.2 w (hδ_sub (ball_subset_closedBall hw))).2)
      have hK_closed : IsClosed K_n := by
        let _ : T2Space s.carrier := s.closedEmbedding.isEmbedding.t2Space
        exact ((isCompact_closedBall z δ).image_of_continuousOn (hsh.1.mono hδ_sub)).isClosed
      have hQ_sub : ∀ ζ ∈ ball (0 : ℂ) ρ, Q.parameter n ζ ∈ O_n := by
        let V₁ : Set ℂ := ball (0 : ℂ) ρ ∩ Q.parameter n ⁻¹' O_n
        let V₂ : Set ℂ := ball (0 : ℂ) ρ ∩ Q.parameter n ⁻¹' K_nᶜ
        have hQ_c : ContinuousOn (Q.parameter n) (ball (0 : ℂ) ρ) :=
          (hQcont n).mono (ball_subset_closedBall.trans hρ_ball)
        have hV₁_open : IsOpen V₁ := hQ_c.isOpen_inter_preimage isOpen_ball hO_open
        have hV₂_open : IsOpen V₂ := hQ_c.isOpen_inter_preimage isOpen_ball hK_closed.isOpen_compl
        have hcover : ball (0 : ℂ) ρ ⊆ V₁ ∪ V₂ := by
          intro ζ hζ
          by_cases hK : Q.parameter n ζ ∈ K_n
          · left
            obtain ⟨w, hwK, hw_eq⟩ := hK
            have hgr := (hsh.2 w (hδ_sub hwK)).2
            have hw_eq' : w = w_n n ζ := by
              dsimp [w_n]; rw [← hw_eq, hgr]
              apply Complex.ext <;> simp [spatialGraphProjection]
            exact ⟨hζ, w, hw_eq' ▸ hw_in ζ hζ, hw_eq⟩
          · exact Or.inr ⟨hζ, hK⟩
        have hdisj : Disjoint V₁ V₂ := by
          rw [Set.disjoint_left]
          rintro ζ ⟨_, hO⟩ ⟨_, hKc⟩
          exact hKc (Set.image_mono ball_subset_closedBall hO)
        have h0V₁ : (0 : ℂ) ∈ ball (0 : ℂ) ρ ∩ V₁ :=
          ⟨mem_ball_self hρ_pos, mem_ball_self hρ_pos, z, mem_ball_self hδ_pos, hQ0n.symm⟩
        intro ζ hζ
        by_contra hnot
        have hζV₂ : ζ ∈ ball (0 : ℂ) ρ ∩ V₂ := by
          rcases hcover hζ with h1 | h2
          · exact absurd h1.2 hnot
          · exact ⟨hζ, h2⟩
        obtain ⟨ζ', _, h1, h2⟩ := (convex_ball (0 : ℂ) ρ).isPreconnected V₁ V₂ hV₁_open hV₂_open
          hcover ⟨0, h0V₁⟩ ⟨ζ, hζV₂⟩
        exact Set.disjoint_left.mp hdisj h1 h2
      intro ζ hζ
      obtain ⟨w, hw_ball, hw_eq⟩ := hQ_sub ζ hζ
      have hgr := (hsh.2 w (hδ_sub (ball_subset_closedBall hw_ball))).2
      have hw_id : w = w_n n ζ := by
        dsimp [w_n]; rw [← hw_eq, hgr]
        apply Complex.ext <;> simp [spatialGraphProjection]
      refine ⟨hw_in ζ hζ, ?_⟩
      rw [← hw_eq, ← hw_id]; exact hgr
    -- Pass to the limit along `l` at each fixed `ζ ∈ ball 0 ρ`!
    intro ζ hζ
    have hζc : ζ ∈ closedBall (0 : ℂ) ρ := ball_subset_closedBall hζ
    have hlim_LHS : Tendsto (fun n => T_n n (a n • s.position (Q.parameter n ζ) - a n • s.position (p_n n)))
        (l : Filter ℕ) (𝓝 (T_lim (Q.position ζ - WithLp.ofLp x₀))) := by
      rw [Metric.tendsto_nhds]
      intro η hη
      filter_upwards [hpos_unif η hη] with n hn
      simpa [dist_eq_norm] using hn ζ hζc
    have hlim_w : Tendsto (fun n => w_n n ζ) (l : Filter ℕ) (𝓝 (f ζ)) :=
      (spatialGraphProjection 0 1).continuous.continuousAt.tendsto.comp hlim_LHS
    have hlim_h1 : Tendsto (fun n => h₁ n (w_n n ζ)) (l : Filter ℕ) (𝓝 (u_lim (f ζ))) := by
      rw [Metric.tendsto_nhds]
      intro η hη
      have hf_in : f ζ ∈ ball z (‖z‖ / 3) := ball_subset_ball (by dsimp [δ]; linarith) (hρ_f ζ hζc)
      filter_upwards [hclopen_ev, hunif (η / 2) (by positivity),
        Metric.tendsto_nhds.mp hlim_w (50 * η) (by positivity)] with n hcl hun hwn
      have hw_in : w_n n ζ ∈ ball z (‖z‖ / 3) := ball_subset_ball (by dsimp [δ]; linarith) (hcl ζ hζ).1
      have h1 : |h₁ n (w_n n ζ) - u_lim (w_n n ζ)| < η / 2 := hun (w_n n ζ) (ball_subset_closedBall hw_in)
      have h2 : |u_lim (w_n n ζ) - u_lim (f ζ)| ≤ (1 / 100 : ℝ) * dist (w_n n ζ) (f ζ) :=
        hlip (w_n n ζ) hw_in (f ζ) hf_in
      rw [Real.dist_eq]
      have htri := abs_sub_le (h₁ n (w_n n ζ)) (u_lim (w_n n ζ)) (u_lim (f ζ))
      linarith
    have hlim_RHS : Tendsto (fun n => ![(w_n n ζ).re, (w_n n ζ).im, h₁ n (w_n n ζ)])
        (l : Filter ℕ) (𝓝 ![(f ζ).re, (f ζ).im, u_lim (f ζ)]) := by
      rw [tendsto_pi_nhds]; intro i; fin_cases i
      · exact Complex.continuous_re.continuousAt.tendsto.comp hlim_w
      · exact Complex.continuous_im.continuousAt.tendsto.comp hlim_w
      · exact hlim_h1
    have hlim_LHS' : Tendsto (fun n => ![(w_n n ζ).re, (w_n n ζ).im, h₁ n (w_n n ζ)])
        (l : Filter ℕ) (𝓝 (T_lim (Q.position ζ - WithLp.ofLp x₀))) :=
      hlim_LHS.congr' (hclopen_ev.mono fun n hn => (hn ζ hζ).2)
    exact tendsto_nhds_unique hlim_LHS' hlim_RHS
  -- Step: `fderiv ℝ f 0` is injective (since `u_lim` is `1/100`-Lipschitz on `ball z (‖z‖/3)` and `Q.regular 0`).
  have hf_inj0 : Injective (fderiv ℝ f 0) := by
    intro v₁ v₂ hv
    set v : ℂ := v₁ - v₂
    have hfv : fderiv ℝ f 0 v = 0 := by rw [map_sub, hv, sub_self]
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (1 / 4096) := mem_ball_self (by norm_num)
    let G : ℂ → Fin 3 → ℝ := fun ζ => T_lim (Q.position ζ - WithLp.ofLp x₀)
    have hG_sm0 : ContDiffAt ℝ ∞ G 0 :=
      T_lim.contDiff.contDiffAt.comp _ ((Q.analytic 0 h0).contDiffAt.sub contDiffAt_const)
    have hG_fd : HasFDerivAt G (T_lim.toContinuousLinearMap.comp (fderiv ℝ Q.position 0)) 0 :=
      T_lim.hasFDerivAt.comp 0 ((Q.analytic 0 h0).differentiableAt.hasFDerivAt.sub_const _)
    have hGv01 : (fderiv ℝ G 0 v) 0 = 0 ∧ (fderiv ℝ G 0 v) 1 = 0 := by
      have hf_eq : f = spatialGraphProjection 0 1 ∘ G := rfl
      have hfd_f : fderiv ℝ f 0 = (spatialGraphProjection 0 1).comp (fderiv ℝ G 0) :=
        ((spatialGraphProjection 0 1).hasFDerivAt.comp 0 (hG_sm0.differentiableAt (by simp)).hasFDerivAt).fderiv
      have h0' : spatialGraphProjection 0 1 (fderiv ℝ G 0 v) = 0 := by
        simpa only [hfd_f, ContinuousLinearMap.comp_apply] using hfv
      exact ⟨by simpa [spatialGraphProjection] using congrArg Complex.re h0',
             by simpa [spatialGraphProjection] using congrArg Complex.im h0'⟩
    have hGv2 : (fderiv ℝ G 0 v) 2 = 0 := by
      -- Compare slopes along `t ↦ t • v`: `|(G (t•v) - G 0) 2| ≤ (1/100) * ‖f (t•v) - f 0‖ = o(t)`!
      have hline : HasDerivAt (fun t : ℝ => t • v) v 0 := by
        simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const v
      have hG2_d : HasDerivAt (fun t : ℝ => G (t • v) 2) ((fderiv ℝ G 0 v) 2) 0 := by
        have h1 : HasDerivAt (fun t : ℝ => G (t • v)) (fderiv ℝ G 0 v) 0 := by
          have hG0 : HasFDerivAt G (fderiv ℝ G 0) ((0 : ℝ) • v) := by
            rw [zero_smul]; exact (hG_sm0.differentiableAt (by simp)).hasFDerivAt
          exact hG0.comp_hasDerivAt (0 : ℝ) hline
        exact (ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
      have hf_d : HasDerivAt (fun t : ℝ => f (t • v)) 0 0 := by
        have hf0_d : HasFDerivAt f (fderiv ℝ f 0) ((0 : ℝ) • v) := by
          rw [zero_smul]; exact (hf_sm0.differentiableAt (by simp)).hasFDerivAt
        have h1 : HasDerivAt (f ∘ fun t : ℝ => t • v) (fderiv ℝ f 0 v) 0 :=
          hf0_d.comp_hasDerivAt (0 : ℝ) hline
        rwa [hfv] at h1
      have hslope_G := hG2_d.tendsto_slope_zero_right.abs
      have hslope_f : Tendsto (fun t : ℝ => (1 / 100 : ℝ) * ‖t⁻¹ • (f ((0 + t) • v) - f ((0 : ℝ) • v))‖)
          (𝓝[>] 0) (𝓝 0) := by
        simpa using (hf_d.tendsto_slope_zero_right.norm).const_mul (1 / 100 : ℝ)
      have hle_ev : ∀ᶠ t : ℝ in 𝓝[>] 0,
          |t⁻¹ • (G ((0 + t) • v) 2 - G ((0 : ℝ) • v) 2)| ≤
            (1 / 100 : ℝ) * ‖t⁻¹ • (f ((0 + t) • v) - f ((0 : ℝ) • v))‖ := by
        have hρv : ∀ᶠ t : ℝ in 𝓝[>] 0, t • v ∈ ball (0 : ℂ) ρ := by
          have hc : ContinuousAt (fun t : ℝ => t • v) 0 := continuousAt_id.smul continuousAt_const
          exact nhdsWithin_le_nhds (hc.preimage_mem_nhds (by simpa using ball_mem_nhds (0 : ℂ) hρ_pos))
        filter_upwards [hρv, self_mem_nhdsWithin] with t ht ht_pos
        have ht0 : (0 : ℝ) < t := ht_pos
        rw [zero_add, zero_smul]
        have hGt := congrFun (hQ_eq_u (t • v) ht) 2
        have hG0 := congrFun (hQ_eq_u 0 (mem_ball_self hρ_pos)) 2
        change G (t • v) 2 = u_lim (f (t • v)) at hGt
        change G 0 2 = u_lim (f 0) at hG0
        rw [hGt, hG0, smul_eq_mul, abs_mul, abs_inv, abs_of_pos ht0,
          norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht0]
        have hft_in : f (t • v) ∈ ball z (‖z‖ / 3) :=
          ball_subset_ball (by dsimp [δ]; linarith) (hρ_f (t • v) (ball_subset_closedBall ht))
        have hf0_in : f 0 ∈ ball z (‖z‖ / 3) := by rw [hf0]; exact mem_ball_self (by positivity)
        have hl := hlip (f (t • v)) hft_in (f 0) hf0_in
        rw [dist_eq_norm] at hl
        have h1 : t⁻¹ * |u_lim (f (t • v)) - u_lim (f 0)| ≤ t⁻¹ * ((1 / 100 : ℝ) * ‖f (t • v) - f 0‖) :=
          mul_le_mul_of_nonneg_left hl (inv_nonneg.mpr ht0.le)
        linarith
      exact abs_nonpos_iff.mp (le_of_tendsto_of_tendsto hslope_G hslope_f hle_ev)
    have hGv_zero : fderiv ℝ G 0 v = 0 := by
      ext i; fin_cases i
      · exact hGv01.1
      · exact hGv01.2
      · exact hGv2
    rw [hG_fd.fderiv, ContinuousLinearMap.comp_apply] at hGv_zero
    have hQv : fderiv ℝ Q.position 0 v = 0 := T_lim.injective (hGv_zero.trans T_lim.map_zero.symm)
    exact sub_eq_zero.mp ((Q.regular 0 h0) (hQv.trans (map_zero _).symm))
  -- Apply IFT to `f` at `0` (`f 0 = z`)!
  have hf_bij0 : Bijective (fderiv ℝ f 0) :=
    ⟨hf_inj0, LinearMap.surjective_of_injective (f := (fderiv ℝ f 0).toLinearMap) hf_inj0⟩
  let Df : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofBijective (fderiv ℝ f 0).toLinearMap hf_bij0).toContinuousLinearEquiv
  have hDf : HasFDerivAt f (Df : ℂ →L[ℝ] ℂ) 0 := (hf_sm0.differentiableAt (by simp)).hasFDerivAt
  let e := hf_sm0.toOpenPartialHomeomorph f hDf (by simp)
  have h0_src : (0 : ℂ) ∈ e.source := hf_sm0.mem_toOpenPartialHomeomorph_source hDf (by simp)
  have hz_tgt : z ∈ e.target := by
    have : e 0 = z := hf0
    rw [← this]; exact e.map_source h0_src
  have he_symm_z : e.symm z = 0 := by
    have h0 : e 0 = z := hf0
    conv_lhs => rw [← h0]
    exact e.left_inv h0_src
  have he_symm_sm : ContDiffAt ℝ ∞ e.symm z := by
    have h := hf_sm0.to_localInverse hDf (by simp)
    change ContDiffAt ℝ ∞ e.symm (f 0) at h
    rwa [hf0] at h
  have hsymm_in_ρ : ∀ᶠ w in 𝓝 z, e.symm w ∈ ball (0 : ℂ) ρ := by
    have hc : ContinuousAt e.symm z := he_symm_sm.continuousAt
    exact hc.preimage_mem_nhds (by rw [he_symm_z]; exact ball_mem_nhds 0 hρ_pos)
  have hgraph_eq : euclideanGraph u_lim =ᶠ[𝓝 z]
      ((fun v => T_lim (v - WithLp.ofLp x₀)) ∘ Q.position) ∘ e.symm := by
    filter_upwards [e.open_target.mem_nhds hz_tgt, hsymm_in_ρ] with w hw_tgt hw_ρ
    have hfw : f (e.symm w) = w := e.right_inv hw_tgt
    have hq := hQ_eq_u (e.symm w) hw_ρ
    rw [hfw] at hq
    exact hq.symm
  have hu_sm : ContDiffAt ℝ ∞ u_lim z := by
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (1 / 4096) := mem_ball_self (by norm_num)
    have hcomp : ContDiffAt ℝ ∞ (fun w => (((fun v => T_lim (v - WithLp.ofLp x₀)) ∘ Q.position) ∘ e.symm) w 2) z := by
      have hQ0 : ContDiffAt ℝ ∞ Q.position (e.symm z) := by rw [he_symm_z]; exact (Q.analytic 0 h0).contDiffAt
      exact (ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)).contDiff.contDiffAt.comp _
        ((T_lim.contDiff.contDiffAt.comp _ (hQ0.sub contDiffAt_const)).comp z he_symm_sm)
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [hgraph_eq] with w hw
    exact congrFun hw 2
  have hu_min : MinimalGraphEquation u_lim z := by
    rw [← euclideanGraph_zero_mean_curvature_iff (hu_sm.of_le (by norm_num))]
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (1 / 4096) := mem_ball_self (by norm_num)
    have hQ_min : coordinateMeanCurvature Q.position (e.symm z) = 0 := by
      rw [he_symm_z]; exact Q.meanCurvature_zero h0
    have hQ_trans : coordinateMeanCurvature (fun ζ => Q.position ζ - WithLp.ofLp x₀) (e.symm z) = 0 := by
      have h := coordinate_minimal_dilation_translation (a := (1 : ℝ)) one_ne_zero (WithLp.ofLp x₀) hQ_min
      simpa only [one_smul] using h
    have hTQ_min : coordinateMeanCurvature ((fun v => T_lim (v - WithLp.ofLp x₀)) ∘ Q.position) (e.symm z) = 0 :=
      coordinate_minimal_linear_similarity T_lim (fun u v => by rw [one_mul]; exact hT_lim_orth u v) hQ_trans
    have hTQ_sm : ContDiffAt ℝ 2 ((fun v => T_lim (v - WithLp.ofLp x₀)) ∘ Q.position) (e.symm z) := by
      rw [he_symm_z]
      exact T_lim.contDiff.contDiffAt.comp _
        (((Q.analytic 0 h0).contDiffAt.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).sub contDiffAt_const)
    have hrep := minimal_surface_reparametrization hTQ_sm (he_symm_sm.of_le (by norm_num)) hTQ_min
    have hsame : coordinateMeanCurvature (euclideanGraph u_lim) z =
        coordinateMeanCurvature (((fun v => T_lim (v - WithLp.ofLp x₀)) ∘ Q.position) ∘ e.symm) z :=
      coordinateMeanCurvature_congr hgraph_eq
    rw [hsame]; exact hrep
  have hu_grad : ‖fderiv ℝ u_lim z‖ ≤ 1 / 100 :=
    opNorm_le_of_lipschitz_ball (by positivity) (by norm_num) (hu_sm.differentiableAt (by simp)) hlip
  -- Local leaf membership via `A.leaf_contains_patch_nbhd`.
  obtain ⟨rQ, hrQ_pos, _, _, hQ_leaf⟩ := A.leaf_contains_patch_nbhd hy_reg (A.mem_leaf_self y_z) Q
  have hsymm_in_rQ : ∀ᶠ w in 𝓝 z, e.symm w ∈ ball (0 : ℂ) rQ :=
    he_symm_sm.continuousAt.preimage_mem_nhds (by rw [he_symm_z]; exact ball_mem_nhds 0 hrQ_pos)
  have hU₀_open : IsOpen (ball (0 : ℂ) r₀ \ {(0 : ℂ)}) := isOpen_ball.sdiff isClosed_singleton
  obtain ⟨r_leaf, hr_leaf_pos, hr_leaf_sub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (inter_mem (hU₀_open.mem_nhds hz) hsymm_in_rQ)
      (inter_mem (e.open_target.mem_nhds hz_tgt) hsymm_in_ρ))
  refine ⟨hu_sm, hu_min, hu_grad, r_leaf, hr_leaf_pos, fun w hw => ?_⟩
  obtain ⟨⟨hw_U₀, hw_rQ⟩, ⟨hw_tgt, hw_ρ⟩⟩ := hr_leaf_sub hw
  have hfw : f (e.symm w) = w := e.right_inv hw_tgt
  have hq := hQ_eq_u (e.symm w) hw_ρ
  rw [hfw] at hq
  have hQ_pos_eq : coordinateToEuclidean (Q.position (e.symm w)) =
      x₀ + coordinateToEuclidean (T_lim.symm ![w.re, w.im, u_lim w]) := by
    have h1 : Q.position (e.symm w) - WithLp.ofLp x₀ = T_lim.symm ![w.re, w.im, u_lim w] := by
      have := congrArg T_lim.symm hq
      simpa using this
    have h2 := eq_add_of_sub_eq' h1
    rw [h2, map_add]; rfl
  refine ⟨hw_U₀, ?_⟩
  rw [← hQ_pos_eq]
  exact (hQ_leaf (e.symm w) hw_rQ).1

/-! ### Part 4: Main Theorem — Smooth Extended Minimal Leaf at Every `x₀ ∈ S \ {0}` -/

/-- **Track A2-3c Main Theorem**: given `OneSidedEmbeddedMinimalDiskEstimate` and any
`BlowdownRegularAtlas` `(S, L, l, A)` of a `PaperSurface`, at EVERY nonzero singular point
`x₀ ∈ S \ {0}` there exist:
- a radius `r₀ > 0` (`r₀ ≤ ‖x₀‖ / 32`),
- an orthogonal frame `T_lim : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)`,
- a **`C^∞` minimal graph** `u_ext : ℂ → ℝ` on the **ENTIRE** disk `ball 0 r₀` (including `0`,
  with `u_ext 0 = 0`, `ContDiffAt ℝ ∞ u_ext w`, `MinimalGraphEquation u_ext w`, and
  `‖fderiv ℝ u_ext w‖ ≤ 1/100` on `ball 0 r₀ \ {0}`),
- ONE single regular blowdown lamination leaf `A.leaf y₀ ⊆ L \ S` containing EVERY punctured point
  `x₀ + coordinateToEuclidean (T_lim.symm ![w.re, w.im, u_ext w])` (`w ∈ ball 0 r₀ \ {0}`), and
- the approximating frames `T_n → T_lim`, anchors `a n • X (p_n n) → x₀`, and local strictly
  ordered two-sheet graphs `(Φ₁, Φ₂, h₁, h₂)` converging uniformly to `u_ext`! -/
theorem paper_uniform_singular_smooth_extended_disks
    (cm : OneSidedEmbeddedMinimalDiskEstimate) (s : PaperSurface)
    (a : ℕ → ℝ) (shrinks : Tendsto a atTop (𝓝 0))
    {l : Ultrafilter ℕ} (hfiner : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    : ∃ c : ℝ, 0<c ∧ ∀ {x₀ : E3}, x₀∈S → x₀≠0 →
    ∃ (r₀ : ℝ) (T_lim : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (u_ext : ℂ → ℝ) (y₀ : E3)
      (T_n : ℕ → (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (p_n : ℕ → s.carrier),
      0 < r₀ ∧ c*‖x₀‖≤r₀ ∧ r₀ ≤ ‖x₀‖ / 32 ∧
      (∀ u v, T_lim u ⬝ᵥ T_lim v = u ⬝ᵥ v) ∧
      (∀ n u v, T_n n u ⬝ᵥ T_n n v = u ⬝ᵥ v) ∧
      Tendsto (fun n => (T_n n).toContinuousLinearMap) (l : Filter ℕ) (𝓝 T_lim.toContinuousLinearMap) ∧
      Tendsto (fun n => a n • coordinateToEuclidean (s.position (p_n n))) (l : Filter ℕ) (𝓝 x₀) ∧
      u_ext 0 = 0 ∧
      (∀ w ∈ ball (0 : ℂ) r₀, ContDiffAt ℝ ∞ u_ext w ∧ MinimalGraphEquation u_ext w) ∧
      (∀ w ∈ ball (0 : ℂ) r₀ \ {(0 : ℂ)}, |u_ext w| ≤ 4 * ‖w‖ ∧ ‖fderiv ℝ u_ext w‖ ≤ 1 / 100) ∧
      y₀ ∈ L \ S ∧
      (∀ w ∈ ball (0 : ℂ) r₀ \ {(0 : ℂ)},
        x₀ + coordinateToEuclidean (T_lim.symm ![w.re, w.im, u_ext w]) ∈ A.leaf y₀) ∧
      (∀ z ∈ ball (0 : ℂ) r₀ \ {(0 : ℂ)},
        ∃ (Φ₁ Φ₂ : ℕ → ℂ → s.carrier) (h₁ h₂ : ℕ → ℂ → ℝ),
          (∀ᶠ n in atTop,
            ContinuousOn (Φ₁ n) (ball z (‖z‖ / 3)) ∧
            ContinuousOn (Φ₂ n) (ball z (‖z‖ / 3)) ∧
            ∀ w ∈ ball z (‖z‖ / 3),
              ContDiffAt ℝ ∞ (h₁ n) w ∧ ContDiffAt ℝ ∞ (h₂ n) w ∧
              h₁ n w < h₂ n w ∧
              T_n n (a n • s.position (Φ₁ n w) - a n • s.position (p_n n)) = ![w.re, w.im, h₁ n w] ∧
              T_n n (a n • s.position (Φ₂ n w) - a n • s.position (p_n n)) = ![w.re, w.im, h₂ n w]) ∧
          (∀ δ : ℝ, 0 < δ → ∀ᶠ n in (l : Filter ℕ), ∀ w ∈ closedBall z (‖z‖ / 3),
            |h₁ n w - u_ext w| < δ ∧ |h₂ n w - u_ext w| < δ)) := by
  classical
  obtain ⟨c,cp,allPoints⟩ := paper_uniform_punctured_singular_graph_with_sheets cm s a A.positive shrinks hfiner blowup outside
  refine ⟨c,cp,?_⟩
  intro x₀ hx₀_S hx₀_ne
  obtain ⟨r₀, T_lim, u_lim, T_n, p_n, hr₀_pos, scaleLower, hr₀_x₀, hT_lim_orth, hT_orth_all,
      hT_norm_lim, hp_lim, hu_bdd, hloc⟩ := allPoints hx₀_S hx₀_ne
  let u_ext : ℂ → ℝ := fun w => if w = 0 then 0 else u_lim w
  have hu_ext0 : u_ext 0 = 0 := by simp [u_ext]
  have hu_ext_eq_nz : ∀ w ≠ (0 : ℂ), u_ext w = u_lim w := fun w hw => by simp [u_ext, hw]
  have hu_ext_ev : ∀ z ∈ ball (0 : ℂ) r₀ \ {(0 : ℂ)}, u_ext =ᶠ[𝓝 z] u_lim := fun z hz => by
    filter_upwards [(isOpen_ball.sdiff isClosed_singleton).mem_nhds hz] with w hw
    exact hu_ext_eq_nz w hw.2
  have hu_ext_bdd : ∀ w ∈ ball (0 : ℂ) r₀ \ {(0 : ℂ)}, |u_ext w| ≤ 4 * ‖w‖ := fun w hw => by
    rw [hu_ext_eq_nz w hw.2]; exact hu_bdd w hw
  have hu_ext_cont0 : ContinuousAt u_ext 0 := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨min r₀ (ε / 4), lt_min hr₀_pos (by positivity), fun w hw => ?_⟩
    rw [dist_zero_right] at hw
    rw [hu_ext0, Real.dist_eq, sub_zero]
    by_cases hw0 : w = 0
    · subst hw0; simpa [hu_ext0] using hε
    · have hw_in : w ∈ ball (0 : ℂ) r₀ \ {(0 : ℂ)} :=
        ⟨by rw [mem_ball, dist_zero_right]; exact lt_of_lt_of_le hw (min_le_left _ _), hw0⟩
      have hw4 : ‖w‖ < ε / 4 := lt_of_lt_of_le hw (min_le_right _ _)
      linarith [hu_ext_bdd w hw_in]
  -- Apply `singular_limit_graph_smooth_minimal_and_leaf_at` at every `z ∈ ball 0 r₀ \ {0}`.
  have hpunct : ∀ z ∈ ball (0 : ℂ) r₀ \ {(0 : ℂ)},
      ContDiffAt ℝ ∞ u_ext z ∧ MinimalGraphEquation u_ext z ∧ ‖fderiv ℝ u_ext z‖ ≤ 1 / 100 ∧
      ∃ r_leaf : ℝ, 0 < r_leaf ∧
        ∀ w ∈ ball z r_leaf,
          w ∈ ball (0 : ℂ) r₀ \ {(0 : ℂ)} ∧
          x₀ + coordinateToEuclidean (T_lim.symm ![w.re, w.im, u_ext w]) ∈
            A.leaf (x₀ + coordinateToEuclidean (T_lim.symm ![z.re, z.im, u_ext z])) := by
    intro z hz
    obtain ⟨hlip, hy_reg, Φ₁, Φ₂, h₁, h₂, hsheets, hunif⟩ := hloc z hz
    have hsheet1 : ∀ᶠ n in atTop,
        ContinuousOn (Φ₁ n) (ball z (‖z‖ / 3)) ∧
        ∀ w ∈ ball z (‖z‖ / 3),
          ContDiffAt ℝ ∞ (h₁ n) w ∧
          T_n n (a n • s.position (Φ₁ n w) - a n • s.position (p_n n)) = ![w.re, w.im, h₁ n w] :=
      hsheets.mono fun n hn => ⟨hn.1, fun w hw => ⟨(hn.2.2 w hw).1, (hn.2.2 w hw).2.2.2.1⟩⟩
    have hunif1 : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in (l : Filter ℕ), ∀ w ∈ closedBall z (‖z‖ / 3),
        |h₁ n w - u_lim w| < δ := fun δ hδ => (hunif δ hδ).mono fun n hn w hw => (hn w hw).1
    obtain ⟨hsm, hmin, hgrad, r_leaf, hr_leaf_pos, hleaf⟩ :=
      singular_limit_graph_smooth_minimal_and_leaf_at A hfiner regular hits outside
        hT_lim_orth hT_orth_all hT_norm_lim hp_lim hz hlip hy_reg hsheet1 hunif1
    have hev := hu_ext_ev z hz
    have hsm_e : ContDiffAt ℝ ∞ u_ext z := hsm.congr_of_eventuallyEq hev
    have hmin_e : MinimalGraphEquation u_ext z := by
      rw [← euclideanGraph_zero_mean_curvature_iff (hsm_e.of_le (by norm_num))]
      rw [← euclideanGraph_zero_mean_curvature_iff (hsm.of_le (by norm_num))] at hmin
      have hge : euclideanGraph u_ext =ᶠ[𝓝 z] euclideanGraph u_lim := hev.mono fun w hw => by
        ext i; fin_cases i <;> simp [euclideanGraph, hw]
      rw [coordinateMeanCurvature_congr hge]
      exact hmin
    have hgrad_e : ‖fderiv ℝ u_ext z‖ ≤ 1 / 100 := by
      rw [hev.fderiv_eq]; exact hgrad
    refine ⟨hsm_e, hmin_e, hgrad_e, r_leaf, hr_leaf_pos, fun w hw => ?_⟩
    obtain ⟨hw_in, hw_leaf⟩ := hleaf w hw
    refine ⟨hw_in, ?_⟩
    rwa [hu_ext_eq_nz w hw_in.2, hu_ext_eq_nz z hz.2]
  -- Bers–Lewy removable singularity at `0`!
  obtain ⟨hsm0, hmin0⟩ := bers_lewy_removable_singularity hr₀_pos
    (fun z hz => (hpunct z hz).1)
    (fun z hz => (hpunct z hz).2.1)
    (fun z hz => (hpunct z hz).2.2.1.trans (by norm_num))
    hu_ext0 hu_ext_cont0
  -- All punctured points lie in ONE single blowdown leaf `A.leaf y₀` by connectedness of `ball 0 r₀ \ {0}`!
  let w₀ : ℂ := ((r₀ / 2 : ℝ) : ℂ)
  have hw₀_in : w₀ ∈ ball (0 : ℂ) r₀ \ {(0 : ℂ)} := by
    refine ⟨?_, Complex.ofReal_ne_zero.mpr (by positivity)⟩
    rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  let y₀ : E3 := x₀ + coordinateToEuclidean (T_lim.symm ![w₀.re, w₀.im, u_ext w₀])
  have hy₀_reg : y₀ ∈ L \ S := by
    dsimp [y₀]; rw [hu_ext_eq_nz w₀ hw₀_in.2]; exact (hloc w₀ hw₀_in).2.1
  have hall_leaf : ∀ w ∈ ball (0 : ℂ) r₀ \ {(0 : ℂ)},
      x₀ + coordinateToEuclidean (T_lim.symm ![w.re, w.im, u_ext w]) ∈ A.leaf y₀ := by
    let U₀ : Set ℂ := ball (0 : ℂ) r₀ \ {(0 : ℂ)}
    let V₁ : Set ℂ := {w ∈ U₀ | x₀ + coordinateToEuclidean (T_lim.symm ![w.re, w.im, u_ext w]) ∈ A.leaf y₀}
    let V₂ : Set ℂ := {w ∈ U₀ | x₀ + coordinateToEuclidean (T_lim.symm ![w.re, w.im, u_ext w]) ∉ A.leaf y₀}
    have hV₁_open : IsOpen V₁ := by
      rw [isOpen_iff_mem_nhds]
      intro z ⟨hzU, hzL⟩
      obtain ⟨_, _, _, r_leaf, hr_leaf_pos, hleaf⟩ := hpunct z hzU
      refine Filter.mem_of_superset (ball_mem_nhds z hr_leaf_pos) fun w hw => ?_
      obtain ⟨hwU, hwz⟩ := hleaf w hw
      exact ⟨hwU, Relation.EqvGen.trans y₀ _ _ hzL hwz⟩
    have hV₂_open : IsOpen V₂ := by
      rw [isOpen_iff_mem_nhds]
      intro z ⟨hzU, hznL⟩
      obtain ⟨_, _, _, r_leaf, hr_leaf_pos, hleaf⟩ := hpunct z hzU
      refine Filter.mem_of_superset (ball_mem_nhds z hr_leaf_pos) fun w hw => ?_
      obtain ⟨hwU, hwz⟩ := hleaf w hw
      exact ⟨hwU, fun hwL => hznL (Relation.EqvGen.trans y₀ _ _ hwL (Relation.EqvGen.symm _ _ hwz))⟩
    have hcover : U₀ ⊆ V₁ ∪ V₂ := fun w hw => by
      by_cases h : x₀ + coordinateToEuclidean (T_lim.symm ![w.re, w.im, u_ext w]) ∈ A.leaf y₀
      · exact Or.inl ⟨hw, h⟩
      · exact Or.inr ⟨hw, h⟩
    have hne₁ : (U₀ ∩ V₁).Nonempty := ⟨w₀, hw₀_in, hw₀_in, A.mem_leaf_self y₀⟩
    intro w hw
    by_contra hnot
    obtain ⟨z, _, hz₁, hz₂⟩ := (isPreconnected_ball_diff_zero_aux hr₀_pos) V₁ V₂
      hV₁_open hV₂_open hcover hne₁ ⟨w, hw, hw, hnot⟩
    exact hz₂.2 hz₁.2
  refine ⟨r₀, T_lim, u_ext, y₀, T_n, p_n, hr₀_pos, scaleLower, hr₀_x₀, hT_lim_orth, hT_orth_all,
    hT_norm_lim, hp_lim, hu_ext0, ?_, ?_, hy₀_reg, hall_leaf, ?_⟩
  · intro w hw
    by_cases hw0 : w = 0
    · subst hw0; exact ⟨hsm0, hmin0⟩
    · exact ⟨(hpunct w ⟨hw, hw0⟩).1, (hpunct w ⟨hw, hw0⟩).2.1⟩
  · intro w hw
    exact ⟨hu_ext_bdd w hw, (hpunct w hw).2.2.1⟩
  · intro z hz
    obtain ⟨_, _, Φ₁, Φ₂, h₁, h₂, hsheets, hunif⟩ := hloc z hz
    refine ⟨Φ₁, Φ₂, h₁, h₂, hsheets, fun δ hδ => ?_⟩
    filter_upwards [hunif δ hδ] with n hn w hw
    have hw_nz : w ≠ 0 := by
      have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz.2
      have hdist : ‖w - z‖ ≤ ‖z‖ / 3 := by simpa [mem_closedBall, dist_eq_norm] using hw
      have htri := norm_sub_norm_le z w
      rw [norm_sub_rev] at htri
      exact norm_pos_iff.mp (by linarith)
    rw [hu_ext_eq_nz w hw_nz]
    exact hn w hw

/-- A smoothly extended leaf at an individual nonzero singular point. -/
theorem paper_singular_blowdown_smooth_extended_leaf
    (cm : OneSidedEmbeddedMinimalDiskEstimate) (s : PaperSurface)
    (a : ℕ → ℝ) (shrinks : Tendsto a atTop (𝓝 0))
    {l : Ultrafilter ℕ} (hfiner : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {x₀ : E3} (hx₀_S : x₀ ∈ S) (hx₀_ne : x₀ ≠ 0) :
    ∃ (r₀ : ℝ) (T_lim : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (u_ext : ℂ → ℝ) (y₀ : E3)
      (T_n : ℕ → (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (p_n : ℕ → s.carrier),
      0 < r₀ ∧ r₀ ≤ ‖x₀‖ / 32 ∧
      (∀ u v, T_lim u ⬝ᵥ T_lim v = u ⬝ᵥ v) ∧
      (∀ n u v, T_n n u ⬝ᵥ T_n n v = u ⬝ᵥ v) ∧
      Tendsto (fun n => (T_n n).toContinuousLinearMap) (l : Filter ℕ) (𝓝 T_lim.toContinuousLinearMap) ∧
      Tendsto (fun n => a n • coordinateToEuclidean (s.position (p_n n))) (l : Filter ℕ) (𝓝 x₀) ∧
      u_ext 0 = 0 ∧
      (∀ w ∈ ball (0 : ℂ) r₀, ContDiffAt ℝ ∞ u_ext w ∧ MinimalGraphEquation u_ext w) ∧
      (∀ w ∈ ball (0 : ℂ) r₀ \ {(0 : ℂ)}, |u_ext w| ≤ 4 * ‖w‖ ∧ ‖fderiv ℝ u_ext w‖ ≤ 1 / 100) ∧
      y₀ ∈ L \ S ∧
      (∀ w ∈ ball (0 : ℂ) r₀ \ {(0 : ℂ)},
        x₀ + coordinateToEuclidean (T_lim.symm ![w.re, w.im, u_ext w]) ∈ A.leaf y₀) ∧
      (∀ z ∈ ball (0 : ℂ) r₀ \ {(0 : ℂ)},
        ∃ (Φ₁ Φ₂ : ℕ → ℂ → s.carrier) (h₁ h₂ : ℕ → ℂ → ℝ),
          (∀ᶠ n in atTop,
            ContinuousOn (Φ₁ n) (ball z (‖z‖ / 3)) ∧
            ContinuousOn (Φ₂ n) (ball z (‖z‖ / 3)) ∧
            ∀ w ∈ ball z (‖z‖ / 3),
              ContDiffAt ℝ ∞ (h₁ n) w ∧ ContDiffAt ℝ ∞ (h₂ n) w ∧
              h₁ n w < h₂ n w ∧
              T_n n (a n • s.position (Φ₁ n w) - a n • s.position (p_n n)) = ![w.re, w.im, h₁ n w] ∧
              T_n n (a n • s.position (Φ₂ n w) - a n • s.position (p_n n)) = ![w.re, w.im, h₂ n w]) ∧
          (∀ δ : ℝ, 0 < δ → ∀ᶠ n in (l : Filter ℕ), ∀ w ∈ closedBall z (‖z‖ / 3),
            |h₁ n w - u_ext w| < δ ∧ |h₂ n w - u_ext w| < δ)) := by
  obtain ⟨c,_,allPoints⟩ := paper_uniform_singular_smooth_extended_disks cm s a shrinks hfiner A blowup regular hits outside
  obtain ⟨r,T,u,y,Tn,pn,rp,_,rest⟩ := allPoints hx₀_S hx₀_ne
  exact ⟨r,T,u,y,Tn,pn,rp,rest⟩

end TwoAxisHelicoid.Paper

#print axioms TwoAxisHelicoid.Paper.paper_uniform_singular_smooth_extended_disks
