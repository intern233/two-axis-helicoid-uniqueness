import TwoAxisHelicoid.ThinSlabPart3Constants

/-!
# CM IV Part III stacking basics: local log-minimality, sign, height, and Node B4 wrapper

Provides the lightweight shared lemmas for `ThinSlabPairGraph` used across `ThinSlabStacking`,
`ThinSlabStackingClopen`, `ThinSlabStackingOrder`, and `ThinSlabPropIII22`:

* `sublinear_sep_log_minimal_of_open`: local log-polar minimal graph equation on any open set;
* `ThinSlabPairGraph.sep_ne_zero`, `sep_strict_sign`, `height_linear_bound`,
  `height_linear_bound_all`, `total_drop_at_inner`;
* `ThinSlabPairGraph.uts_outer_tilt_and_scale`: Node B4 (`thin_slab_uts_outer_tilt_transfer`)
  instantiated for any `ThinSlabPairGraph` on `R_loc ≥ r / 16`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Metric Matrix Topology Filter
open scoped Matrix RealInnerProductSpace ContDiff Manifold ENNReal

/-! ## Local log-polar minimal equation on an open set -/

/-- Purely local version of `sublinear_sep_log_minimal_of_mean_curvature`: requires only an open
neighborhood `U` of `a` (no radius-1 ball), using `logarithmicGraphBranch a` on a small disk. -/
theorem sublinear_sep_log_minimal_of_open {u : ℂ → ℝ} {U : Set ℂ} {a : ℂ}
    (openU : IsOpen U) (ha : a ∈ U)
    (smooth : ∀ z ∈ U, ContDiffAt ℝ ∞ u z)
    (minimal : ∀ z ∈ U, coordinateMeanCurvature (logarithmicGraph u) z = 0) :
    SublinearSepLogMinimal u a := by
  have hba : logarithmicGraphBranch a 0 = a := logarithmicGraphBranch_center a
  have hbr_sm : ContDiffAt ℝ ∞ (logarithmicGraphBranch a) 0 := by
    have h1 : ContDiffAt ℝ ∞ (fun w : ℂ => (1 : ℂ) + w / exp a) 0 :=
      contDiffAt_const.add (((contDiffAt_id (𝕜 := ℂ)).div contDiffAt_const (exp_ne_zero a)).restrict_scalars ℝ)
    have hlog : ContDiffAt ℝ ∞ Complex.log ((1 : ℂ) + 0 / exp a) := by
      rw [zero_div, add_zero]
      exact ((analyticAt_id (𝕜 := ℂ) (z := (1 : ℂ))).clog
        (by simp [Complex.mem_slitPlane_iff])).contDiffAt.restrict_scalars ℝ
    have hcomp : ContDiffAt ℝ ∞ (Complex.log ∘ fun w : ℂ => (1 : ℂ) + w / exp a) 0 :=
      ContDiffAt.comp (0 : ℂ) hlog h1
    exact contDiffAt_const.add hcomp
  have hbr_cont : ContinuousAt (logarithmicGraphBranch a) 0 := hbr_sm.continuousAt
  have hU_ev : ∀ᶠ w in 𝓝 (0 : ℂ),
      logarithmicGraphBranch a w ∈ U ∧ w ∈ ball (0 : ℂ) (‖exp a‖ / 2) := by
    have h1 : ∀ᶠ w in 𝓝 (0 : ℂ), logarithmicGraphBranch a w ∈ U :=
      hbr_cont.eventually (by rw [hba]; exact openU.mem_nhds ha)
    have h2 : ∀ᶠ w in 𝓝 (0 : ℂ), w ∈ ball (0 : ℂ) (‖exp a‖ / 2) :=
      isOpen_ball.mem_nhds (mem_ball_self (by have := norm_pos_iff.mpr (exp_ne_zero a); positivity))
    exact h1.and h2
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.eventually_nhds_iff.mp hU_ev
  let v : ℂ → ℝ := u ∘ logarithmicGraphBranch a
  have hv_sm : ∀ w ∈ ball (0 : ℂ) r, ContDiffAt ℝ ∞ v w := by
    intro w hw
    have hmem := hr_sub (by simpa [dist_zero_right] using hw)
    have hbr_w : ContDiffAt ℝ ∞ (logarithmicGraphBranch a) w := by
      have h1 : ContDiffAt ℝ ∞ (fun z : ℂ => (1 : ℂ) + z / exp a) w :=
        contDiffAt_const.add (((contDiffAt_id (𝕜 := ℂ)).div contDiffAt_const (exp_ne_zero a)).restrict_scalars ℝ)
      have hslit : 1 + w / exp a ∈ Complex.slitPlane := by
        apply Complex.mem_slitPlane_of_norm_lt_one
        rw [norm_div]
        have hlt : ‖w‖ < ‖exp a‖ / 2 := mem_ball_zero_iff.mp hmem.2
        have hpos : 0 < ‖exp a‖ := norm_pos_iff.mpr (exp_ne_zero a)
        rw [div_lt_iff₀ hpos]; linarith only [hlt, hpos]
      have hlog : ContDiffAt ℝ ∞ Complex.log (1 + w / exp a) :=
        ((analyticAt_id (𝕜 := ℂ) (z := 1 + w / exp a)).clog hslit).contDiffAt.restrict_scalars ℝ
      have hcomp : ContDiffAt ℝ ∞ (Complex.log ∘ fun z : ℂ => (1 : ℂ) + z / exp a) w :=
        ContDiffAt.comp w hlog h1
      exact contDiffAt_const.add hcomp
    exact (smooth _ hmem.1).comp w hbr_w
  have hv_min0 : MinimalGraphEquation v 0 := by
    have hgerm : (fun w : ℂ => ![(exp a + w).re, (exp a + w).im, v w]) =ᶠ[𝓝 (0 : ℂ)]
        logarithmicGraph u ∘ logarithmicGraphBranch a := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr_pos)] with w hw
      have hmem := hr_sub (by simpa [dist_zero_right] using hw)
      have hexp := (logarithmicGraphBranch_control hmem.2).2
      ext j; fin_cases j <;> simp [logarithmicGraph, v, hexp]
    have hcmc0 : coordinateMeanCurvature (fun w : ℂ => ![(exp a + w).re, (exp a + w).im, v w]) 0 = 0 := by
      rw [coordinateMeanCurvature_congr hgerm]
      have hsm1 : ContDiffAt ℝ 2 (logarithmicGraph u) a :=
        (logarithmicGraph_contDiffAt (smooth a ha)).of_le (by norm_num)
      have hsm2 : ContDiffAt ℝ 2 (logarithmicGraphBranch a) 0 := hbr_sm.of_le (by norm_num)
      exact minimal_surface_reparametrization (by rwa [hba]) hsm2 (by rw [hba]; exact minimal a ha)
    have hcmc_shift : coordinateMeanCurvature (euclideanGraph v) 0 = 0 := by
      have haff := coordinate_minimal_orthogonal_affine
        (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) (fun _ _ => rfl)
        ![-(exp a).re, -(exp a).im, 0] hcmc0
      refine Eq.trans ?_ haff
      refine coordinateMeanCurvature_congr (Filter.Eventually.of_forall fun w => ?_)
      ext j; fin_cases j <;> simp [euclideanGraph]
    exact (euclideanGraph_zero_mean_curvature_iff ((hv_sm 0 (mem_ball_self hr_pos)).of_le (by simp))).mp
      hcmc_shift
  let V : Set ℂ := ball a 1 ∩ (fun y : ℂ => exp y - exp a) ⁻¹' ball (0 : ℂ) r
  have openV : IsOpen V :=
    isOpen_ball.inter (isOpen_ball.preimage (continuous_exp.sub continuous_const))
  have aV : a ∈ V := ⟨mem_ball_self one_pos, by simp [hr_pos]⟩
  refine sublinear_sep_log_minimal_of_cartesian (v := v) (openV.mem_nhds aV) ?_ ?_
    ((hv_sm 0 (mem_ball_self hr_pos)).of_le (by simp)) hv_min0
  · intro z hz
    filter_upwards [isOpen_ball.mem_nhds hz.1] with y hy
    simp only [v, Function.comp_apply, sublinear_sep_branch_exp hy]
  · intro z hz
    exact (hv_sm _ hz.2).differentiableAt (by simp)

/-! ## Shared properties of `ThinSlabPairGraph` -/

theorem ThinSlabPairGraph.sep_ne_zero {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀} {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₂ C₃ : ℝ}
    (g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃)
    {w : ℂ} (hw : w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N)
    (hw2 : w + logarithmicGraphStep ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N) :
    sublinearSepSeparation g.u w ≠ 0 := by
  intro h0
  have hueq : g.u (w + logarithmicGraphStep) = g.u w := sub_eq_zero.mp h0
  have hlg : logarithmicGraph g.u (w + logarithmicGraphStep) = logarithmicGraph g.u w := by
    ext j; fin_cases j <;> simp [logarithmicGraph, logarithmicGraph_horizontal_period, hueq]
  have hT := g.mg.graph (w + logarithmicGraphStep) hw2
  rw [hlg, ← g.mg.graph w hw] at hT
  have hYsub : Y (g.Ψ (w + logarithmicGraphStep)) - Y y = Y (g.Ψ w) - Y y := g.T.injective hT
  have hY : Y (g.Ψ (w + logarithmicGraphStep)) = Y (g.Ψ w) := sub_left_inj.mp hYsub
  have hΨ : g.Ψ (w + logarithmicGraphStep) = g.Ψ w := d.closedEmbedding.injective hY
  have hw_eq : w + logarithmicGraphStep = w := g.injOn hw2 hw hΨ
  have hstep0 : logarithmicGraphStep = 0 := by linear_combination hw_eq
  have him := congrArg Complex.im hstep0
  simp [logarithmicGraphStep] at him

theorem ThinSlabPairGraph.sep_strict_sign {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀} {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₂ C₃ : ℝ}
    (g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃) (hN : 2 ≤ N)
    (hs : 0 < s) (hC₂ : 0 < C₂) (hscale : 4 * C₂ * s < R_loc) :
    (∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N,
        w + logarithmicGraphStep ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N →
        0 < sublinearSepSeparation g.u w) ∨
    (∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N,
        w + logarithmicGraphStep ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N →
        sublinearSepSeparation g.u w < 0) := by
  set Ω₁ : Set ℂ := almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α (N - 1)
  have hN1_le : 1 ≤ N := by omega
  have hNcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hN1_le
  have hmem_pair : ∀ w ∈ Ω₁,
      w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N ∧
      w + logarithmicGraphStep ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N := by
    intro w hw
    have him2 : w.im < g.α + 2 * Real.pi * ((N : ℝ) - 1) := by simpa [hNcast] using hw.2.2.2
    refine ⟨⟨hw.1, hw.2.1, hw.2.2.1, by linarith only [him2, Real.pi_pos]⟩,
      ⟨by simpa [logarithmicGraphStep] using hw.1, by simpa [logarithmicGraphStep] using hw.2.1,
       by simp [logarithmicGraphStep]; linarith only [hw.2.2.1, Real.pi_pos],
       by simp [logarithmicGraphStep]; linarith only [him2]⟩⟩
  have hback : ∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N,
      w + logarithmicGraphStep ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N → w ∈ Ω₁ := by
    intro w hw hw2
    refine ⟨hw.1, hw.2.1, hw.2.2.1, ?_⟩
    rw [hNcast]
    have h := hw2.2.2.2
    simp [logarithmicGraphStep] at h
    linarith only [h]
  have hconv : Convex ℝ Ω₁ := by
    intro x hx y' hy' a b ha hb hab
    have hre : (a • x + b • y').re = a * x.re + b * y'.re := by simp
    have him : (a • x + b • y').im = a * x.im + b * y'.im := by simp
    have hmix_lt : ∀ {c u v : ℝ}, c < u → c < v → c < a * u + b * v := fun {c u v} hu hv => by
      by_cases ha0 : a = 0
      · subst ha0; have hb1 : b = 1 := by linarith only [hab]
        rw [hb1]; linarith only [hv]
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have h1 : a * c < a * u := mul_lt_mul_of_pos_left hu ha_pos
        have h2 : b * c ≤ b * v := mul_le_mul_of_nonneg_left hv.le hb
        have hsum : a * c + b * c = c := by linear_combination c * hab
        linarith only [h1, h2, hsum]
    have hmix_gt : ∀ {c u v : ℝ}, u < c → v < c → a * u + b * v < c := fun {c u v} hu hv => by
      by_cases ha0 : a = 0
      · subst ha0; have hb1 : b = 1 := by linarith only [hab]
        rw [hb1]; linarith only [hv]
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have h1 : a * u < a * c := mul_lt_mul_of_pos_left hu ha_pos
        have h2 : b * v ≤ b * c := mul_le_mul_of_nonneg_left hv.le hb
        have hsum : a * c + b * c = c := by linear_combination c * hab
        linarith only [h1, h2, hsum]
    exact ⟨by rw [hre]; exact hmix_lt hx.1 hy'.1, by rw [hre]; exact hmix_gt hx.2.1 hy'.2.1,
      by rw [him]; exact hmix_lt hx.2.2.1 hy'.2.2.1, by rw [him]; exact hmix_gt hx.2.2.2 hy'.2.2.2⟩
  have hcont : ContinuousOn (sublinearSepSeparation g.u) Ω₁ := by
    intro w hw
    have hp := hmem_pair w hw
    exact (((g.mg.smooth _ hp.2).continuousAt.comp (f := fun z : ℂ => z + logarithmicGraphStep)
      (continuousAt_id.add continuousAt_const)).sub
      (g.mg.smooth _ hp.1).continuousAt).continuousWithinAt
  have hne : ∀ w ∈ Ω₁, sublinearSepSeparation g.u w ≠ 0 :=
    fun w hw => g.sep_ne_zero (hmem_pair w hw).1 (hmem_pair w hw).2
  set w₀ : ℂ := (Real.log s : ℂ) + ((g.α + Real.pi : ℝ) : ℂ) * I
  have hw₀ : w₀ ∈ Ω₁ := by
    have hN1 : (1 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by
      have : (1 : ℕ) ≤ N - 1 := by omega
      exact_mod_cast this
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [w₀, add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, mul_one,
        sub_zero, add_zero]
      exact Real.log_lt_log (by positivity) (by linarith only [hs])
    · simp only [w₀, add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, mul_one,
        sub_zero, add_zero]
      apply Real.log_lt_log hs
      rw [lt_div_iff₀ (by positivity)]; nlinarith only [hscale, hC₂, hs]
    · simp only [w₀, add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_one, mul_zero,
        zero_add, add_zero]; linarith only [Real.pi_pos]
    · simp only [w₀, add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_one, mul_zero,
        zero_add, add_zero]; nlinarith only [Real.pi_pos, hN1]
  rcases lt_or_gt_of_ne (hne w₀ hw₀) with hneg | hpos
  · right
    intro w hw hw2
    have hw₁ := hback w hw hw2
    by_contra hnot
    push Not at hnot
    have hpos' : 0 < sublinearSepSeparation g.u w := lt_of_le_of_ne hnot (hne w hw₁).symm
    have h0mem : (0 : ℝ) ∈ sublinearSepSeparation g.u '' Ω₁ :=
      hconv.isPreconnected.intermediate_value hw₀ hw₁ hcont ⟨hneg.le, hpos'.le⟩
    obtain ⟨w', hw'1, hw'0⟩ := h0mem
    exact hne w' hw'1 hw'0
  · left
    intro w hw hw2
    have hw₁ := hback w hw hw2
    by_contra hnot
    push Not at hnot
    have hneg' : sublinearSepSeparation g.u w < 0 := lt_of_le_of_ne hnot (hne w hw₁)
    have h0mem : (0 : ℝ) ∈ sublinearSepSeparation g.u '' Ω₁ :=
      hconv.isPreconnected.intermediate_value hw₁ hw₀ hcont ⟨hneg'.le, hpos.le⟩
    obtain ⟨w', hw'1, hw'0⟩ := h0mem
    exact hne w' hw'1 hw'0

theorem ThinSlabPairGraph.height_linear_bound {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀} {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₂ C₃ : ℝ}
    (g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃) (hN : 1 ≤ N)
    (hs : 0 < s) (hC₂ : 0 < C₂) (hscale : 4 * C₂ * s < R_loc)
    (hε0 : 0 ≤ ε) (hNε : 2 * Real.pi * (N : ℝ) * ε ≤ 1 / 2) :
    ∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N, Real.log s ≤ w.re →
      |g.u w| ≤ 4 * Real.exp w.re := by
  obtain ⟨θ₀, hθ₁, hθ₂, hdist⟩ := g.near_center
  set w₀ : ℂ := (Real.log s : ℂ) + (θ₀ : ℂ) * I
  have hw₀ : w₀ ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [w₀, add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, mul_one,
        sub_zero, add_zero]
      exact Real.log_lt_log (by positivity) (by linarith only [hs])
    · simp only [w₀, add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, mul_one,
        sub_zero, add_zero]
      apply Real.log_lt_log hs; rw [lt_div_iff₀ (by positivity)]; nlinarith only [hscale, hC₂, hs]
    · simpa [w₀] using hθ₁
    · simpa [w₀] using hθ₂
  have hdist_ext : dist (coordinateToEuclidean (Y (g.Ψ w₀))) (coordinateToEuclidean (Y y)) ≤ 2 * s := by
    rw [dist_comm]
    exact dist_le_of_thinSlabIntrinsicEDist_le d (by positivity) hdist
  have hu0 : |g.u w₀| ≤ 2 * s := by
    have hnorm_eq : ‖coordinateToEuclidean (g.T (Y (g.Ψ w₀) - Y y))‖ =
        dist (coordinateToEuclidean (Y (g.Ψ w₀))) (coordinateToEuclidean (Y y)) := by
      rw [orthogonal_coord_norm_eq g.mg.orthogonal, dist_eq_norm, ← map_sub]
    have hgr := g.mg.graph w₀ hw₀
    have hsq : |g.u w₀| ^ 2 ≤ ‖coordinateToEuclidean (g.T (Y (g.Ψ w₀) - Y y))‖ ^ 2 := by
      rw [hgr, ← real_inner_self_eq_norm_sq, coordinateToEuclidean_apply,
        EuclideanSpace.inner_toLp_toLp, star_trivial, sq_abs]
      simp only [dotProduct, Fin.sum_univ_three, logarithmicGraph, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      nlinarith only [sq_nonneg (exp w₀).re, sq_nonneg (exp w₀).im]
    exact (le_of_sq_le_sq hsq (norm_nonneg _)).trans (by linarith only [hnorm_eq, hdist_ext])
  have hε1 : ε ≤ 1 := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hpi := Real.pi_gt_three
    have hprod : 1 ≤ Real.pi * (N : ℝ) := by nlinarith only [hN1, hpi]
    nlinarith only [hNε, hprod, hε0]
  have hs₂ : s < R_loc / (2 * C₂) := by
    rw [lt_div_iff₀ (by positivity)]; nlinarith only [hscale, hC₂, hs]
  intro w hw hsw
  exact thin_slab_multigraph_height_linear_bound g.mg hε0 hε1 (by linarith only [hNε])
    (by positivity) (by linarith only [hs]) hs₂ hθ₁ hθ₂ hu0 hw hsw

theorem ThinSlabPairGraph.height_linear_bound_all {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀} {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₂ C₃ : ℝ}
    (g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃) (hN : 1 ≤ N)
    (hs : 0 < s) (hC₂ : 0 < C₂) (hscale : 4 * C₂ * s < R_loc)
    (hε0 : 0 ≤ ε) (hNε : 2 * Real.pi * (N : ℝ) * ε ≤ 1 / 2) :
    ∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N,
      |g.u w| ≤ 24 * Real.exp w.re := by
  have hge := g.height_linear_bound hN hs hC₂ hscale hε0 hNε
  have hε1 : ε ≤ 1 := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hpi := Real.pi_gt_three
    have hprod : 1 ≤ Real.pi * (N : ℝ) := by nlinarith only [hN1, hpi]
    nlinarith only [hNε, hprod, hε0]
  intro w hw
  by_cases hsw : Real.log s ≤ w.re
  · exact (hge w hw hsw).trans (by nlinarith only [Real.exp_pos w.re])
  · push Not at hsw
    set w₁ : ℂ := (Real.log s : ℂ) + (w.im : ℂ) * I
    have hw₁_re : w₁.re = Real.log s := by simp [w₁]
    have hw₁_mem : w₁ ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N := by
      refine ⟨by rw [hw₁_re]; exact Real.log_lt_log (by positivity) (by linarith only [hs]),
        by rw [hw₁_re]; apply Real.log_lt_log hs; rw [lt_div_iff₀ (by positivity)]; nlinarith only [hscale, hC₂, hs],
        by simpa [w₁] using hw.2.2.1, by simpa [w₁] using hw.2.2.2⟩
    have hu₁ : |g.u w₁| ≤ 4 * s := by
      have h := hge w₁ hw₁_mem (by rw [hw₁_re])
      rwa [hw₁_re, Real.exp_log hs] at h
    have hseg : ∀ t ∈ Icc w.re (Real.log s),
        (t : ℂ) + (w.im : ℂ) * I ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N := by
      intro t ht
      refine ⟨by simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, mul_one,
          sub_zero, add_zero]; linarith only [hw.1, ht.1],
        by simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, mul_one,
          sub_zero, add_zero]; linarith only [hw₁_mem.2.1, hw₁_re, ht.2],
        by simpa using hw.2.2.1, by simpa using hw.2.2.2⟩
    have hderiv : ∀ t ∈ Icc w.re (Real.log s),
        HasDerivWithinAt (fun τ : ℝ => g.u ((τ : ℂ) + (w.im : ℂ) * I))
          (fderiv ℝ g.u ((t : ℂ) + (w.im : ℂ) * I) 1) (Icc w.re (Real.log s)) t := by
      intro t ht
      have hdu := (g.mg.smooth _ (hseg t ht)).differentiableAt (by simp)
      have hline : HasDerivAt (fun τ : ℝ => (τ : ℂ) + (w.im : ℂ) * I) 1 t := by
        simpa using (hasDerivAt_id t).ofReal_comp.add_const ((w.im : ℂ) * I)
      exact (hdu.hasFDerivAt.comp_hasDerivAt t hline).hasDerivWithinAt
    have hspeed : ∀ t ∈ Ico w.re (Real.log s),
        ‖fderiv ℝ g.u ((t : ℂ) + (w.im : ℂ) * I) 1‖ ≤ s := by
      intro t ht
      have hg := g.mg.gradient _ (hseg t (Ico_subset_Icc_self ht))
      rw [Real.norm_eq_abs]
      have hre_t : ((t : ℂ) + (w.im : ℂ) * I).re = t := by simp
      rw [hre_t] at hg
      have hexp_sq : Real.exp (2 * t) = Real.exp t ^ 2 := by rw [sq, ← Real.exp_add]; congr 1; ring
      rw [hexp_sq] at hg
      have hsq : fderiv ℝ g.u ((t : ℂ) + (w.im : ℂ) * I) 1 ^ 2 ≤ (ε * Real.exp t) ^ 2 := by
        nlinarith only [hg, sq_nonneg (fderiv ℝ g.u ((t : ℂ) + (w.im : ℂ) * I) I)]
      have habs : |fderiv ℝ g.u ((t : ℂ) + (w.im : ℂ) * I) 1| ≤ ε * Real.exp t :=
        abs_le_of_sq_le_sq hsq (by positivity)
      have het : Real.exp t ≤ s := by
        calc Real.exp t ≤ Real.exp (Real.log s) := Real.exp_le_exp.mpr ht.2.le
          _ = s := Real.exp_log hs
      exact habs.trans (by nlinarith only [het, hε0, hε1, Real.exp_pos t])
    have hlip := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hspeed (Real.log s)
      ⟨hsw.le, le_rfl⟩
    have hweq : (w.re : ℂ) + (w.im : ℂ) * I = w := Complex.re_add_im w
    rw [hweq, Real.norm_eq_abs] at hlip
    have hlog_diff : Real.log s - w.re ≤ 2 := by
      have h1 : Real.log (s / 4) < w.re := hw.1
      have h4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
      rw [Real.log_div hs.ne' (by norm_num), h4] at h1
      linarith only [h1, Real.log_two_lt_d9]
    have hexp_gt : s / 4 < Real.exp w.re := by
      have h1 := Real.exp_lt_exp.mpr hw.1
      rwa [Real.exp_log (by positivity)] at h1
    have hdiff : |g.u w₁ - g.u w| ≤ 2 * s := hlip.trans (by nlinarith only [hlog_diff, hs])
    have htri := abs_sub_le (g.u w) (g.u w₁) 0
    simp only [sub_zero] at htri
    rw [abs_sub_comm (g.u w) (g.u w₁)] at htri
    linarith only [htri, hdiff, hu₁, hexp_gt]

theorem ThinSlabPairGraph.total_drop_at_inner {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀} {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₂ C₃ : ℝ}
    (g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃) (hN : 3 ≤ N)
    (hs : 0 < s) (hC₂ : 0 < C₂) (hscale : 4 * C₂ * s < R_loc) :
    let θ_sep : ℝ := g.α + 1 / 4
    (Real.log s : ℂ) + (θ_sep : ℂ) * I ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N ∧
    (Real.log s : ℂ) + ((θ_sep + ((N - 1 : ℕ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I ∈
      almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N ∧
    ((N - 1 : ℕ) : ℝ) * C₃ * s ≤
      |g.u ((Real.log s : ℂ) + (θ_sep : ℂ) * I) -
       g.u ((Real.log s : ℂ) + ((θ_sep + ((N - 1 : ℕ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I)| := by
  intro θ_sep
  have hN1_le : 1 ≤ N := by omega
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hN1_le
  have hmem : ∀ j : ℕ, j ≤ N - 1 →
      (Real.log s : ℂ) + ((θ_sep + (j : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I ∈
        almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N := by
    intro j hj
    have hj_le : (j : ℝ) ≤ (N : ℝ) - 1 := by
      have hj' : (j : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast hj
      linarith only [hcast, hj']
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, mul_one,
        sub_zero, add_zero]
      exact Real.log_lt_log (by positivity) (by linarith only [hs])
    · simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, mul_one,
        sub_zero, add_zero]
      apply Real.log_lt_log hs; rw [lt_div_iff₀ (by positivity)]; nlinarith only [hscale, hC₂, hs]
    · simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_one, mul_zero,
        zero_add, add_zero, θ_sep]
      have hnn : (0 : ℝ) ≤ (j : ℝ) * (2 * Real.pi) := by positivity
      linarith only [hnn]
    · simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_one, mul_zero,
        zero_add, add_zero, θ_sep]
      have hpi := Real.pi_gt_three
      nlinarith only [hj_le, hpi]
  have h0 : (Real.log s : ℂ) + (θ_sep : ℂ) * I ∈
      almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N := by
    simpa using hmem 0 (Nat.zero_le _)
  have hk := hmem (N - 1) le_rfl
  refine ⟨h0, hk, ?_⟩
  have hstep_eq : ∀ j : ℕ,
      (Real.log s : ℂ) + ((θ_sep + ((j + 1 : ℕ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I =
      ((Real.log s : ℂ) + ((θ_sep + (j : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I) + logarithmicGraphStep := by
    intro j; simp only [logarithmicGraphStep, Nat.cast_add, Nat.cast_one]; push_cast; ring
  have hsign := g.sep_strict_sign (by omega) hs hC₂ hscale
  rcases hsign with hpos | hneg
  · have hind : ∀ j ≤ N - 1, (j : ℝ) * (C₃ * s) ≤
        g.u ((Real.log s : ℂ) + ((θ_sep + (j : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I) -
        g.u ((Real.log s : ℂ) + (θ_sep : ℂ) * I) := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have hm1 : m ≤ N - 1 := Nat.le_of_succ_le hm
        have hw1 := hmem m hm1
        have hw2 : ((Real.log s : ℂ) + ((θ_sep + (m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I) +
            logarithmicGraphStep ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N := by
          rw [← hstep_eq m]; exact hmem (m + 1) hm
        have hsep := g.sep_inner _ hw1 hw2 (by simp)
        rw [abs_of_pos (hpos _ hw1 hw2)] at hsep
        rw [hstep_eq m, Nat.cast_add, Nat.cast_one]
        unfold sublinearSepSeparation at hsep
        linarith only [hsep, ih hm1]
    have hfin := hind (N - 1) le_rfl
    rw [abs_sub_comm]
    exact (by linarith only [hfin] : ((N - 1 : ℕ) : ℝ) * C₃ * s ≤ _).trans (le_abs_self _)
  · have hind : ∀ j ≤ N - 1, (j : ℝ) * (C₃ * s) ≤
        g.u ((Real.log s : ℂ) + (θ_sep : ℂ) * I) -
        g.u ((Real.log s : ℂ) + ((θ_sep + (j : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I) := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have hm1 : m ≤ N - 1 := Nat.le_of_succ_le hm
        have hw1 := hmem m hm1
        have hw2 : ((Real.log s : ℂ) + ((θ_sep + (m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I) +
            logarithmicGraphStep ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N := by
          rw [← hstep_eq m]; exact hmem (m + 1) hm
        have hsep := g.sep_inner _ hw1 hw2 (by simp)
        rw [abs_of_neg (hneg _ hw1 hw2)] at hsep
        rw [hstep_eq m, Nat.cast_add, Nat.cast_one]
        unfold sublinearSepSeparation at hsep
        linarith only [hsep, ih hm1]
    have hfin := hind (N - 1) le_rfl
    exact (by linarith only [hfin] : ((N - 1 : ℕ) : ℝ) * C₃ * s ≤ _).trans (le_abs_self _)

/-- **Node B4 instantiation for any `ThinSlabPairGraph` on `R_loc ≥ r / 16`.**
Produces `s ≤ (R_loc / 2) / Cbar`, plane tilt `≤ 1 / 1000`, and the full UTS tilt transfer
`‖σ • n_V - e₃‖ ≤ δ / 8` + slope/Hessian decay on the middle window. -/
theorem ThinSlabPairGraph.uts_outer_tilt_and_scale {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r : ℝ}
    (c : ThinSlabPart3Constants) (d : ThinSlabVerticalDisk M Y V r c.β₀)
    {y : M} {s R_loc : ℝ} (hy : y ∈ V) (hs : 0 < s) (hR_lo : r / 16 ≤ R_loc)
    (hscale : 4 * c.C₂ * s < R_loc)
    (g : ThinSlabPairGraph d y s R_loc part3N c.ε c.C₂ c.C₃) :
    s ≤ (R_loc / 2) / c.Cbar ∧
    Real.sqrt ((g.T ![0, 0, 1] 0) ^ 2 + (g.T ![0, 0, 1] 1) ^ 2) ≤ 1 / 1000 ∧
    ∃ (k : ℕ) (ℓ : ℤ) (V_sl : ℂ) (σ : ℝ),
      (R_loc / (2 * c.C₂)) / Real.exp (utsGrowthSheets + 1) ≤ 2 ^ (k + 1) * (part3Muts * s) ∧
      g.α ≤ 2 * Real.pi * (ℓ : ℝ) - (Real.pi * utsGrowthSheets + 2 * Real.pi + 1) ∧
      2 * Real.pi * (ℓ : ℝ) + (Real.pi * utsGrowthSheets + 2 * Real.pi + 1) ≤
        g.α + 2 * Real.pi * (part3N : ℝ) ∧
      ‖V_sl‖ ≤ c.ε ∧ (σ = 1 ∨ σ = -1) ∧
      ‖coordinateToEuclidean (σ • g.T.symm (utsSlopeUnitNormal V_sl)) -
        coordinateToEuclidean (![0, 0, 1] : Fin 3 → ℝ)‖ ≤ c.δ / 8 ∧
      (∀ z : ℂ, Real.log (part3Muts * s) + 1 ≤ z.re →
        z.re ≤ Real.log (2 ^ (k + 1) * (part3Muts * s)) - 1 →
        |z.im - (2 * Real.pi * (ℓ : ℝ) + 2 * Real.pi)| ≤ Real.pi →
        ‖utsMgSlope g.u z - V_sl‖ + utsMgHess g.u z ≤ utsPairFactor * c.ε *
          (Real.sqrt (Real.exp z.re / (2 ^ (k + 1) * (part3Muts * s))) +
           Real.sqrt (part3Muts * s / Real.exp z.re))) := by
  have hC₂_pos : 0 < c.C₂ := by linarith only [c.hC₂]
  have hC₃_pos : 0 < c.C₃ := c.hC₃
  have hβ₀_pos : 0 < c.β₀ := c.hβ₀_pos
  have hε_pos : 0 < c.ε := c.hε_pos
  have hMuts_pos : 0 < part3Muts := part3Muts_pos
  have hKδ_pos : 0 < c.K_δ := by linarith only [c.hKδ_ge_5]
  have hCbar_pos : 0 < c.Cbar := by
    have : 0 < 64 * c.C₂ * c.C₀ := by nlinarith only [c.hC₂, c.hC₀]
    linarith only [c.hCbar_ge_C₀, this]
  have hr : 0 < r := d.r_pos
  have hR_pos : 0 < R_loc := by linarith only [hR_lo, hr]
  have hh_pos : 0 < c.β₀ * r := mul_pos hβ₀_pos hr
  have hN3 : 3 ≤ part3N := le_trans (by norm_num) part3N_ge_30
  have hsign := g.sep_strict_sign (by omega) hs hC₂_pos hscale
  obtain ⟨hw_sep0, hw_sepk, hdrop⟩ := g.total_drop_at_inner hN3 hs hC₂_pos hscale
  have hslab : ∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * c.C₂)) g.α part3N,
      |(Y (g.Ψ w) - Y y) 2 - (-Y y 2)| ≤ c.β₀ * r := by
    intro w hw
    have hmemV : g.Ψ w ∈ V := (connectedComponentIn_subset _ _ (g.mapsTo_comp w hw)).1
    simpa [Pi.sub_apply, sub_neg_eq_add, sub_add_cancel] using d.slab (g.Ψ w) (subset_closure hmemV)
  have hc₃ : |-Y y 2| ≤ c.β₀ * r := by rw [abs_neg]; exact d.slab y (subset_closure hy)
  have hslab2 : ∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * c.C₂)) g.α part3N,
      |(Y (g.Ψ w) - Y y) 2| ≤ 2 * (c.β₀ * r) := by
    intro w hw; have h1 := hslab w hw; rw [abs_le] at h1 hc₃ ⊢; constructor <;> linarith only [h1.1, h1.2, hc₃.1, hc₃.2]
  have hρ_mid_gt : s / 4 < (R_loc / 2) / (2 * c.C₂) := by
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; nlinarith only [hscale, hC₂_pos, hs]
  have hρ_mid_lt : (R_loc / 2) / (2 * c.C₂) < R_loc / (2 * c.C₂) :=
    div_lt_div_of_pos_right (by linarith only [hR_pos]) (by positivity)
  have htilt_1000 : 4 * c.C₂ * (c.β₀ * r) / (R_loc / 2) + Real.pi * c.ε / 2 ≤ 1 / 1000 := by
    have h1 : 4 * c.C₂ * (c.β₀ * r) / (R_loc / 2) ≤ 4 * c.C₂ * (c.β₀ * r) / (r / 32) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith only [hR_lo])
    have h2 : 4 * c.C₂ * (c.β₀ * r) / (r / 32) = 128 * c.C₂ * c.β₀ := by
      calc 4 * c.C₂ * (c.β₀ * r) / (r / 32) = (128 * c.C₂ * c.β₀) * (r / r) := by ring
        _ = 128 * c.C₂ * c.β₀ := by rw [div_self hr.ne', mul_one]
    linarith only [h1, h2, c.hβ₀_tilt, c.hε_tilt_budget]
  have htilt_21 : 4 * c.C₂ * (c.β₀ * r) / (R_loc / 2) + Real.pi * c.ε / 2 ≤ 21 / 100 :=
    htilt_1000.trans (by norm_num)
  have htilt_raw := thin_slab_multigraph_plane_tilt g.mg hN3 (by positivity) hε_pos.le
    (by positivity : 0 ≤ 2 * (c.β₀ * r)) hρ_mid_gt hρ_mid_lt hslab2
  have hrew_tilt : 2 * (c.β₀ * r) / ((R_loc / 2) / (2 * c.C₂)) + Real.pi * c.ε / 2 =
      4 * c.C₂ * (c.β₀ * r) / (R_loc / 2) + Real.pi * c.ε / 2 := by
    rw [div_div_eq_mul_div]; ring
  rw [hrew_tilt] at htilt_raw
  have hs_raw := thin_slab_multigraph_scale_bound g.mg (by positivity : 0 ≤ 2 * (c.β₀ * r))
    (htilt_raw.trans htilt_21) hw_sep0 hw_sepk hslab2 hdrop
  have hN1_pos : (0 : ℝ) < ((part3N - 1 : ℕ) : ℝ) := by
    have : (1 : ℕ) ≤ part3N - 1 := by have := part3N_ge_30; omega
    have : (1 : ℝ) ≤ ((part3N - 1 : ℕ) : ℝ) := by exact_mod_cast this
    linarith only [this]
  have hs_le_h : s ≤ 6 * (c.β₀ * r) / (((part3N - 1 : ℕ) : ℝ) * c.C₃) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith only [hs_raw, c.hC₃, hN1_pos, hs]
  have hscale_Cbar : 6 * (c.β₀ * r) * c.Cbar ≤ ((part3N - 1 : ℕ) : ℝ) * c.C₃ * (R_loc / 2) := by
    have h1 := mul_le_mul_of_nonneg_right c.hβ₀_scale_Cbar (by positivity : 0 ≤ r / 32)
    have h2 : 192 * c.β₀ * c.Cbar * (r / 32) = 6 * (c.β₀ * r) * c.Cbar := by ring
    have h3 : ((part3N - 1 : ℕ) : ℝ) * c.C₃ * (r / 32) ≤
        ((part3N - 1 : ℕ) : ℝ) * c.C₃ * (R_loc / 2) :=
      mul_le_mul_of_nonneg_left (by linarith only [hR_lo]) (by positivity)
    linarith only [h1, h2, h3]
  have hs_le_R2 : s ≤ (R_loc / 2) / c.Cbar := by
    rw [le_div_iff₀ hCbar_pos]
    have hmul := mul_le_mul_of_nonneg_right hs_le_h hCbar_pos.le
    have hdiv : 6 * (c.β₀ * r) / (((part3N - 1 : ℕ) : ℝ) * c.C₃) * c.Cbar ≤ R_loc / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith only [hscale_Cbar]
    exact hmul.trans hdiv
  set ℓ : ℤ := Int.ceil ((g.α + Real.pi * utsGrowthSheets + 2 * Real.pi + 1) / (2 * Real.pi))
  have hα1 : g.α ≤ 2 * Real.pi * (ℓ : ℝ) - (Real.pi * utsGrowthSheets + 2 * Real.pi + 1) := by
    have h1 : (g.α + Real.pi * utsGrowthSheets + 2 * Real.pi + 1) / (2 * Real.pi) ≤ (ℓ : ℝ) := Int.le_ceil _
    have h2 := (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).mp h1
    linarith only [h2]
  have hα2 : 2 * Real.pi * (ℓ : ℝ) + (Real.pi * utsGrowthSheets + 2 * Real.pi + 1) ≤
      g.α + 2 * Real.pi * (part3N : ℝ) := by
    have h1 : (ℓ : ℝ) < (g.α + Real.pi * utsGrowthSheets + 2 * Real.pi + 1) / (2 * Real.pi) + 1 :=
      Int.ceil_lt_add_one _
    have h2 : 2 * Real.pi * (ℓ : ℝ) < g.α + Real.pi * utsGrowthSheets + 4 * Real.pi + 1 := by
      have hm := mul_lt_mul_of_pos_left h1 (by positivity : 0 < 2 * Real.pi)
      have heq : 2 * Real.pi * ((g.α + Real.pi * utsGrowthSheets + 2 * Real.pi + 1) / (2 * Real.pi) + 1) =
          g.α + Real.pi * utsGrowthSheets + 4 * Real.pi + 1 := by
        rw [mul_add, mul_div_cancel₀ _ (by positivity)]; ring
      linarith only [hm, heq]
    have hNuts := part3N_ge_uts
    have hpi := Real.pi_gt_three
    nlinarith only [h2, hNuts, hpi]
  set R₀ : ℝ := part3Muts * s
  have hR₀_pos : 0 < R₀ := mul_pos hMuts_pos hs
  set ρ₂ : ℝ := R_loc / (2 * c.C₂)
  set q : ℝ := ρ₂ / (Real.exp (utsGrowthSheets + 1) * R₀)
  have hq_ge : Real.exp 4 ≤ q := by
    have hq_low : c.Cbar / (c.C₂ * Real.exp (utsGrowthSheets + 1) * part3Muts) ≤ q := by
      dsimp only [q, ρ₂, R₀]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : c.Cbar * s ≤ R_loc / 2 := by rwa [le_div_iff₀ hCbar_pos, mul_comm] at hs_le_R2
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ Real.exp (utsGrowthSheets + 1) * part3Muts)
      have h3 : (R_loc / (2 * c.C₂)) * (c.C₂ * Real.exp (utsGrowthSheets + 1) * part3Muts) =
          (R_loc / 2) * (Real.exp (utsGrowthSheets + 1) * part3Muts) := by
        calc (R_loc / (2 * c.C₂)) * (c.C₂ * Real.exp (utsGrowthSheets + 1) * part3Muts) =
            (R_loc / 2) * (Real.exp (utsGrowthSheets + 1) * part3Muts) * (c.C₂ / c.C₂) := by ring
          _ = (R_loc / 2) * (Real.exp (utsGrowthSheets + 1) * part3Muts) := by rw [div_self hC₂_pos.ne', mul_one]
      have h4 : c.Cbar * (Real.exp (utsGrowthSheets + 1) * (part3Muts * s)) =
          c.Cbar * s * (Real.exp (utsGrowthSheets + 1) * part3Muts) := by ring
      linarith only [h2, h3, h4]
    have hcb : Real.exp 4 ≤ c.Cbar / (c.C₂ * Real.exp (utsGrowthSheets + 1) * part3Muts) := by
      rw [le_div_iff₀ (by positivity)]
      have h1 := c.hCbar_ge_utsDom
      have hexp : Real.exp 4 * Real.exp (utsGrowthSheets + 1) ≤ Real.exp (2 * utsGrowthSheets + 10) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [utsGrowthSheets_gt_ten])
      have h2 := mul_le_mul_of_nonneg_right hexp (mul_nonneg hC₂_pos.le hMuts_pos.le)
      have h3 : Real.exp 4 * (c.C₂ * Real.exp (utsGrowthSheets + 1) * part3Muts) =
          Real.exp 4 * Real.exp (utsGrowthSheets + 1) * (c.C₂ * part3Muts) := by ring
      have h4 : Real.exp (2 * utsGrowthSheets + 10) * (c.C₂ * part3Muts) ≤
          64 * c.C₂ * Real.exp (2 * utsGrowthSheets + 10) * part3Muts := by
        have hnn : 0 ≤ c.C₂ * Real.exp (2 * utsGrowthSheets + 10) * part3Muts := by positivity
        linarith only [hnn]
      linarith only [h1, h2, h3, h4]
    exact hcb.trans hq_low
  have hq_pos : 0 < q := lt_of_lt_of_le (Real.exp_pos 4) hq_ge
  have hq_ge1 : 1 ≤ q := (Real.one_le_exp (by norm_num)).trans hq_ge
  set k : ℕ := Nat.floor (Real.logb 2 q)
  have hlogb_nn : 0 ≤ Real.logb 2 q := Real.logb_nonneg one_lt_two hq_ge1
  have h2k_le : (2 : ℝ) ^ k ≤ q := by
    have h1 : (k : ℝ) ≤ Real.logb 2 q := Nat.floor_le hlogb_nn
    have h2 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h1
    rwa [Real.rpow_natCast, Real.rpow_logb zero_lt_two (by norm_num) hq_pos] at h2
  have hq_lt_2k1 : q < (2 : ℝ) ^ (k + 1) := by
    have h1 : Real.logb 2 q < (k : ℝ) + 1 := Nat.lt_floor_add_one (Real.logb 2 q)
    have h2 := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) h1
    rw [Real.rpow_logb zero_lt_two (by norm_num) hq_pos, ← Nat.cast_add_one, Real.rpow_natCast] at h2
    exact h2
  have hhigh : Real.exp (utsGrowthSheets + 1) * ((2 : ℝ) ^ k * R₀) ≤ ρ₂ := by
    have h1 := mul_le_mul_of_nonneg_right h2k_le (by positivity : 0 ≤ Real.exp (utsGrowthSheets + 1) * R₀)
    have h2 : q * (Real.exp (utsGrowthSheets + 1) * R₀) = ρ₂ := by
      dsimp only [q]; exact div_mul_cancel₀ _ (by positivity)
    have h3 : Real.exp (utsGrowthSheets + 1) * ((2 : ℝ) ^ k * R₀) =
        (2 : ℝ) ^ k * (Real.exp (utsGrowthSheets + 1) * R₀) := by ring
    linarith only [h1, h2, h3]
  have hRout_ge : (R_loc / (2 * c.C₂)) / Real.exp (utsGrowthSheets + 1) ≤ (2 : ℝ) ^ (k + 1) * R₀ := by
    have h1 := mul_le_mul_of_nonneg_right hq_lt_2k1.le hR₀_pos.le
    have h2 : q * R₀ = (R_loc / (2 * c.C₂)) / Real.exp (utsGrowthSheets + 1) := by
      dsimp only [q, ρ₂]; rw [div_mul_eq_div_div, div_mul_cancel₀ _ hR₀_pos.ne']
    linarith only [h1, h2]
  have hlong : Real.log R₀ + 4 ≤ Real.log ((2 : ℝ) ^ (k + 1) * R₀) := by
    rw [Real.log_mul (by positivity) hR₀_pos.ne', add_comm]
    have h1 : (4 : ℝ) ≤ Real.log ((2 : ℝ) ^ (k + 1)) := by
      rw [← Real.log_exp 4]; exact Real.log_le_log (Real.exp_pos 4) (hq_ge.trans hq_lt_2k1.le)
    linarith only [h1]
  have hlow : s / 4 ≤ Real.exp (-(utsGrowthSheets + 1)) * R₀ := by
    dsimp only [R₀, part3Muts]
    rw [Real.exp_neg, show (Real.exp (utsGrowthSheets + 1))⁻¹ * (Real.exp (utsGrowthSheets + 1) / 2 * s) =
      (s / 2) * (Real.exp (utsGrowthSheets + 1) / Real.exp (utsGrowthSheets + 1)) by ring,
      div_self (Real.exp_pos _).ne', mul_one]
    linarith only [hs]
  have hanchor_low : Real.log R₀ + 1 ≤ Real.log (c.K_δ * (c.β₀ * r)) := by
    have heR₀ : Real.exp 1 * R₀ ≤ c.K_δ * (c.β₀ * r) := by
      calc Real.exp 1 * R₀ = Real.exp 1 * part3Muts * s := by dsimp only [R₀]; ring
        _ ≤ Real.exp 1 * part3Muts * (6 * (c.β₀ * r) / (((part3N - 1 : ℕ) : ℝ) * c.C₃)) :=
            mul_le_mul_of_nonneg_left hs_le_h (by positivity)
        _ = (6 * Real.exp 1 * part3Muts / (((part3N - 1 : ℕ) : ℝ) * c.C₃)) * (c.β₀ * r) := by ring
        _ ≤ c.K_δ * (c.β₀ * r) := by
            refine mul_le_mul_of_nonneg_right ?_ hh_pos.le
            rw [div_le_iff₀ (by positivity)]; linarith only [c.hKδ_anchor_low]
    have h1 := Real.log_le_log (by positivity) heR₀
    rwa [Real.log_mul (Real.exp_pos 1).ne' hR₀_pos.ne', Real.log_exp, add_comm] at h1
  have hanchor_high : Real.log (c.K_δ * (c.β₀ * r)) ≤ Real.log ((2 : ℝ) ^ (k + 1) * R₀) - 1 := by
    have hK_pos : 0 < c.K_δ := by linarith only [c.hKδ_ge_5]
    have heKh : Real.exp 1 * (c.K_δ * (c.β₀ * r)) ≤ (2 : ℝ) ^ (k + 1) * R₀ := by
      refine le_trans ?_ hRout_ge
      rw [le_div_iff₀ (Real.exp_pos _)]
      have h1 := mul_le_mul_of_nonneg_right c.hβ₀_anchor_high (by positivity : 0 ≤ r / (32 * c.C₂))
      have h2 : 64 * Real.exp 1 * c.K_δ * c.β₀ * c.C₂ * Real.exp (utsGrowthSheets + 1) * (r / (32 * c.C₂)) =
          2 * (Real.exp 1 * (c.K_δ * (c.β₀ * r)) * Real.exp (utsGrowthSheets + 1)) := by
        calc 64 * Real.exp 1 * c.K_δ * c.β₀ * c.C₂ * Real.exp (utsGrowthSheets + 1) * (r / (32 * c.C₂)) =
            2 * (Real.exp 1 * (c.K_δ * (c.β₀ * r)) * Real.exp (utsGrowthSheets + 1)) * (c.C₂ / c.C₂) := by ring
          _ = 2 * (Real.exp 1 * (c.K_δ * (c.β₀ * r)) * Real.exp (utsGrowthSheets + 1)) := by
              rw [div_self hC₂_pos.ne', mul_one]
      have h3 : r / (32 * c.C₂) ≤ R_loc / (2 * c.C₂) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hm := mul_le_mul_of_nonneg_right hR_lo (by positivity : 0 ≤ 32 * c.C₂)
        linarith only [hm, show r / 16 * (32 * c.C₂) = r * (2 * c.C₂) by ring]
      have hnn : 0 ≤ Real.exp 1 * (c.K_δ * (c.β₀ * r)) * Real.exp (utsGrowthSheets + 1) := by positivity
      linarith only [h1, h2, h3, hnn]
    have h1 := Real.log_le_log (by positivity) heKh
    rw [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp] at h1
    linarith only [h1]
  have hanchor_uts_outer : utsPairFactor * c.ε *
      Real.sqrt (c.K_δ * (c.β₀ * r) / ((2 : ℝ) ^ (k + 1) * R₀)) ≤ c.δ / 32 := by
    have hK_pos : 0 < c.K_δ := by linarith only [c.hKδ_ge_5]
    have hratio : c.K_δ * (c.β₀ * r) / ((2 : ℝ) ^ (k + 1) * R₀) ≤
        64 * c.K_δ * c.β₀ * c.C₂ * Real.exp (utsGrowthSheets + 1) := by
      have hR_lb : (r / (32 * c.C₂)) / Real.exp (utsGrowthSheets + 1) ≤ (2 : ℝ) ^ (k + 1) * R₀ := by
        refine le_trans (div_le_div_of_nonneg_right ?_ (Real.exp_pos _).le) hRout_ge
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hm := mul_le_mul_of_nonneg_right hR_lo (by positivity : 0 ≤ 32 * c.C₂)
        linarith only [hm, show r / 16 * (32 * c.C₂) = r * (2 * c.C₂) by ring]
      have h1 := div_le_div_of_nonneg_left (by positivity : 0 ≤ c.K_δ * (c.β₀ * r)) (by positivity) hR_lb
      have h2 : c.K_δ * (c.β₀ * r) / ((r / (32 * c.C₂)) / Real.exp (utsGrowthSheets + 1)) =
          32 * c.K_δ * c.β₀ * c.C₂ * Real.exp (utsGrowthSheets + 1) := by
        calc c.K_δ * (c.β₀ * r) / ((r / (32 * c.C₂)) / Real.exp (utsGrowthSheets + 1)) =
            (32 * c.K_δ * c.β₀ * c.C₂ * Real.exp (utsGrowthSheets + 1)) * (r / r) := by
              rw [div_div_eq_mul_div, div_div_eq_mul_div]; ring
          _ = 32 * c.K_δ * c.β₀ * c.C₂ * Real.exp (utsGrowthSheets + 1) := by rw [div_self hr.ne', mul_one]
      have hnn : 0 ≤ c.K_δ * c.β₀ * c.C₂ * Real.exp (utsGrowthSheets + 1) := by positivity
      linarith only [h1, h2, hnn]
    exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hratio)
      (by have := utsPairFactor_pos; positivity)).trans c.hβ₀_anchor_uts
  obtain ⟨hs_bar, htilt_out, V_sl, hV_norm, σ, hσ, hV_tilt, hV_uts⟩ :=
    thin_slab_uts_outer_tilt_transfer g.mg (by positivity) hs (by positivity : 0 < R_loc / 2) hC₂_pos
      c.hC₃ hCbar_pos c.hδ_pos c.hKδ_ge_5 hh_pos hR₀_pos hMuts_pos hN3 hε_pos
      (c.hε_le_1000.trans (by norm_num)) c.hε_tiny le_rfl hlong hlow hhigh hα1 hα2 hsign
      hρ_mid_gt hρ_mid_lt htilt_21 hc₃ hslab hw_sep0 hw_sepk hdrop hscale_Cbar hanchor_low
      hanchor_high c.hKδ_outer c.hKδ_inner hanchor_uts_outer
  exact ⟨hs_bar, htilt_out.trans htilt_1000, k, ℓ, V_sl, σ, hRout_ge, hα1, hα2, hV_norm, hσ, hV_tilt, hV_uts⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.sublinear_sep_log_minimal_of_open
#print axioms TwoAxisHelicoid.ThinSlabPairGraph.uts_outer_tilt_and_scale
