import TwoAxisHelicoid.ThinSlabPropII13NestingAux
import TwoAxisHelicoid.ThinSlabPropII13StepOrderNear

/-!
# Thin-slab CM IV Prop II.1.3 nesting: Easy Subcases 1 & 2 (`NestingEasy`)

Proves `B'.oh.SigmaMinus ⊆ B.oh.SigmaMinus ∪ thinSlabExtrinsicBallComponent Y V y (4 * s)` in the two
non-overlapping ("Easy") regimes:
1. `thinSlab_nested_easy_near` (Easy Subcase 1): `D ≤ 4 * s`, `y' ∉ Σ_{y, 8 * s}`, and
   `D + B'.base.R_out < 8 * s` — `B'.base.D` lies inside `B_{8 * s}(y)` and cannot meet
   `frontier B.oh.SigmaMinus` (since `frontier B.oh.SigmaMinus ∩ B_{8 * s}(y) ⊆ Σ_{y, 8 * s}`).
2. `thinSlab_nested_easy_far` (Easy Subcase 2): `4 * s < D`, `32 * s' ≤ D`,
   `B'.base.R_out < (7 / 8) * D`, and `B'.base.R_out < D - (11 / 10) * s` — works directly in the
   normalized frame `B.ds.L_norm`, where `B'.base.D` projects into a single open half-plane of radii
   `(s, R_loc / (4 * C₂))` and stays strictly on one side of the outermost single-valued sheet of `g.Ψ`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Metric Matrix Topology Filter Function InnerProductSpace Manifold
open scoped Matrix RealInnerProductSpace ContDiff Manifold ENNReal

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ## 1. Easy Subcase 1 (Near small disk: `D ≤ 4 * s ∧ D + B'.base.R_out < 8 * s`) -/

theorem thinSlab_nested_easy_near
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀}
    {y y' : M} {s s' R_loc R_loc' : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s)
    (hN : 24 ≤ N) (hC₂ : 8 ≤ C₂)
    (hscale : 8 * C₂ * thinSlabPropII13C0 * s < R_loc)
    {g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃}
    {g' : ThinSlabPairGraph d y' s' R_loc' N ε C₂ C₃}
    (B : ThinSlabRegionsBundle d g) (B' : ThinSlabRegionsBundle d g')
    (hy'_sm : y' ∈ B.oh.SigmaMinus)
    (hnot8 : y' ∉ thinSlabExtrinsicBallComponent Y V y (8 * s))
    (hsmall : dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) + B'.base.R_out < 8 * s) :
    B'.oh.SigmaMinus ⊆ B.oh.SigmaMinus ∪ thinSlabExtrinsicBallComponent Y V y (4 * s) := by
  have hD'_sub_B8 : B'.base.D ⊆
      V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (coordinateToEuclidean (Y y)) (8 * s) := by
    intro q hq
    refine ⟨B'.base.D_cl_sub_V (subset_closure hq), mem_ball.mpr ?_⟩
    have h1 : dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y')) < B'.base.R_out :=
      mem_ball.mp (B'.base.D_maps hq)
    have htri := dist_triangle (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y'))
      (coordinateToEuclidean (Y y))
    change dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) < 8 * s
    linarith only [htri, h1, hsmall]
  have hD'_conn : IsPreconnected B'.base.D := by
    rw [B'.base.D_eq]; exact isPreconnected_connectedComponentIn
  have hno_fr : Disjoint B'.base.D (frontier B.oh.SigmaMinus) := by
    rw [disjoint_left]
    intro q hqD hqfr
    have hq8 : q ∈ thinSlabExtrinsicBallComponent Y V y (8 * s) :=
      thinSlab_frontier_SigmaMinus_in_B8s hp hN hC₂ hscale B hqfr (mem_ball.mp (hD'_sub_B8 hqD).2)
    have hcomp_eq : connectedComponentIn
        (V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (coordinateToEuclidean (Y y)) (8 * s)) q =
        thinSlabExtrinsicBallComponent Y V y (8 * s) :=
      (connectedComponentIn_eq hq8).symm
    have hsub8 : B'.base.D ⊆ thinSlabExtrinsicBallComponent Y V y (8 * s) := by
      rw [← hcomp_eq]
      exact hD'_conn.subset_connectedComponentIn hqD hD'_sub_B8
    exact hnot8 (hsub8 B'.base.y_in_D)
  have hD'_sub_SM : B'.base.D ⊆ B.oh.SigmaMinus := by
    intro q hqD
    by_contra hnot
    have h1 : (B'.base.D ∩ B.oh.SigmaMinus).Nonempty := ⟨y', B'.base.y_in_D, hy'_sm⟩
    have h2 : (B'.base.D ∩ (closure B.oh.SigmaMinus)ᶜ).Nonempty := by
      refine ⟨q, hqD, fun hcl => disjoint_left.mp hno_fr hqD ⟨hcl, ?_⟩⟩
      rwa [B.oh.open_SigmaMinus.interior_eq]
    have hcov : B'.base.D ⊆ B.oh.SigmaMinus ∪ (closure B.oh.SigmaMinus)ᶜ := by
      intro p hp
      by_cases hpSM : p ∈ B.oh.SigmaMinus
      · exact Or.inl hpSM
      · refine Or.inr (fun hcl => disjoint_left.mp hno_fr hp ⟨hcl, ?_⟩)
        rwa [B.oh.open_SigmaMinus.interior_eq]
    obtain ⟨p, -, hpSM, hpNot⟩ := hD'_conn B.oh.SigmaMinus (closure B.oh.SigmaMinus)ᶜ
      B.oh.open_SigmaMinus isClosed_closure.isOpen_compl hcov h1 h2
    exact hpNot (subset_closure hpSM)
  intro q hq
  have hqD : q ∈ B'.base.D := by
    rw [B'.SigmaMinus_eq] at hq
    split_ifs at hq with h
    · exact B'.sp.W_low_sub_D (B'.sp.U_low_eq ▸ hq).1
    · exact B'.sp.W_high_sub_D (B'.sp.U_high_eq ▸ hq).1
  exact Or.inl (hD'_sub_SM hqD)

/-! ## 2. Easy Subcase 2 helpers -/

/-- For any `4 * s < D` and `32 * s' ≤ D` (with NO `D < R_loc / (5 C₂)` restriction), `y' ∉ B.oh.Ehat`. -/
theorem thinSlab_nested_y'_not_Ehat_all_far
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀}
    {y y' : M} {s s' R_loc : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s) (hp' : ThinSlabPairIII11 d C₁ 8 y' s')
    (hN : 24 ≤ N) (hε_pos : 0 < ε) (hε_milli : ε ≤ 1 / 1000)
    (hC₁ : 1 ≤ C₁) (hC₂ : 8 ≤ C₂)
    (hscale : 8 * C₂ * thinSlabPropII13C0 * s < R_loc)
    {g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃}
    (B : ThinSlabRegionsBundle d g)
    (hfar : 4 * s < dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)))
    (h32 : 32 * s' ≤ dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y))) :
    y' ∉ B.oh.Ehat := by
  intro hE
  have hs_pos : 0 < s := hp.s_pos
  have hs'_pos : 0 < s' := hp'.s_pos
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  have hs_out : 100 * s < R_loc / (2 * C₂) := by
    have h1 : 8 * C₂ * 100 * s ≤ 8 * C₂ * thinSlabPropII13C0 * s :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left thinSlabPropII13C0_ge_100 (by positivity)) hs_pos.le
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)]
    nlinarith only [h1.trans_lt hscale, hC₂_pos, hs_pos]
  have hs_out4 : 50 * s < R_loc / (4 * C₂) := by
    linarith only [hs_out, show R_loc / (2 * C₂) = 2 * (R_loc / (4 * C₂)) by ring]
  have hN1 : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N)
  have hN2 : ((N - 2 : ℕ) : ℝ) + 1 = ((N - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N - 1)
  have hmul : 32 * C₁ ≤ dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) * (C₁ / s') := by
    have h1 := mul_le_mul_of_nonneg_right h32 (div_nonneg (by linarith only [hC₁]) hs'_pos.le)
    have h2 : 32 * s' * (C₁ / s') = 32 * C₁ := by field_simp [hs'_pos.ne']
    linarith only [h1, h2]
  rw [B.Ehat_eq] at hE
  rcases hE with (hc | ⟨w, hw, hw_eq⟩) | ⟨w, hw, hw_eq⟩
  · have h1 : dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) < 2 * s :=
      mem_ball.mp (connectedComponentIn_subset _ _ hc).2
    linarith only [h1, hfar, hs_pos]
  · have hcurv := g.mg.curvature w hw
    rw [hw_eq, hp'.scale_eq] at hcurv
    have hsq := thinSlab_dist_sq_g_eq B.ds hw
    rw [hw_eq] at hsq
    have hρ_pos : 0 < Real.exp w.re := Real.exp_pos w.re
    have hu_le : |B.ds.u_norm w| ≤ 4 * Real.exp w.re := by
      have htight := thinSlab_doubleSpiral_tight_height hp hε_pos hε_milli hN hC₂ hscale B.ds
      have hρ_lo : s / 4 < Real.exp w.re := by rw [← Real.exp_log (by positivity : (0 : ℝ) < s / 4)]; exact Real.exp_lt_exp.mpr hw.1
      have hρ_hi : Real.exp w.re < R_loc / (2 * C₂) := by
        rw [← Real.exp_log (by linarith only [hs_out, hs_pos] : (0 : ℝ) < R_loc / (2 * C₂))]; exact Real.exp_lt_exp.mpr hw.2.1
      have h1 := htight.1 (Real.exp w.re) ⟨hρ_lo, hρ_hi⟩ w.im ⟨hw.2.2.1, hw.2.2.2⟩
      rw [Real.log_exp, Complex.re_add_im] at h1
      by_cases hρ_le : Real.exp w.re ≤ 2 * s
      · have habs : |Real.exp w.re - s| ≤ 2 * s := abs_le.mpr ⟨by linarith only [hρ_pos, hs_pos], by linarith only [hρ_le, hs_pos]⟩
        have hu2 : |B.ds.u_norm w| ≤ 2 * s := by linarith only [h1, habs, hs_pos]
        have hu_sq : B.ds.u_norm w ^ 2 ≤ (2 * s) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu2 2
        have hd4 : (4 * s) ^ 2 < dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) ^ 2 :=
          sq_lt_sq' (by linarith only [dist_nonneg (x := coordinateToEuclidean (Y y')) (y := coordinateToEuclidean (Y y)), hs_pos]) hfar
        exfalso; nlinarith only [hsq, hu_sq, hd4, hρ_le, hρ_pos, hs_pos]
      · push Not at hρ_le
        have habs : |Real.exp w.re - s| ≤ Real.exp w.re := abs_le.mpr ⟨by linarith only [hρ_le, hs_pos], by linarith only [hs_pos]⟩
        linarith only [h1, habs, hρ_le, hs_pos]
    have hu_sq : B.ds.u_norm w ^ 2 ≤ (4 * Real.exp w.re) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu_le 2
    have hD_le : dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) ≤ 5 * Real.exp w.re :=
      le_of_sq_le_sq (by nlinarith only [hsq, hu_sq, hρ_pos]) (by positivity)
    have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    have hcurv' : (C₁ / s') * Real.exp w.re ≤ ε := by
      have hnn : 0 ≤ (C₁ / s') * Real.exp w.re := mul_nonneg (div_nonneg (by linarith only [hC₁]) hs'_pos.le) hρ_pos.le
      have hmul1 : (C₁ / s') * Real.exp w.re ≤ Real.sqrt 2 * ((C₁ / s') * Real.exp w.re) := by nlinarith only [hsqrt2, hnn]
      linarith only [hmul1, hcurv, show Real.sqrt 2 * ((C₁ / s') * Real.exp w.re) = Real.sqrt 2 * (C₁ / s') * Real.exp w.re by ring]
    have hprod : dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) * (C₁ / s') ≤ 5 * ε := by
      nlinarith only [hD_le, hcurv', div_nonneg (by linarith only [hC₁]) hs'_pos.le]
    linarith only [hmul, hprod, hε_milli, hC₁]
  · have hcurv := B.ds.mg₂.curvature w hw
    rw [hw_eq, hp'.scale_eq] at hcurv
    have hreg₂_sub_ext : w ∈ thinSlabOtherHalfUExt s R_loc C₂ g.α N := by
      have h1 : R_loc / (4 * C₂) < (7 / 24 : ℝ) * R_loc / C₂ := by
        have hpos : 0 < R_loc / (4 * C₂) := by linarith only [hs_out4, hs_pos]
        linarith only [hpos, show (7 / 24 : ℝ) * R_loc / C₂ = (7 / 6 : ℝ) * (R_loc / (4 * C₂)) by ring]
      exact ⟨(Real.log_lt_log (by positivity) (by linarith only [hs_pos])).trans hw.1,
             hw.2.1.trans (Real.log_lt_log (by linarith only [hs_out4, hs_pos]) h1),
             by rw [B.ds.α₂_eq] at hw; linarith only [hw.2.2.1, Real.pi_pos],
             by rw [B.ds.α₂_eq] at hw; nlinarith only [hw.2.2.2, hN1, hN2, Real.pi_pos]⟩
    have hsq := thinSlab_dist_sq_Ψ₂_eq B.ds hreg₂_sub_ext
    rw [hw_eq] at hsq
    have hρ_pos : 0 < Real.exp w.re := Real.exp_pos w.re
    have hu_le : |B.ds.u₂_norm w| ≤ 4 * Real.exp w.re := by
      have h1 := B.ds.height₂ w hw
      rcases B.ds.choice with ⟨hff, _, _⟩ | ⟨hft, _, _⟩
      · rwa [B.ds.u₂_norm_eq.1 hff]
      · rw [B.ds.u₂_norm_eq.2 hft]; dsimp only; rwa [abs_neg]
    have hu_sq : B.ds.u₂_norm w ^ 2 ≤ (4 * Real.exp w.re) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu_le 2
    have hD_le : dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) ≤ 5 * Real.exp w.re :=
      le_of_sq_le_sq (by nlinarith only [hsq, hu_sq, hρ_pos]) (by positivity)
    have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    have hcurv' : (C₁ / s') * Real.exp w.re ≤ 1 / 1000 := by
      have hnn : 0 ≤ (C₁ / s') * Real.exp w.re := mul_nonneg (div_nonneg (by linarith only [hC₁]) hs'_pos.le) hρ_pos.le
      have hmul1 : (C₁ / s') * Real.exp w.re ≤ Real.sqrt 2 * ((C₁ / s') * Real.exp w.re) := by nlinarith only [hsqrt2, hnn]
      linarith only [hmul1, hcurv, show Real.sqrt 2 * ((C₁ / s') * Real.exp w.re) = Real.sqrt 2 * (C₁ / s') * Real.exp w.re by ring]
    have hprod : dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) * (C₁ / s') ≤ 5 * (1 / 1000 : ℝ) := by
      nlinarith only [hD_le, hcurv', div_nonneg (by linarith only [hC₁]) hs'_pos.le]
    linarith only [hmul, hprod, hC₁]

theorem thinSlab_u_norm_shift_le_of_nat
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀}
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₂ C₃ : ℝ}
    {g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃}
    (ds : ThinSlabDoubleSpiralData d g)
    {w : ℂ} (k : ℕ)
    (hw1 : w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N)
    (hw2 : w + (k : ℂ) * logarithmicGraphStep ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N) :
    ds.u_norm (w + (k : ℂ) * logarithmicGraphStep) ≤ ds.u_norm w := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hw_k : w + (k : ℂ) * logarithmicGraphStep ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N := by
      refine ⟨by simpa [logarithmicGraphStep] using hw1.1, by simpa [logarithmicGraphStep] using hw1.2.1, ?_, ?_⟩
      · have hnn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have him : (w + (k : ℂ) * logarithmicGraphStep).im = w.im + (k : ℝ) * (2 * Real.pi) := by
          simp [logarithmicGraphStep]
        rw [him]; nlinarith only [hw1.2.2.1, hnn, Real.pi_pos]
      · have h2 := hw2.2.2.2
        have him1 : (w + (k : ℂ) * logarithmicGraphStep).im = w.im + (k : ℝ) * (2 * Real.pi) := by
          simp [logarithmicGraphStep]
        have him2 : (w + ((k + 1 : ℕ) : ℂ) * logarithmicGraphStep).im = w.im + ((k : ℝ) + 1) * (2 * Real.pi) := by
          simp [logarithmicGraphStep]
        rw [him2] at h2; rw [him1]; linarith only [h2, Real.pi_pos]
    have hstep : w + ((k + 1 : ℕ) : ℂ) * logarithmicGraphStep =
        (w + (k : ℂ) * logarithmicGraphStep) + logarithmicGraphStep := by push_cast; ring
    have hlt := ds.sep_norm (w + (k : ℂ) * logarithmicGraphStep) hw_k (hstep ▸ hw2)
    rw [hstep]
    exact hlt.le.trans (ih hw_k)

theorem thinSlab_easy_far_Py'_2_lt
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀}
    {y y' : M} {s s' R_loc R_loc' : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s) (hp' : ThinSlabPairIII11 d C₁ 8 y' s')
    (hN : 24 ≤ N) (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 10000) (hC₂ : 8 ≤ C₂)
    (hscale : 8 * C₂ * thinSlabPropII13C0 * s < R_loc)
    (hscale' : 8 * C₂ * thinSlabPropII13C0 * s' < R_loc')
    (hβ : β₀ * r ≤ (1 / (16000 * C₂)) * R_loc)
    (hβ' : β₀ * r ≤ (1 / (16000 * C₂)) * R_loc')
    {g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃}
    {g' : ThinSlabPairGraph d y' s' R_loc' N ε C₂ C₃}
    (B : ThinSlabRegionsBundle d g) (B' : ThinSlabRegionsBundle d g')
    (hD_pos : 0 < dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)))
    (hsmall1 : B'.base.R_out < (7 / 8 : ℝ) * dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y))) :
    |B.ds.L_norm (Y y' - Y y) 2| < (1 / 1000 : ℝ) * dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) := by
  set D : ℝ := dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y))
  have hvgap : |Y y' 2 - Y y 2| ≤ (1 / 1900 : ℝ) * B'.base.R_out :=
    thinSlab_nested_vertical_gap_le hp' hC₂ hscale' hβ' hp.memV B'
  have htilt_g : Real.sqrt ((g.T ![0, 0, 1] 0) ^ 2 + (g.T ![0, 0, 1] 1) ^ 2) ≤ 1 / 2000 :=
    thinSlab_frame_almost_vertical d hp hN hε_pos hε_le hC₂ hscale hβ g
  have htL : Real.sqrt ((B.ds.L_norm.symm ![0, 0, 1] 0) ^ 2 + (B.ds.L_norm.symm ![0, 0, 1] 1) ^ 2) ≤ 1 / 2000 := by
    have ht1 : Real.sqrt ((B.ds.L_norm ![0, 0, 1] 0) ^ 2 + (B.ds.L_norm ![0, 0, 1] 1) ^ 2) ≤ 1 / 2000 := by
      rcases B.ds.choice with ⟨_, hL, _⟩ | ⟨_, hL, _⟩
      · rwa [hL]
      · rw [hL]; simpa [utsMgHeightFlip] using htilt_g
    have hsymm2 : B.ds.L_norm.symm ![0, 0, 1] 2 = B.ds.L_norm ![0, 0, 1] 2 := by
      have h1 := orthogonal_symm_dot_right B.ds.L_orth ![0, 0, 1] ![0, 0, 1]
      simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul, one_mul, mul_zero,
        mul_one, zero_add] at h1
      exact h1
    have hu1 : (B.ds.L_norm ![0, 0, 1] 0) ^ 2 + (B.ds.L_norm ![0, 0, 1] 1) ^ 2 + (B.ds.L_norm ![0, 0, 1] 2) ^ 2 = 1 := by
      have h1 := B.ds.L_orth ![0, 0, 1] ![0, 0, 1]
      simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul, one_mul, zero_add] at h1
      nlinarith only [h1]
    have hu2 : (B.ds.L_norm.symm ![0, 0, 1] 0) ^ 2 + (B.ds.L_norm.symm ![0, 0, 1] 1) ^ 2 +
        (B.ds.L_norm.symm ![0, 0, 1] 2) ^ 2 = 1 := by
      have h1 := orthogonal_symm B.ds.L_orth ![0, 0, 1] ![0, 0, 1]
      simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul, one_mul, zero_add] at h1
      nlinarith only [h1]
    have hsq1 : (B.ds.L_norm ![0, 0, 1] 0) ^ 2 + (B.ds.L_norm ![0, 0, 1] 1) ^ 2 ≤ (1 / 2000 : ℝ) ^ 2 := by
      have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) ht1 2; rwa [Real.sq_sqrt (by positivity)] at h
    calc Real.sqrt _ ≤ Real.sqrt ((1 / 2000 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by rw [hsymm2] at hu2; linarith only [hu1, hu2, hsq1])
      _ = 1 / 2000 := Real.sqrt_sq (by norm_num)
  have hdot : B.ds.L_norm (Y y' - Y y) 2 = (Y y' 0 - Y y 0) * B.ds.L_norm.symm ![0, 0, 1] 0 +
      (Y y' 1 - Y y 1) * B.ds.L_norm.symm ![0, 0, 1] 1 +
      (Y y' 2 - Y y 2) * B.ds.L_norm.symm ![0, 0, 1] 2 := by
    have h1 := B.ds.L_orth (Y y' - Y y) (B.ds.L_norm.symm ![0, 0, 1])
    simp only [ContinuousLinearEquiv.apply_symm_apply, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, mul_zero, zero_add, mul_one] at h1
    exact h1
  have ha2_le : |B.ds.L_norm.symm ![0, 0, 1] 2| ≤ 1 := by
    have h1 := orthogonal_symm B.ds.L_orth ![0, 0, 1] ![0, 0, 1]
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul, one_mul, zero_add] at h1
    exact abs_le_of_sq_le_sq (by nlinarith only [h1, sq_nonneg (B.ds.L_norm.symm ![0, 0, 1] 0), sq_nonneg (B.ds.L_norm.symm ![0, 0, 1] 1)]) zero_le_one
  have hcs : |(Y y' 0 - Y y 0) * B.ds.L_norm.symm ![0, 0, 1] 0 +
      (Y y' 1 - Y y 1) * B.ds.L_norm.symm ![0, 0, 1] 1| ≤ (1 / 2000 : ℝ) * D := by
    have h1 : ((Y y' 0 - Y y 0) * B.ds.L_norm.symm ![0, 0, 1] 0 +
        (Y y' 1 - Y y 1) * B.ds.L_norm.symm ![0, 0, 1] 1) ^ 2 ≤
        ((Y y' 0 - Y y 0) ^ 2 + (Y y' 1 - Y y 1) ^ 2) *
        ((B.ds.L_norm.symm ![0, 0, 1] 0) ^ 2 + (B.ds.L_norm.symm ![0, 0, 1] 1) ^ 2) := by
      nlinarith only [sq_nonneg ((Y y' 0 - Y y 0) * B.ds.L_norm.symm ![0, 0, 1] 1 -
        (Y y' 1 - Y y 1) * B.ds.L_norm.symm ![0, 0, 1] 0)]
    have h2 : D ^ 2 = ‖spatialGraphProjection 0 1 (Y y') - spatialGraphProjection 0 1 (Y y)‖ ^ 2 +
        (Y y' 2 - Y y 2) ^ 2 :=
      thinSlab_dist_sq_eq_horiz_sq_add_vert_sq (P := Y y') (Q := Y y)
    have h3 : (Y y' 0 - Y y 0) ^ 2 + (Y y' 1 - Y y 1) ^ 2 ≤ D ^ 2 := by
      have hh : ‖spatialGraphProjection 0 1 (Y y') - spatialGraphProjection 0 1 (Y y)‖ ^ 2 =
          (Y y' 0 - Y y 0) ^ 2 + (Y y' 1 - Y y 1) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [spatialGraphProjection]; ring
      nlinarith only [h2, hh, sq_nonneg (Y y' 2 - Y y 2)]
    have h4 := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by positivity)] at h4
    have h5 : Real.sqrt ((Y y' 0 - Y y 0) ^ 2 + (Y y' 1 - Y y 1) ^ 2) ≤ D := by
      calc Real.sqrt _ ≤ Real.sqrt (D ^ 2) := Real.sqrt_le_sqrt h3
        _ = D := Real.sqrt_sq hD_pos.le
    nlinarith only [h4, h5, htL, Real.sqrt_nonneg ((Y y' 0 - Y y 0) ^ 2 + (Y y' 1 - Y y 1) ^ 2), hD_pos]
  rw [hdot]
  have htri := abs_add_le ((Y y' 0 - Y y 0) * B.ds.L_norm.symm ![0, 0, 1] 0 +
      (Y y' 1 - Y y 1) * B.ds.L_norm.symm ![0, 0, 1] 1)
    ((Y y' 2 - Y y 2) * B.ds.L_norm.symm ![0, 0, 1] 2)
  have ht3 : |(Y y' 2 - Y y 2) * B.ds.L_norm.symm ![0, 0, 1] 2| < (1 / 2000 : ℝ) * D := by
    rw [abs_mul]
    have hlt_v : |Y y' 2 - Y y 2| < (1 / 2000 : ℝ) * D := by linarith only [hvgap, hsmall1, hD_pos]
    nlinarith only [hlt_v, ha2_le, abs_nonneg (Y y' 2 - Y y 2), abs_nonneg (B.ds.L_norm.symm ![0, 0, 1] 2), hD_pos]
  linarith only [htri, hcs, ht3]

theorem thinSlab_easy_far_fr_decomp
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀}
    {y y' : M} {s s' R_loc R_loc' : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s)
    (hN : 24 ≤ N) (hε_pos : 0 < ε) (hε_milli : ε ≤ 1 / 1000) (hC₂ : 8 ≤ C₂)
    (hscale : 8 * C₂ * thinSlabPropII13C0 * s < R_loc)
    {g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃}
    {g' : ThinSlabPairGraph d y' s' R_loc' N ε C₂ C₃}
    (B : ThinSlabRegionsBundle d g) (B' : ThinSlabRegionsBundle d g')
    (hclD'_sub_D : closure B'.base.D ⊆ B.base.D)
    {q : M} (hqD : q ∈ B'.base.D)
    (hqfr : q ∈ frontier (B.oh.SigmaMinus ∪ thinSlabExtrinsicBallComponent Y V y (4 * s))) :
    4 * s ≤ dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) ∧
    ((q ∈ if 0 ≤ B.ds.L_norm ![0, 0, 1] 2 then B.sp.U_high else B.sp.U_low) ∨
     (∃ ρ ∈ Icc ((4 / 5 : ℝ) * s) (R_loc / (3 * C₂)),
       ∃ θ ∈ Icc (g.α + 2 * Real.pi) (g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ)),
         q = g.Ψ ((Real.log ρ : ℂ) + (θ : ℂ) * I)) ∨
     (∃ ρ ∈ Icc ((4 / 5 : ℝ) * s) (R_loc / (4 * C₂) - s / 4),
       ∃ θ ∈ Icc (B.ds.α₂ + 2 * Real.pi) (B.ds.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ)),
         q = B.ds.Ψ₂ ((Real.log ρ : ℂ) + (θ : ℂ) * I))) := by
  have hs_pos : 0 < s := hp.s_pos
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  have hs_out : 100 * s < R_loc / (2 * C₂) := by
    have h1 : 8 * C₂ * 100 * s ≤ 8 * C₂ * thinSlabPropII13C0 * s :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left thinSlabPropII13C0_ge_100 (by positivity)) hs_pos.le
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)]
    nlinarith only [h1.trans_lt hscale, hC₂_pos, hs_pos]
  have hs_out4 : 50 * s < R_loc / (4 * C₂) := by
    linarith only [hs_out, show R_loc / (2 * C₂) = 2 * (R_loc / (4 * C₂)) by ring]
  let instLC : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace ℂ M
  have hCore4_open : IsOpen (thinSlabExtrinsicBallComponent Y V y (4 * s)) :=
    (d.openV.inter ((coordinateToEuclidean.continuous.comp d.closedEmbedding.continuous).isOpen_preimage _
      isOpen_ball)).connectedComponentIn
  have hU_open : IsOpen (B.oh.SigmaMinus ∪ thinSlabExtrinsicBallComponent Y V y (4 * s)) :=
    B.oh.open_SigmaMinus.union hCore4_open
  have hnot_in : q ∉ B.oh.SigmaMinus ∪ thinSlabExtrinsicBallComponent Y V y (4 * s) := by
    rw [← hU_open.interior_eq]; exact hqfr.2
  have hnot_SM : q ∉ B.oh.SigmaMinus := fun h => hnot_in (Or.inl h)
  have hnot_C4 : q ∉ thinSlabExtrinsicBallComponent Y V y (4 * s) := fun h => hnot_in (Or.inr h)
  have hge4 : 4 * s ≤ dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) := by
    by_contra hlt4; push Not at hlt4
    have hcl_u : q ∈ closure B.oh.SigmaMinus ∪ closure (thinSlabExtrinsicBallComponent Y V y (4 * s)) := by
      rw [← closure_union]; exact hqfr.1
    rcases hcl_u with hclSM | hclC4
    · have hfrSM : q ∈ frontier B.oh.SigmaMinus := ⟨hclSM, by rwa [B.oh.open_SigmaMinus.interior_eq]⟩
      have hfrW : q ∈ frontier (if 0 ≤ B.ds.L_norm ![0, 0, 1] 2 then B.sp.W_low else B.sp.W_high) := by
        have hclCore_sub : closure (thinSlabExtrinsicBallComponent Y V y (2 * s)) ⊆
            thinSlabExtrinsicBallComponent Y V y (4 * s) := by
          have hCore_sub_D : thinSlabExtrinsicBallComponent Y V y (2 * s) ⊆ B.base.D := by
            rw [B.base.D_eq]
            exact connectedComponentIn_mono y (inter_subset_inter_right V
              (preimage_mono (ball_subset_ball (by linarith only [B.base.R_out_mem.1, hs_out4, hs_pos]))))
          have hcl_V : closure (thinSlabExtrinsicBallComponent Y V y (2 * s)) ⊆ V :=
            (closure_mono hCore_sub_D).trans B.base.D_cl_sub_V
          have hcl_le : closure (thinSlabExtrinsicBallComponent Y V y (2 * s)) ⊆
              {p : M | dist (coordinateToEuclidean (Y p)) (coordinateToEuclidean (Y y)) ≤ 2 * s} :=
            closure_minimal (fun p hp2 => (mem_ball.mp (connectedComponentIn_subset _ _ hp2).2).le)
              (isClosed_le ((coordinateToEuclidean.continuous.comp d.closedEmbedding.continuous).dist continuous_const) continuous_const)
          exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
            (subset_closure (mem_connectedComponentIn ⟨hp.memV, mem_ball_self (by positivity)⟩))
            (fun p hpcl => ⟨hcl_V hpcl, mem_ball.mpr (lt_of_le_of_lt (hcl_le hpcl) (by linarith only [hs_pos]))⟩)
        have hnot_C2 : q ∉ closure (thinSlabExtrinsicBallComponent Y V y (2 * s)) :=
          fun h => hnot_C4 (hclCore_sub h)
        rw [B.SigmaMinus_eq] at hfrSM
        split_ifs at hfrSM ⊢ with hL
        · refine ⟨closure_mono (B.sp.U_low_eq ▸ sdiff_subset) hfrSM.1, ?_⟩
          rw [B.sp.W_low_open.interior_eq]; intro hW
          exact hfrSM.2 (by rw [B.sp.U_low_open.interior_eq, B.sp.U_low_eq]; exact ⟨hW, hnot_C2⟩)
        · refine ⟨closure_mono (B.sp.U_high_eq ▸ sdiff_subset) hfrSM.1, ?_⟩
          rw [B.sp.W_high_open.interior_eq]; intro hW
          exact hfrSM.2 (by rw [B.sp.U_high_open.interior_eq, B.sp.U_high_eq]; exact ⟨hW, hnot_C2⟩)
      exact hnot_C4 (thinSlab_frontier_W_side_in_Core4 hp hN hε_pos hε_milli hC₂ hscale B hfrW hlt4)
    · have hqO : q ∈ V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (coordinateToEuclidean (Y y)) (4 * s) :=
        ⟨B'.base.D_cl_sub_V (subset_closure hqD), mem_ball.mpr hlt4⟩
      have hO_open : IsOpen (V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (coordinateToEuclidean (Y y)) (4 * s)) :=
        d.openV.inter ((coordinateToEuclidean.continuous.comp d.closedEmbedding.continuous).isOpen_preimage _ isOpen_ball)
      have hcc_open : IsOpen (connectedComponentIn
          (V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (coordinateToEuclidean (Y y)) (4 * s)) q) :=
        hO_open.connectedComponentIn
      obtain ⟨p, hp_cc, hp_C4⟩ := _root_.mem_closure_iff.mp hclC4 _ hcc_open (mem_connectedComponentIn hqO)
      have h1 : connectedComponentIn
          (V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (coordinateToEuclidean (Y y)) (4 * s)) p =
          connectedComponentIn
          (V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (coordinateToEuclidean (Y y)) (4 * s)) q :=
        (connectedComponentIn_eq hp_cc).symm
      have h2 : connectedComponentIn
          (V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (coordinateToEuclidean (Y y)) (4 * s)) p =
          thinSlabExtrinsicBallComponent Y V y (4 * s) :=
        (connectedComponentIn_eq hp_C4).symm
      have hq_in : q ∈ thinSlabExtrinsicBallComponent Y V y (4 * s) := by
        rw [← h2, h1]; exact mem_connectedComponentIn hqO
      exact hnot_C4 hq_in
  refine ⟨hge4, ?_⟩
  have hqBD : q ∈ B.base.D := hclD'_sub_D (subset_closure hqD)
  rcases B.sp.annulus_decomp q hqBD (by linarith only [hge4, hs_pos]) with hUl | hUh | hK1 | hK2
  · by_cases hL : 0 ≤ B.ds.L_norm ![0, 0, 1] 2
    · exact absurd (by rw [B.SigmaMinus_eq]; simp only [hL, ↓reduceIte]; exact hUl) hnot_SM
    · exact Or.inl (by simp only [hL, ↓reduceIte]; exact hUl)
  · by_cases hL : 0 ≤ B.ds.L_norm ![0, 0, 1] 2
    · exact Or.inl (by simp only [hL, ↓reduceIte]; exact hUh)
    · exact absurd (by rw [B.SigmaMinus_eq]; simp only [hL, ↓reduceIte]; exact hUh) hnot_SM
  · exact Or.inr (Or.inl hK1)
  · exact Or.inr (Or.inr hK2)

/-- Unified half-plane log branch `L_log` and sign-preservation on `B'.base.D` for BOTH `U_low` and `U_high`! -/
theorem thinSlab_easy_far_L_log_and_sign
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀}
    {y y' : M} {s s' R_loc R_loc' : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s) (hC₂ : 8 ≤ C₂)
    (hscale : 8 * C₂ * thinSlabPropII13C0 * s < R_loc)
    {g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃}
    {g' : ThinSlabPairGraph d y' s' R_loc' N ε C₂ C₃}
    (B : ThinSlabRegionsBundle d g) (B' : ThinSlabRegionsBundle d g')
    {e_L : ℂ} (he_L : ‖e_L‖ = 1)
    {θ_L : ℝ} (hθL_exp : exp ((θ_L : ℂ) * I) = e_L)
    (hθL_lo : g.α + Real.pi / 2 ≤ θ_L)
    (hθL_hi : θ_L + Real.pi / 2 ≤ g.α + 2 * Real.pi * (N : ℝ))
    (hz_prop : ∀ m ∈ B'.base.D,
      0 < (spatialGraphProjection 0 1 (B.ds.L_norm (Y m - Y y)) * e_L⁻¹).re ∧
      s < ‖spatialGraphProjection 0 1 (B.ds.L_norm (Y m - Y y))‖ ∧
      ‖spatialGraphProjection 0 1 (B.ds.L_norm (Y m - Y y))‖ < R_loc / (4 * C₂)) :
    (∀ m ∈ B'.base.D,
      (Complex.log (spatialGraphProjection 0 1 (B.ds.L_norm (Y m - Y y)) * e_L⁻¹) + (θ_L : ℂ) * I).re =
        Real.log ‖spatialGraphProjection 0 1 (B.ds.L_norm (Y m - Y y))‖ ∧
      θ_L - Real.pi / 2 < (Complex.log (spatialGraphProjection 0 1 (B.ds.L_norm (Y m - Y y)) * e_L⁻¹) + (θ_L : ℂ) * I).im ∧
      (Complex.log (spatialGraphProjection 0 1 (B.ds.L_norm (Y m - Y y)) * e_L⁻¹) + (θ_L : ℂ) * I).im < θ_L + Real.pi / 2 ∧
      exp (Complex.log (spatialGraphProjection 0 1 (B.ds.L_norm (Y m - Y y)) * e_L⁻¹) + (θ_L : ℂ) * I) =
        spatialGraphProjection 0 1 (B.ds.L_norm (Y m - Y y)) ∧
      Complex.log (spatialGraphProjection 0 1 (B.ds.L_norm (Y m - Y y)) * e_L⁻¹) + (θ_L : ℂ) * I ∈
        almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N) ∧
    (∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      σ * B.ds.L_norm (Y y' - Y y) 2 <
        σ * B.ds.u_norm (Complex.log (spatialGraphProjection 0 1 (B.ds.L_norm (Y y' - Y y)) * e_L⁻¹) + (θ_L : ℂ) * I) →
      ∀ m ∈ B'.base.D,
        σ * B.ds.L_norm (Y m - Y y) 2 <
          σ * B.ds.u_norm (Complex.log (spatialGraphProjection 0 1 (B.ds.L_norm (Y m - Y y)) * e_L⁻¹) + (θ_L : ℂ) * I)) := by
  let P : M → Fin 3 → ℝ := fun m => B.ds.L_norm (Y m - Y y)
  let z : M → ℂ := fun m => spatialGraphProjection 0 1 (P m)
  let L_log : M → ℂ := fun m => Complex.log (z m * e_L⁻¹) + (θ_L : ℂ) * I
  have hs_pos : 0 < s := hp.s_pos
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  have hs_out : 100 * s < R_loc / (2 * C₂) := by
    have h1 : 8 * C₂ * 100 * s ≤ 8 * C₂ * thinSlabPropII13C0 * s :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left thinSlabPropII13C0_ge_100 (by positivity)) hs_pos.le
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)]
    nlinarith only [h1.trans_lt hscale, hC₂_pos, hs_pos]
  have hs_out4 : 50 * s < R_loc / (4 * C₂) := by
    linarith only [hs_out, show R_loc / (2 * C₂) = 2 * (R_loc / (4 * C₂)) by ring]
  have hR4_lt2 : R_loc / (4 * C₂) < R_loc / (2 * C₂) := by
    linarith only [hs_out4, hs_pos, show R_loc / (2 * C₂) = 2 * (R_loc / (4 * C₂)) by ring]
  have hP_cont : Continuous P := B.ds.L_norm.continuous.comp (d.closedEmbedding.continuous.sub continuous_const)
  have hz_cont : Continuous z := (spatialGraphProjection 0 1).continuous.comp hP_cont
  have hP_inj : Function.Injective P := fun a b h =>
    d.closedEmbedding.injective (sub_left_inj.mp (B.ds.L_norm.injective h))
  have hL_prop : ∀ m ∈ B'.base.D,
      (L_log m).re = Real.log ‖z m‖ ∧
      θ_L - Real.pi / 2 < (L_log m).im ∧ (L_log m).im < θ_L + Real.pi / 2 ∧
      exp (L_log m) = z m ∧
      L_log m ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N := by
    intro m hm
    obtain ⟨hre_p, hlo, hhi⟩ := hz_prop m hm
    have hne : z m * e_L⁻¹ ≠ 0 := by intro h0; rw [h0, zero_re] at hre_p; exact lt_irrefl 0 hre_p
    have harg := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre_p))
    have hre_eq : (L_log m).re = Real.log ‖z m‖ := by
      dsimp only [L_log]; rw [add_re, Complex.log_re, norm_mul, norm_inv, he_L, inv_one, mul_one]; simp
    have him_eq : (L_log m).im = Complex.arg (z m * e_L⁻¹) + θ_L := by
      simp [L_log, Complex.log_im]
    have he_L_ne : e_L ≠ 0 := norm_pos_iff.mp (by linarith only [he_L] : 0 < ‖e_L‖)
    have hexp_eq : exp (L_log m) = z m := by
      dsimp only [L_log]
      rw [exp_add, Complex.exp_log hne, hθL_exp, mul_assoc, inv_mul_cancel₀ he_L_ne, mul_one]
    refine ⟨hre_eq, by linarith only [him_eq, harg.1], by linarith only [him_eq, harg.2], hexp_eq, ?_⟩
    refine ⟨by rw [hre_eq]; exact Real.log_lt_log (by positivity) (by linarith only [hlo, hs_pos]),
      by rw [hre_eq]; exact Real.log_lt_log (hs_pos.trans hlo) (hhi.trans hR4_lt2),
      by linarith only [him_eq, harg.1, hθL_lo],
      by linarith only [him_eq, harg.2, hθL_hi]⟩
  refine ⟨hL_prop, ?_⟩
  have hY_norm_emb : IsClosedEmbedding P :=
    B.ds.L_norm.toHomeomorph.isClosedEmbedding.comp
      ((Homeomorph.subRight (Y y)).isClosedEmbedding.comp d.closedEmbedding)
  have hY_norm_reg : ∀ p : M, RegularImmersionChart P (chartAt ℂ p) := fun p w hw => by
    obtain ⟨hsm, hinj'⟩ := d.regular p w hw
    refine ⟨B.ds.L_norm.contDiff.contDiffAt.comp _ (hsm.sub contDiffAt_const), ?_⟩
    have hfd : fderiv ℝ (P ∘ (chartAt ℂ p).symm) w =
        B.ds.L_norm.toContinuousLinearMap.comp (fderiv ℝ (Y ∘ (chartAt ℂ p).symm) w) :=
      (B.ds.L_norm.hasFDerivAt.comp w ((hsm.differentiableAt (by simp)).hasFDerivAt.sub_const (Y y))).fderiv
    rw [hfd]; exact B.ds.L_norm.injective.comp hinj'
  let W_0 : Set ℂ := {w : ℂ | Real.log s < w.re ∧ w.re < Real.log (R_loc / (4 * C₂)) ∧
    θ_L - Real.pi / 2 < w.im ∧ w.im < θ_L + Real.pi / 2}
  have hW0_open : IsOpen W_0 := by
    have hEq : W_0 = ({w : ℂ | Real.log s < w.re} ∩ {w : ℂ | w.re < Real.log (R_loc / (4 * C₂))}) ∩
        ({w : ℂ | θ_L - Real.pi / 2 < w.im} ∩ {w : ℂ | w.im < θ_L + Real.pi / 2}) := by ext w; simp [W_0]; tauto
    rw [hEq]
    exact ((isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const))
  have hW0_sub : W_0 ⊆ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N := fun w hw =>
    ⟨(Real.log_lt_log (by positivity) (by linarith only [hs_pos])).trans hw.1,
     hw.2.1.trans (Real.log_lt_log (by linarith only [hs_out4, hs_pos]) hR4_lt2),
     by linarith only [hw.2.2.1, hθL_lo],
     by linarith only [hw.2.2.2, hθL_hi]⟩
  have hG0_open : IsOpen (g.Ψ '' W_0) :=
    thinSlab_log_graph_image_isOpen hY_norm_emb hY_norm_reg hW0_open (B.ds.mg_norm.continuous.mono hW0_sub)
      (fun w hw => ⟨B.ds.mg_norm.graph w (hW0_sub hw), B.ds.mg_norm.smooth w (hW0_sub hw)⟩)
  have hL_cont : ContinuousOn L_log B'.base.D := by
    intro m hm
    have h1 : ContinuousAt (fun x => z x * e_L⁻¹) m := hz_cont.continuousAt.mul continuousAt_const
    have h2 : ContinuousAt Complex.log (z m * e_L⁻¹) :=
      ((analyticAt_id (𝕜 := ℂ)).clog (Complex.mem_slitPlane_iff.mpr (Or.inl (hz_prop m hm).1))).continuousAt
    have hcomp : ContinuousAt (fun x => Complex.log (z x * e_L⁻¹)) m :=
      ContinuousAt.comp (g := Complex.log) (f := fun x => z x * e_L⁻¹) h2 h1
    exact (hcomp.add continuousAt_const).continuousWithinAt
  have hfn_cont : ContinuousOn (fun m => P m 2 - B.ds.u_norm (L_log m)) B'.base.D :=
    ((continuous_apply (2 : Fin 3)).comp hP_cont).continuousOn.sub
      (fun m hm => ((B.ds.mg_norm.smooth _ (hL_prop m hm).2.2.2.2).continuousAt.comp_continuousWithinAt (hL_cont m hm)))
  have hmem_G0_iff : ∀ m ∈ B'.base.D, m ∈ g.Ψ '' W_0 ↔ P m 2 = B.ds.u_norm (L_log m) := by
    intro m hm
    obtain ⟨hre_m, him1, him2, hexp_m, hdom_m⟩ := hL_prop m hm
    obtain ⟨_, hlo, hhi⟩ := hz_prop m hm
    have hLm_W0 : L_log m ∈ W_0 := ⟨by rw [hre_m]; exact Real.log_lt_log hs_pos hlo,
      by rw [hre_m]; exact Real.log_lt_log (hs_pos.trans hlo) hhi, him1, him2⟩
    constructor
    · rintro ⟨w, hwW0, rfl⟩
      have hgr := B.ds.mg_norm.graph w (hW0_sub hwW0)
      have hzw : z (g.Ψ w) = exp w := by
        dsimp only [z, P]; rw [hgr]; apply Complex.ext <;> simp [spatialGraphProjection, logarithmicGraph]
      have hexp_eq : exp w = exp (L_log (g.Ψ w)) := hzw.symm.trans hexp_m.symm
      obtain ⟨k_int, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
      have him_eq : w.im = (L_log (g.Ψ w)).im + (k_int : ℝ) * (2 * Real.pi) := by
        have := congrArg Complex.im hk; simp at this; linarith only [this]
      have hk0 : k_int = 0 := by
        by_contra hne
        have hge1 : (1 : ℝ) ≤ |(k_int : ℝ)| := by exact_mod_cast Int.one_le_abs hne
        have hdiff : |w.im - (L_log (g.Ψ w)).im| < Real.pi :=
          abs_lt.mpr ⟨by linarith only [hwW0.2.2.1, him2], by linarith only [hwW0.2.2.2, him1]⟩
        have heq_abs : |w.im - (L_log (g.Ψ w)).im| = |(k_int : ℝ)| * (2 * Real.pi) := by
          rw [show w.im - (L_log (g.Ψ w)).im = (k_int : ℝ) * (2 * Real.pi) by linarith only [him_eq],
            abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
        nlinarith only [hge1, hdiff, heq_abs, Real.pi_pos]
      have hw_eq_L : w = L_log (g.Ψ w) := by simpa [hk0] using hk
      rw [← hw_eq_L]; dsimp only [P]; rw [hgr]; simp [logarithmicGraph]
    · intro hP2
      refine ⟨L_log m, hLm_W0, hP_inj (by
        change B.ds.L_norm (Y (g.Ψ (L_log m)) - Y y) = P m
        rw [B.ds.mg_norm.graph _ hdom_m]
        ext j; fin_cases j
        · simpa [z, P, spatialGraphProjection, logarithmicGraph] using congrArg Complex.re hexp_m
        · simpa [z, P, spatialGraphProjection, logarithmicGraph] using congrArg Complex.im hexp_m
        · simp [logarithmicGraph, hP2])⟩
  have hD'_conn : IsPreconnected B'.base.D := by
    rw [B'.base.D_eq]; exact isPreconnected_connectedComponentIn
  intro σ hσ hstart m hm
  let U_lt : Set M := B'.base.D ∩ {x | σ * (P x 2 - B.ds.u_norm (L_log x)) < 0}
  let U_gt : Set M := B'.base.D ∩ {x | 0 < σ * (P x 2 - B.ds.u_norm (L_log x))}
  have hsfn_cont : ContinuousOn (fun x => σ * (P x 2 - B.ds.u_norm (L_log x))) B'.base.D :=
    continuousOn_const.mul hfn_cont
  have hUlt_open : IsOpen U_lt := by
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    have h1 : {a : M | σ * (P a 2 - B.ds.u_norm (L_log a)) < 0} ∈ 𝓝[B'.base.D] x :=
      (hsfn_cont x hx.1) (isOpen_Iio.mem_nhds hx.2)
    rw [nhdsWithin_eq_nhds.mpr (B'.base.D_open.mem_nhds hx.1), _root_.mem_nhds_iff] at h1
    obtain ⟨t, ht_sub, ht_open, hxt⟩ := h1
    exact ⟨t ∩ B'.base.D, fun a ha => ⟨ha.2, ht_sub ha.1⟩, ht_open.inter B'.base.D_open, hxt, hx.1⟩
  have hUgt_open : IsOpen U_gt := by
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    have h1 : {a : M | 0 < σ * (P a 2 - B.ds.u_norm (L_log a))} ∈ 𝓝[B'.base.D] x :=
      (hsfn_cont x hx.1) (isOpen_Ioi.mem_nhds hx.2)
    rw [nhdsWithin_eq_nhds.mpr (B'.base.D_open.mem_nhds hx.1), _root_.mem_nhds_iff] at h1
    obtain ⟨t, ht_sub, ht_open, hxt⟩ := h1
    exact ⟨t ∩ B'.base.D, fun a ha => ⟨ha.2, ht_sub ha.1⟩, ht_open.inter B'.base.D_open, hxt, hx.1⟩
  have hσ_ne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  by_contra hge; push Not at hge
  have h1 : (B'.base.D ∩ U_lt).Nonempty := ⟨y', B'.base.y_in_D, B'.base.y_in_D, by show σ * (P y' 2 - B.ds.u_norm (L_log y')) < 0; rw [mul_sub]; linarith only [hstart]⟩
  have h2 : (B'.base.D ∩ (U_gt ∪ g.Ψ '' W_0)).Nonempty := by
    rcases eq_or_lt_of_le hge with hEq | hgt
    · have hzero : P m 2 - B.ds.u_norm (L_log m) = 0 :=
        (mul_eq_zero.mp (by rw [mul_sub]; linarith only [hEq] : σ * (P m 2 - B.ds.u_norm (L_log m)) = 0)).resolve_left hσ_ne
      exact ⟨m, hm, Or.inr ((hmem_G0_iff m hm).mpr (by linarith only [hzero]))⟩
    · exact ⟨m, hm, Or.inl ⟨hm, by show 0 < σ * (P m 2 - B.ds.u_norm (L_log m)); rw [mul_sub]; linarith only [hgt]⟩⟩
  have hcov : B'.base.D ⊆ U_lt ∪ (U_gt ∪ g.Ψ '' W_0) := by
    intro x hx
    rcases lt_trichotomy (σ * (P x 2 - B.ds.u_norm (L_log x))) 0 with hlt | hEq | hgt
    · exact Or.inl ⟨hx, hlt⟩
    · have hzero : P x 2 - B.ds.u_norm (L_log x) = 0 := (mul_eq_zero.mp hEq).resolve_left hσ_ne
      exact Or.inr (Or.inr ((hmem_G0_iff x hx).mpr (by linarith only [hzero])))
    · exact Or.inr (Or.inl ⟨hx, hgt⟩)
  obtain ⟨x, hxD, hxLt, hxGt | hxG0⟩ := hD'_conn U_lt (U_gt ∪ g.Ψ '' W_0)
    hUlt_open (hUgt_open.union hG0_open) hcov h1 h2
  · have hlt : σ * (P x 2 - B.ds.u_norm (L_log x)) < 0 := hxLt.2
    have hgt : 0 < σ * (P x 2 - B.ds.u_norm (L_log x)) := hxGt.2
    linarith only [hlt, hgt]
  · have hlt : σ * (P x 2 - B.ds.u_norm (L_log x)) < 0 := hxLt.2
    have hEq := (hmem_G0_iff x hxD).mp hxG0
    have hval : σ * (P x 2 - B.ds.u_norm (L_log x)) = 0 := by rw [hEq, sub_self, mul_zero]
    linarith only [hlt, hval]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.thinSlab_nested_easy_near
#print axioms TwoAxisHelicoid.thinSlab_nested_y'_not_Ehat_all_far
#print axioms TwoAxisHelicoid.thinSlab_u_norm_shift_le_of_nat
#print axioms TwoAxisHelicoid.thinSlab_easy_far_Py'_2_lt
#print axioms TwoAxisHelicoid.thinSlab_easy_far_fr_decomp
#print axioms TwoAxisHelicoid.thinSlab_easy_far_L_log_and_sign
