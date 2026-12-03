import TwoAxisHelicoid.HalfSpacePropII13Regions
import TwoAxisHelicoid.HSNestEasy
import TwoAxisHelicoid.HSNestBig

/-!
# Half-Space CM IV Proposition II.1.3 Master Nesting (`halfSpace_propII13_nesting`)

Proves:
1. `halfSpace_frame_almost_vertical`: `√((g.T e₃ 0)² + (g.T e₃ 1)²) ≤ 1 / 2000` under one-sided
   half-space `0 ≤ Y · 2` plus single-point base height `Y y 2 ≤ (1 / (8000 * C₂)) * R_loc`.
2. `halfSpace_nested_vertical_gap_le`: `|Y y' 2 - Y y 2| ≤ (1 / 1900) * B'.base.R_out` under
   one-sided half-space `0 ≤ Y · 2` plus `Y y 2, Y y' 2 ≤ (1 / (8000 * C₂)) * R_loc'`.
3. `halfSpace_propII13_nesting`: complete CM IV Prop II.1.3 nesting
   `B'.oh.SigmaMinus ⊆ B.oh.SigmaMinus ∪ Σ_{y, 4 s}` under pure one-sided half-space!
-/

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Metric Matrix Topology Filter Function InnerProductSpace Manifold
open scoped Matrix RealInnerProductSpace ContDiff Manifold ENNReal

/-- Half-space frame tilt bound: under `0 ≤ Y · 2` on `closure V` and `Y y 2 ≤ (1 / (8000 * C₂)) * R_loc`,
the `g.T` frame is vertical up to `1 / 2000`. -/
theorem halfSpace_frame_almost_vertical
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀)
    (hHS : ∀ q ∈ closure V, 0 ≤ Y q 2)
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s)
    (hN : 24 ≤ N) (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 40000)
    (hNε : 2 * Real.pi * (N : ℝ) * ε ≤ 1 / 100)
    (hC₂ : 8 ≤ C₂)
    (hscale : 8 * C₂ * halfSpacePropII13C0 * s < R_loc)
    (hy_h : Y y 2 ≤ (1 / (8000 * C₂)) * R_loc)
    (g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃) :
    Real.sqrt ((g.T ![0, 0, 1] 0) ^ 2 + (g.T ![0, 0, 1] 1) ^ 2) ≤ 1 / 2000 := by
  have hs_pos : 0 < s := hp.s_pos
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  have hs_out : 100 * s < R_loc / (2 * C₂) := by
    have h1 : 8 * C₂ * 100 * s ≤ 8 * C₂ * halfSpacePropII13C0 * s :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left halfSpacePropII13C0_ge_100 (by positivity)) hs_pos.le
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)]
    nlinarith only [h1.trans_lt hscale, hC₂_pos, hs_pos]
  have hR_pos : 0 < R_loc := by
    have h := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)).mp hs_out
    nlinarith only [h, hs_pos, hC₂_pos]
  -- Base height `|g.u (log s + (g.α + π) i)| ≤ 2 * s` from `g.near_center` + angular oscillation.
  obtain ⟨θ₀, hθ₀_lo, hθ₀_hi, hθ₀_edist⟩ := g.near_center
  have hθ₀_dist : dist (coordinateToEuclidean (Y y))
      (coordinateToEuclidean (Y (g.Ψ ((Real.log s : ℂ) + (θ₀ : ℂ) * I)))) ≤ 2 * s :=
    dist_le_of_thinSlabIntrinsicEDist_le d (by positivity) hθ₀_edist
  have hw₀_mem : (Real.log s : ℂ) + (θ₀ : ℂ) * I ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N :=
    ⟨by simp; exact Real.log_lt_log (by positivity) (by linarith only [hs_pos]),
     by simp; exact Real.log_lt_log hs_pos (by linarith only [hs_out, hs_pos]),
     by simp; exact hθ₀_lo, by simp; exact hθ₀_hi⟩
  have hbase_θ₀ : |g.u ((Real.log s : ℂ) + (θ₀ : ℂ) * I)| ≤ (174 / 100 : ℝ) * s := by
    have hnorm_le : ‖coordinateToEuclidean (g.T (Y (g.Ψ ((Real.log s : ℂ) + (θ₀ : ℂ) * I)) - Y y))‖ ≤ 2 * s := by
      rw [orthogonal_coord_norm_eq g.mg.orthogonal, map_sub, ← dist_eq_norm, dist_comm]
      exact hθ₀_dist
    rw [g.mg.graph _ hw₀_mem] at hnorm_le
    have hsq : ‖coordinateToEuclidean (logarithmicGraph g.u ((Real.log s : ℂ) + (θ₀ : ℂ) * I))‖ ^ 2 ≤ (2 * s) ^ 2 :=
      sq_le_sq' (by linarith only [norm_nonneg (coordinateToEuclidean (logarithmicGraph g.u ((Real.log s : ℂ) + (θ₀ : ℂ) * I))), hs_pos]) hnorm_le
    rw [← real_inner_self_eq_norm_sq, coordinateToEuclidean_apply, EuclideanSpace.inner_toLp_toLp, star_trivial] at hsq
    simp only [dotProduct, Fin.sum_univ_three, logarithmicGraph, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hsq
    have hexp_sq : (Complex.exp ((Real.log s : ℂ) + (θ₀ : ℂ) * I)).re ^ 2 +
        (Complex.exp ((Real.log s : ℂ) + (θ₀ : ℂ) * I)).im ^ 2 = s ^ 2 := by
      have h1 : (Complex.exp ((Real.log s : ℂ) + (θ₀ : ℂ) * I)).re ^ 2 +
          (Complex.exp ((Real.log s : ℂ) + (θ₀ : ℂ) * I)).im ^ 2 =
          ‖Complex.exp ((Real.log s : ℂ) + (θ₀ : ℂ) * I)‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [h1, Complex.norm_exp]; simp [Real.exp_log hs_pos]
    apply abs_le_of_sq_le_sq _ (by positivity)
    nlinarith only [hsq, hexp_sq, sq_nonneg s]
  have hθ_anc_hi : g.α + Real.pi < g.α + 2 * Real.pi * (N : ℝ) := by
    have hN24 : (24 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith only [hN24, Real.pi_pos]
  have hu_anc : |g.u ((Real.log s : ℂ) + ((g.α + Real.pi : ℝ) : ℂ) * I)| ≤ 2 * s := by
    have h1 : (⟨Real.log s, g.α + Real.pi⟩ : ℂ) ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N :=
      ⟨Real.log_lt_log (by positivity) (by linarith only [hs_pos]),
       Real.log_lt_log hs_pos (by linarith only [hs_out, hs_pos]),
       by linarith only [Real.pi_pos], hθ_anc_hi⟩
    have h2 : (⟨Real.log s, θ₀⟩ : ℂ) ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N :=
      ⟨Real.log_lt_log (by positivity) (by linarith only [hs_pos]),
       Real.log_lt_log hs_pos (by linarith only [hs_out, hs_pos]), hθ₀_lo, hθ₀_hi⟩
    have hdiff : |g.u ⟨Real.log s, g.α + Real.pi⟩ - g.u ⟨Real.log s, θ₀⟩| ≤ (1 / 100 : ℝ) * s := by
      rcases le_total (g.α + Real.pi) θ₀ with hle | hle
      · have ho := Paper.almostFlatMultigraph_angular_oscillation hε_pos.le g.mg hle h1 h2
        rw [Real.exp_log hs_pos, abs_sub_comm] at ho
        have hgap : θ₀ - (g.α + Real.pi) ≤ 2 * Real.pi * (N : ℝ) := by linarith only [hθ₀_hi, Real.pi_pos]
        calc _ ≤ ε * s * (θ₀ - (g.α + Real.pi)) := ho
          _ ≤ ε * s * (2 * Real.pi * (N : ℝ)) := mul_le_mul_of_nonneg_left hgap (by positivity)
          _ = (2 * Real.pi * (N : ℝ) * ε) * s := by ring
          _ ≤ (1 / 100 : ℝ) * s := mul_le_mul_of_nonneg_right hNε hs_pos.le
      · have ho := Paper.almostFlatMultigraph_angular_oscillation hε_pos.le g.mg hle h2 h1
        rw [Real.exp_log hs_pos] at ho
        have hgap : (g.α + Real.pi) - θ₀ ≤ 2 * Real.pi * (N : ℝ) := by linarith only [hθ₀_lo, hθ_anc_hi]
        calc _ ≤ ε * s * ((g.α + Real.pi) - θ₀) := ho
          _ ≤ ε * s * (2 * Real.pi * (N : ℝ)) := mul_le_mul_of_nonneg_left hgap (by positivity)
          _ = (2 * Real.pi * (N : ℝ) * ε) * s := by ring
          _ ≤ (1 / 100 : ℝ) * s := mul_le_mul_of_nonneg_right hNε hs_pos.le
    have heq1 : (Real.log s : ℂ) + ((g.α + Real.pi : ℝ) : ℂ) * I = ⟨Real.log s, g.α + Real.pi⟩ := by apply Complex.ext <;> simp
    have heq2 : (Real.log s : ℂ) + (θ₀ : ℂ) * I = ⟨Real.log s, θ₀⟩ := by apply Complex.ext <;> simp
    rw [heq1]; rw [heq2] at hbase_θ₀
    have htri := abs_add_le (g.u ⟨Real.log s, g.α + Real.pi⟩ - g.u ⟨Real.log s, θ₀⟩) (g.u ⟨Real.log s, θ₀⟩)
    rw [sub_add_cancel] at htri
    linarith only [htri, hdiff, hbase_θ₀, hs_pos]
  -- Apply `Paper.almostFlatMultigraph_halfspace_tilt_bound` on `N = 1` sheet!
  have hsub1 : almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α 1 ⊆
      almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N := fun w hw => by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    have hw2 : w.im < g.α + 2 * Real.pi := by simpa using hw.2.2.2
    exact ⟨hw.1, hw.2.1, hw.2.2.1, by nlinarith only [hw2, hN1, Real.pi_pos]⟩
  have hmg1 : AlmostFlatMultigraph (fun q => Y q - Y y) (surfaceCurvatureScale Y) g.T
      g.Ψ g.u (s / 4) (R_loc / (2 * C₂)) g.α 1 ε :=
    { orthogonal := g.mg.orthogonal, continuous := g.mg.continuous.mono hsub1
      graph := fun w hw => g.mg.graph w (hsub1 hw), smooth := fun w hw => g.mg.smooth w (hsub1 hw)
      minimal := fun w hw => g.mg.minimal w (hsub1 hw), gradient := fun w hw => g.mg.gradient w (hsub1 hw)
      curvature := fun w hw => g.mg.curvature w (hsub1 hw) }
  have hn0 : (![0, 0, 1] : Fin 3 → ℝ) ⬝ᵥ ![0, 0, 1] = 1 := by simp [dotProduct, Fin.sum_univ_three]
  have hw_anc : (Real.log s : ℂ) + ((g.α + Real.pi : ℝ) : ℂ) * I ∈
      almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α 1 :=
    ⟨by simp; exact Real.log_lt_log (by positivity) (by linarith only [hs_pos]),
     by simp; exact Real.log_lt_log hs_pos (by linarith only [hs_out, hs_pos]),
     by simp [Real.pi_pos], by simp; linarith only [Real.pi_pos]⟩
  have hhs_mg : ∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α 1,
      0 ≤ (![0, 0, 1] : Fin 3 → ℝ) ⬝ᵥ (Y (g.Ψ w) - Y y) + Y y 2 := by
    intro w hw
    have hmemV : g.Ψ w ∈ V := (connectedComponentIn_subset _ _ (g.mapsTo_comp w (hsub1 hw))).1
    have hdot : (![0, 0, 1] : Fin 3 → ℝ) ⬝ᵥ (Y (g.Ψ w) - Y y) + Y y 2 = Y (g.Ψ w) 2 := by
      simp only [dotProduct, Fin.sum_univ_three, Pi.sub_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        zero_mul, one_mul, zero_add]; ring
    rw [hdot]; exact hHS _ (subset_closure hmemV)
  have htilt := Paper.almostFlatMultigraph_halfspace_tilt_bound (by positivity)
    (by linarith only [hs_out, hs_pos]) le_rfl hε_pos.le hmg1 hn0 hhs_mg hw_anc
  have hv_unit : g.T ![0, 0, 1] 0 ^ 2 + g.T ![0, 0, 1] 1 ^ 2 + g.T ![0, 0, 1] 2 ^ 2 = 1 := by
    have h := g.mg.orthogonal ![0, 0, 1] ![0, 0, 1]
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h
    nlinarith only [h]
  have hdot_sym : g.T.symm ![0, 0, 1] ⬝ᵥ ![0, 0, 1] = g.T ![0, 0, 1] 2 := by
    have h1 := g.mg.orthogonal (g.T.symm ![0, 0, 1]) ![0, 0, 1]
    rw [g.T.apply_symm_apply] at h1; rw [← h1]
    simp [dotProduct, Fin.sum_univ_three]
  have h1_sub : 1 - (g.T.symm ![0, 0, 1] ⬝ᵥ ![0, 0, 1]) ^ 2 = g.T ![0, 0, 1] 0 ^ 2 + g.T ![0, 0, 1] 1 ^ 2 := by
    rw [hdot_sym]; linarith only [hv_unit]
  rw [h1_sub] at htilt
  have hterm_s : 2 * s / (R_loc / (2 * C₂)) ≤ 1 / 200000 := by
    have hC0_t : 64 / halfSpacePropII13TiltMax ≤ halfSpacePropII13C0 :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have ht_le : halfSpacePropII13TiltMax ≤ 1 / 480000 := min_le_left _ _
    have hC0_big : (1000000 : ℝ) ≤ halfSpacePropII13C0 := by
      have h1 : (1000000 : ℝ) ≤ 64 / halfSpacePropII13TiltMax := by
        rw [le_div_iff₀ halfSpacePropII13TiltMax_pos]; linarith only [ht_le, halfSpacePropII13TiltMax_pos]
      exact h1.trans hC0_t
    have h1 : 8 * C₂ * 1000000 * s < R_loc :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC0_big (by positivity)) hs_pos.le).trans_lt hscale
    have h2 : 2 * s / (R_loc / (2 * C₂)) = (4 * C₂ * s) / R_loc := by
      field_simp [hR_pos.ne', hC₂_pos.ne']; ring
    rw [h2, div_le_iff₀ hR_pos]; nlinarith only [h1, hC₂_pos, hs_pos]
  have hterm_y : Y y 2 / (R_loc / (2 * C₂)) ≤ 1 / 4000 := by
    have h1 : Y y 2 / (R_loc / (2 * C₂)) = (2 * C₂ * Y y 2) / R_loc := by
      field_simp [hR_pos.ne', hC₂_pos.ne']
    rw [h1, div_le_iff₀ hR_pos]
    have h2 : 2 * C₂ * Y y 2 ≤ 2 * C₂ * ((1 / (8000 * C₂)) * R_loc) :=
      mul_le_mul_of_nonneg_left hy_h (by positivity)
    have h3 : 2 * C₂ * ((1 / (8000 * C₂)) * R_loc) = (1 / 4000 : ℝ) * R_loc := by
      field_simp [hC₂_pos.ne']; ring
    linarith only [h2, h3]
  have hterm_e : ε * (1 + 2 * Real.pi * ((1 : ℕ) : ℝ)) ≤ 9 / 40000 := by
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have h1 : ε * (1 + 2 * Real.pi * ((1 : ℕ) : ℝ)) ≤ (1 / 40000 : ℝ) * (1 + 2 * 4) := by
      have hm1 := mul_le_mul_of_nonneg_right hε_le (by positivity : (0 : ℝ) ≤ 1 + 2 * Real.pi * ((1 : ℕ) : ℝ))
      have hm2 : (1 / 40000 : ℝ) * (1 + 2 * Real.pi * ((1 : ℕ) : ℝ)) ≤ (1 / 40000 : ℝ) * (1 + 2 * 4) := by
        simp only [Nat.cast_one, mul_one]; linarith only [hpi4]
      exact hm1.trans hm2
    linarith only [h1]
  have hsplit : (|g.u ((Real.log s : ℂ) + ((g.α + Real.pi : ℝ) : ℂ) * I)| + Y y 2) / (R_loc / (2 * C₂)) ≤
      2 * s / (R_loc / (2 * C₂)) + Y y 2 / (R_loc / (2 * C₂)) := by
    rw [add_div]
    exact add_le_add (div_le_div_of_nonneg_right hu_anc (by positivity : (0 : ℝ) ≤ R_loc / (2 * C₂))) le_rfl
  linarith only [htilt, hsplit, hterm_s, hterm_y, hterm_e]

/-- Half-space vertical gap bound between `y` and `y'` for `NestingEasy`. -/
theorem halfSpace_nested_vertical_gap_le
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀}
    (hHS : ∀ q ∈ closure V, 0 ≤ Y q 2)
    {y y' : M} {s' R_loc' : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp' : ThinSlabPairIII11 d C₁ 8 y' s')
    (hC₂ : 8 ≤ C₂)
    (hscale' : 8 * C₂ * thinSlabPropII13C0 * s' < R_loc')
    (hyV : y ∈ V)
    (hy_h' : Y y 2 ≤ (1 / (8000 * C₂)) * R_loc')
    (hy'_h' : Y y' 2 ≤ (1 / (8000 * C₂)) * R_loc')
    {g' : ThinSlabPairGraph d y' s' R_loc' N ε C₂ C₃}
    (B' : ThinSlabRegionsBundle d g') :
    |Y y' 2 - Y y 2| ≤ (1 / 1900 : ℝ) * B'.base.R_out := by
  have hs'_pos : 0 < s' := hp'.s_pos
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  have hs'_out4 : 50 * s' < R_loc' / (4 * C₂) := by
    have h1 : 8 * C₂ * 100 * s' ≤ 8 * C₂ * thinSlabPropII13C0 * s' :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left thinSlabPropII13C0_ge_100 (by positivity)) hs'_pos.le
    have h2 : 100 * s' < R_loc' / (2 * C₂) := by
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)]
      nlinarith only [h1.trans_lt hscale', hC₂_pos, hs'_pos]
    linarith only [h2, show R_loc' / (2 * C₂) = 2 * (R_loc' / (4 * C₂)) by ring]
  have hy0 : 0 ≤ Y y 2 := hHS y (subset_closure hyV)
  have hy'0 : 0 ≤ Y y' 2 := hHS y' (subset_closure hp'.memV)
  have hgap : |Y y' 2 - Y y 2| ≤ (1 / 2000 : ℝ) * (R_loc' / (4 * C₂)) := by
    have heq : (1 / (8000 * C₂)) * R_loc' = (1 / 2000 : ℝ) * (R_loc' / (4 * C₂)) := by
      field_simp [hC₂_pos.ne']; ring
    rw [abs_le]
    exact ⟨by linarith only [hy0, hy'0, hy_h', heq], by linarith only [hy0, hy'0, hy'_h', heq]⟩
  have hR_lb : (49 / 50 : ℝ) * (R_loc' / (4 * C₂)) < B'.base.R_out := by
    linarith only [B'.base.R_out_mem.1, hs'_out4, hs'_pos]
  nlinarith only [hgap, hR_lb, hs'_out4, hs'_pos]

/-- **Master Half-Space CM IV Proposition II.1.3 Nesting Theorem**:
for any vertical disk `d` in the upper half-space `{Y · 2 ≥ 0}` and nested pairs `(y, s, R_loc)`,
`(y', s', R_loc')` with base heights `≤ (1 / (8000 * C₂)) * R_loc'`, proves
`B'.oh.SigmaMinus ⊆ B.oh.SigmaMinus ∪ Σ_{y, 4 s}`! -/
theorem halfSpace_propII13_nesting
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀}
    (hHS : ∀ q ∈ closure V, 0 ≤ Y q 2)
    {y y' : M} {s s' R_loc R_loc' : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s) (hp' : ThinSlabPairIII11 d C₁ 8 y' s')
    (hN : 24 ≤ N) (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 40000)
    (hNε : 2 * Real.pi * (N : ℝ) * ε ≤ 1 / 100)
    (hC₁ : 1 ≤ C₁) (hC₂ : 8 ≤ C₂)
    (hscale : 8 * C₂ * halfSpacePropII13C0 * s < R_loc)
    (hscale' : 8 * C₂ * halfSpacePropII13C0 * s' < R_loc')
    (hy_h : Y y 2 ≤ (1 / (8000 * C₂)) * R_loc)
    (hy_h' : Y y 2 ≤ (1 / (8000 * C₂)) * R_loc')
    (hy'_h' : Y y' 2 ≤ (1 / (8000 * C₂)) * R_loc')
    {g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃}
    {g' : ThinSlabPairGraph d y' s' R_loc' N ε C₂ C₃}
    (B : ThinSlabRegionsBundle d g) (B' : ThinSlabRegionsBundle d g')
    (hR_nest : R_loc' + 4 * C₂ * (dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) + s) ≤ R_loc)
    (hy'_sm : y' ∈ B.oh.SigmaMinus)
    (hCore4' : thinSlabExtrinsicBallComponent Y V y' (4 * s') ⊆
      B.oh.SigmaMinus \ (B.oh.E ∪ thinSlabExtrinsicBallComponent Y V y (4 * s)))
    (hsep :
      (4 * s < dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) ∧
       32 * s' ≤ dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y))) ∨
      (y' ∉ thinSlabExtrinsicBallComponent Y V y (8 * s) ∧ 32 * s' ≤ s)) :
    B'.oh.SigmaMinus ⊆ B.oh.SigmaMinus ∪ thinSlabExtrinsicBallComponent Y V y (4 * s) := by
  have hs_pos : 0 < s := hp.s_pos
  have hs'_pos : 0 < s' := hp'.s_pos
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  have hε_10k : ε ≤ 1 / 10000 := by linarith only [hε_le]
  have hscale_ts : 8 * C₂ * thinSlabPropII13C0 * s < R_loc :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left halfSpacePropII13C0_ge_thinSlab (by positivity)) hs_pos.le).trans_lt hscale
  have hscale'_ts : 8 * C₂ * thinSlabPropII13C0 * s' < R_loc' :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left halfSpacePropII13C0_ge_thinSlab (by positivity)) hs'_pos.le).trans_lt hscale'
  have htilt_g := halfSpace_frame_almost_vertical d hHS hp hN hε_pos hε_le hNε hC₂ hscale hy_h g
  have htilt_g' := halfSpace_frame_almost_vertical d hHS hp' hN hε_pos hε_le hNε hC₂ hscale' hy'_h' g'
  have hgap := halfSpace_nested_vertical_gap_le hHS hp' hC₂ hscale'_ts hp.memV hy_h' hy'_h' B'
  by_cases hfar : 4 * s < dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y))
  · have h32 : 32 * s' ≤ dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) := by
      rcases hsep with ⟨-, h⟩ | ⟨-, h⟩
      · exact h
      · linarith only [h, hfar, hs_pos]
    by_cases hbig : (7 / 8 : ℝ) * dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) ≤ B'.base.R_out ∨
        dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) - (11 / 10 : ℝ) * s ≤ B'.base.R_out
    · exact HSNest.thinSlab_nested_big_overlap hp hp' hN hε_pos hε_10k hNε hC₁ hC₂ hscale_ts hscale'_ts
        htilt_g htilt_g' B B' hR_nest hy'_sm hCore4' (Or.inr ⟨hfar, h32, hbig⟩)
    · push Not at hbig
      exact HSNest.thinSlab_nested_easy_far hp hp' hN hε_pos hε_10k hC₁ hC₂ hscale_ts hscale'_ts
        htilt_g B B' hgap hR_nest hy'_sm hfar h32 hbig.1 hbig.2
  · push Not at hfar
    have ⟨hnot8, h32⟩ : y' ∉ thinSlabExtrinsicBallComponent Y V y (8 * s) ∧ 32 * s' ≤ s := by
      rcases hsep with ⟨hgt, -⟩ | h
      · exact absurd hgt (not_lt_of_ge hfar)
      · exact h
    by_cases hbig : 8 * s ≤ dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) + B'.base.R_out
    · exact HSNest.thinSlab_nested_big_overlap hp hp' hN hε_pos hε_10k hNε hC₁ hC₂ hscale_ts hscale'_ts
        htilt_g htilt_g' B B' hR_nest hy'_sm hCore4' (Or.inl ⟨hfar, hnot8, h32, hbig⟩)
    · push Not at hbig
      exact HSNest.thinSlab_nested_easy_near hp hN hC₂ hscale_ts B B' hy'_sm hnot8 hbig

end TwoAxisHelicoid
