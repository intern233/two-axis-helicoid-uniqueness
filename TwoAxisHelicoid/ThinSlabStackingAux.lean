import TwoAxisHelicoid.ThinSlabStackingGeom

/-!
# Shared horizontal-ball and convexity helpers for Part III sheet stacking

Provides lightweight shared geometric lemmas consumed by `ThinSlabStackingCase2a`,
`ThinSlabStackingStepOrder`, `ThinSlabStackingBridge`, `ThinSlabStackingUTS`, and
`ThinSlabStackingOrder`:

* `thinSlab_dist_sq_eq_horiz_sq_add_vert_sq`: Euclidean distance squared split;
* `thinSlab_subset_open_of_isPreconnected_disjoint_frontier`: preconnected subset avoiding frontier;
* `ThinSlabPairGraph.dist_sq_eq`: `dist (X (g.Ψ w)) (X y) ^ 2 = exp w.re ^ 2 + g.u w ^ 2`;
* `ThinSlabHorizontalPairGraph.w_map_mem_inner`, `w_map_mem_full`: log-domain containment;
* `convex_almostFlatLogRegion`: convexity of any `almostFlatLogRegion`;
* `thin_slab_horiz_point_in_ball_comp`: 3-4-5 right-triangle lemma placing any horizontal sheet
  point at radius `(21 / 10) * s` inside `Σ_{y, (31 / 10) * s}`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Metric Matrix Topology Filter
open scoped Matrix RealInnerProductSpace ContDiff Manifold ENNReal

/-- Euclidean distance squared splits into horizontal norm squared plus vertical difference squared. -/
theorem thinSlab_dist_sq_eq_horiz_sq_add_vert_sq {P : Fin 3 → ℝ} {Q : Fin 3 → ℝ} :
    dist (coordinateToEuclidean P) (coordinateToEuclidean Q) ^ 2 =
      ‖spatialGraphProjection 0 1 P - spatialGraphProjection 0 1 Q‖ ^ 2 + (P 2 - Q 2) ^ 2 := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, ← map_sub, coordinateToEuclidean_apply,
    EuclideanSpace.inner_toLp_toLp, star_trivial, Complex.sq_norm, Complex.normSq_apply]
  simp [dotProduct, Fin.sum_univ_three, spatialGraphProjection]
  ring

/-- A preconnected set meeting an open set `O` and avoiding `frontier O` is contained in `O`. -/
theorem thinSlab_subset_open_of_isPreconnected_disjoint_frontier {M : Type*} [TopologicalSpace M]
    {S O : Set M} (hS : IsPreconnected S) (hO : IsOpen O)
    {q₀ : M} (hq₀S : q₀ ∈ S) (hq₀O : q₀ ∈ O) (hfr : ∀ q ∈ S, q ∉ frontier O) :
    S ⊆ O := by
  intro q hqS
  by_contra hq_not
  have hsub : S ⊆ O ∪ (closure O)ᶜ := by
    intro p hp
    by_cases hpO : p ∈ O
    · exact Or.inl hpO
    · right; intro hpcl; exact hfr p hp ⟨hpcl, by rwa [hO.interior_eq]⟩
  have hq_compl : q ∈ (closure O)ᶜ := by
    rcases hsub hqS with h1 | h2
    · exact (hq_not h1).elim
    · exact h2
  obtain ⟨p, -, hpO, hpC⟩ := hS O (closure O)ᶜ hO isClosed_closure.isOpen_compl hsub
    ⟨q₀, hq₀S, hq₀O⟩ ⟨q, hqS, hq_compl⟩
  exact hpC (subset_closure hpO)

/-- `dist (X (g.Ψ w)) (X y) ^ 2 = Real.exp w.re ^ 2 + g.u w ^ 2`. -/
theorem ThinSlabPairGraph.dist_sq_eq {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r β : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β} {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₂ C₃ : ℝ}
    (g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃)
    {w : ℂ} (hw : w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N) :
    dist (coordinateToEuclidean (Y (g.Ψ w))) (coordinateToEuclidean (Y y)) ^ 2 =
      Real.exp w.re ^ 2 + g.u w ^ 2 := by
  rw [dist_eq_norm, ← map_sub, ← orthogonal_coord_norm_eq g.mg.orthogonal, g.mg.graph w hw,
    ← real_inner_self_eq_norm_sq, coordinateToEuclidean_apply, EuclideanSpace.inner_toLp_toLp,
    star_trivial]
  have hexp : (exp w).re ^ 2 + (exp w).im ^ 2 = Real.exp w.re ^ 2 := by
    have h1 : ‖exp w‖ ^ 2 = (exp w).re ^ 2 + (exp w).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [← h1, Complex.norm_exp]
  simp only [dotProduct, Fin.sum_univ_three, logarithmicGraph, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  linarith only [hexp, show (exp w).re * (exp w).re + (exp w).im * (exp w).im + g.u w * g.u w =
    ((exp w).re ^ 2 + (exp w).im ^ 2) + g.u w ^ 2 by ring]

/-- `hg.w_map` lands in the inner `(part3N - 4)` turns `(g.α + 4π, part3N - 4)` (matching v4.2 `below_graph`). -/
theorem ThinSlabHorizontalPairGraph.w_map_mem_inner {M : Type} [TopologicalSpace M]
    [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r : ℝ}
    {c : ThinSlabPart3Constants} {d : ThinSlabVerticalDisk M Y V r c.β₀}
    {y : M} {s R_loc : ℝ} {g : ThinSlabPairGraph d y s R_loc part3N c.ε c.C₂ c.C₃}
    (hg : ThinSlabHorizontalPairGraph c d g) (hs : 0 < s)
    {ξ : ℂ} (hξ : ξ ∈ almostFlatLogRegion (2 * s) (R_loc / (4 * c.C₂)) hg.α_h (part3N - 5)) :
    hg.w_map ξ ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * c.C₂)) (g.α + 4 * Real.pi) (part3N - 4) := by
  have hw := hg.mapsTo_w hξ
  exact ⟨lt_trans (Real.log_lt_log (by positivity) (by linarith only [hs])) hw.1, hw.2.1,
    hw.2.2.1, hw.2.2.2⟩

/-- `hg.w_map` lands inside the full `part3N`-turn log region of `g`. -/
theorem ThinSlabHorizontalPairGraph.w_map_mem_full {M : Type} [TopologicalSpace M]
    [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r : ℝ}
    {c : ThinSlabPart3Constants} {d : ThinSlabVerticalDisk M Y V r c.β₀}
    {y : M} {s R_loc : ℝ} {g : ThinSlabPairGraph d y s R_loc part3N c.ε c.C₂ c.C₃}
    (hg : ThinSlabHorizontalPairGraph c d g) (hs : 0 < s)
    {ξ : ℂ} (hξ : ξ ∈ almostFlatLogRegion (2 * s) (R_loc / (4 * c.C₂)) hg.α_h (part3N - 5)) :
    hg.w_map ξ ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * c.C₂)) g.α part3N := by
  have hw := hg.w_map_mem_inner hs hξ
  have hN30 := part3N_ge_30
  have hpi := Real.pi_pos
  have hcast : ((part3N - 4 : ℕ) : ℝ) = (part3N : ℝ) - 4 := by
    simpa using Nat.cast_sub (R := ℝ) (show 4 ≤ part3N by omega)
  have him2 : (hg.w_map ξ).im < g.α + 4 * Real.pi + 2 * Real.pi * ((part3N : ℝ) - 4) := by
    simpa [hcast] using hw.2.2.2
  exact ⟨hw.1, hw.2.1, by linarith only [hw.2.2.1, hpi], by linarith only [him2, hpi]⟩

/-- Convexity of any `almostFlatLogRegion`. -/
theorem convex_almostFlatLogRegion (ρ₁ ρ₂ α : ℝ) (N : ℕ) :
    Convex ℝ (almostFlatLogRegion ρ₁ ρ₂ α N) := by
  intro a ha b hb u v hu hv huv
  have hmix_lt : ∀ {c₀ x y : ℝ}, c₀ < x → c₀ < y → c₀ < u * x + v * y := fun {c₀ x y} hx hy => by
    by_cases hu0 : u = 0
    · subst hu0; have hv1 : v = 1 := by linarith only [huv]
      rw [hv1]; linarith only [hy]
    · have h1 := mul_lt_mul_of_pos_left hx (lt_of_le_of_ne hu (Ne.symm hu0))
      have h2 := mul_le_mul_of_nonneg_left hy.le hv
      have hsum : u * c₀ + v * c₀ = c₀ := by linear_combination c₀ * huv
      linarith only [h1, h2, hsum]
  have hmix_gt : ∀ {c₀ x y : ℝ}, x < c₀ → y < c₀ → u * x + v * y < c₀ := fun {c₀ x y} hx hy => by
    by_cases hu0 : u = 0
    · subst hu0; have hv1 : v = 1 := by linarith only [huv]
      rw [hv1]; linarith only [hy]
    · have h1 := mul_lt_mul_of_pos_left hx (lt_of_le_of_ne hu (Ne.symm hu0))
      have h2 := mul_le_mul_of_nonneg_left hy.le hv
      have hsum : u * c₀ + v * c₀ = c₀ := by linear_combination c₀ * huv
      linarith only [h1, h2, hsum]
  exact ⟨by simp only [add_re, real_smul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]; exact hmix_lt ha.1 hb.1,
    by simp only [add_re, real_smul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]; exact hmix_gt ha.2.1 hb.2.1,
    by simp only [add_im, real_smul, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]; exact hmix_lt ha.2.2.1 hb.2.2.1,
    by simp only [add_im, real_smul, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]; exact hmix_gt ha.2.2.2 hb.2.2.2⟩

/-- **3-4-5 right-triangle lemma**: any horizontal sheet point of `hg` at horizontal distance
`(21 / 10) * s` from `y'` lies in the extrinsic ball component `Σ_{y, (31 / 10) * s}`
(`2.4^2 + 1.8^2 = 3.0^2 < 3.1^2`). -/
theorem thin_slab_horiz_point_in_ball_comp {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r : ℝ}
    {c : ThinSlabPart3Constants} {d : ThinSlabVerticalDisk M Y V r c.β₀}
    {y : M} {s R_loc : ℝ} {g : ThinSlabPairGraph d y s R_loc part3N c.ε c.C₂ c.C₃}
    (hg : ThinSlabHorizontalPairGraph c d g)
    (hyV : y ∈ V) (hs : 0 < s) (hscale : 4 * c.C₂ * s < R_loc)
    (hy_in : dist (coordinateToEuclidean (Y y)) 0 + R_loc < 2 * r)
    {ξ : ℂ} (hξ : ξ ∈ almostFlatLogRegion (2 * s) (R_loc / (4 * c.C₂)) hg.α_h (part3N - 5))
    (hξ_re : Real.exp ξ.re ≤ (21 / 10) * s) :
    g.Ψ (hg.w_map ξ) ∈ thinSlabExtrinsicBallComponent Y V y ((31 / 10) * s) := by
  have hC₂ : 8 ≤ c.C₂ := c.hC₂
  set w₂ := hg.w_map ξ
  have hw₂_full := hg.w_map_mem_full hs hξ
  have hw₂_re : Real.exp w₂.re ≤ (231 / 100) * s := by
    have h := thin_slab_horizontal_re_bound hg hs hξ
    linarith only [h, hξ_re]
  let S_conn : Set ℂ := almostFlatLogRegion (s / 4) ((24 / 10) * s) g.α part3N
  have hS_sub_Ω : S_conn ⊆ almostFlatLogRegion (s / 4) (R_loc / (2 * c.C₂)) g.α part3N := by
    intro w hw
    have h24_lt : (24 / 10) * s < R_loc / (2 * c.C₂) := by
      have hCbar_pos : 0 < c.Cbar := by
        have h1 : 0 < 64 * c.C₂ * c.C₄ := by have := c.hC₄; positivity
        linarith only [h1, c.hCbar_ge_C₄]
      have hmul : s * c.Cbar ≤ R_loc / 2 := (le_div_iff₀ hCbar_pos).mp hg.hs_Cbar
      have hC₄ : 32 ≤ c.C₄ := c.hC₄
      have h1 : 64 * c.C₂ * 32 ≤ c.Cbar := by nlinarith only [c.hCbar_ge_C₄, hC₂, hC₄]
      have h2 : s * (2048 * c.C₂) ≤ s * c.Cbar := mul_le_mul_of_nonneg_left (by linarith only [h1]) hs.le
      rw [lt_div_iff₀ (by linarith only [hC₂])]
      nlinarith only [h2, hmul, hC₂, hs]
    exact ⟨hw.1, lt_trans hw.2.1 (Real.log_lt_log (by positivity) h24_lt), hw.2.2.1, hw.2.2.2⟩
  have hS_maps : g.Ψ '' S_conn ⊆
      V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (coordinateToEuclidean (Y y)) ((31 / 10) * s) := by
    rintro q ⟨w, hw, rfl⟩
    have hw_Ω := hS_sub_Ω hw
    have hre_lt : Real.exp w.re < (24 / 10) * s := by
      have := Real.exp_lt_exp.mpr hw.2.1; rwa [Real.exp_log (by positivity)] at this
    have hu := g.height_near_center_bound hs (by linarith only [hC₂]) hscale c.hε_pos c.hε_le_part3Eps hw_Ω
      (by linarith only [hs]) hre_lt.le
    have hdsq := g.dist_sq_eq hw_Ω
    have hsq : dist (coordinateToEuclidean (Y (g.Ψ w))) (coordinateToEuclidean (Y y)) ^ 2 <
        ((31 / 10) * s) ^ 2 := by
      have hu2 : g.u w ^ 2 ≤ ((18 / 10) * s) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by linarith only [hu, hs]) 2
      have hr2 : Real.exp w.re ^ 2 ≤ ((24 / 10) * s) ^ 2 :=
        pow_le_pow_left₀ (Real.exp_pos _).le hre_lt.le 2
      nlinarith only [hdsq, hu2, hr2, hs]
    refine ⟨(connectedComponentIn_subset _ _ (g.mapsTo_comp w hw_Ω)).1, mem_ball.mpr ?_⟩
    change dist (coordinateToEuclidean (Y (g.Ψ w))) (coordinateToEuclidean (Y y)) < (31 / 10) * s
    nlinarith only [hsq, dist_nonneg (x := coordinateToEuclidean (Y (g.Ψ w))) (y := coordinateToEuclidean (Y y)), hs]
  obtain ⟨θ₀, hθ₀1, hθ₀2, hdist₀⟩ := g.near_center
  set w₀ : ℂ := (Real.log s : ℂ) + (θ₀ : ℂ) * I
  have hw₀_S : w₀ ∈ S_conn := ⟨by simp [w₀]; exact Real.log_lt_log (by positivity) (by linarith only [hs]),
    by simp [w₀]; exact Real.log_lt_log hs (by linarith only [hs]),
    by simpa [w₀] using hθ₀1, by simpa [w₀] using hθ₀2⟩
  have hw₂_S : w₂ ∈ S_conn := ⟨hw₂_full.1,
    by rw [← Real.exp_lt_exp, Real.exp_log (by positivity)]; linarith only [hw₂_re, hs],
    hw₂_full.2.2.1, hw₂_full.2.2.2⟩
  have hq₀_C : g.Ψ w₀ ∈ thinSlabExtrinsicBallComponent Y V y ((31 / 10) * s) := by
    apply mem_extrinsicBallComponent_of_intrinsicEDist_lt d hyV (by positivity)
    · have h1 : (31 / 10) * s < R_loc := by nlinarith only [hscale, hC₂, hs]
      linarith only [hy_in, h1]
    · exact lt_of_le_of_lt hdist₀ ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith only [hs]))
  have hconn : IsPreconnected (g.Ψ '' S_conn) :=
    (convex_almostFlatLogRegion _ _ _ _).isPreconnected.image g.Ψ (g.mg.continuous.mono hS_sub_Ω)
  have hcomp_eq : thinSlabExtrinsicBallComponent Y V y ((31 / 10) * s) =
      connectedComponentIn (V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (coordinateToEuclidean (Y y)) ((31 / 10) * s))
        (g.Ψ w₀) := connectedComponentIn_eq hq₀_C
  rw [hcomp_eq]
  exact hconn.subset_connectedComponentIn ⟨w₀, hw₀_S, rfl⟩ hS_maps ⟨w₂, hw₂_S, rfl⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.thinSlab_dist_sq_eq_horiz_sq_add_vert_sq
#print axioms TwoAxisHelicoid.thinSlab_subset_open_of_isPreconnected_disjoint_frontier
#print axioms TwoAxisHelicoid.ThinSlabPairGraph.dist_sq_eq
#print axioms TwoAxisHelicoid.ThinSlabHorizontalPairGraph.w_map_mem_inner
#print axioms TwoAxisHelicoid.ThinSlabHorizontalPairGraph.w_map_mem_full
#print axioms TwoAxisHelicoid.convex_almostFlatLogRegion
#print axioms TwoAxisHelicoid.thin_slab_horiz_point_in_ball_comp
