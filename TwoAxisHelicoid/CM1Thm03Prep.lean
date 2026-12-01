import TwoAxisHelicoid.CM4ThmII22Reduction
import TwoAxisHelicoid.CM1PushoffLoopCore
import TwoAxisHelicoid.OrthogonalMeanCurvature
import TwoAxisHelicoid.MinimalSurfaceCurvatureScale

/-!
# CM I Theorem 0.3 Preparation: Rigid-Motion Normalization, Curvature Invariance & Height Bounds

Provides the canonical normalization layer reducing `CM1Theorem03Statement` (arbitrary center `p`,
arbitrary orthogonal frame `T`, arbitrary starting angle `α₀`, arbitrary sheet monotonicity) to
the canonical normalized setting (`Y' p = 0`, `T = refl`, `α₀ = -π`, strictly decreasing sheets
`u_g (w + 2πi) < u_g w`, explicit global height bound `|u_g| ≤ M_u`):

1. `cm1_thm03_curvatureScale_orthogonal_affine`: `surfaceCurvatureScale (fun m => o + L (Y m)) q =
   surfaceCurvatureScale Y q` for any orthogonal `L : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)` and translation `o`.
2. `cm1_thm03_multigraph_height_bound`: MVT global height bound on `almostFlatLogRegion r_in r_out α N`
   from a single anchored point `|u w₀| ≤ B₀` and gradient bound `ε`.
3. `cm1_thm03_normalize_initial_multigraph`: normalizes any `CM1Theorem03Statement` hypothesis into
   a strictly decreasing `T = refl`, `α₀ = -π` multigraph `(Y', Ψ_g, u_g)` together with a pullback
   converting any normalized extension `(Ψ_ext, u_ext, α_ext)` back into a full `CM1Theorem03Statement`
   solution `(Ψ, u, α)`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Function Filter Metric Topology InnerProductSpace Manifold Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace Matrix

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Orthogonal-affine invariance of `surfaceCurvatureScale` -/

private lemma cm1_orthogonal_matrix_det_sq
    (L : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (orth : ∀ a b, L a ⬝ᵥ L b = a ⬝ᵥ b) :
    (LinearMap.toMatrix' L.toLinearEquiv.toLinearMap).det ^ 2 = 1 := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := LinearMap.toMatrix' L.toLinearEquiv.toLinearMap
  have hAtA : Aᵀ * A = 1 := by
    ext i j
    change ∑ k : Fin 3, A k i * A k j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j
    have h1 : ∀ k : Fin 3, A k i = L (Pi.single i 1) k := fun k => by
      simp [A, LinearMap.toMatrix'_apply]
    have h2 : ∀ k : Fin 3, A k j = L (Pi.single j 1) k := fun k => by
      simp [A, LinearMap.toMatrix'_apply]
    have hsum : ∑ k : Fin 3, A k i * A k j = L (Pi.single i 1) ⬝ᵥ L (Pi.single j 1) := by
      simp only [dotProduct, h1, h2]
    rw [hsum, orth]
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.one_apply_eq, dotProduct, Fin.sum_univ_three, Pi.single_apply]
      fin_cases i <;> norm_num
    · simp only [Matrix.one_apply_ne hij, dotProduct, Fin.sum_univ_three, Pi.single_apply]
      fin_cases i <;> fin_cases j <;> simp_all
  have hdet := congrArg Matrix.det hAtA
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hdet
  linarith only [hdet]

private lemma cm1_cross_dot_self (a b : Fin 3 → ℝ) :
    (a ⨯₃ b) ⬝ᵥ (a ⨯₃ b) = (a ⬝ᵥ a) * (b ⬝ᵥ b) - (a ⬝ᵥ b) ^ 2 := by
  simp only [dotProduct, Fin.sum_univ_three, crossProduct, LinearMap.mk₂_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

/-- Orthogonal-affine invariance of `chartGaussianCurvature`. -/
theorem cm1_chartGaussianCurvature_orthogonal_affine {X : ℂ → Fin 3 → ℝ} {z : ℂ}
    (L : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (orth : ∀ a b, L a ⬝ᵥ L b = a ⬝ᵥ b) (o : Fin 3 → ℝ) :
    chartGaussianCurvature (fun w => o + L (X w)) z = chartGaussianCurvature X z := by
  let Y : ℂ → Fin 3 → ℝ := fun w => o + L (X w)
  let d : ℝ := (LinearMap.toMatrix' L.toLinearEquiv.toLinearMap).det
  have hd2 : d ^ 2 = 1 := cm1_orthogonal_matrix_det_sq L orth
  have hfirst : fderiv ℝ Y = fun w => L.toContinuousLinearMap.comp (fderiv ℝ X w) := by
    funext w
    rw [show fderiv ℝ Y w = fderiv ℝ (L ∘ X) w from fderiv_const_add o, L.comp_fderiv]
  have hfirstAt (u : ℂ) : fderiv ℝ Y z u = L (fderiv ℝ X z u) := by rw [hfirst]; rfl
  have hsecond (u v : ℂ) :
      iteratedFDeriv ℝ 2 Y z ![u, v] = L (iteratedFDeriv ℝ 2 X z ![u, v]) := by
    rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, hfirst, fderiv_continuousLinearEquiv_comp]
    rfl
  have hcross_norm :
      (L (fderiv ℝ X z 1) ⨯₃ L (fderiv ℝ X z I)) ⬝ᵥ (L (fderiv ℝ X z 1) ⨯₃ L (fderiv ℝ X z I)) =
      (fderiv ℝ X z 1 ⨯₃ fderiv ℝ X z I) ⬝ᵥ (fderiv ℝ X z 1 ⨯₃ fderiv ℝ X z I) := by
    rw [cm1_cross_dot_self, cm1_cross_dot_self, orth, orth, orth]
  have htriple (u v w : Fin 3 → ℝ) : L u ⬝ᵥ (L v ⨯₃ L w) = (u ⬝ᵥ (v ⨯₃ w)) * d :=
    spatial_triple_product_map L.toLinearEquiv.toLinearMap u v w
  have hII (u v : ℂ) :
      chartScalarSecondFundamentalForm Y z u v = d * chartScalarSecondFundamentalForm X z u v := by
    unfold chartScalarSecondFundamentalForm unitCrossNormal
    rw [hfirstAt 1, hfirstAt I, hsecond u v, hcross_norm, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, htriple]
    ring
  change chartGaussianCurvature Y z = chartGaussianCurvature X z
  unfold chartGaussianCurvature
  simp only [hfirstAt, hII, orth]
  have hnum : (d * chartScalarSecondFundamentalForm X z 1 1 *
      (d * chartScalarSecondFundamentalForm X z I I) -
      (d * chartScalarSecondFundamentalForm X z 1 I) ^ 2) =
      d ^ 2 * (chartScalarSecondFundamentalForm X z 1 1 *
        chartScalarSecondFundamentalForm X z I I -
        (chartScalarSecondFundamentalForm X z 1 I) ^ 2) := by ring
  rw [hnum, hd2, one_mul]

/-- Orthogonal-affine invariance of `surfaceCurvatureScale`. -/
theorem cm1_thm03_curvatureScale_orthogonal_affine {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ}
    (L : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (orth : ∀ a b, L a ⬝ᵥ L b = a ⬝ᵥ b) (o : Fin 3 → ℝ)
    (q : M) :
    surfaceCurvatureScale (fun m => o + L (Y m)) q = surfaceCurvatureScale Y q := by
  unfold surfaceCurvatureScale chartCurvatureScale
  have hcomp : (fun m => o + L (Y m)) ∘ (chartAt ℂ q).symm =
      fun w => o + L ((Y ∘ (chartAt ℂ q).symm) w) := rfl
  rw [hcomp, cm1_chartGaussianCurvature_orthogonal_affine L orth o]

/-! ### 2. Global height bound on `almostFlatLogRegion` from one anchored point -/

/-- Global height bound on `almostFlatLogRegion r_in r_out α N` from an anchored point
`w₀ ∈ almostFlatLogRegion r_in r_out α N` with `|u w₀| ≤ B₀` and gradient bound `ε`. -/
theorem cm1_thm03_multigraph_height_bound
    {M : Type*} [TopologicalSpace M]
    {Y : M → Fin 3 → ℝ} {κ : M → ℝ} {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)}
    {Ψ : ℂ → M} {u : ℂ → ℝ} {r_in r_out α : ℝ} {N : ℕ} {ε B₀ : ℝ}
    (hr_in : 0 < r_in) (hr_lt : r_in < r_out) (hε : 0 < ε)
    (mg : AlmostFlatMultigraph Y κ T Ψ u r_in r_out α N ε)
    {w₀ : ℂ} (hw₀ : w₀ ∈ almostFlatLogRegion r_in r_out α N) (hB₀ : |u w₀| ≤ B₀) :
    ∀ w ∈ almostFlatLogRegion r_in r_out α N,
      |u w| ≤ B₀ + ε * (r_out + 2 * Real.pi * (N : ℝ) * r_out) := by
  have hr_out : 0 < r_out := hr_in.trans hr_lt
  intro w hw
  let w₁ : ℂ := (w.re : ℂ) + (w₀.im : ℂ) * I
  have hw₁_re : w₁.re = w.re := by simp [w₁]
  have hw₁_im : w₁.im = w₀.im := by simp [w₁]
  -- 1. Radial bound: `|u w₁ - u w₀| ≤ ε * r_out`.
  have hrad : |u w₁ - u w₀| ≤ ε * r_out := by
    let a : ℝ := min w₀.re w.re
    let b : ℝ := max w₀.re w.re
    have hab : a ≤ b := le_trans (min_le_left _ _) (le_max_left _ _)
    let f : ℝ → ℝ := fun t => u ((t : ℂ) + (w₀.im : ℂ) * I)
    have hmem : ∀ t ∈ Icc a b, (t : ℂ) + (w₀.im : ℂ) * I ∈ almostFlatLogRegion r_in r_out α N := by
      intro t ⟨hta, htb⟩
      have hlo : Real.log r_in < t := lt_of_lt_of_le (lt_min hw₀.1 hw.1) hta
      have hhi : t < Real.log r_out := lt_of_le_of_lt htb (max_lt hw₀.2.1 hw.2.1)
      refine ⟨by simpa using hlo, by simpa using hhi, by simpa using hw₀.2.2.1,
        by simpa using hw₀.2.2.2⟩
    have hf_deriv : ∀ t ∈ Icc a b,
        HasDerivAt f (fderiv ℝ u ((t : ℂ) + (w₀.im : ℂ) * I) 1) t := by
      intro t ht
      have hsm := (mg.smooth _ (hmem t ht)).differentiableAt (by simp)
      have hline : HasDerivAt (fun s : ℝ => (s : ℂ) + (w₀.im : ℂ) * I) (1 : ℂ) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).add_const ((w₀.im : ℂ) * I)
      exact hsm.hasFDerivAt.comp_hasDerivAt t hline
    have hderiv_abs : ∀ t ∈ Icc a b,
        |fderiv ℝ u ((t : ℂ) + (w₀.im : ℂ) * I) 1| ≤ ε * Real.exp t := by
      intro t ht
      have hg := mg.gradient _ (hmem t ht)
      have hre : ((t : ℂ) + (w₀.im : ℂ) * I).re = t := by simp
      rw [hre] at hg
      have hexp2 : Real.exp (2 * t) = Real.exp t ^ 2 := by rw [two_mul, Real.exp_add, sq]
      rw [hexp2] at hg
      have hsq : fderiv ℝ u ((t : ℂ) + (w₀.im : ℂ) * I) 1 ^ 2 ≤ (ε * Real.exp t) ^ 2 := by
        nlinarith only [hg, sq_nonneg (fderiv ℝ u ((t : ℂ) + (w₀.im : ℂ) * I) I)]
      exact abs_le_of_sq_le_sq hsq (mul_nonneg hε.le (Real.exp_pos t).le)
    let g_hi : ℝ → ℝ := fun t => f t - ε * Real.exp t
    let g_lo : ℝ → ℝ := fun t => f t + ε * Real.exp t
    have hhi_deriv : ∀ t ∈ Icc a b,
        HasDerivAt g_hi (fderiv ℝ u ((t : ℂ) + (w₀.im : ℂ) * I) 1 - ε * Real.exp t) t :=
      fun t ht => (hf_deriv t ht).sub ((Real.hasDerivAt_exp t).const_mul ε)
    have hlo_deriv : ∀ t ∈ Icc a b,
        HasDerivAt g_lo (fderiv ℝ u ((t : ℂ) + (w₀.im : ℂ) * I) 1 + ε * Real.exp t) t :=
      fun t ht => (hf_deriv t ht).add ((Real.hasDerivAt_exp t).const_mul ε)
    have hghi_anti : AntitoneOn g_hi (Icc a b) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
      · exact fun t ht => (hhi_deriv t ht).continuousAt.continuousWithinAt
      · exact fun t ht => (hhi_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have hts := interior_subset ht
        rw [(hhi_deriv t hts).deriv]
        linarith only [(abs_le.mp (hderiv_abs t hts)).2]
    have hglo_mono : MonotoneOn g_lo (Icc a b) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
      · exact fun t ht => (hlo_deriv t ht).continuousAt.continuousWithinAt
      · exact fun t ht => (hlo_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have hts := interior_subset ht
        rw [(hlo_deriv t hts).deriv]
        linarith only [(abs_le.mp (hderiv_abs t hts)).1]
    have hgb_le : g_hi b ≤ g_hi a := hghi_anti (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
    have hga_le : g_lo a ≤ g_lo b := hglo_mono (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
    have hfb_fa : |f b - f a| ≤ ε * (Real.exp b - Real.exp a) := by
      dsimp only [g_hi, g_lo] at hgb_le hga_le
      exact abs_le.mpr ⟨by linarith only [hga_le], by linarith only [hgb_le]⟩
    have hexp_b : Real.exp b < r_out := by
      have hb_lt : b < Real.log r_out := max_lt hw₀.2.1 hw.2.1
      calc Real.exp b < Real.exp (Real.log r_out) := Real.exp_lt_exp.mpr hb_lt
        _ = r_out := Real.exp_log hr_out
    have hdiff_eq : |u w₁ - u w₀| = |f b - f a| := by
      have hfw : f w.re = u w₁ := rfl
      have hfw0 : f w₀.re = u w₀ := by
        dsimp only [f]; congr 1; apply Complex.ext <;> simp
      rw [← hfw, ← hfw0]
      rcases le_total w₀.re w.re with hle | hle
      · rw [show a = w₀.re from min_eq_left hle, show b = w.re from max_eq_right hle]
      · rw [show a = w.re from min_eq_right hle, show b = w₀.re from max_eq_left hle, abs_sub_comm]
    rw [hdiff_eq]
    have hexp_a : 0 < Real.exp a := Real.exp_pos a
    nlinarith only [hfb_fa, hexp_b, hexp_a, hε]
  -- 2. Angular bound: `|u w - u w₁| ≤ ε * (2 * Real.pi * N * r_out)`.
  have hang : |u w - u w₁| ≤ ε * (2 * Real.pi * (N : ℝ) * r_out) := by
    let c : ℝ := min w₀.im w.im
    let d : ℝ := max w₀.im w.im
    have hcd : c ≤ d := le_trans (min_le_left _ _) (le_max_left _ _)
    let k : ℝ → ℝ := fun s => u ((w.re : ℂ) + (s : ℂ) * I)
    have hmem : ∀ s ∈ Icc c d, (w.re : ℂ) + (s : ℂ) * I ∈ almostFlatLogRegion r_in r_out α N := by
      intro s ⟨hsc, hsd⟩
      have hlo : α < s := lt_of_lt_of_le (lt_min hw₀.2.2.1 hw.2.2.1) hsc
      have hhi : s < α + 2 * Real.pi * (N : ℝ) := lt_of_le_of_lt hsd (max_lt hw₀.2.2.2 hw.2.2.2)
      refine ⟨by simpa using hw.1, by simpa using hw.2.1, by simpa using hlo, by simpa using hhi⟩
    have hk_deriv : ∀ s ∈ Icc c d,
        HasDerivAt k (fderiv ℝ u ((w.re : ℂ) + (s : ℂ) * I) I) s := by
      intro s hs
      have hsm := (mg.smooth _ (hmem s hs)).differentiableAt (by simp)
      have hline : HasDerivAt (fun t : ℝ => (w.re : ℂ) + (t : ℂ) * I) I s := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const I).const_add (w.re : ℂ)
      exact hsm.hasFDerivAt.comp_hasDerivAt s hline
    have hexp_w : Real.exp w.re < r_out := by
      calc Real.exp w.re < Real.exp (Real.log r_out) := Real.exp_lt_exp.mpr hw.2.1
        _ = r_out := Real.exp_log hr_out
    have hderiv_abs : ∀ s ∈ Icc c d,
        |fderiv ℝ u ((w.re : ℂ) + (s : ℂ) * I) I| ≤ ε * r_out := by
      intro s hs
      have hg := mg.gradient _ (hmem s hs)
      have hre : ((w.re : ℂ) + (s : ℂ) * I).re = w.re := by simp
      rw [hre] at hg
      have hexp2 : Real.exp (2 * w.re) = Real.exp w.re ^ 2 := by rw [two_mul, Real.exp_add, sq]
      rw [hexp2] at hg
      have hsq : fderiv ℝ u ((w.re : ℂ) + (s : ℂ) * I) I ^ 2 ≤ (ε * Real.exp w.re) ^ 2 := by
        nlinarith only [hg, sq_nonneg (fderiv ℝ u ((w.re : ℂ) + (s : ℂ) * I) 1)]
      exact (abs_le_of_sq_le_sq hsq (mul_nonneg hε.le (Real.exp_pos _).le)).trans
        (mul_le_mul_of_nonneg_left hexp_w.le hε.le)
    let q_hi : ℝ → ℝ := fun s => k s - ε * r_out * s
    let q_lo : ℝ → ℝ := fun s => k s + ε * r_out * s
    have hhi_deriv : ∀ s ∈ Icc c d,
        HasDerivAt q_hi (fderiv ℝ u ((w.re : ℂ) + (s : ℂ) * I) I - ε * r_out) s := fun s hs => by
      have hlin : HasDerivAt (fun t : ℝ => ε * r_out * t) (ε * r_out) s := by
        simpa using (hasDerivAt_id s).const_mul (ε * r_out)
      exact (hk_deriv s hs).sub hlin
    have hlo_deriv : ∀ s ∈ Icc c d,
        HasDerivAt q_lo (fderiv ℝ u ((w.re : ℂ) + (s : ℂ) * I) I + ε * r_out) s := fun s hs => by
      have hlin : HasDerivAt (fun t : ℝ => ε * r_out * t) (ε * r_out) s := by
        simpa using (hasDerivAt_id s).const_mul (ε * r_out)
      exact (hk_deriv s hs).add hlin
    have hqhi_anti : AntitoneOn q_hi (Icc c d) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc c d)
      · exact fun s hs => (hhi_deriv s hs).continuousAt.continuousWithinAt
      · exact fun s hs => (hhi_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt
      · intro s hs
        have hss := interior_subset hs
        rw [(hhi_deriv s hss).deriv]
        linarith only [(abs_le.mp (hderiv_abs s hss)).2]
    have hqlo_mono : MonotoneOn q_lo (Icc c d) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc c d)
      · exact fun s hs => (hlo_deriv s hs).continuousAt.continuousWithinAt
      · exact fun s hs => (hlo_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt
      · intro s hs
        have hss := interior_subset hs
        rw [(hlo_deriv s hss).deriv]
        linarith only [(abs_le.mp (hderiv_abs s hss)).1]
    have hqd_le : q_hi d ≤ q_hi c := hqhi_anti (left_mem_Icc.mpr hcd) (right_mem_Icc.mpr hcd) hcd
    have hqc_le : q_lo c ≤ q_lo d := hqlo_mono (left_mem_Icc.mpr hcd) (right_mem_Icc.mpr hcd) hcd
    have hkd_kc : |k d - k c| ≤ ε * r_out * (d - c) := by
      dsimp only [q_hi, q_lo] at hqd_le hqc_le
      exact abs_le.mpr ⟨by linarith only [hqc_le], by linarith only [hqd_le]⟩
    have hdc : d - c ≤ 2 * Real.pi * (N : ℝ) := by
      have hc_gt : α < c := lt_min hw₀.2.2.1 hw.2.2.1
      have hd_lt : d < α + 2 * Real.pi * (N : ℝ) := max_lt hw₀.2.2.2 hw.2.2.2
      linarith only [hc_gt, hd_lt]
    have hdiff_eq : |u w - u w₁| = |k d - k c| := by
      have hkw : k w.im = u w := by dsimp only [k]; congr 1; apply Complex.ext <;> simp
      have hkw1 : k w₀.im = u w₁ := rfl
      rw [← hkw, ← hkw1]
      rcases le_total w₀.im w.im with hle | hle
      · rw [show c = w₀.im from min_eq_left hle, show d = w.im from max_eq_right hle]
      · rw [show c = w.im from min_eq_right hle, show d = w₀.im from max_eq_left hle, abs_sub_comm]
    rw [hdiff_eq]
    have hεr : 0 ≤ ε * r_out := mul_nonneg hε.le hr_out.le
    calc |k d - k c| ≤ ε * r_out * (d - c) := hkd_kc
      _ ≤ ε * r_out * (2 * Real.pi * (N : ℝ)) := mul_le_mul_of_nonneg_left hdc hεr
      _ = ε * (2 * Real.pi * (N : ℝ) * r_out) := by ring
  -- 3. Combine via triangle inequality.
  have htri : |u w| ≤ |u w₀| + |u w₁ - u w₀| + |u w - u w₁| := by
    have h1 : |u w| = |(u w - u w₁) + (u w₁ - u w₀) + u w₀| := by ring_nf
    rw [h1]
    calc |(u w - u w₁) + (u w₁ - u w₀) + u w₀|
        ≤ |(u w - u w₁) + (u w₁ - u w₀)| + |u w₀| := abs_add_le _ _
      _ ≤ |u w - u w₁| + |u w₁ - u w₀| + |u w₀| := by linarith only [abs_add_le (u w - u w₁) (u w₁ - u w₀)]
      _ = |u w₀| + |u w₁ - u w₀| + |u w - u w₁| := by ring
  linarith only [htri, hB₀, hrad, hang]

/-! ### 3. Rigid-motion normalization, angle/sign helpers, and extension pullback -/

/-- Optional vertical flip `(x₀, x₁, x₂) ↦ (x₀, x₁, ±x₂)` indexed by `flip : Bool`. -/
def cm1SignedVerticalCLE (flip : Bool) : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
  if flip then cm1VerticalFlipCLE else ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)

/-- Vertical sign factor `±1` corresponding to `flip : Bool`. -/
def cm1SignVal (flip : Bool) : ℝ := if flip then -1 else 1

lemma cm1SignedVerticalCLE_orthogonal (flip : Bool) (a b : Fin 3 → ℝ) :
    cm1SignedVerticalCLE flip a ⬝ᵥ cm1SignedVerticalCLE flip b = a ⬝ᵥ b := by
  cases flip
  · rfl
  · exact cm1VerticalFlipCLE_orthogonal a b

lemma cm1SignVal_mul_self (flip : Bool) : cm1SignVal flip * cm1SignVal flip = 1 := by
  cases flip <;> simp [cm1SignVal]

lemma cm1SignVal_sq (flip : Bool) : cm1SignVal flip ^ 2 = 1 := by
  rw [sq]; exact cm1SignVal_mul_self flip

/-- Shifting angle by `θ` and optionally flipping height preserves `logarithmicGraph` via an
orthogonal linear map. -/
lemma cm1_logarithmicGraph_rotate_flip (u : ℂ → ℝ) (θ : ℝ) (flip : Bool) (w : ℂ) :
    cm1SignedVerticalCLE flip
      (cm1HorizontalRotationCLE (-θ) (logarithmicGraph u (w + (θ : ℂ) * I))) =
    logarithmicGraph (fun z => cm1SignVal flip * u (z + (θ : ℂ) * I)) w := by
  have hre : (w + (θ : ℂ) * I).re = w.re := by simp
  have him : (w + (θ : ℂ) * I).im = w.im + θ := by simp
  have h0 : Real.cos (-θ) * (Complex.exp (w + (θ : ℂ) * I)).re -
      Real.sin (-θ) * (Complex.exp (w + (θ : ℂ) * I)).im = (Complex.exp w).re := by
    rw [Complex.exp_re, Complex.exp_im, Complex.exp_re, hre, him]
    have hcos := Real.cos_add (-θ) (w.im + θ)
    rw [show -θ + (w.im + θ) = w.im by ring] at hcos
    linear_combination Real.exp w.re * hcos.symm
  have h1 : Real.sin (-θ) * (Complex.exp (w + (θ : ℂ) * I)).re +
      Real.cos (-θ) * (Complex.exp (w + (θ : ℂ) * I)).im = (Complex.exp w).im := by
    rw [Complex.exp_re, Complex.exp_im, Complex.exp_im, hre, him]
    have hsin := Real.sin_add (-θ) (w.im + θ)
    rw [show -θ + (w.im + θ) = w.im by ring] at hsin
    linear_combination Real.exp w.re * hsin.symm
  cases flip <;> ext i <;> fin_cases i
  · exact h0
  · exact h1
  · simp [cm1SignedVerticalCLE, cm1HorizontalRotationCLE, cm1SignVal, logarithmicGraph]
  · exact h0
  · exact h1
  · simp [cm1SignedVerticalCLE, cm1VerticalFlipCLE, cm1HorizontalRotationCLE, cm1SignVal,
      logarithmicGraph]

/-- Complex-domain translation preserves vanishing `coordinateMeanCurvature`. -/
private lemma cm1_coordinateMeanCurvature_comp_add_zero {X : ℂ → Fin 3 → ℝ} {c w : ℂ}
    (hmin : coordinateMeanCurvature X (w + c) = 0) :
    coordinateMeanCurvature (fun z => X (z + c)) w = 0 := by
  have h1 : fderiv ℝ (fun z => X (z + c)) = fun z => fderiv ℝ X (z + c) := by
    funext z; exact fderiv_comp_add_right c
  have h1w : ∀ v, fderiv ℝ (fun z => X (z + c)) w v = fderiv ℝ X (w + c) v := fun v => by
    rw [h1]
  have h2w : ∀ u v, fderiv ℝ (fderiv ℝ (fun z => X (z + c))) w u v =
      fderiv ℝ (fderiv ℝ X) (w + c) u v := fun u v => by
    rw [h1]
    exact congrArg (fun L => L u v) (fderiv_comp_add_right (𝕜 := ℝ) (f := fderiv ℝ X) (x := w) c)
  rw [coordinateMeanCurvature_zero_iff_numerator] at hmin ⊢
  simp only [meanCurvatureNumerator, h1w, h2w]
  exact hmin

/-- Shifting angle by `θ` and optionally flipping height preserves minimality of `logarithmicGraph`. -/
lemma cm1_logarithmicGraph_minimal_shift_flip {u : ℂ → ℝ} {θ : ℝ} {flip : Bool} {w : ℂ}
    (hmin : coordinateMeanCurvature (logarithmicGraph u) (w + (θ : ℂ) * I) = 0) :
    coordinateMeanCurvature
      (logarithmicGraph (fun z => cm1SignVal flip * u (z + (θ : ℂ) * I))) w = 0 := by
  let R : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
    (cm1HorizontalRotationCLE (-θ)).trans (cm1SignedVerticalCLE flip)
  have hR_orth : ∀ a b, R a ⬝ᵥ R b = a ⬝ᵥ b := fun a b => by
    simp only [R, ContinuousLinearEquiv.trans_apply]
    rw [cm1SignedVerticalCLE_orthogonal, cm1HorizontalRotationCLE_orthogonal]
  have hfun : logarithmicGraph (fun z => cm1SignVal flip * u (z + (θ : ℂ) * I)) =
      fun z => (0 : Fin 3 → ℝ) + R (logarithmicGraph u (z + (θ : ℂ) * I)) := by
    funext z
    rw [zero_add]
    exact (cm1_logarithmicGraph_rotate_flip u θ flip z).symm
  rw [hfun]
  exact coordinate_minimal_orthogonal_affine R hR_orth 0
    (cm1_coordinateMeanCurvature_comp_add_zero hmin)

/-- An injective `N`-valued `AlmostFlatMultigraph` (`2 ≤ N`) has constant strict monotonicity sign
between consecutive sheets: there exists `flip : Bool` such that `z ↦ cm1SignVal flip * u z` is
strictly decreasing in the `2πi`-step direction throughout `almostFlatLogRegion`. -/
theorem cm1_thm03_sheet_monotonicity_sign
    {M : Type*} [TopologicalSpace M]
    {Y : M → Fin 3 → ℝ} (hY_inj : Injective Y)
    {κ : M → ℝ} {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)}
    {Ψ : ℂ → M} {u : ℂ → ℝ} {r_in r_out α : ℝ} {N : ℕ} {ε : ℝ}
    (hr_in : 0 < r_in) (hr_lt : r_in < r_out) (hN : 2 ≤ N)
    (mg : AlmostFlatMultigraph Y κ T Ψ u r_in r_out α N ε)
    (hΨ_inj : InjOn Ψ (almostFlatLogRegion r_in r_out α N)) :
    ∃ flip : Bool, ∀ w ∈ almostFlatLogRegion r_in r_out α N,
      w + logarithmicGraphStep ∈ almostFlatLogRegion r_in r_out α N →
      cm1SignVal flip * u (w + logarithmicGraphStep) < cm1SignVal flip * u w := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hN1_cast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  let S_ov : Set ℂ := almostFlatLogRegion r_in r_out α (N - 1)
  have hSov_sub : S_ov ⊆ almostFlatLogRegion r_in r_out α N := fun w hw =>
    ⟨hw.1, hw.2.1, hw.2.2.1, by
      have h1 := hw.2.2.2; rw [hN1_cast] at h1; nlinarith only [h1, hpi]⟩
  have hSov_step : ∀ w ∈ S_ov, w + logarithmicGraphStep ∈ almostFlatLogRegion r_in r_out α N := by
    intro w hw
    have hre : (w + logarithmicGraphStep).re = w.re := by simp [logarithmicGraphStep]
    have him : (w + logarithmicGraphStep).im = w.im + 2 * Real.pi := by simp [logarithmicGraphStep]
    refine ⟨by rw [hre]; exact hw.1, by rw [hre]; exact hw.2.1,
      by rw [him]; linarith only [hw.2.2.1, hpi], ?_⟩
    rw [him]
    have h1 := hw.2.2.2; rw [hN1_cast] at h1; linarith only [h1]
  have hSov_iff : ∀ w, w ∈ S_ov ↔
      w ∈ almostFlatLogRegion r_in r_out α N ∧
      w + logarithmicGraphStep ∈ almostFlatLogRegion r_in r_out α N := by
    intro w
    constructor
    · intro hw; exact ⟨hSov_sub hw, hSov_step w hw⟩
    · rintro ⟨hw, hw'⟩
      refine ⟨hw.1, hw.2.1, hw.2.2.1, ?_⟩
      have him : (w + logarithmicGraphStep).im = w.im + 2 * Real.pi := by simp [logarithmicGraphStep]
      have h2 := hw'.2.2.2; rw [him] at h2; rw [hN1_cast]; linarith only [h2]
  -- `S_ov` is convex, hence preconnected, and nonempty.
  have hSov_conv : Convex ℝ S_ov := by
    intro x hx y hy a b ha hb hab
    have hre : (a • x + b • y).re = a * x.re + b * y.re := by
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
    have him : (a • x + b • y).im = a * x.im + b * y.im := by
      simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hre]
      rcases eq_or_lt_of_le ha with rfl | ha'
      · simp at hab; subst hab; simpa using hy.1
      · have h1 := mul_lt_mul_of_pos_left hx.1 ha'
        have h2 := mul_le_mul_of_nonneg_left hy.1.le hb
        have h3 : a * Real.log r_in + b * Real.log r_in = Real.log r_in := by
          rw [← add_mul, hab, one_mul]
        linarith only [h1, h2, h3]
    · rw [hre]
      rcases eq_or_lt_of_le ha with rfl | ha'
      · simp at hab; subst hab; simpa using hy.2.1
      · have h1 := mul_lt_mul_of_pos_left hx.2.1 ha'
        have h2 := mul_le_mul_of_nonneg_left hy.2.1.le hb
        have h3 : a * Real.log r_out + b * Real.log r_out = Real.log r_out := by
          rw [← add_mul, hab, one_mul]
        linarith only [h1, h2, h3]
    · rw [him]
      rcases eq_or_lt_of_le ha with rfl | ha'
      · simp at hab; subst hab; simpa using hy.2.2.1
      · have h1 := mul_lt_mul_of_pos_left hx.2.2.1 ha'
        have h2 := mul_le_mul_of_nonneg_left hy.2.2.1.le hb
        have h3 : a * α + b * α = α := by rw [← add_mul, hab, one_mul]
        linarith only [h1, h2, h3]
    · rw [him]
      rcases eq_or_lt_of_le ha with rfl | ha'
      · simp at hab; subst hab; simpa using hy.2.2.2
      · have h1 := mul_lt_mul_of_pos_left hx.2.2.2 ha'
        have h2 := mul_le_mul_of_nonneg_left hy.2.2.2.le hb
        have h3 : a * (α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ)) +
            b * (α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ)) = α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ) := by
          rw [← add_mul, hab, one_mul]
        linarith only [h1, h2, h3]
  let w_ref : ℂ := ((Real.log r_in + Real.log r_out) / 2 : ℂ) + ((α + Real.pi : ℝ) : ℂ) * I
  have hw_ref : w_ref ∈ S_ov := by
    have hlog : Real.log r_in < Real.log r_out := Real.log_lt_log hr_in hr_lt
    have hN1_ge : (1 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ N - 1 by omega)
    refine ⟨by simp [w_ref]; linarith only [hlog], by simp [w_ref]; linarith only [hlog],
      by simp [w_ref]; linarith only [hpi], by simp [w_ref]; nlinarith only [hpi, hN1_ge]⟩
  let Δ : ℂ → ℝ := fun w => u (w + logarithmicGraphStep) - u w
  have hΔ_cont : ContinuousOn Δ S_ov := fun w hw => by
    have hc1 : ContinuousAt (fun z => u (z + logarithmicGraphStep)) w :=
      ContinuousAt.comp (g := u) (f := fun z => z + logarithmicGraphStep)
        (mg.smooth _ (hSov_step w hw)).continuousAt (continuousAt_id.add continuousAt_const)
    have hc2 : ContinuousAt u w := (mg.smooth _ (hSov_sub hw)).continuousAt
    exact (hc1.sub hc2).continuousWithinAt
  have hΔ_ne : ∀ w ∈ S_ov, Δ w ≠ 0 := by
    intro w hw h0
    have hu_eq : u (w + logarithmicGraphStep) = u w := sub_eq_zero.mp h0
    have hlg : logarithmicGraph u (w + logarithmicGraphStep) = logarithmicGraph u w := by
      simp only [logarithmicGraph, logarithmicGraph_horizontal_period, hu_eq]
    have hTY : T (Y (Ψ (w + logarithmicGraphStep))) = T (Y (Ψ w)) := by
      rw [mg.graph _ (hSov_step w hw), mg.graph _ (hSov_sub hw), hlg]
    have hΨ_eq : Ψ (w + logarithmicGraphStep) = Ψ w := hY_inj (T.injective hTY)
    have hw_eq : w + logarithmicGraphStep = w := hΨ_inj (hSov_step w hw) (hSov_sub hw) hΨ_eq
    exact logarithmicGraphStep_ne_zero (add_left_cancel (hw_eq.trans (add_zero w).symm))
  have hconn_img : IsPreconnected (Δ '' S_ov) := hSov_conv.isPreconnected.image Δ hΔ_cont
  have h0_nmem : (0 : ℝ) ∉ Δ '' S_ov := by rintro ⟨w, hw, h0⟩; exact hΔ_ne w hw h0
  rcases lt_or_gt_of_ne (hΔ_ne w_ref hw_ref) with href | href
  · refine ⟨false, fun w hw hw' => ?_⟩
    have hwS : w ∈ S_ov := (hSov_iff w).mpr ⟨hw, hw'⟩
    have hlt : Δ w < 0 := by
      by_contra hge; push Not at hge
      have h0in : (0 : ℝ) ∈ Icc (Δ w_ref) (Δ w) := ⟨href.le, hge⟩
      exact h0_nmem (hconn_img.Icc_subset ⟨w_ref, hw_ref, rfl⟩ ⟨w, hwS, rfl⟩ h0in)
    simp only [cm1SignVal, Bool.false_eq_true, ↓reduceIte, one_mul]
    exact sub_neg.mp hlt
  · refine ⟨true, fun w hw hw' => ?_⟩
    have hwS : w ∈ S_ov := (hSov_iff w).mpr ⟨hw, hw'⟩
    have hgt : 0 < Δ w := by
      by_contra hle; push Not at hle
      have h0in : (0 : ℝ) ∈ Icc (Δ w) (Δ w_ref) := ⟨hle, href.le⟩
      exact h0_nmem (hconn_img.Icc_subset ⟨w, hwS, rfl⟩ ⟨w_ref, hw_ref, rfl⟩ h0in)
    simp only [cm1SignVal, ↓reduceIte, neg_mul, one_mul]
    linarith only [sub_pos.mp hgt]

/-- **Complete rigid-motion normalization and extension pullback for `CM1Theorem03Statement`**:
given any initial `N_in`-valued `AlmostFlatMultigraph` `(T, Ψ₀, u₀, α₀)` inside a transverse
closed minimal disk `U ⊆ M` in `ball (X p) R₀` with `2 ≤ N_in`, `r₀ < r_init`, and an anchored
height `|u₀ w₀| ≤ B₀`, produces an orthogonal affine map `Y' q := (-L (Y p)) + L (Y q)` and
normalized `(Ψ_g, u_g)` with `Y' p = 0`, `T = refl`, `α = -π`, strictly decreasing sheets,
global height bound, AND a pullback converting any normalized extension `(Ψ_ext, u_ext, α_ext)`
back into a full `CM1Theorem03Statement` solution `(Ψ, u, α)`! -/
theorem cm1_thm03_normalize_and_pullback
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ}
    (embedded : IsClosedEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {U : Set M} {p : M} {R₀ r₀ r_init : ℝ}
    (hU_maps : MapsTo (coordinateToEuclidean ∘ Y) U (ball (coordinateToEuclidean (Y p)) R₀))
    (hU_fr : ∀ q ∈ frontier U,
      coordinateToEuclidean (Y q) ∈ sphere (coordinateToEuclidean (Y p)) R₀)
    (hU_trans : ∀ q : M, dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y p)) = R₀ →
      ∃ a : M, q ∈ (chartAt ℂ a).source ∧ ∃ v : ℂ,
        ⟪coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ a).symm) ((chartAt ℂ a) q) v),
          coordinateToEuclidean (Y p) - coordinateToEuclidean (Y q)⟫ ≠ 0)
    (hr₀ : 0 < r₀) (hr_lt : r₀ < r_init)
    {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} {Ψ₀ : ℂ → M} {u₀ : ℂ → ℝ} {α₀ : ℝ}
    {N_in : ℕ} {ε_in B₀ : ℝ} (hN_in : 2 ≤ N_in) (hε_in : 0 < ε_in)
    (mg₀ : AlmostFlatMultigraph (fun q => Y q - Y p) (surfaceCurvatureScale Y) T Ψ₀ u₀
      r₀ r_init α₀ N_in ε_in)
    (hΨ₀_U : ∀ w ∈ almostFlatLogRegion r₀ r_init α₀ N_in, Ψ₀ w ∈ U)
    (hΨ₀_inj : InjOn Ψ₀ (almostFlatLogRegion r₀ r_init α₀ N_in))
    (hanchor : ∃ w₀ ∈ almostFlatLogRegion r₀ r_init α₀ N_in, |u₀ w₀| ≤ B₀) :
    ∃ (Y' : M → Fin 3 → ℝ) (Ψ_g : ℂ → M) (u_g : ℂ → ℝ),
      IsClosedEmbedding Y' ∧
      (∀ q, RegularImmersionChart Y' (chartAt ℂ q)) ∧
      (∀ q, coordinateMeanCurvature (Y' ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0) ∧
      Y' p = 0 ∧
      MapsTo (coordinateToEuclidean ∘ Y') U (ball (0 : 𝔼) R₀) ∧
      (∀ q ∈ frontier U, coordinateToEuclidean (Y' q) ∈ sphere (0 : 𝔼) R₀) ∧
      (∀ q : M, dist (coordinateToEuclidean (Y' q)) (0 : 𝔼) = R₀ →
        ∃ a : M, q ∈ (chartAt ℂ a).source ∧ ∃ v : ℂ,
          ⟪coordinateToEuclidean (fderiv ℝ (Y' ∘ (chartAt ℂ a).symm) ((chartAt ℂ a) q) v),
            -coordinateToEuclidean (Y' q)⟫ ≠ 0) ∧
      AlmostFlatMultigraph Y' (surfaceCurvatureScale Y')
        (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_g u_g r₀ r_init (-Real.pi) N_in ε_in ∧
      (∀ w ∈ almostFlatLogRegion r₀ r_init (-Real.pi) N_in, Ψ_g w ∈ U) ∧
      InjOn Ψ_g (almostFlatLogRegion r₀ r_init (-Real.pi) N_in) ∧
      (∀ w ∈ almostFlatLogRegion r₀ r_init (-Real.pi) N_in,
        w + logarithmicGraphStep ∈ almostFlatLogRegion r₀ r_init (-Real.pi) N_in →
        u_g (w + logarithmicGraphStep) < u_g w) ∧
      (∀ w ∈ almostFlatLogRegion r₀ r_init (-Real.pi) N_in,
        |u_g w| ≤ B₀ + ε_in * (r_init + 2 * Real.pi * (N_in : ℝ) * r_init)) ∧
      (∀ (r_ext_in r_ext_out α_ext : ℝ) (N_out : ℕ) (ε_out : ℝ)
        (Ψ_ext : ℂ → M) (u_ext : ℂ → ℝ),
        -Real.pi ≤ α_ext →
        α_ext + 2 * Real.pi * (N_out : ℝ) ≤ -Real.pi + 2 * Real.pi * (N_in : ℝ) →
        AlmostFlatMultigraph Y' (surfaceCurvatureScale Y')
          (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_ext u_ext r_ext_in r_ext_out α_ext N_out ε_out →
        (∀ w ∈ almostFlatLogRegion r_ext_in r_ext_out α_ext N_out, Ψ_ext w ∈ U) →
        InjOn Ψ_ext (almostFlatLogRegion r_ext_in r_ext_out α_ext N_out) →
        (∀ w ∈ almostFlatLogRegion r_ext_in r_init α_ext N_out, Ψ_ext w = Ψ_g w ∧ u_ext w = u_g w) →
        ∃ (Ψ : ℂ → M) (u : ℂ → ℝ) (α : ℝ),
          α₀ ≤ α ∧ α + 2 * Real.pi * (N_out : ℝ) ≤ α₀ + 2 * Real.pi * (N_in : ℝ) ∧
          AlmostFlatMultigraph (fun q => Y q - Y p) (surfaceCurvatureScale Y) T Ψ u
            r_ext_in r_ext_out α N_out ε_out ∧
          (∀ w ∈ almostFlatLogRegion r_ext_in r_ext_out α N_out, Ψ w ∈ U) ∧
          InjOn Ψ (almostFlatLogRegion r_ext_in r_ext_out α N_out) ∧
          (∀ w ∈ almostFlatLogRegion r_ext_in r_init α N_out, Ψ w = Ψ₀ w ∧ u w = u₀ w)) := by
  have hYsub_inj : Injective (fun q => Y q - Y p) := fun a b hab =>
    embedded.injective (sub_left_inj.mp hab)
  obtain ⟨flip, hflip_dec⟩ := cm1_thm03_sheet_monotonicity_sign hYsub_inj hr₀ hr_lt hN_in mg₀ hΨ₀_inj
  let θ_sh : ℝ := α₀ + Real.pi
  let L : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
    (T.trans (cm1HorizontalRotationCLE (-θ_sh))).trans (cm1SignedVerticalCLE flip)
  have hL_orth : ∀ a b, L a ⬝ᵥ L b = a ⬝ᵥ b := fun a b => by
    simp only [L, ContinuousLinearEquiv.trans_apply]
    rw [cm1SignedVerticalCLE_orthogonal, cm1HorizontalRotationCLE_orthogonal, mg₀.orthogonal]
  let o : Fin 3 → ℝ := -L (Y p)
  let Y' : M → Fin 3 → ℝ := fun q => o + L (Y q)
  have hY'_eq : ∀ q : M, Y' q = L (Y q - Y p) := fun q => by
    simp only [Y', o, map_sub]; abel
  have hY'_p : Y' p = 0 := by rw [hY'_eq, sub_self, map_zero]
  have hpres := cm1_orthogonal_affine_preserves_minimal_surface embedded regular minimal L hL_orth o
  obtain ⟨hemb', hreg', hmin', hdist', htrans'⟩ := hpres
  have hκ' : ∀ q : M, surfaceCurvatureScale Y' q = surfaceCurvatureScale Y q :=
    cm1_thm03_curvatureScale_orthogonal_affine L hL_orth o
  have hoLp : o + L (Y p) = 0 := hY'_p
  have hX0 : coordinateToEuclidean (o + L (Y p)) = (0 : 𝔼) := by rw [hoLp]; exact map_zero _
  have hU_maps' : MapsTo (coordinateToEuclidean ∘ Y') U (ball (0 : 𝔼) R₀) := by
    intro q hq
    rw [mem_ball, ← hX0]
    change dist (coordinateToEuclidean (o + L (Y q))) (coordinateToEuclidean (o + L (Y p))) < R₀
    rw [hdist']
    exact mem_ball.mp (hU_maps hq)
  have hU_fr' : ∀ q ∈ frontier U, coordinateToEuclidean (Y' q) ∈ sphere (0 : 𝔼) R₀ := by
    intro q hq
    rw [mem_sphere, ← hX0]
    change dist (coordinateToEuclidean (o + L (Y q))) (coordinateToEuclidean (o + L (Y p))) = R₀
    rw [hdist']
    exact mem_sphere.mp (hU_fr q hq)
  have hU_trans' : ∀ q : M, dist (coordinateToEuclidean (Y' q)) (0 : 𝔼) = R₀ →
      ∃ a : M, q ∈ (chartAt ℂ a).source ∧ ∃ v : ℂ,
        ⟪coordinateToEuclidean (fderiv ℝ (Y' ∘ (chartAt ℂ a).symm) ((chartAt ℂ a) q) v),
          -coordinateToEuclidean (Y' q)⟫ ≠ 0 := by
    intro q hq
    rw [← hX0] at hq
    obtain ⟨a, ha, v, hv⟩ := htrans' (Y p) R₀ hU_trans q hq
    refine ⟨a, ha, v, ?_⟩
    rwa [hX0, zero_sub] at hv
  let c : ℂ := (θ_sh : ℂ) * I
  let Ψ_g : ℂ → M := fun w => Ψ₀ (w + c)
  let u_g : ℂ → ℝ := fun w => cm1SignVal flip * u₀ (w + c)
  have hshift_mem : ∀ w ∈ almostFlatLogRegion r₀ r_init (-Real.pi) N_in,
      w + c ∈ almostFlatLogRegion r₀ r_init α₀ N_in := by
    intro w hw
    have hre : (w + c).re = w.re := by simp [c]
    have him : (w + c).im = w.im + θ_sh := by simp [c]
    refine ⟨by rw [hre]; exact hw.1, by rw [hre]; exact hw.2.1,
      by rw [him]; dsimp only [θ_sh]; linarith only [hw.2.2.1],
      by rw [him]; dsimp only [θ_sh]; linarith only [hw.2.2.2]⟩
  have hmg_g : AlmostFlatMultigraph Y' (surfaceCurvatureScale Y')
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_g u_g r₀ r_init (-Real.pi) N_in ε_in :=
    { orthogonal := fun _ _ => rfl
      continuous := mg₀.continuous.comp (continuousOn_id.add continuousOn_const) hshift_mem
      graph := fun w hw => by
        change Y' (Ψ₀ (w + c)) = logarithmicGraph u_g w
        rw [hY'_eq]
        change cm1SignedVerticalCLE flip
            (cm1HorizontalRotationCLE (-θ_sh) (T (Y (Ψ₀ (w + c)) - Y p))) =
          logarithmicGraph u_g w
        rw [mg₀.graph _ (hshift_mem w hw)]
        exact cm1_logarithmicGraph_rotate_flip u₀ θ_sh flip w
      smooth := fun w hw =>
        contDiffAt_const.mul ((mg₀.smooth _ (hshift_mem w hw)).comp w
          (contDiffAt_id.add contDiffAt_const))
      minimal := fun w hw => cm1_logarithmicGraph_minimal_shift_flip (mg₀.minimal _ (hshift_mem w hw))
      gradient := fun w hw => by
        have hfd : fderiv ℝ u_g w = cm1SignVal flip • fderiv ℝ u₀ (w + c) := by
          have hd : DifferentiableAt ℝ (fun z => u₀ (z + c)) w :=
            ((mg₀.smooth _ (hshift_mem w hw)).differentiableAt (by simp)).comp w
              (differentiableAt_id.add (differentiableAt_const c))
          rw [show u_g = fun z => cm1SignVal flip * u₀ (z + c) from rfl,
            fderiv_const_mul hd, fderiv_comp_add_right (𝕜 := ℝ) c]
        rw [hfd]
        have h1 : (cm1SignVal flip • fderiv ℝ u₀ (w + c)) 1 ^ 2 +
            (cm1SignVal flip • fderiv ℝ u₀ (w + c)) I ^ 2 =
            cm1SignVal flip ^ 2 * (fderiv ℝ u₀ (w + c) 1 ^ 2 + fderiv ℝ u₀ (w + c) I ^ 2) := by
          simp only [_root_.smul_apply, smul_eq_mul]; ring
        rw [h1, cm1SignVal_sq, one_mul]
        have hg := mg₀.gradient _ (hshift_mem w hw)
        have hre : (w + c).re = w.re := by simp [c]
        rwa [hre] at hg
      curvature := fun w hw => by
        rw [hκ']
        have hc := mg₀.curvature _ (hshift_mem w hw)
        have hre : (w + c).re = w.re := by simp [c]
        rwa [hre] at hc }
  have hΨg_U : ∀ w ∈ almostFlatLogRegion r₀ r_init (-Real.pi) N_in, Ψ_g w ∈ U :=
    fun w hw => hΨ₀_U _ (hshift_mem w hw)
  have hΨg_inj : InjOn Ψ_g (almostFlatLogRegion r₀ r_init (-Real.pi) N_in) := fun w₁ hw₁ w₂ hw₂ h =>
    add_right_cancel (hΨ₀_inj (hshift_mem w₁ hw₁) (hshift_mem w₂ hw₂) h)
  have hdec_g : ∀ w ∈ almostFlatLogRegion r₀ r_init (-Real.pi) N_in,
      w + logarithmicGraphStep ∈ almostFlatLogRegion r₀ r_init (-Real.pi) N_in →
      u_g (w + logarithmicGraphStep) < u_g w := by
    intro w hw hw'
    have heq : (w + logarithmicGraphStep) + c = (w + c) + logarithmicGraphStep := by ring
    dsimp only [u_g]
    rw [heq]
    exact hflip_dec (w + c) (hshift_mem w hw) (by rw [← heq]; exact hshift_mem _ hw')
  have hht_g : ∀ w ∈ almostFlatLogRegion r₀ r_init (-Real.pi) N_in,
      |u_g w| ≤ B₀ + ε_in * (r_init + 2 * Real.pi * (N_in : ℝ) * r_init) := by
    obtain ⟨w₀, hw₀, hB₀⟩ := hanchor
    have hw₀' : w₀ - c ∈ almostFlatLogRegion r₀ r_init (-Real.pi) N_in := by
      have hre : (w₀ - c).re = w₀.re := by simp [c]
      have him : (w₀ - c).im = w₀.im - θ_sh := by simp [c]
      refine ⟨by rw [hre]; exact hw₀.1, by rw [hre]; exact hw₀.2.1,
        by rw [him]; dsimp only [θ_sh]; linarith only [hw₀.2.2.1],
        by rw [him]; dsimp only [θ_sh]; linarith only [hw₀.2.2.2]⟩
    have hB₀' : |u_g (w₀ - c)| ≤ B₀ := by
      dsimp only [u_g]
      rw [sub_add_cancel, abs_mul]
      have habs : |cm1SignVal flip| = 1 := by cases flip <;> simp [cm1SignVal]
      rwa [habs, one_mul]
    exact cm1_thm03_multigraph_height_bound hr₀ hr_lt hε_in hmg_g hw₀' hB₀'
  refine ⟨Y', Ψ_g, u_g, hemb', hreg', hmin', hY'_p, hU_maps', hU_fr', hU_trans',
    hmg_g, hΨg_U, hΨg_inj, hdec_g, hht_g, ?_⟩
  -- Pullback of any normalized extension `(Ψ_ext, u_ext, α_ext)` back to `(Y - Y p, T)`.
  intro r_ext_in r_ext_out α_ext N_out ε_out Ψ_ext u_ext hα_lo hα_hi hmg_ext hΨext_U hΨext_inj hov
  let α : ℝ := α_ext + θ_sh
  let Ψ : ℂ → M := fun w => Ψ_ext (w - c)
  let u : ℂ → ℝ := fun w => cm1SignVal flip * u_ext (w - c)
  have hsub_mem : ∀ r1 r2 w, w ∈ almostFlatLogRegion r1 r2 α N_out →
      w - c ∈ almostFlatLogRegion r1 r2 α_ext N_out := by
    intro r1 r2 w hw
    have hre : (w - c).re = w.re := by simp [c]
    have him : (w - c).im = w.im - θ_sh := by simp [c]
    refine ⟨by rw [hre]; exact hw.1, by rw [hre]; exact hw.2.1,
      by rw [him]; dsimp only [α] at hw; linarith only [hw.2.2.1],
      by rw [him]; dsimp only [α] at hw; linarith only [hw.2.2.2]⟩
  have hsub_eq : ∀ w : ℂ, w - c = w + ((-θ_sh : ℝ) : ℂ) * I := fun w => by
    simp only [c, Complex.ofReal_neg, neg_mul, sub_eq_add_neg]
  have hT_of_Y' : ∀ q : M,
      T (Y q - Y p) = cm1HorizontalRotationCLE θ_sh (cm1SignedVerticalCLE flip (Y' q)) := by
    intro q
    rw [hY'_eq q]
    simp only [L, ContinuousLinearEquiv.trans_apply]
    have hflip_inv : ∀ v, cm1SignedVerticalCLE flip (cm1SignedVerticalCLE flip v) = v := by
      intro v; cases flip
      · rfl
      · exact cm1VerticalFlipCLE.left_inv v
    rw [hflip_inv]
    have hrot_inv : ∀ v, cm1HorizontalRotationCLE θ_sh (cm1HorizontalRotationCLE (-θ_sh) v) = v := by
      intro v
      ext i; fin_cases i
      · change Real.cos θ_sh * (Real.cos (-θ_sh) * v 0 - Real.sin (-θ_sh) * v 1) -
            Real.sin θ_sh * (Real.sin (-θ_sh) * v 0 + Real.cos (-θ_sh) * v 1) = v 0
        rw [Real.cos_neg, Real.sin_neg]
        linear_combination v 0 * Real.cos_sq_add_sin_sq θ_sh
      · change Real.sin θ_sh * (Real.cos (-θ_sh) * v 0 - Real.sin (-θ_sh) * v 1) +
            Real.cos θ_sh * (Real.sin (-θ_sh) * v 0 + Real.cos (-θ_sh) * v 1) = v 1
        rw [Real.cos_neg, Real.sin_neg]
        linear_combination v 1 * Real.cos_sq_add_sin_sq θ_sh
      · rfl
    exact (hrot_inv _).symm
  have hcomm_rot_flip : ∀ v,
      cm1HorizontalRotationCLE θ_sh (cm1SignedVerticalCLE flip v) =
      cm1SignedVerticalCLE flip (cm1HorizontalRotationCLE θ_sh v) := by
    intro v; cases flip
    · rfl
    · ext i; fin_cases i <;> rfl
  refine ⟨Ψ, u, α, by dsimp only [α, θ_sh]; linarith only [hα_lo],
    by dsimp only [α, θ_sh]; linarith only [hα_hi], ?_, ?_, ?_, ?_⟩
  · exact
      { orthogonal := mg₀.orthogonal
        continuous := hmg_ext.continuous.comp (continuousOn_id.sub continuousOn_const)
          (fun w hw => hsub_mem r_ext_in r_ext_out w hw)
        graph := fun w hw => by
          rw [hT_of_Y', hcomm_rot_flip]
          dsimp only [Ψ]
          have hg := hmg_ext.graph (w - c) (hsub_mem r_ext_in r_ext_out w hw)
          have hg' : Y' (Ψ_ext (w - c)) = logarithmicGraph u_ext (w - c) := hg
          rw [hg', hsub_eq w]
          have hlg := cm1_logarithmicGraph_rotate_flip u_ext (-θ_sh) flip w
          rw [neg_neg] at hlg
          rw [hlg]
          have hu_eq : (fun z => cm1SignVal flip * u_ext (z + ((-θ_sh : ℝ) : ℂ) * I)) = u := by
            funext z; dsimp only [u]; rw [hsub_eq z]
          rw [hu_eq]
        smooth := fun w hw =>
          contDiffAt_const.mul ((hmg_ext.smooth _ (hsub_mem r_ext_in r_ext_out w hw)).comp w
            (contDiffAt_id.sub contDiffAt_const))
        minimal := fun w hw => by
          have hu_eq : u = fun z => cm1SignVal flip * u_ext (z + ((-θ_sh : ℝ) : ℂ) * I) := by
            funext z; dsimp only [u]; rw [hsub_eq z]
          rw [hu_eq]
          have hm := hmg_ext.minimal _ (hsub_mem r_ext_in r_ext_out w hw)
          rw [hsub_eq w] at hm
          exact cm1_logarithmicGraph_minimal_shift_flip hm
        gradient := fun w hw => by
          have hfd : fderiv ℝ u w = cm1SignVal flip • fderiv ℝ u_ext (w - c) := by
            have hfun : u = fun z => cm1SignVal flip * u_ext (z + (-c)) := by
              funext z; simp only [u, sub_eq_add_neg]
            have hd0 : DifferentiableAt ℝ u_ext (w + (-c)) := by
              rw [← sub_eq_add_neg]
              exact (hmg_ext.smooth _ (hsub_mem r_ext_in r_ext_out w hw)).differentiableAt (by simp)
            have hd : DifferentiableAt ℝ (fun z => u_ext (z + (-c))) w :=
              hd0.comp w (differentiableAt_id.add (differentiableAt_const (-c)))
            rw [hfun, fderiv_const_mul hd, fderiv_comp_add_right (𝕜 := ℝ) (-c), ← sub_eq_add_neg]
          rw [hfd]
          have h1 : (cm1SignVal flip • fderiv ℝ u_ext (w - c)) 1 ^ 2 +
              (cm1SignVal flip • fderiv ℝ u_ext (w - c)) I ^ 2 =
              cm1SignVal flip ^ 2 * (fderiv ℝ u_ext (w - c) 1 ^ 2 + fderiv ℝ u_ext (w - c) I ^ 2) := by
            simp only [_root_.smul_apply, smul_eq_mul]; ring
          rw [h1, cm1SignVal_sq, one_mul]
          have hg := hmg_ext.gradient _ (hsub_mem r_ext_in r_ext_out w hw)
          have hre : (w - c).re = w.re := by simp [c]
          rwa [hre] at hg
        curvature := fun w hw => by
          have hc := hmg_ext.curvature _ (hsub_mem r_ext_in r_ext_out w hw)
          rw [hκ'] at hc
          have hre : (w - c).re = w.re := by simp [c]
          rwa [hre] at hc }
  · exact fun w hw => hΨext_U _ (hsub_mem r_ext_in r_ext_out w hw)
  · intro w₁ hw₁ w₂ hw₂ h
    exact sub_left_inj.mp (hΨext_inj (hsub_mem r_ext_in r_ext_out w₁ hw₁)
      (hsub_mem r_ext_in r_ext_out w₂ hw₂) h)
  · intro w hw
    obtain ⟨hΨ_ov, hu_ov⟩ := hov (w - c) (hsub_mem r_ext_in r_init w hw)
    refine ⟨?_, ?_⟩
    · dsimp only [Ψ]; rw [hΨ_ov]; dsimp only [Ψ_g]; rw [sub_add_cancel]
    · dsimp only [u]; rw [hu_ov]; dsimp only [u_g]; rw [sub_add_cancel, ← mul_assoc,
        cm1SignVal_mul_self, one_mul]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm1_chartGaussianCurvature_orthogonal_affine
#print axioms TwoAxisHelicoid.cm1_thm03_curvatureScale_orthogonal_affine
#print axioms TwoAxisHelicoid.cm1_thm03_multigraph_height_bound
#print axioms TwoAxisHelicoid.cm1_thm03_sheet_monotonicity_sign
#print axioms TwoAxisHelicoid.cm1_thm03_normalize_and_pullback
