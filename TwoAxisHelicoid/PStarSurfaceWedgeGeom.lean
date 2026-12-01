import TwoAxisHelicoid.PStarSurfaceWedgeRays
import TwoAxisHelicoid.PStarSurfaceSC
import TwoAxisHelicoid.PStarSurfacePolarWedge
import TwoAxisHelicoid.PStarSurfaceLogGraph

/-!
# Surface Bridge Module 3B-3B2: Wedge Open Containment & Helpers

Given the two radial minimizing geodesics `(γ₁, γ₂)` and open polar wedge `(θ₁, θ₂)` from
`pstar_surface_two_radial_rays`, proves:
* `pstar_rect_const_integral` and `pstar_smoothTrans_affine_deriv_le` (reused by `PStarSurfaceWedgeChi`),
* `pstar_surface_wedge_open_containment`: clopen containment
  `U_w := W_{2 t} ∩ {r_in < d < 2 t} ⊆ U_good := oh.SigmaMinus ∪ P₁_bot ∪ P₁_top ∪ P₂_bot ∪ P₂_top`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
section PStarSurfaceWedgeGeom

open Set Function Bundle Manifold Complex Filter Metric MeasureTheory Topology Matrix
  InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
  DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis
open scoped Manifold ContDiff Topology ENNReal Matrix RealInnerProductSpace

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-! ## 1. Shared Helpers: Planar Rectangle Integral & Smooth-Transition Derivative Bound -/

theorem pstar_rect_const_integral {x₁ x₂ θ₁ θ₂ c : ℝ} (hx : x₁ ≤ x₂) (hθ : θ₁ ≤ θ₂) :
    ∫ _z in {w : ℂ | x₁ < w.re ∧ w.re < x₂ ∧ θ₁ < w.im ∧ w.im < θ₂}, c =
      c * ((x₂ - x₁) * (θ₂ - θ₁)) := by
  have hmp := Complex.volume_preserving_equiv_real_prod
  have hpre : {w : ℂ | x₁ < w.re ∧ w.re < x₂ ∧ θ₁ < w.im ∧ w.im < θ₂} =
      Complex.measurableEquivRealProd ⁻¹' (Ioo x₁ x₂ ×ˢ Ioo θ₁ θ₂) := by
    ext z; simp [Complex.measurableEquivRealProd, mem_prod, mem_Ioo, and_assoc]
  rw [hpre, setIntegral_const, smul_eq_mul, MeasureTheory.Measure.real_def,
    hmp.measure_preimage (MeasurableSet.prod measurableSet_Ioo measurableSet_Ioo).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hx),
    ENNReal.toReal_ofReal (sub_nonneg.mpr hθ)]
  ring

theorem pstar_smoothTrans_affine_deriv_le (a b δ x : ℝ) (hδ : 0 < δ) :
    |deriv (fun y => Real.smoothTransition ((y - a) / δ)) x| ≤ pstarSmoothTransBound / δ ∧
    |deriv (fun y => Real.smoothTransition ((b - y) / δ)) x| ≤ pstarSmoothTransBound / δ := by
  constructor
  · have ha : HasDerivAt (fun y => (y - a) / δ) (δ⁻¹) x := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id x).sub_const a).div_const δ
    have ht := ((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable (by simp) ((x - a) / δ)).hasDerivAt
    have hcomp := ht.comp x ha
    rw [show (fun y => Real.smoothTransition ((y - a) / δ)) = Real.smoothTransition ∘ fun y => (y - a) / δ from rfl,
      hcomp.deriv, abs_mul, abs_of_pos (inv_pos.mpr hδ), ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (pstar_abs_deriv_smoothTransition_le _) hδ.le
  · have ha : HasDerivAt (fun y => (b - y) / δ) (-δ⁻¹) x := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id x).const_sub b).div_const δ
    have ht := ((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable (by simp) ((b - x) / δ)).hasDerivAt
    have hcomp := ht.comp x ha
    rw [show (fun y => Real.smoothTransition ((b - y) / δ)) = Real.smoothTransition ∘ fun y => (b - y) / δ from rfl,
      hcomp.deriv, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hδ), ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (pstar_abs_deriv_smoothTransition_le _) hδ.le

/-! ## 2. Geometry & Topology Helpers -/

theorem pstar_open_rect (a b c₁ c₂ : ℝ) :
    IsOpen {w : ℂ | a < w.re ∧ w.re < b ∧ c₁ < w.im ∧ w.im < c₂} :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt Complex.continuous_re continuous_const).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im continuous_const)))

theorem pstar_convex_rect (a b c₁ c₂ : ℝ) :
    Convex ℝ {w : ℂ | a < w.re ∧ w.re < b ∧ c₁ < w.im ∧ w.im < c₂} := by
  intro z₁ hz₁ z₂ hz₂ t₁ t₂ ht₁ ht₂ hsum
  simp only [Set.mem_ofPred_eq] at hz₁ hz₂ ⊢
  simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  have hlt : ∀ {p₁ p₂ c : ℝ}, c < p₁ → c < p₂ → c < t₁ * p₁ + t₂ * p₂ := fun {p₁ p₂ c} hp₁ hp₂ => by
    rcases eq_or_lt_of_le ht₁ with rfl | h1
    · have h2 : t₂ = 1 := by linarith only [hsum]
      rw [h2]; linarith only [hp₂]
    · have h3 := mul_lt_mul_of_pos_left hp₁ h1
      have h4 := mul_le_mul_of_nonneg_left hp₂.le ht₂
      have h5 : (t₁ + t₂) * c = c := by rw [hsum, one_mul]
      linarith only [h3, h4, h5]
  have hgt : ∀ {p₁ p₂ c : ℝ}, p₁ < c → p₂ < c → t₁ * p₁ + t₂ * p₂ < c := fun {p₁ p₂ c} hp₁ hp₂ => by
    rcases eq_or_lt_of_le ht₁ with rfl | h1
    · have h2 : t₂ = 1 := by linarith only [hsum]
      rw [h2]; linarith only [hp₂]
    · have h3 := mul_lt_mul_of_pos_left hp₁ h1
      have h4 := mul_le_mul_of_nonneg_left hp₂.le ht₂
      have h5 : (t₁ + t₂) * c = c := by rw [hsum, one_mul]
      linarith only [h3, h4, h5]
  exact ⟨hlt hz₁.1 hz₂.1, hgt hz₁.2.1 hz₂.2.1, hlt hz₁.2.2.1 hz₂.2.2.1, hgt hz₁.2.2.2 hz₂.2.2.2⟩

theorem pstar_complex_closedRect_compact (a b c₁ c₂ : ℝ) :
    IsCompact {w : ℂ | a ≤ w.re ∧ w.re ≤ b ∧ c₁ ≤ w.im ∧ w.im ≤ c₂} := by
  have hpre : {w : ℂ | a ≤ w.re ∧ w.re ≤ b ∧ c₁ ≤ w.im ∧ w.im ≤ c₂} =
      Complex.equivRealProdCLM.symm '' (Icc a b ×ˢ Icc c₁ c₂) := by
    ext z; constructor
    · intro hz; exact ⟨(z.re, z.im), ⟨⟨hz.1, hz.2.1⟩, ⟨hz.2.2.1, hz.2.2.2⟩⟩,
        Complex.equivRealProdCLM.symm_apply_apply z⟩
    · rintro ⟨⟨x, y₀⟩, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl⟩
      have hre : (Complex.equivRealProdCLM.symm (x, y₀)).re = x := rfl
      have him : (Complex.equivRealProdCLM.symm (x, y₀)).im = y₀ := rfl
      exact ⟨hre ▸ h1, hre ▸ h2, him ▸ h3, him ▸ h4⟩
  rw [hpre]; exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous

theorem pstar_open_half_strips {φ : ℝ → ℝ} {a b lo hi : ℝ} (hφc : ContinuousOn φ (Icc a b)) :
    IsOpen {w : ℂ | a < w.re ∧ w.re < b ∧ lo < w.im ∧ w.im < φ w.re} ∧
    IsOpen {w : ℂ | a < w.re ∧ w.re < b ∧ φ w.re < w.im ∧ w.im < hi} := by
  constructor
  · rw [Metric.isOpen_iff]; rintro w ⟨h1, h2, h3, h4⟩
    have hcont_at : ContinuousAt (fun z : ℂ => φ z.re - z.im) w :=
      ((hφc w.re ⟨h1.le, h2.le⟩).continuousAt (Icc_mem_nhds h1 h2)).comp Complex.continuous_re.continuousAt
        |>.sub Complex.continuous_im.continuousAt
    obtain ⟨δ, hδ0, hδ⟩ := Metric.eventually_nhds_iff.mp
      (hcont_at.eventually (isOpen_Ioi.mem_nhds (show (0 : ℝ) < φ w.re - w.im by linarith only [h4])))
    let δ' := min δ (min (w.re - a) (min (b - w.re) (w.im - lo)))
    refine ⟨δ', lt_min hδ0 (lt_min (by linarith only [h1]) (lt_min (by linarith only [h2]) (by linarith only [h3]))), fun z hz => ?_⟩
    have hre_d : |z.re - w.re| < δ' := (Complex.abs_re_le_norm (z - w)).trans_lt (mem_ball_iff_norm.mp hz)
    have him_d : |z.im - w.im| < δ' := (Complex.abs_im_le_norm (z - w)).trans_lt (mem_ball_iff_norm.mp hz)
    have hlt := hδ ((mem_ball.mp hz).trans_le (min_le_left _ _))
    have hd1 : δ' ≤ w.re - a := (min_le_right _ _).trans (min_le_left _ _)
    have hd2 : δ' ≤ b - w.re := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hd3 : δ' ≤ w.im - lo := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    exact ⟨by linarith only [(abs_lt.mp hre_d).1, hd1], by linarith only [(abs_lt.mp hre_d).2, hd2],
      by linarith only [(abs_lt.mp him_d).1, hd3], by linarith only [hlt]⟩
  · rw [Metric.isOpen_iff]; rintro w ⟨h1, h2, h3, h4⟩
    have hcont_at : ContinuousAt (fun z : ℂ => z.im - φ z.re) w :=
      Complex.continuous_im.continuousAt.sub
        (((hφc w.re ⟨h1.le, h2.le⟩).continuousAt (Icc_mem_nhds h1 h2)).comp Complex.continuous_re.continuousAt)
    obtain ⟨δ, hδ0, hδ⟩ := Metric.eventually_nhds_iff.mp
      (hcont_at.eventually (isOpen_Ioi.mem_nhds (show (0 : ℝ) < w.im - φ w.re by linarith only [h3])))
    let δ' := min δ (min (w.re - a) (min (b - w.re) (hi - w.im)))
    refine ⟨δ', lt_min hδ0 (lt_min (by linarith only [h1]) (lt_min (by linarith only [h2]) (by linarith only [h4]))), fun z hz => ?_⟩
    have hre_d : |z.re - w.re| < δ' := (Complex.abs_re_le_norm (z - w)).trans_lt (mem_ball_iff_norm.mp hz)
    have him_d : |z.im - w.im| < δ' := (Complex.abs_im_le_norm (z - w)).trans_lt (mem_ball_iff_norm.mp hz)
    have hlt := hδ ((mem_ball.mp hz).trans_le (min_le_left _ _))
    have hd1 : δ' ≤ w.re - a := (min_le_right _ _).trans (min_le_left _ _)
    have hd2 : δ' ≤ b - w.re := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hd3 : δ' ≤ hi - w.im := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    exact ⟨by linarith only [(abs_lt.mp hre_d).1, hd1], by linarith only [(abs_lt.mp hre_d).2, hd2],
      by linarith only [hlt], by linarith only [(abs_lt.mp him_d).2, hd3]⟩

theorem pstar_compact_half_strips {φ : ℝ → ℝ} {a b lo hi : ℝ}
    (hφc : ContinuousOn φ (Icc a b))
    (hφ_bd : ∀ x ∈ Icc a b, lo ≤ φ x ∧ φ x ≤ hi) :
    IsCompact {w : ℂ | a ≤ w.re ∧ w.re ≤ b ∧ lo ≤ w.im ∧ w.im ≤ φ w.re} ∧
    IsCompact {w : ℂ | a ≤ w.re ∧ w.re ≤ b ∧ φ w.re ≤ w.im ∧ w.im ≤ hi} := by
  have hR := pstar_complex_closedRect_compact a b lo hi
  constructor
  · have hsub : {w : ℂ | a ≤ w.re ∧ w.re ≤ b ∧ lo ≤ w.im ∧ w.im ≤ φ w.re} ⊆
        {w : ℂ | a ≤ w.re ∧ w.re ≤ b ∧ lo ≤ w.im ∧ w.im ≤ hi} :=
      fun w hw => ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.trans (hφ_bd w.re ⟨hw.1, hw.2.1⟩).2⟩
    refine hR.of_isClosed_subset ?_ hsub
    rw [← closure_subset_iff_isClosed]; intro z hz
    have hzR := closure_minimal hsub hR.isClosed hz
    refine ⟨hzR.1, hzR.2.1, hzR.2.2.1, ?_⟩
    by_contra hgt; push Not at hgt
    have hfc : ContinuousWithinAt (fun w : ℂ => w.im - φ w.re) {w : ℂ | a ≤ w.re ∧ w.re ≤ b} z :=
      Complex.continuous_im.continuousWithinAt.sub
        ((hφc z.re ⟨hzR.1, hzR.2.1⟩).comp Complex.continuous_re.continuousWithinAt fun _ hw => hw)
    obtain ⟨δ, hδ0, hδ⟩ := Metric.mem_nhdsWithin_iff.mp (hfc.preimage_mem_nhdsWithin (isOpen_Ioi.mem_nhds (sub_pos.mpr hgt)))
    obtain ⟨w, hwK, hwB⟩ := Metric.mem_closure_iff.mp hz δ hδ0
    have hw_gt : 0 < w.im - φ w.re := hδ ⟨by rw [mem_ball, dist_comm]; exact hwB, ⟨hwK.1, hwK.2.1⟩⟩
    linarith only [hw_gt, hwK.2.2.2]
  · have hsub : {w : ℂ | a ≤ w.re ∧ w.re ≤ b ∧ φ w.re ≤ w.im ∧ w.im ≤ hi} ⊆
        {w : ℂ | a ≤ w.re ∧ w.re ≤ b ∧ lo ≤ w.im ∧ w.im ≤ hi} :=
      fun w hw => ⟨hw.1, hw.2.1, (hφ_bd w.re ⟨hw.1, hw.2.1⟩).1.trans hw.2.2.1, hw.2.2.2⟩
    refine hR.of_isClosed_subset ?_ hsub
    rw [← closure_subset_iff_isClosed]; intro z hz
    have hzR := closure_minimal hsub hR.isClosed hz
    refine ⟨hzR.1, hzR.2.1, ?_, hzR.2.2.2⟩
    by_contra hgt; push Not at hgt
    have hfc : ContinuousWithinAt (fun w : ℂ => φ w.re - w.im) {w : ℂ | a ≤ w.re ∧ w.re ≤ b} z :=
      ((hφc z.re ⟨hzR.1, hzR.2.1⟩).comp Complex.continuous_re.continuousWithinAt fun _ hw => hw).sub
        Complex.continuous_im.continuousWithinAt
    obtain ⟨δ, hδ0, hδ⟩ := Metric.mem_nhdsWithin_iff.mp (hfc.preimage_mem_nhdsWithin (isOpen_Ioi.mem_nhds (sub_pos.mpr hgt)))
    obtain ⟨w, hwK, hwB⟩ := Metric.mem_closure_iff.mp hz δ hδ0
    have hw_gt : 0 < φ w.re - w.im := hδ ⟨by rw [mem_ball, dist_comm]; exact hwB, ⟨hwK.1, hwK.2.1⟩⟩
    linarith only [hw_gt, hwK.2.2.1]

theorem pstar_wedge_buffer_dichotomy
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀)
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₂ C₃ : ℝ}
    (g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃)
    (oh : ThinSlabOtherHalfData d g)
    (hs : 0 < s) (hε1000 : ε ≤ 1 / 1000) (hC₂ : 8 ≤ C₂)
    (hRloc : 100 * C₂ * s < R_loc)
    {Ψ' : ℂ → M} {u' : ℂ → ℝ} {T' : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} {α_b : ℝ}
    (horth : ∀ a b, T' a ⬝ᵥ T' b = a ⬝ᵥ b)
    (hcont : ContinuousOn Ψ' (almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) α_b 1))
    (hopen : IsOpen (Ψ' '' almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) α_b 1))
    (hgr : ∀ z ∈ almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) α_b 1,
      T' (Y (Ψ' z) - Y y) = logarithmicGraph u' z)
    (hub : ∀ z ∈ almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) α_b 1,
      |u' z| ≤ 3 * s + ε * Real.exp z.re)
    (hdisj_in : Disjoint (Ψ' '' almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) α_b 1)
      (g.Ψ '' almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (g.α + 2 * Real.pi) (N - 2) ∪
       oh.Ψ₂ '' almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) (oh.α₂ + 2 * Real.pi) (N - 4))) :
    let B := almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) α_b 1
    (∀ w ∈ B, Ψ' w ∈ oh.SigmaMinus) ∨ Disjoint (Ψ' '' B) oh.SigmaMinus := by
  intro B
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  have hRloc_pos : 0 < R_loc := by nlinarith only [hRloc, hC₂_pos, hs]
  have hB_conv : Convex ℝ B := pstar_convex_rect _ _ _ _
  have hB_rad : ∀ z ∈ B, 5 * s < dist (coordinateToEuclidean (Y (Ψ' z))) (coordinateToEuclidean (Y y)) ∧
      dist (coordinateToEuclidean (Y (Ψ' z))) (coordinateToEuclidean (Y y)) < R_loc / (5 * C₂) := by
    intro z hz
    have hr_lo : 5 * s < Real.exp z.re := by
      rw [← Real.exp_log (by positivity : 0 < 5 * s)]; exact Real.exp_lt_exp.mpr hz.1
    have hr_hi : Real.exp z.re < R_loc / (6 * C₂) := by
      rw [← Real.exp_log (by positivity : 0 < R_loc / (6 * C₂))]; exact Real.exp_lt_exp.mpr hz.2.1
    have hu_le : |u' z| ≤ (61 / 100 : ℝ) * Real.exp z.re := by
      have h1 := hub z hz; nlinarith only [h1, hr_lo, hε1000, Real.exp_pos z.re]
    rw [dist_eq_norm, ← map_sub, ← pstar_orth_norm_eq T' horth, hgr z hz]
    have hxy : (Complex.exp z).re ^ 2 + (Complex.exp z).im ^ 2 = Real.exp z.re ^ 2 := by
      have h1 : (Complex.exp z).re ^ 2 + (Complex.exp z).im ^ 2 = ‖Complex.exp z‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [h1, Complex.norm_exp]
    have hnsq : ‖coordinateToEuclidean (logarithmicGraph u' z)‖ ^ 2 = Real.exp z.re ^ 2 + (u' z) ^ 2 := by
      rw [coordinateToEuclidean_apply, EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_three, logarithmicGraph, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      linarith only [hxy]
    constructor
    · have hge : Real.exp z.re ≤ ‖coordinateToEuclidean (logarithmicGraph u' z)‖ :=
        (sq_le_sq₀ (Real.exp_pos _).le (norm_nonneg _)).mp (by nlinarith only [hnsq, sq_nonneg (u' z)])
      linarith only [hr_lo, hge]
    · have husq : (u' z) ^ 2 ≤ ((61 / 100 : ℝ) * Real.exp z.re) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu_le 2
      have hle : ‖coordinateToEuclidean (logarithmicGraph u' z)‖ ≤ (118 / 100 : ℝ) * Real.exp z.re :=
        (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (by nlinarith only [hnsq, husq, Real.exp_pos z.re])
      have hlt_f : (118 / 100 : ℝ) * (R_loc / (6 * C₂)) < R_loc / (5 * C₂) := by
        rw [show (118 / 100 : ℝ) * (R_loc / (6 * C₂)) = (118 / 600 : ℝ) * (R_loc / C₂) by ring,
          show R_loc / (5 * C₂) = (1 / 5 : ℝ) * (R_loc / C₂) by ring]
        exact mul_lt_mul_of_pos_right (by norm_num) (div_pos hRloc_pos hC₂_pos)
      nlinarith only [hle, hr_hi, hlt_f]
  have hdisj_core : Disjoint (Ψ' '' B) (closure (thinSlabExtrinsicBallComponent Y V y (4 * s))) := by
    rw [Set.disjoint_left]; rintro r ⟨z, hz, rfl⟩ hcl
    have hle4 : dist (coordinateToEuclidean (Y (Ψ' z))) (coordinateToEuclidean (Y y)) ≤ 4 * s := by
      have hsub : thinSlabExtrinsicBallComponent Y V y (4 * s) ⊆
          {p : M | dist (coordinateToEuclidean (Y p)) (coordinateToEuclidean (Y y)) ≤ 4 * s} :=
        fun p hp => (mem_ball.mp (connectedComponentIn_subset _ _ hp).2).le
      exact closure_minimal hsub
        (isClosed_le ((coordinateToEuclidean.continuous.comp d.closedEmbedding.continuous).dist continuous_const)
          continuous_const) hcl
    linarith only [(hB_rad z hz).1, hle4, hs]
  rcases pstar_surface_buffer_turn_dichotomy d oh (hB_conv.isPreconnected.image Ψ' hcont)
    (by rintro r ⟨z, hz, rfl⟩; exact (hB_rad z hz).2) hdisj_core
    (hdisj_in.closure_right hopen) with hsub | hdisj
  · exact Or.inl fun w hw => hsub ⟨w, hw, rfl⟩
  · exact Or.inr hdisj

theorem pstar_wedge_graph_dist_le_any
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (embedded : IsEmbedding Y) (smoothY : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (q : M) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q w⟫ = g.inner q v w)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (y₀ : M) {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} {Ψ : ℂ → M} {u : ℂ → ℝ}
    {ρ₁ ρ₂ α ε_g s R_anc R_hi θ₀ : ℝ} {N_t : ℕ}
    (horth : ∀ a b, T a ⬝ᵥ T b = a ⬝ᵥ b)
    (hsm : ∀ z ∈ almostFlatLogRegion ρ₁ ρ₂ α N_t, ContDiffAt ℝ ∞ u z)
    (hgr : ∀ z ∈ almostFlatLogRegion ρ₁ ρ₂ α N_t, T (Y (Ψ z) - Y y₀) = logarithmicGraph u z)
    (hgrad : ∀ z ∈ almostFlatLogRegion ρ₁ ρ₂ α N_t,
      fderiv ℝ u z 1 ^ 2 + fderiv ℝ u z I ^ 2 ≤ ε_g ^ 2 * Real.exp (2 * z.re))
    (hs : 0 < s) (hRanc : 0 ≤ R_anc) (hε0 : 0 ≤ ε_g) (hε1 : ε_g ≤ 1 / 1000)
    (hρ₁ : 0 < ρ₁) (hρ₁_lt : ρ₁ < s) (hs_lt : s < ρ₂) (hs_le_hi : s ≤ R_hi)
    (hθ₀_lo : α < θ₀) (hθ₀_hi : θ₀ < α + 2 * Real.pi * (N_t : ℝ))
    (hanchor0 : riemannianEDistOf g y₀ (Ψ ((Real.log s : ℂ) + (θ₀ : ℂ) * I)) ≤ ENNReal.ofReal (R_anc * s))
    {w : ℂ} (hw : w ∈ almostFlatLogRegion ρ₁ ρ₂ α N_t) (hw_hi : Real.exp w.re ≤ R_hi) :
    riemannianEDistOf g y₀ (Ψ w) ≤
      ENNReal.ofReal (R_anc * s + 4 * Real.pi * (N_t : ℝ) * s + 2 * R_hi) := by
  let U := almostFlatLogRegion ρ₁ ρ₂ α N_t
  have hU_open : IsOpen U := pstar_open_rect _ _ _ _
  have hslope : ∀ z ∈ U, ‖utsMgSlope u z‖ ≤ ε_g := fun z hz => by
    rw [uts_mg_slope_norm]
    have hgn : ‖utsMgGrad u z‖ ≤ ε_g * Real.exp z.re := by
      have hsq : ‖utsMgGrad u z‖ ^ 2 ≤ (ε_g * Real.exp z.re) ^ 2 := by
        rw [uts_mg_grad_norm_sq, mul_pow, ← Real.exp_nat_mul]
        simpa [show (2 : ℕ) * z.re = 2 * z.re by ring] using hgrad z hz
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    calc Real.exp (-z.re) * ‖utsMgGrad u z‖
        ≤ Real.exp (-z.re) * (ε_g * Real.exp z.re) := mul_le_mul_of_nonneg_left hgn (Real.exp_pos _).le
      _ = ε_g * (Real.exp (-z.re) * Real.exp z.re) := by ring
      _ = ε_g := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  set w₀ : ℂ := (Real.log s : ℂ) + (θ₀ : ℂ) * I
  set w₁ : ℂ := (Real.log s : ℂ) + (w.im : ℂ) * I
  have hseg1 : ∀ τ ∈ Icc (0 : ℝ) 1, w₀ + (τ : ℂ) * (w₁ - w₀) ∈ U := fun τ hτ => by
    have hre : (w₀ + (τ : ℂ) * (w₁ - w₀)).re = Real.log s := by simp [w₀, w₁]
    have him : (w₀ + (τ : ℂ) * (w₁ - w₀)).im = (1 - τ) * θ₀ + τ * w.im := by simp [w₀, w₁]; ring
    refine ⟨by rw [hre]; exact Real.log_lt_log hρ₁ hρ₁_lt, by rw [hre]; exact Real.log_lt_log hs hs_lt, ?_, ?_⟩
    · rw [him]; rcases eq_or_lt_of_le hτ.1 with rfl | h0
      · linarith only [hθ₀_lo]
      · have h1 := mul_le_mul_of_nonneg_left hθ₀_lo.le (by linarith only [hτ.2] : 0 ≤ 1 - τ)
        have h2 := mul_lt_mul_of_pos_left hw.2.2.1 h0; linarith only [h1, h2]
    · rw [him]; rcases eq_or_lt_of_le hτ.1 with rfl | h0
      · linarith only [hθ₀_hi]
      · have h1 := mul_le_mul_of_nonneg_left hθ₀_hi.le (by linarith only [hτ.2] : 0 ≤ 1 - τ)
        have h2 := mul_lt_mul_of_pos_left hw.2.2.2 h0; linarith only [h1, h2]
  have hd1 : riemannianEDistOf g (Ψ w₀) (Ψ w₁) ≤ ENNReal.ofReal (4 * Real.pi * (N_t : ℝ) * s) := by
    have h := (pstar_surface_log_graph_segment_dist g embedded smoothY isometric regular y₀ horth
      hU_open hsm hgr hε0 hseg1 (fun τ hτ => hslope _ (hseg1 τ hτ))).2
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    have hre0 : w₀.re = Real.log s := by simp [w₀]
    have hre1 : w₁.re = Real.log s := by simp [w₁]
    have hmax : max (Real.exp w₀.re) (Real.exp w₁.re) = s := by rw [hre0, hre1, max_self, Real.exp_log hs]
    have hnorm : ‖w₁ - w₀‖ ≤ 2 * Real.pi * (N_t : ℝ) := by
      have hdiff : w₁ - w₀ = ((w.im - θ₀ : ℝ) : ℂ) * I := by apply Complex.ext <;> simp [w₀, w₁]
      rw [hdiff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith only [hθ₀_lo, hθ₀_hi, hw.2.2.1, hw.2.2.2]
    rw [hmax]
    have h1 : (1 + ε_g) * s * ‖w₁ - w₀‖ ≤ (1 + 1 / 1000 : ℝ) * s * (2 * Real.pi * (N_t : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (by linarith only [hε1]) hs.le) hnorm (norm_nonneg _) (by positivity)
    have h2 : (0 : ℝ) ≤ Real.pi * (N_t : ℝ) * s := by positivity
    nlinarith only [h1, h2]
  have hd2 : riemannianEDistOf g (Ψ w₁) (Ψ w) ≤ ENNReal.ofReal (2 * R_hi) := by
    have hRhi_pos : 0 < R_hi := lt_of_lt_of_le hs hs_le_hi
    rcases le_total (Real.log s) w.re with hle | hle
    · have hseg : ∀ x ∈ Icc (Real.log s) w.re, (x : ℂ) + (w.im : ℂ) * I ∈ U := fun x hx =>
        ⟨by simp; exact (Real.log_lt_log hρ₁ hρ₁_lt).trans_le hx.1,
         by simp; exact hx.2.trans_lt hw.2.1, by simpa using hw.2.2.1, by simpa using hw.2.2.2⟩
      have h := (pstar_surface_log_graph_radial_dist g embedded smoothY isometric regular y₀ horth
        hU_open hsm hgr hle hε0 hseg (fun x hx => hslope _ (hseg x hx))).2
      have hwf : (w.re : ℂ) + (w.im : ℂ) * I = w := by apply Complex.ext <;> simp
      rw [hwf] at h
      exact h.trans (ENNReal.ofReal_le_ofReal (by
        rw [Real.exp_log hs]; nlinarith only [hw_hi, hε0, hε1, hs, hRhi_pos, Real.exp_pos w.re]))
    · have hseg : ∀ x ∈ Icc w.re (Real.log s), (x : ℂ) + (w.im : ℂ) * I ∈ U := fun x hx =>
        ⟨by simp; exact hw.1.trans_le hx.1,
         by simp; exact hx.2.trans_lt (Real.log_lt_log hs hs_lt), by simpa using hw.2.2.1, by simpa using hw.2.2.2⟩
      have h := (pstar_surface_log_graph_radial_dist g embedded smoothY isometric regular y₀ horth
        hU_open hsm hgr hle hε0 hseg (fun x hx => hslope _ (hseg x hx))).2
      have hwf : (w.re : ℂ) + (w.im : ℂ) * I = w := by apply Complex.ext <;> simp
      rw [hwf, riemannianEDistOf_comm] at h
      exact h.trans (ENNReal.ofReal_le_ofReal (by
        rw [Real.exp_log hs]; nlinarith only [hs_le_hi, hε0, hε1, Real.exp_pos w.re, hs]))
  refine ((riemannianEDistOf_triangle g y₀ (Ψ w₀) (Ψ w)).trans
    (add_le_add le_rfl (riemannianEDistOf_triangle g (Ψ w₀) (Ψ w₁) (Ψ w)))).trans ?_
  have hRhi_pos : 0 < R_hi := lt_of_lt_of_le hs hs_le_hi
  rw [show R_anc * s + 4 * Real.pi * (N_t : ℝ) * s + 2 * R_hi =
    R_anc * s + (4 * Real.pi * (N_t : ℝ) * s + 2 * R_hi) by ring,
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add hanchor0 (add_le_add hd1 hd2)

/-- Generic seam-closure lemma for either `g.Ψ '' inner₁` or `oh.Ψ₂ '' inner₂`. -/
theorem pstar_wedge_inner_seam_case
    {M V₀ : Type} [TopologicalSpace M] [T2Space M] [TopologicalSpace V₀] [T2Space V₀]
    {ιV : V₀ → M} {Sm E_in : Set M} (hSm_open : IsOpen Sm) (hE_open : IsOpen E_in)
    (hdisj_ESm : Disjoint E_in Sm)
    (hιV_cont : Continuous ιV) (hInd : IsInducing ιV)
    {Ψ' : ℂ → M} {a b a_buf b_buf α' : ℝ} {K_in : ℕ} {Ω' : Set ℂ}
    (hK_ge : (2 : ℝ) ≤ (K_in : ℝ))
    (ha_buf : a_buf < a) (hb_buf : b < b_buf)
    (hΩ'_sub_rect : ∀ w : ℂ, a ≤ w.re → w.re ≤ b → α' + 2 * Real.pi ≤ w.im →
      w.im ≤ α' + 2 * Real.pi * ((K_in + 1 : ℕ) : ℝ) → w ∈ Ω')
    (hΩ'_sub_buf : ∀ w : ℂ, a_buf < w.re → w.re < b_buf → α' < w.im →
      w.im < α' + 2 * Real.pi * ((K_in + 2 : ℕ) : ℝ) → w ∈ Ω')
    (hΨ'_cont : ContinuousOn Ψ' Ω')
    (hopen_img : ∀ W : Set ℂ, IsOpen W → W ⊆ Ω' → IsOpen (Ψ' '' W))
    (hinner_sub_E : ∀ w : ℂ, w ∈ Ω' → α' + 2 * Real.pi < w.im →
      w.im < α' + 2 * Real.pi * ((K_in + 1 : ℕ) : ℝ) → Ψ' w ∈ E_in)
    (hAnn : Set V₀) (hAnn_open : IsOpen hAnn)
    (hlift_in : ∀ w : ℂ, w ∈ Ω' → ∃ v : V₀, ιV v = Ψ' w)
    (hre_ann : ∀ (v : V₀), v ∈ hAnn → ∀ w ∈ Ω', ιV v = Ψ' w → a < w.re ∧ w.re < b)
    {P_b P_t : Prop}
    (hdich_b : P_b ∨ Disjoint (Ψ' '' {w : ℂ | a_buf < w.re ∧ w.re < b_buf ∧ α' < w.im ∧ w.im < α' + 2 * Real.pi}) Sm)
    (hdich_t : P_t ∨ Disjoint (Ψ' '' {w : ℂ | a_buf < w.re ∧ w.re < b_buf ∧
      α' + 2 * Real.pi * ((K_in + 1 : ℕ) : ℝ) < w.im ∧ w.im < α' + 2 * Real.pi * ((K_in + 2 : ℕ) : ℝ)}) Sm)
    {p : V₀} (hpAnn : p ∈ hAnn) (hp_clSm : ιV p ∈ closure Sm)
    (hp_cl_in : ιV p ∈ closure (Ψ' '' {w : ℂ | w ∈ Ω' ∧ α' + 2 * Real.pi < w.im ∧
      w.im < α' + 2 * Real.pi * ((K_in + 1 : ℕ) : ℝ)})) :
    ∃ w : ℂ, a < w.re ∧ w.re < b ∧ ιV p = Ψ' w ∧
      ((P_b ∧ w.im = α' + 2 * Real.pi) ∨ (P_t ∧ w.im = α' + 2 * Real.pi * ((K_in + 1 : ℕ) : ℝ))) := by
  have hpi := Real.pi_pos
  have hK1_eq : ((K_in + 1 : ℕ) : ℝ) = (K_in : ℝ) + 1 := by push_cast; ring
  have hK2_eq : ((K_in + 2 : ℕ) : ℝ) = (K_in : ℝ) + 2 := by push_cast; ring
  let K_r : Set ℂ := {w : ℂ | a ≤ w.re ∧ w.re ≤ b ∧ α' + 2 * Real.pi ≤ w.im ∧
    w.im ≤ α' + 2 * Real.pi * ((K_in + 1 : ℕ) : ℝ)}
  have hKr_sub : K_r ⊆ Ω' := fun w hw => hΩ'_sub_rect w hw.1 hw.2.1 hw.2.2.1 hw.2.2.2
  have hKr_closed : IsClosed (Ψ' '' K_r) :=
    ((pstar_complex_closedRect_compact _ _ _ _).image_of_continuousOn (hΨ'_cont.mono hKr_sub)).isClosed
  have hp_in_Kr : ιV p ∈ Ψ' '' K_r := by
    rw [← hKr_closed.closure_eq, _root_.mem_closure_iff]; intro O hOo hpO
    have hp_clV : p ∈ closure (ιV ⁻¹' (Ψ' '' {w : ℂ | w ∈ Ω' ∧ α' + 2 * Real.pi < w.im ∧
        w.im < α' + 2 * Real.pi * ((K_in + 1 : ℕ) : ℝ)})) := by
      rw [_root_.mem_closure_iff]; intro OV hOVo hpOV
      rw [hInd.isOpen_iff] at hOVo; obtain ⟨OM, hOMo, rfl⟩ := hOVo
      obtain ⟨m, hmOM, ⟨w, hw, rfl⟩⟩ := _root_.mem_closure_iff.mp hp_cl_in OM hOMo hpOV
      obtain ⟨v, hv_eq⟩ := hlift_in w hw.1
      exact ⟨v, by rw [mem_preimage, hv_eq]; exact hmOM, by rw [mem_preimage, hv_eq]; exact ⟨w, hw, rfl⟩⟩
    obtain ⟨v, ⟨hvO, hvAnn⟩, ⟨w, hw, hw_eq⟩⟩ :=
      _root_.mem_closure_iff.mp hp_clV _ ((hOo.preimage hιV_cont).inter hAnn_open) ⟨hpO, hpAnn⟩
    have hre := hre_ann v hvAnn w hw.1 hw_eq.symm
    exact ⟨ιV v, hvO, w, ⟨hre.1.le, hre.2.le, hw.2.1.le, hw.2.2.le⟩, hw_eq⟩
  obtain ⟨w, hwK, hw_eq⟩ := hp_in_Kr
  have hre := hre_ann p hpAnn w (hKr_sub hwK) hw_eq.symm
  have hw_not_in : ¬(α' + 2 * Real.pi < w.im ∧ w.im < α' + 2 * Real.pi * ((K_in + 1 : ℕ) : ℝ)) := by
    rintro ⟨h1, h2⟩
    exact Set.disjoint_left.mp (hdisj_ESm.closure_right hE_open)
      (hw_eq ▸ hinner_sub_E w (hKr_sub hwK) h1 h2) hp_clSm
  have hw_im_eq : w.im = α' + 2 * Real.pi ∨ w.im = α' + 2 * Real.pi * ((K_in + 1 : ℕ) : ℝ) := by
    rcases eq_or_lt_of_le hwK.2.2.1 with h1 | h1
    · exact Or.inl h1.symm
    · rcases eq_or_lt_of_le hwK.2.2.2 with h2 | h2
      · exact Or.inr h2
      · exact absurd ⟨h1, h2⟩ hw_not_in
  refine ⟨w, hre.1, hre.2, hw_eq.symm, ?_⟩
  rcases hw_im_eq with hbot | htop
  · refine Or.inl ⟨?_, hbot⟩
    rcases hdich_b with hP | hdisj
    · exact hP
    · exfalso
      let Bw : Set ℂ := {z : ℂ | a_buf < z.re ∧ z.re < b_buf ∧ α' < z.im ∧
        z.im < α' + 2 * Real.pi * ((K_in + 1 : ℕ) : ℝ)}
      have hBw_sub : Bw ⊆ Ω' := fun z hz => hΩ'_sub_buf z hz.1 hz.2.1 hz.2.2.1
        (by nlinarith only [hz.2.2.2, hK1_eq, hK2_eq, hpi])
      have hw_Bw : w ∈ Bw := ⟨ha_buf.trans hre.1, hre.2.trans hb_buf, by linarith only [hbot, hpi],
        by nlinarith only [hbot, hK1_eq, hK_ge, hpi]⟩
      obtain ⟨q, ⟨z, hz, rfl⟩, hq_S⟩ := _root_.mem_closure_iff.mp hp_clSm (Ψ' '' Bw)
        (hopen_img Bw (pstar_open_rect _ _ _ _) hBw_sub) ⟨w, hw_Bw, hw_eq⟩
      obtain ⟨δ, hδ0, hδ⟩ := Metric.isOpen_iff.mp
        ((hΨ'_cont.mono hBw_sub).isOpen_inter_preimage (pstar_open_rect _ _ _ _) hSm_open) z ⟨hz, hq_S⟩
      let z' : ℂ := if z.im = α' + 2 * Real.pi then z - ((δ / 2 : ℝ) : ℂ) * I else z
      have hz'_in : z' ∈ Bw ∩ Ψ' ⁻¹' Sm := by
        dsimp only [z']; split_ifs
        · exact hδ (by rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_mul,
            Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith only [hδ0])
        · exact ⟨hz, hq_S⟩
      have hz'_ne : z'.im ≠ α' + 2 * Real.pi := by
        dsimp only [z']; split_ifs with h
        · simp [h]; linarith only [hδ0]
        · exact h
      rcases lt_or_gt_of_ne hz'_ne with hlt | hgt
      · exact Set.disjoint_left.mp hdisj ⟨z', ⟨hz'_in.1.1, hz'_in.1.2.1, hz'_in.1.2.2.1, hlt⟩, rfl⟩ hz'_in.2
      · exact Set.disjoint_left.mp hdisj_ESm (hinner_sub_E z' (hBw_sub hz'_in.1) hgt hz'_in.1.2.2.2) hz'_in.2
  · refine Or.inr ⟨?_, htop⟩
    rcases hdich_t with hP | hdisj
    · exact hP
    · exfalso
      let Bw : Set ℂ := {z : ℂ | a_buf < z.re ∧ z.re < b_buf ∧ α' + 2 * Real.pi < z.im ∧
        z.im < α' + 2 * Real.pi * ((K_in + 2 : ℕ) : ℝ)}
      have hBw_sub : Bw ⊆ Ω' := fun z hz => hΩ'_sub_buf z hz.1 hz.2.1 (by linarith only [hz.2.2.1, hpi]) hz.2.2.2
      have hw_Bw : w ∈ Bw := ⟨ha_buf.trans hre.1, hre.2.trans hb_buf,
        by nlinarith only [htop, hK1_eq, hK_ge, hpi], by nlinarith only [htop, hK1_eq, hK2_eq, hpi]⟩
      obtain ⟨q, ⟨z, hz, rfl⟩, hq_S⟩ := _root_.mem_closure_iff.mp hp_clSm (Ψ' '' Bw)
        (hopen_img Bw (pstar_open_rect _ _ _ _) hBw_sub) ⟨w, hw_Bw, hw_eq⟩
      obtain ⟨δ, hδ0, hδ⟩ := Metric.isOpen_iff.mp
        ((hΨ'_cont.mono hBw_sub).isOpen_inter_preimage (pstar_open_rect _ _ _ _) hSm_open) z ⟨hz, hq_S⟩
      let z' : ℂ := if z.im = α' + 2 * Real.pi * ((K_in + 1 : ℕ) : ℝ) then z + ((δ / 2 : ℝ) : ℂ) * I else z
      have hz'_in : z' ∈ Bw ∩ Ψ' ⁻¹' Sm := by
        dsimp only [z']; split_ifs
        · exact hδ (by rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul,
            Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith only [hδ0])
        · exact ⟨hz, hq_S⟩
      have hz'_ne : z'.im ≠ α' + 2 * Real.pi * ((K_in + 1 : ℕ) : ℝ) := by
        dsimp only [z']; split_ifs with h
        · simp [h]; linarith only [hδ0]
        · exact h
      rcases lt_or_gt_of_ne hz'_ne with hlt | hgt
      · exact Set.disjoint_left.mp hdisj_ESm (hinner_sub_E z' (hBw_sub hz'_in.1) hz'_in.1.2.2.1 hlt) hz'_in.2
      · exact Set.disjoint_left.mp hdisj ⟨z', ⟨hz'_in.1.1, hz'_in.1.2.1, hgt, hz'_in.1.2.2.2⟩, rfl⟩ hz'_in.2

/-- Preconnectedness of the open annulus wedge `U_w = W_{2 t} ∩ {r_in < d < 2 t}`. -/
theorem pstar_wedge_uw_preconnected
    {V₀ : Type} [TopologicalSpace V₀] [T2Space V₀] [ChartedSpace ℂ V₀]
    [IsManifold 𝓘(ℝ,ℂ) ∞ V₀] [SigmaCompactSpace V₀] [PreconnectedSpace V₀]
    [T2Space (TangentBundle 𝓘(ℝ,ℂ) V₀)]
    {Y : V₀ → Fin 3 → ℝ}
    (g_m : SmoothRiemannianMetric 𝓘(ℝ,ℂ) V₀)
    (hSmV : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (hIsoV : ∀ (q : V₀) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q w⟫ =
      g_m.inner q v w)
    (hRegV : ∀ q : V₀, RegularImmersionChart Y (chartAt ℂ q))
    (hMinV : ∀ q : V₀, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (yV : V₀) {r_in t θ₁ θ₂ : ℝ} (hRin_pos : 0 < r_in) (ht_pos : 0 < t)
    (hcomp3 : IsCompact {q : V₀ | riemannianEDistOf g_m yV q ≤ ENNReal.ofReal (3 * t)})
    (hnorm3 : IsNormalIntrinsicBall g_m yV (3 * t)) :
    IsPreconnected {q : V₀ | q ∈ pstarPolarWedge g_m yV θ₁ θ₂ (2 * t) ∧
      ENNReal.ofReal r_in < riemannianEDistOf g_m yV q ∧
      riemannianEDistOf g_m yV q < ENNReal.ofReal (2 * t)} := by
  have hdom3 : ∀ z ∈ ball (0 : ℂ) (3 * t), normalFrame g_m yV z ∈ expDomain g_m yV :=
    fun z hz => framed_exp_domain_of_compact_distance_ball g_m yV hcomp3 hz
  let A_pol : Set (ℝ × ℝ) := Ioo r_in (2 * t) ×ˢ Ioo θ₁ θ₂
  let f_pol : ℝ × ℝ → V₀ := fun p => framedExpMap g_m yV (polarCartesian (polarParameterCLM p))
  have hmap_ball : MapsTo (fun p : ℝ × ℝ => polarCartesian (polarParameterCLM p)) A_pol (ball (0 : ℂ) (3 * t)) := by
    rintro ⟨ρ, θ⟩ ⟨⟨hρ1, hρ2⟩, -⟩
    rw [mem_ball_zero_iff, polarCartesian_parameter_norm (lt_trans hRin_pos hρ1).le θ]; linarith only [hρ2, ht_pos]
  have hloc3 := (finite_exponential_metric_data g_m yV isOpen_ball hdom3
    (minimal_nonpos_curv_sectional g_m hSmV hIsoV hRegV hMinV)).2.2.2.2
  have hcont_exp : ContinuousOn (framedExpMap g_m yV) (ball (0 : ℂ) (3 * t)) := fun z hz => by
    obtain ⟨Φ, hΦ_mem, hΦ_eq⟩ := hloc3 ⟨z, hz⟩
    exact ((Φ.contMDiffOn_toFun.continuousOn.continuousAt (Φ.open_source.mem_nhds hΦ_mem)).congr
      (Filter.eventuallyEq_of_mem (Φ.open_source.mem_nhds hΦ_mem) fun w hw => (hΦ_eq hw).symm)).continuousWithinAt
  have hf_cont : ContinuousOn f_pol A_pol :=
    hcont_exp.comp (polarCartesian_smooth.continuous.comp polarParameterCLM.continuous).continuousOn hmap_ball
  have himg_eq : f_pol '' A_pol = {q : V₀ | q ∈ pstarPolarWedge g_m yV θ₁ θ₂ (2 * t) ∧
      ENNReal.ofReal r_in < riemannianEDistOf g_m yV q ∧
      riemannianEDistOf g_m yV q < ENNReal.ofReal (2 * t)} := by
    ext q; constructor
    · rintro ⟨⟨ρ, θ⟩, ⟨⟨hρ1, hρ2⟩, ⟨hθ1, hθ2⟩⟩, rfl⟩
      set z : ℂ := polarCartesian (polarParameterCLM (ρ, θ))
      have hz_norm : ‖z‖ = ρ := polarCartesian_parameter_norm (lt_trans hRin_pos hρ1).le θ
      have hz_3t : z ∈ ball (0 : ℂ) (3 * t) := by rw [mem_ball_zero_iff, hz_norm]; linarith only [hρ2, ht_pos]
      refine ⟨⟨z, ⟨ρ, ⟨lt_trans hRin_pos hρ1, hρ2⟩, θ, ⟨hθ1, hθ2⟩, rfl⟩, rfl⟩, ?_, ?_⟩
      · change ENNReal.ofReal r_in < riemannianEDistOf g_m yV (framedExpMap g_m yV z)
        rw [hnorm3.distance z hz_3t, hz_norm]; exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans hRin_pos hρ1)).mpr hρ1
      · change riemannianEDistOf g_m yV (framedExpMap g_m yV z) < ENNReal.ofReal (2 * t)
        rw [hnorm3.distance z hz_3t, hz_norm]; exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hρ2
    · rintro ⟨⟨z, ⟨ρ, ⟨hρ0, hρ2⟩, θ, ⟨hθ1, hθ2⟩, rfl⟩, rfl⟩, hd1, -⟩
      have hz_norm : ‖polarCartesian (polarParameterCLM (ρ, θ))‖ = ρ := polarCartesian_parameter_norm hρ0.le θ
      have hz_3t : polarCartesian (polarParameterCLM (ρ, θ)) ∈ ball (0 : ℂ) (3 * t) := by
        rw [mem_ball_zero_iff, hz_norm]; linarith only [hρ2, ht_pos]
      rw [hnorm3.distance _ hz_3t, hz_norm] at hd1
      have hρ1 : r_in < ρ := by
        by_contra hle; push Not at hle; exact not_lt_of_ge (ENNReal.ofReal_le_ofReal hle) hd1
      exact ⟨(ρ, θ), ⟨⟨hρ1, hρ2⟩, ⟨hθ1, hθ2⟩⟩, rfl⟩
  rw [← himg_eq]; exact (isPreconnected_Ioo.prod isPreconnected_Ioo).image f_pol hf_cont

/-- Closure classification for a conditional open lower/upper half-strip image. -/
theorem pstar_wedge_halfstrip_closure_mem
    {M : Type} [TopologicalSpace M] [T2Space M]
    {Ψ' : ℂ → M} {φ : ℝ → ℝ} {a b lo hi : ℝ} {Ω' : Set ℂ} {P : Prop} [Decidable P] {m : M}
    (hφc : ContinuousOn φ (Icc a b)) (hφ_bd : ∀ x ∈ Icc a b, lo ≤ φ x ∧ φ x ≤ hi)
    (hΨc : ContinuousOn Ψ' Ω')
    (hrect : ∀ w : ℂ, a ≤ w.re → w.re ≤ b → lo ≤ w.im → w.im ≤ hi → w ∈ Ω')
    (hre : ∀ w ∈ Ω', m = Ψ' w → a < w.re ∧ w.re < b)
    (hnot_ray : ∀ x ∈ Icc a b, m ≠ Ψ' ((x : ℂ) + (φ x : ℂ) * I)) :
    (m ∈ closure (if P then Ψ' '' {w : ℂ | a < w.re ∧ w.re < b ∧ lo < w.im ∧ w.im < φ w.re} else ∅) →
      P ∧ ∃ w : ℂ, a < w.re ∧ w.re < b ∧ (w.im = lo ∨ (lo < w.im ∧ w.im < φ w.re)) ∧ m = Ψ' w) ∧
    (m ∈ closure (if P then Ψ' '' {w : ℂ | a < w.re ∧ w.re < b ∧ φ w.re < w.im ∧ w.im < hi} else ∅) →
      P ∧ ∃ w : ℂ, a < w.re ∧ w.re < b ∧ (w.im = hi ∨ (φ w.re < w.im ∧ w.im < hi)) ∧ m = Ψ' w) := by
  classical
  constructor
  · intro hcl; split_ifs at hcl with hP
    · have hKsub : {w : ℂ | a ≤ w.re ∧ w.re ≤ b ∧ lo ≤ w.im ∧ w.im ≤ φ w.re} ⊆ Ω' :=
        fun w hw => hrect w hw.1 hw.2.1 hw.2.2.1 (hw.2.2.2.trans (hφ_bd w.re ⟨hw.1, hw.2.1⟩).2)
      have hWsub : {w : ℂ | a < w.re ∧ w.re < b ∧ lo < w.im ∧ w.im < φ w.re} ⊆
          {w : ℂ | a ≤ w.re ∧ w.re ≤ b ∧ lo ≤ w.im ∧ w.im ≤ φ w.re} :=
        fun w hw => ⟨hw.1.le, hw.2.1.le, hw.2.2.1.le, hw.2.2.2.le⟩
      obtain ⟨w, hwK, hw_eq⟩ := closure_minimal (image_mono hWsub)
        ((pstar_compact_half_strips hφc hφ_bd).1.image_of_continuousOn (hΨc.mono hKsub)).isClosed hcl
      have hr := hre w (hKsub hwK) hw_eq.symm
      refine ⟨hP, w, hr.1, hr.2, ?_, hw_eq.symm⟩
      rcases eq_or_lt_of_le hwK.2.2.1 with hlo | hlo
      · exact Or.inl hlo.symm
      · rcases eq_or_lt_of_le hwK.2.2.2 with hφ | hφ
        · exact absurd (hw_eq.symm.trans (by congr 1; apply Complex.ext <;> simp [hφ]))
            (hnot_ray w.re ⟨hwK.1, hwK.2.1⟩)
        · exact Or.inr ⟨hlo, hφ⟩
    · simp at hcl
  · intro hcl; split_ifs at hcl with hP
    · have hKsub : {w : ℂ | a ≤ w.re ∧ w.re ≤ b ∧ φ w.re ≤ w.im ∧ w.im ≤ hi} ⊆ Ω' :=
        fun w hw => hrect w hw.1 hw.2.1 ((hφ_bd w.re ⟨hw.1, hw.2.1⟩).1.trans hw.2.2.1) hw.2.2.2
      have hWsub : {w : ℂ | a < w.re ∧ w.re < b ∧ φ w.re < w.im ∧ w.im < hi} ⊆
          {w : ℂ | a ≤ w.re ∧ w.re ≤ b ∧ φ w.re ≤ w.im ∧ w.im ≤ hi} :=
        fun w hw => ⟨hw.1.le, hw.2.1.le, hw.2.2.1.le, hw.2.2.2.le⟩
      obtain ⟨w, hwK, hw_eq⟩ := closure_minimal (image_mono hWsub)
        ((pstar_compact_half_strips hφc hφ_bd).2.image_of_continuousOn (hΨc.mono hKsub)).isClosed hcl
      have hr := hre w (hKsub hwK) hw_eq.symm
      refine ⟨hP, w, hr.1, hr.2, ?_, hw_eq.symm⟩
      rcases eq_or_lt_of_le hwK.2.2.2 with hhi | hhi
      · exact Or.inl hhi
      · rcases eq_or_lt_of_le hwK.2.2.1 with hφ | hφ
        · exact absurd (hw_eq.symm.trans (by congr 1; apply Complex.ext <;> simp [hφ]))
            (hnot_ray w.re ⟨hwK.1, hwK.2.1⟩)
        · exact Or.inr ⟨hφ, hhi⟩
    · simp at hcl

/-- Four buffer-turn dichotomies and open-image properties for `g.Ψ` and `oh.Ψ₂`. -/
theorem pstar_wedge_four_dichotomies
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀)
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₂ C₃ : ℝ}
    (hN : 2 * utsGrowthSheets + 24 ≤ (N : ℝ))
    (hs : 0 < s) (hε0 : 0 < ε) (hε1000 : ε ≤ 1 / 1000)
    (hNε : 2 * Real.pi * (N : ℝ) * ε ≤ 1 / 100) (hC₂ : 8 ≤ C₂)
    (hRloc_100 : 100 * C₂ * s < R_loc)
    (g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃)
    (oh : ThinSlabOtherHalfData d g) :
    let Ω₁ := almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N
    let Ω₂ := almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) oh.α₂ (N - 2)
    (∀ W : Set ℂ, IsOpen W → W ⊆ Ω₁ → IsOpen (g.Ψ '' W)) ∧
    (∀ W : Set ℂ, IsOpen W → W ⊆ Ω₂ → IsOpen (oh.Ψ₂ '' W)) ∧
    ((∀ w ∈ almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) g.α 1, g.Ψ w ∈ oh.SigmaMinus) ∨
      Disjoint (g.Ψ '' almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) g.α 1) oh.SigmaMinus) ∧
    ((∀ w ∈ almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) (g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ)) 1, g.Ψ w ∈ oh.SigmaMinus) ∨
      Disjoint (g.Ψ '' almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) (g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ)) 1) oh.SigmaMinus) ∧
    ((∀ w ∈ almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) oh.α₂ 1, oh.Ψ₂ w ∈ oh.SigmaMinus) ∨
      Disjoint (oh.Ψ₂ '' almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) oh.α₂ 1) oh.SigmaMinus) ∧
    ((∀ w ∈ almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) (oh.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ)) 1, oh.Ψ₂ w ∈ oh.SigmaMinus) ∨
      Disjoint (oh.Ψ₂ '' almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) (oh.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ)) 1) oh.SigmaMinus) := by
  intro Ω₁ Ω₂
  have hpi := Real.pi_pos
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  have hRloc_pos : 0 < R_loc := by nlinarith only [hRloc_100, hC₂_pos, hs]
  have h4s_lt : 4 * s < R_loc / (2 * C₂) := by
    rw [lt_div_iff₀ (by positivity : 0 < 2 * C₂)]; nlinarith only [hRloc_100, hC₂_pos, hs]
  have hhts := pstar_wedge_graphs_height_le d g oh hs hε0 hNε h4s_lt
  have hN4 : 4 ≤ N := by
    have : (4 : ℝ) ≤ (N : ℝ) := by linarith only [hN, utsGrowthSheets_gt_ten]
    exact_mod_cast this
  have hN20 : (20 : ℝ) ≤ ((N - 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; linarith only [hN, utsGrowthSheets_gt_ten]
  have hN1_eq : g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ) + 2 * Real.pi = g.α + 2 * Real.pi * (N : ℝ) := by
    have : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast (by omega : N - 1 + 1 = N)
    nlinarith only [this, hpi]
  have hN2_eq : g.α + 2 * Real.pi + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) = g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ) := by
    have : ((N - 2 : ℕ) : ℝ) + 1 = ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N - 2 + 1 = N - 1)
    nlinarith only [this, hpi]
  have hN3_eq : oh.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ) + 2 * Real.pi = oh.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) := by
    have : ((N - 3 : ℕ) : ℝ) + 1 = ((N - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : N - 3 + 1 = N - 2)
    nlinarith only [this, hpi]
  have hN4_eq : oh.α₂ + 2 * Real.pi + 2 * Real.pi * ((N - 4 : ℕ) : ℝ) = oh.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ) := by
    have : ((N - 4 : ℕ) : ℝ) + 1 = ((N - 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : N - 4 + 1 = N - 3)
    nlinarith only [this, hpi]
  obtain ⟨Φ₁, hΦ₁_coe, hΦ₁_src, -, -, -⟩ := pstar_surface_log_graph_partialDiffeomorph
    (pstarThinSlabSmoothMetric d) d.closedEmbedding.isEmbedding (pstar_thinSlab_smoothY d)
    (pstar_thinSlab_isometric d) d.regular y g.mg.orthogonal (pstar_open_rect _ _ _ _)
    g.injOn g.mg.smooth g.mg.graph
  obtain ⟨Φ₂, hΦ₂_coe, hΦ₂_src, -, -, -⟩ := pstar_surface_log_graph_partialDiffeomorph
    (pstarThinSlabSmoothMetric d) d.closedEmbedding.isEmbedding (pstar_thinSlab_smoothY d)
    (pstar_thinSlab_isometric d) d.regular y oh.mg₂.orthogonal (pstar_open_rect _ _ _ _)
    oh.injOn₂ oh.mg₂.smooth oh.mg₂.graph
  have hopen_img1 : ∀ W : Set ℂ, IsOpen W → W ⊆ Ω₁ → IsOpen (g.Ψ '' W) := fun W hWo hWsub => by
    rw [← hΦ₁_coe]; exact Φ₁.toOpenPartialHomeomorph.isOpen_image_of_subset_source hWo (hΦ₁_src ▸ hWsub)
  have hopen_img2 : ∀ W : Set ℂ, IsOpen W → W ⊆ Ω₂ → IsOpen (oh.Ψ₂ '' W) := fun W hWo hWsub => by
    rw [← hΦ₂_coe]; exact Φ₂.toOpenPartialHomeomorph.isOpen_image_of_subset_source hWo (hΦ₂_src ▸ hWsub)
  have hinner1_sub : almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (g.α + 2 * Real.pi) (N - 2) ⊆ Ω₁ := fun z hz =>
    ⟨hz.1, hz.2.1, by linarith only [hz.2.2.1, hpi], by linarith only [hz.2.2.2, hN2_eq, hN1_eq, hpi]⟩
  have hinner2_sub : almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) (oh.α₂ + 2 * Real.pi) (N - 4) ⊆ Ω₂ := fun z hz =>
    ⟨hz.1, hz.2.1, by linarith only [hz.2.2.1, hpi], by linarith only [hz.2.2.2, hN4_eq, hN3_eq, hpi]⟩
  refine ⟨hopen_img1, hopen_img2, ?_, ?_, ?_, ?_⟩
  · have hsub : almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) g.α 1 ⊆ Ω₁ := fun z hz =>
      ⟨(Real.log_lt_log (by positivity) (by linarith only [hs])).trans hz.1,
       hz.2.1.trans (Real.log_lt_log (by positivity) (div_lt_div_of_pos_left hRloc_pos (by positivity) (by linarith only [hC₂]))),
       hz.2.2.1, by
         have h1 : z.im < g.α + 2 * Real.pi := by simpa using hz.2.2.2
         have hN1 : (1 : ℝ) < (N : ℝ) := by linarith only [hN, utsGrowthSheets_gt_ten]
         nlinarith only [h1, hN1, hpi]⟩
    refine pstar_wedge_buffer_dichotomy d g oh hs hε1000 hC₂ hRloc_100 g.mg.orthogonal
      (g.mg.continuous.mono hsub) (hopen_img1 _ (pstar_open_rect _ _ _ _) hsub)
      (fun z hz => g.mg.graph z (hsub hz)) (fun z hz => hhts.1 z (hsub hz)) ?_
    rw [Set.disjoint_union_right]
    refine ⟨Set.disjoint_left.mpr ?_, oh.disjoint_graphs.mono (image_mono hsub) (image_mono hinner2_sub)⟩
    rintro p ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, heq⟩
    have hzeq := g.injOn (hsub hz₁) (hinner1_sub hz₂) heq.symm; subst hzeq
    have h1 : z₁.im < g.α + 2 * Real.pi := by simpa using hz₁.2.2.2
    linarith only [h1, hz₂.2.2.1]
  · have hsub : almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) (g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ)) 1 ⊆ Ω₁ := fun z hz =>
      ⟨(Real.log_lt_log (by positivity) (by linarith only [hs])).trans hz.1,
       hz.2.1.trans (Real.log_lt_log (by positivity) (div_lt_div_of_pos_left hRloc_pos (by positivity) (by linarith only [hC₂]))),
       by have : (0 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := Nat.cast_nonneg _; nlinarith only [hz.2.2.1, this, hpi],
       by have h1 : z.im < g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ) + 2 * Real.pi := by simpa using hz.2.2.2
          linarith only [h1, hN1_eq]⟩
    refine pstar_wedge_buffer_dichotomy d g oh hs hε1000 hC₂ hRloc_100 g.mg.orthogonal
      (g.mg.continuous.mono hsub) (hopen_img1 _ (pstar_open_rect _ _ _ _) hsub)
      (fun z hz => g.mg.graph z (hsub hz)) (fun z hz => hhts.1 z (hsub hz)) ?_
    rw [Set.disjoint_union_right]
    refine ⟨Set.disjoint_left.mpr ?_, oh.disjoint_graphs.mono (image_mono hsub) (image_mono hinner2_sub)⟩
    rintro p ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, heq⟩
    have hzeq := g.injOn (hsub hz₁) (hinner1_sub hz₂) heq.symm; subst hzeq
    linarith only [hz₁.2.2.1, hz₂.2.2.2, hN2_eq]
  · have hsub : almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) oh.α₂ 1 ⊆ Ω₂ := fun z hz =>
      ⟨(Real.log_lt_log (by positivity) (by linarith only [hs])).trans hz.1,
       hz.2.1.trans (Real.log_lt_log (by positivity) (div_lt_div_of_pos_left hRloc_pos (by positivity) (by linarith only [hC₂]))),
       hz.2.2.1, by
         have h1 : z.im < oh.α₂ + 2 * Real.pi := by simpa using hz.2.2.2
         nlinarith only [h1, hN20, hpi]⟩
    refine pstar_wedge_buffer_dichotomy d g oh hs hε1000 hC₂ hRloc_100 oh.mg₂.orthogonal
      (oh.mg₂.continuous.mono hsub) (hopen_img2 _ (pstar_open_rect _ _ _ _) hsub)
      (fun z hz => oh.mg₂.graph z (hsub hz)) (fun z hz => hhts.2 z (hsub hz)) ?_
    rw [Set.disjoint_union_right]
    refine ⟨oh.disjoint_graphs.symm.mono (image_mono hsub) (image_mono hinner1_sub), Set.disjoint_left.mpr ?_⟩
    rintro p ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, heq⟩
    have hzeq := oh.injOn₂ (hsub hz₁) (hinner2_sub hz₂) heq.symm; subst hzeq
    have h1 : z₁.im < oh.α₂ + 2 * Real.pi := by simpa using hz₁.2.2.2
    linarith only [h1, hz₂.2.2.1]
  · have hsub : almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) (oh.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ)) 1 ⊆ Ω₂ := fun z hz =>
      ⟨(Real.log_lt_log (by positivity) (by linarith only [hs])).trans hz.1,
       hz.2.1.trans (Real.log_lt_log (by positivity) (div_lt_div_of_pos_left hRloc_pos (by positivity) (by linarith only [hC₂]))),
       by have : (0 : ℝ) ≤ ((N - 3 : ℕ) : ℝ) := Nat.cast_nonneg _; nlinarith only [hz.2.2.1, this, hpi],
       by have h1 : z.im < oh.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ) + 2 * Real.pi := by simpa using hz.2.2.2
          linarith only [h1, hN3_eq]⟩
    refine pstar_wedge_buffer_dichotomy d g oh hs hε1000 hC₂ hRloc_100 oh.mg₂.orthogonal
      (oh.mg₂.continuous.mono hsub) (hopen_img2 _ (pstar_open_rect _ _ _ _) hsub)
      (fun z hz => oh.mg₂.graph z (hsub hz)) (fun z hz => hhts.2 z (hsub hz)) ?_
    rw [Set.disjoint_union_right]
    refine ⟨oh.disjoint_graphs.symm.mono (image_mono hsub) (image_mono hinner1_sub), Set.disjoint_left.mpr ?_⟩
    rintro p ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, heq⟩
    have hzeq := oh.injOn₂ (hsub hz₁) (hinner2_sub hz₂) heq.symm; subst hzeq
    linarith only [hz₁.2.2.1, hz₂.2.2.2, hN4_eq]

/-! ## 3. Clopen Containment `W_{2 t} ∩ {r_in < d < 2 t} ⊆ U_good` -/


end PStarSurfaceWedgeGeom
end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.pstar_rect_const_integral
#print axioms TwoAxisHelicoid.pstar_smoothTrans_affine_deriv_le
#print axioms TwoAxisHelicoid.pstar_wedge_inner_seam_case
#print axioms TwoAxisHelicoid.pstar_wedge_halfstrip_closure_mem
#print axioms TwoAxisHelicoid.pstar_wedge_four_dichotomies
