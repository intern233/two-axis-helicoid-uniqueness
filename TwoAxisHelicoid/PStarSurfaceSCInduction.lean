import TwoAxisHelicoid.PStarSurfaceSCStep

/-!
# Surface Bridge Module 4B-1B: Height-Capped Convex-Trapezoid Induction (`pstar_sc_trapezoid_induction`)
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
section PStarSurfaceSCInduction

open Set Function Bundle Manifold Complex Filter Metric MeasureTheory Topology Matrix
  InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis
open scoped Manifold ContDiff Topology ENNReal Matrix RealInnerProductSpace

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

private theorem pstar_sc_step_avoid_ehat
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀)
    {y : M} {s R_loc t : ℝ} {N n : ℕ} {ε C₂ C₃ C₁bar M_sh x_0 x_right : ℝ}
    (hN24 : (24 : ℝ) ≤ (N : ℝ)) (hs : 0 < s) (hC₂ : 8 ≤ C₂) (hC₁bar : 1 ≤ C₁bar)
    (ht_pos : 0 < t) (hRloc_t : 64 * C₂ * t < R_loc)
    (hx0_lo : Real.log (100 * s) ≤ x_0) (hxR_hi : x_right ≤ Real.log (t / 4))
    (hre_in_Ω : ∀ x : ℝ, x_0 - 1 ≤ x → x ≤ x_right + 1 →
      Real.log (s / 4) < x ∧ x < Real.log (R_loc / (2 * C₂)))
    (g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃) (oh : ThinSlabOtherHalfData d g)
    {V₀ : Type} [TopologicalSpace V₀] [T2Space V₀] [ChartedSpace ℂ V₀] [IsManifold 𝓘(ℝ,ℂ) ∞ V₀]
    (g_m : SmoothRiemannianMetric 𝓘(ℝ,ℂ) V₀)
    (ιV : V₀ → M) (yV : V₀) (hιV_y : ιV yV = y)
    (hEmbV : IsEmbedding (Y ∘ ιV)) (hSmV : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ (Y ∘ ιV))
    (hIsoV : ∀ (q : V₀) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ (Y ∘ ιV)) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ (Y ∘ ιV)) q w⟫ =
      g_m.inner q v w)
    (hRegV : ∀ q : V₀, RegularImmersionChart (Y ∘ ιV) (chartAt ℂ q))
    {T_sc : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} {Ψ_gV Φ_n Φ_next : ℂ → V₀} {u_g u_n u_next : ℂ → ℝ}
    (hTsc_orth : ∀ a b, T_sc a ⬝ᵥ T_sc b = a ⬝ᵥ b)
    (hΨ_avoid : ∀ (q : M) (w : ℂ) (h_q : ℝ),
      2 * s < dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) →
      dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) < R_loc / (5 * C₂) →
      Real.log (s / 4) < w.re → w.re < Real.log (R_loc / (2 * C₂)) →
      T_sc (Y q - Y y) = ![(Complex.exp w).re, (Complex.exp w).im, h_q] →
      (∃ φ₀ : ℝ, -(2 * Real.pi) < φ₀ ∧ φ₀ < 0 ∧
        Complex.exp ((w.re : ℂ) + (φ₀ : ℂ) * I) = Complex.exp w ∧
        h_q < u_g ((w.re : ℂ) + (φ₀ : ℂ) * I)) →
      q ∉ oh.Ehat)
    (hagree_prev : ∀ z ∈ pstarSCU x_0 x_right (pstarSCSlope M_sh) (1 / (32000 * C₁bar)) N n,
      Φ_next z = Φ_n z ∧ u_next z = u_n z)
    (hgr_next : ∀ z ∈ pstarSCU x_0 x_right (pstarSCSlope M_sh) (1 / (32000 * C₁bar)) N (n + 1),
      T_sc (Y (ιV (Φ_next z)) - Y y) = logarithmicGraph u_next z)
    (hmg_next : SublinearSepMinimalGraph u_next (pstarSCU x_0 x_right (pstarSCSlope M_sh) (1 / (32000 * C₁bar)) N (n + 1)))
    (hneg_next : ∀ z ∈ pstarSCU x_0 x_right (pstarSCSlope M_sh) (1 / (32000 * C₁bar)) N (n + 1),
      z + logarithmicGraphStep ∈ pstarSCU x_0 x_right (pstarSCSlope M_sh) (1 / (32000 * C₁bar)) N (n + 1) →
      sublinearSepSeparation u_next z < 0)
    (hagree_next : ∀ z ∈ pstarSCU x_0 x_right (pstarSCSlope M_sh) (1 / (32000 * C₁bar)) N (n + 1),
      z ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (-(2 * Real.pi * (N : ℝ))) N →
      Φ_next z = Ψ_gV z ∧ u_next z = u_g z)
    (huw_of : ∀ w ∈ pstarSCT x_0 x_right (pstarSCSlope M_sh) (1 / (32000 * C₁bar) / 4) N (n + 1),
      -(Real.pi / 2) ≤ w.im → |u_n w| ≤ (1 / 20 : ℝ) * Real.exp w.re) :
    ∀ z ∈ pstarSCU x_0 x_right (pstarSCSlope M_sh) (1 / (32000 * C₁bar)) N (n + 1),
      0 ≤ z.im → ιV (Φ_next z) ∉ oh.Ehat := by
  let Ω_g := almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (-(2 * Real.pi * (N : ℝ))) N
  set δ_EP : ℝ := 1 / (32000 * C₁bar)
  have hpi := Real.pi_pos
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  have hδ_pos : 0 < δ_EP := by dsimp only [δ_EP]; positivity
  have hδ_le : δ_EP ≤ 1 / 32000 := by
    dsimp only [δ_EP]; exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith only [hC₁bar])
  have hrad_next : ∀ (w z : ℂ), w ∈ pstarSCT x_0 x_right (pstarSCSlope M_sh) (δ_EP / 4) N (n + 1) →
      -(Real.pi / 2) ≤ w.im → z ∈ ball w δ_EP →
      2 * s < dist (coordinateToEuclidean (Y (ιV (Φ_next z)))) (coordinateToEuclidean (Y y)) ∧
      dist (coordinateToEuclidean (Y (ιV (Φ_next z)))) (coordinateToEuclidean (Y y)) < R_loc / (5 * C₂) := by
    intro w z hw hw_im hz
    have huw_bd := huw_of w hw hw_im
    have hseg : ∀ τ ∈ Icc (0 : ℝ) 1, w + (τ : ℂ) * (z - w) ∈ pstarSCU x_0 x_right (pstarSCSlope M_sh) δ_EP N (n + 1) :=
      fun τ hτ => by
        simp only [pstarSCU, mem_iUnion, exists_prop]
        refine ⟨w, hw, ?_⟩
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ.1]
        have h1 : ‖z - w‖ < δ_EP := mem_ball_iff_norm.mp hz
        nlinarith only [h1, hτ.2, norm_nonneg (z - w)]
    have hslope1 : ∀ τ ∈ Icc (0 : ℝ) 1, ‖utsMgSlope u_next (w + (τ : ℂ) * (z - w))‖ ≤ 1 := fun τ hτ => by
      rw [uts_mg_slope_norm]
      set p := w + (τ : ℂ) * (z - w)
      have hg := hmg_next.gradient p (hseg τ hτ)
      have hgn : ‖utsMgGrad u_next p‖ ≤ Real.exp p.re := by
        have hsq : ‖utsMgGrad u_next p‖ ^ 2 ≤ Real.exp p.re ^ 2 := by
          rw [uts_mg_grad_norm_sq, show Real.exp p.re ^ 2 = Real.exp (2 * p.re) by
            rw [sq, ← Real.exp_add]; congr 1; ring]
          linarith only [hg, Real.exp_pos (2 * p.re)]
        exact (sq_le_sq₀ (norm_nonneg _) (Real.exp_pos _).le).mp hsq
      calc Real.exp (-p.re) * ‖utsMgGrad u_next p‖
          ≤ Real.exp (-p.re) * Real.exp p.re := mul_le_mul_of_nonneg_left hgn (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hdiff_u := (pstar_surface_log_graph_segment_dist g_m hEmbV hSmV hIsoV hRegV yV hTsc_orth
      (pstarSCU_isOpen _ _ _ _ _ _) hmg_next.smooth
      (fun ζ hζ => by simp only [Function.comp_apply, hιV_y]; exact hgr_next ζ hζ)
      zero_le_one hseg hslope1).1
    rw [(hagree_prev w (pstarSCT_succ_subset hN24 hδ_pos hδ_le hw)).2] at hdiff_u
    have hre_d : |z.re - w.re| < δ_EP := (Complex.abs_re_le_norm (z - w)).trans_lt (mem_ball_iff_norm.mp hz)
    have hexp_z_hi : Real.exp z.re ≤ 2 * Real.exp w.re := by
      have h1 : Real.exp z.re ≤ Real.exp (w.re + 1 / 2) := Real.exp_le_exp.mpr (by linarith only [(abs_lt.mp hre_d).2, hδ_le])
      have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have := Real.exp_one_lt_d9
        have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
        exact (sq_le_sq₀ (Real.exp_pos _).le (by norm_num)).mp (by linarith only [hsq, this])
      rw [Real.exp_add] at h1; nlinarith only [h1, h2, Real.exp_pos w.re]
    have hexp_z_lo : Real.exp w.re / 2 ≤ Real.exp z.re := by
      have h1 : Real.exp (-(1 / 2 : ℝ)) * Real.exp w.re ≤ Real.exp z.re := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [(abs_lt.mp hre_d).1, hδ_le])
      have h2 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
        have := Real.add_one_le_exp (-(1 / 2 : ℝ)); linarith only [this]
      nlinarith only [h1, h2, Real.exp_pos w.re]
    have hmax_le : max (Real.exp w.re) (Real.exp z.re) ≤ 2 * Real.exp w.re :=
      max_le (by linarith only [Real.exp_pos w.re]) hexp_z_hi
    have hu_z : |u_next z| ≤ (1 / 10 : ℝ) * Real.exp w.re := by
      have htri := abs_add_le (u_next z - u_n w) (u_n w)
      rw [sub_add_cancel] at htri
      have hzn : ‖z - w‖ < δ_EP := mem_ball_iff_norm.mp hz
      have hmax_nn : 0 ≤ max (Real.exp w.re) (Real.exp z.re) := le_max_of_le_left (Real.exp_pos _).le
      have hprod : max (Real.exp w.re) (Real.exp z.re) * ‖z - w‖ ≤ 2 * Real.exp w.re * (1 / 32000) :=
        mul_le_mul hmax_le (hzn.le.trans hδ_le) (norm_nonneg _) (by positivity)
      nlinarith only [htri, hdiff_u, hprod, huw_bd, Real.exp_pos w.re]
    have hnsq := pstar_sc_norm_lg hTsc_orth (hgr_next z (by simp only [pstarSCU, mem_iUnion, exists_prop]; exact ⟨w, hw, hz⟩))
    have hexp_100 : 100 * s ≤ Real.exp w.re := by
      rw [← Real.exp_log (by positivity : 0 < 100 * s)]; exact Real.exp_le_exp.mpr (hx0_lo.trans hw.1)
    have hexp_t4 : Real.exp w.re ≤ t / 4 := by
      rw [← Real.exp_log (by positivity : 0 < t / 4)]; exact Real.exp_le_exp.mpr (hw.2.1.trans hxR_hi)
    constructor
    · have hge : Real.exp z.re ≤ dist (coordinateToEuclidean (Y (ιV (Φ_next z)))) (coordinateToEuclidean (Y y)) :=
        (sq_le_sq₀ (Real.exp_pos _).le dist_nonneg).mp (by nlinarith only [hnsq, sq_nonneg (u_next z)])
      linarith only [hge, hexp_z_lo, hexp_100, hs]
    · have husq : (u_next z) ^ 2 ≤ ((1 / 10 : ℝ) * Real.exp w.re) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu_z 2
      have hzesq : Real.exp z.re ^ 2 ≤ (2 * Real.exp w.re) ^ 2 :=
        pow_le_pow_left₀ (Real.exp_pos _).le hexp_z_hi 2
      have hle : dist (coordinateToEuclidean (Y (ιV (Φ_next z)))) (coordinateToEuclidean (Y y)) ≤ 3 * Real.exp w.re :=
        (sq_le_sq₀ dist_nonneg (by positivity)).mp (by nlinarith only [hnsq, husq, hzesq, Real.exp_pos w.re])
      have hlt : 3 * (t / 4) < R_loc / (5 * C₂) := by
        rw [lt_div_iff₀ (by positivity : 0 < 5 * C₂)]; nlinarith only [hRloc_t, hC₂_pos, ht_pos]
      linarith only [hle, hexp_t4, hlt]
  have hstrict : ∀ z ∈ pstarSCU x_0 x_right (pstarSCSlope M_sh) δ_EP N (n + 1), 0 < z.im →
      (∀ m : ℕ, z.im ≠ (m : ℝ) * (2 * Real.pi)) → ιV (Φ_next z) ∉ oh.Ehat := by
    intro z hz hz_pos hnot_int
    simp only [pstarSCU, mem_iUnion, exists_prop] at hz
    obtain ⟨w, hw, hzw⟩ := hz
    have him_d : |z.im - w.im| < δ_EP := (Complex.abs_im_le_norm (z - w)).trans_lt (mem_ball_iff_norm.mp hzw)
    have hre_d : |z.re - w.re| < δ_EP := (Complex.abs_re_le_norm (z - w)).trans_lt (mem_ball_iff_norm.mp hzw)
    have hw_im : -(Real.pi / 2) ≤ w.im := by linarith only [hz_pos, (abs_lt.mp him_d).2, hδ_le, hpi3]
    have hrad := hrad_next w z hw hw_im hzw
    set m : ℕ := Nat.floor (z.im / (2 * Real.pi))
    have hm_le : (m : ℝ) * (2 * Real.pi) ≤ z.im := (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
    have hm_lt : (m : ℝ) * (2 * Real.pi) < z.im := lt_of_le_of_ne hm_le (hnot_int m).symm
    have hm_hi : z.im < ((m : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
    set φ₀ : ℝ := z.im - ((m + 1 : ℕ) : ℝ) * (2 * Real.pi)
    have hφ₀_lo : -(2 * Real.pi) < φ₀ := by dsimp only [φ₀]; push_cast; linarith only [hm_lt]
    have hφ₀_hi : φ₀ < 0 := by dsimp only [φ₀]; push_cast; linarith only [hm_hi]
    have hshift_in : ∀ j : ℕ, j ≤ m + 1 →
        z - ((j : ℝ) : ℂ) * logarithmicGraphStep ∈ pstarSCU x_0 x_right (pstarSCSlope M_sh) δ_EP N (n + 1) := by
      intro j hj
      simp only [pstarSCU, mem_iUnion, exists_prop]
      refine ⟨w - ((j : ℝ) : ℂ) * logarithmicGraphStep, ?_, by simpa [mem_ball, dist_eq_norm] using mem_ball.mp hzw⟩
      have hj_le : (j : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hj
      have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      rcases hw with ⟨hw1, hw2, hw3, hw4, hw5⟩
      exact ⟨by simp [logarithmicGraphStep]; exact hw1, by simp [logarithmicGraphStep]; exact hw2,
        by simp [logarithmicGraphStep]
           have h1 : w.im - ((m + 1 : ℕ) : ℝ) * (2 * Real.pi) ≥ -(2 * Real.pi) - δ_EP := by
             dsimp only [φ₀] at hφ₀_lo; linarith only [hφ₀_lo, (abs_lt.mp him_d).2]
           nlinarith only [h1, hj_le, hδ_le, hN24, hpi3],
        by simp [logarithmicGraphStep]; dsimp only [δ_EP]; push_cast at hw4; nlinarith only [hw4, hj_nn, hpi],
        by simp [logarithmicGraphStep]; nlinarith only [hw5, hj_nn, hpi]⟩
    have hu_lt : u_next z < u_next (z - (((m + 1 : ℕ) : ℝ) : ℂ) * logarithmicGraphStep) := by
      have hind : ∀ r : ℕ, r ≤ m + 1 →
          u_next z ≤ u_next (z - ((r : ℝ) : ℂ) * logarithmicGraphStep) ∧
          (1 ≤ r → u_next z < u_next (z - ((r : ℝ) : ℂ) * logarithmicGraphStep)) := by
        intro r
        induction r with
        | zero => intro _; simp
        | succ r ihr =>
          intro hr
          obtain ⟨hle, _⟩ := ihr (by omega)
          have heq : z - (((r + 1 : ℕ) : ℝ) : ℂ) * logarithmicGraphStep + logarithmicGraphStep =
              z - ((r : ℝ) : ℂ) * logarithmicGraphStep := by push_cast; ring
          have hstep := hneg_next (z - (((r + 1 : ℕ) : ℝ) : ℂ) * logarithmicGraphStep)
            (hshift_in (r + 1) hr) (heq ▸ hshift_in r (by omega))
          unfold sublinearSepSeparation at hstep; rw [heq] at hstep
          exact ⟨by linarith only [hle, hstep], fun _ => by linarith only [hle, hstep]⟩
      exact (hind (m + 1) le_rfl).2 (Nat.succ_pos m)
    have hz0_eq : z - (((m + 1 : ℕ) : ℝ) : ℂ) * logarithmicGraphStep = (z.re : ℂ) + (φ₀ : ℂ) * I := by
      apply Complex.ext <;> simp [φ₀, logarithmicGraphStep]
    have hrb := hre_in_Ω z.re (by linarith only [hw.1, (abs_lt.mp hre_d).1, hδ_le])
      (by linarith only [hw.2.1, (abs_lt.mp hre_d).2, hδ_le])
    have hz0_Ω : (z.re : ℂ) + (φ₀ : ℂ) * I ∈ Ω_g :=
      ⟨by simp; exact hrb.1, by simp; exact hrb.2, by simp; nlinarith only [hφ₀_lo, hN24, hpi3],
       by have : -(2 * Real.pi * (N : ℝ)) + 2 * Real.pi * (N : ℝ) = 0 := by ring
          simp; linarith only [hφ₀_hi, this]⟩
    rw [hz0_eq, (hagree_next _ (hz0_eq ▸ hshift_in (m + 1) le_rfl) hz0_Ω).2] at hu_lt
    refine hΨ_avoid (ιV (Φ_next z)) z (u_next z) hrad.1 hrad.2 hrb.1 hrb.2
      (hgr_next z (by simp only [pstarSCU, mem_iUnion, exists_prop]; exact ⟨w, hw, hzw⟩))
      ⟨φ₀, hφ₀_lo, hφ₀_hi, ?_, hu_lt⟩
    rw [← hz0_eq]; dsimp only [logarithmicGraphStep]
    rw [Complex.exp_sub, Complex.ofReal_natCast, Complex.exp_nat_mul,
      show Complex.exp (2 * Real.pi * I) = 1 from Complex.exp_two_pi_mul_I, one_pow, div_one]
  intro z hz hzim hE
  have hcont_at : ContinuousAt (ιV ∘ Φ_next) z := by
    have hev : Y ∘ (ιV ∘ Φ_next) =ᶠ[𝓝 z] fun ζ => Y y + T_sc.symm (logarithmicGraph u_next ζ) := by
      filter_upwards [(pstarSCU_isOpen _ _ _ _ _ _).mem_nhds hz] with ζ hζ
      have h1 := congrArg T_sc.symm (hgr_next ζ hζ); rw [T_sc.symm_apply_apply] at h1
      change Y (ιV (Φ_next ζ)) = _; rw [← h1]; abel
    have hY_at : ContinuousAt (Y ∘ (ιV ∘ Φ_next)) z :=
      (continuousAt_const.add (T_sc.symm.continuous.continuousAt.comp
        (logarithmicGraph_contDiffAt (hmg_next.smooth z hz)).continuousAt)).congr hev.symm
    exact d.closedEmbedding.isEmbedding.isInducing.continuousAt_iff.mpr hY_at
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.isOpen_iff.mp (pstarSCU_isOpen _ _ _ _ _ _) z hz
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.eventually_nhds_iff.mp (hcont_at.eventually (oh.open_Ehat.mem_nhds hE))
  set m₀ : ℕ := Nat.floor (z.im / (2 * Real.pi))
  have hm₀_le : (m₀ : ℝ) * (2 * Real.pi) ≤ z.im := (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  have hm₀_hi : z.im < ((m₀ : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
  let η : ℝ := min (δ₁ / 2) (min (δ₂ / 2) ((((m₀ : ℝ) + 1) * (2 * Real.pi) - z.im) / 2))
  have hη_pos : 0 < η := lt_min (by positivity) (lt_min (by positivity) (by linarith only [hm₀_hi]))
  let z' : ℂ := z + (η : ℂ) * I
  have hz'_dist : dist z' z = η := by
    rw [dist_eq_norm, show z' - z = (η : ℂ) * I by dsimp only [z']; ring,
      norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hη_pos.le]
  have hz'_U : z' ∈ pstarSCU x_0 x_right (pstarSCSlope M_sh) δ_EP N (n + 1) :=
    hball₁ (by rw [mem_ball, hz'_dist]; exact (min_le_left _ _).trans_lt (by linarith only [hδ₁]))
  have hz'_E : ιV (Φ_next z') ∈ oh.Ehat :=
    hball₂ (by rw [hz'_dist]; exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith only [hδ₂]))
  have hz'_im : z'.im = z.im + η := by simp [z']
  have hz'_not_int : ∀ m : ℕ, z'.im ≠ (m : ℝ) * (2 * Real.pi) := by
    intro m hm
    have h1 : (m₀ : ℝ) * (2 * Real.pi) < z'.im := by linarith only [hm₀_le, hη_pos, hz'_im]
    have h2 : z'.im < ((m₀ : ℝ) + 1) * (2 * Real.pi) := by
      have hη_le : η ≤ (((m₀ : ℝ) + 1) * (2 * Real.pi) - z.im) / 2 := (min_le_right _ _).trans (min_le_right _ _)
      linarith only [hz'_im, hη_le, hm₀_hi]
    rw [hm] at h1 h2
    have hlt1 : (m₀ : ℝ) < (m : ℝ) := lt_of_mul_lt_mul_right h1 (by positivity)
    have hlt2 : (m : ℝ) < (m₀ : ℝ) + 1 := lt_of_mul_lt_mul_right h2 (by positivity)
    have hm1 : m₀ < m := by exact_mod_cast hlt1
    have hm2 : m < m₀ + 1 := by exact_mod_cast hlt2
    omega
  exact hstrict z' hz'_U (by linarith only [hzim, hη_pos, hz'_im]) hz'_not_int hz'_E

/-! ## 3. Main Height-Capped Convex-Trapezoid Induction (`pstar_sc_trapezoid_induction`) -/

theorem pstar_sc_trapezoid_induction
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀)
    {y : M} {s R_loc t : ℝ} {N : ℕ} {ε C₂ C₃ C₁bar M_sh N_α x_0 x_right B_uts : ℝ}
    (hN : 2 * utsGrowthSheets + 24 ≤ (N : ℝ))
    (hs : 0 < s) (hε0 : 0 < ε) (hε1000 : ε ≤ 1 / 1000)
    (hNε : 2 * Real.pi * (N : ℝ) * ε ≤ 1 / 100)
    (hC₂ : 8 ≤ C₂) (hC₁bar : 1 ≤ C₁bar) (hM : 1 ≤ M_sh) (hNα : 10 < N_α)
    (hRloc_ball : dist (coordinateToEuclidean (Y y)) 0 + R_loc < 2 * r)
    (ht_pos : 0 < t) (hRloc_t : 64 * C₂ * t < R_loc)
    (g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃)
    (oh : ThinSlabOtherHalfData d g)
    {V₀ : Type} [TopologicalSpace V₀] [T2Space V₀] [ChartedSpace ℂ V₀]
    [IsManifold 𝓘(ℝ,ℂ) ∞ V₀]
    (g_m : SmoothRiemannianMetric 𝓘(ℝ,ℂ) V₀)
    (ιV : V₀ → M) (yV : V₀) (hιV_y : ιV yV = y)
    (hEmbV : IsEmbedding (Y ∘ ιV))
    (hSmV : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ (Y ∘ ιV))
    (hIsoV : ∀ (q : V₀) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ (Y ∘ ιV)) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ (Y ∘ ιV)) q w⟫ =
      g_m.inner q v w)
    (hRegV : ∀ q : V₀, RegularImmersionChart (Y ∘ ιV) (chartAt ℂ q))
    (hMinV : ∀ q : V₀, coordinateMeanCurvature ((Y ∘ ιV) ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {N_V : V₀ → SurfaceEuclideanSpace} (hN_cont : Continuous N_V) (hN_unit : ∀ q, ‖N_V q‖ = 1)
    (hN_perp : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ ((Y ∘ ιV) ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N_V q⟫ = 0)
    (hCurvV : ∀ q : V₀, surfaceCurvatureScale (Y ∘ ιV) q = surfaceCurvatureScale Y (ιV q))
    (hPropV : ∀ (p : V₀) {ρ : ℝ}, 0 ≤ ρ →
      dist (coordinateToEuclidean (Y (ιV p))) 0 + 2 * ρ < 2 * r →
      IsClosed (range (Y ∘ ιV) ∩ closedBall ((Y ∘ ιV) p) ρ))
    (hEdistV : ∀ (p : V₀) {ρ : ℝ}, 0 < ρ →
      dist (coordinateToEuclidean (Y (ιV p))) 0 + ρ < 2 * r →
      ∀ q : V₀, riemannianEDistOf g_m p q < ENNReal.ofReal ρ ↔
        thinSlabIntrinsicEDist d (ιV p) (ιV q) < ENNReal.ofReal ρ)
    (hcurv_amb : ∀ q : M, q ∈ oh.SigmaMinus ∪ oh.Ehat →
      8 * s < dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) →
      dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) < 12 * t →
      surfaceCurvatureScale Y q ≤
        C₁bar / dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)))
    {T_sc : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} {Ψ_gV : ℂ → V₀} {u_g : ℂ → ℝ}
    (hTsc_orth : ∀ a b, T_sc a ⬝ᵥ T_sc b = a ⬝ᵥ b)
    (hΨ_inj : InjOn Ψ_gV (almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (-(2 * Real.pi * (N : ℝ))) N))
    (hΨ_gr : ∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (-(2 * Real.pi * (N : ℝ))) N,
      T_sc (Y (ιV (Ψ_gV w)) - Y y) = logarithmicGraph u_g w)
    (hΨ_sl : ∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (-(2 * Real.pi * (N : ℝ))) N,
      ‖utsMgSlope u_g w‖ ≤ ε)
    (hΨ_mg : SublinearSepMinimalGraph u_g
      (almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (-(2 * Real.pi * (N : ℝ))) N))
    (hΨ_ht : ∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (-(2 * Real.pi * (N : ℝ))) N,
      |u_g w| ≤ 3 * s + ε * Real.exp w.re)
    (hΨ_curv : ∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (-(2 * Real.pi * (N : ℝ))) N,
      surfaceCurvatureScale Y (ιV (Ψ_gV w)) ≤ ε / Real.exp w.re)
    (hΨ_neg : ∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (-(2 * Real.pi * (N : ℝ))) N,
      w + logarithmicGraphStep ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (-(2 * Real.pi * (N : ℝ))) N →
      sublinearSepSeparation u_g w < 0)
    (hΨ_buf : ∀ w ∈ almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) (-(2 * Real.pi)) 1,
      ιV (Ψ_gV w) ∈ oh.SigmaMinus)
    (hΨ_avoid : ∀ (q : M) (w : ℂ) (h_q : ℝ),
      2 * s < dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) →
      dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) < R_loc / (5 * C₂) →
      Real.log (s / 4) < w.re → w.re < Real.log (R_loc / (2 * C₂)) →
      T_sc (Y q - Y y) = ![(Complex.exp w).re, (Complex.exp w).im, h_q] →
      (∃ φ₀ : ℝ, -(2 * Real.pi) < φ₀ ∧ φ₀ < 0 ∧
        Complex.exp ((w.re : ℂ) + (φ₀ : ℂ) * I) = Complex.exp w ∧
        h_q < u_g ((w.re : ℂ) + (φ₀ : ℂ) * I)) →
      q ∉ oh.Ehat)
    (hrot : ∀ (x₀ φ₀ : ℝ) (u : ℂ → ℝ),
      SublinearSepMinimalGraph u
        {z : ℂ | |z.re - x₀| < N_α + 1 ∧ |z.im - φ₀| < Real.pi * N_α + 2 * Real.pi + 1} →
      (∀ z : ℂ, |z.re - x₀| < N_α → |z.im - φ₀| < Real.pi * N_α → sublinearSepSeparation u z < 0) →
      sublinearSepGradSq (fun w => Real.log (-sublinearSepSeparation u w)) ((x₀ : ℂ) + (φ₀ : ℂ) * I) ≤
        (pstarSCAlpha M_sh) ^ 2)
    (hx0_lo : Real.log (100 * s) ≤ x_0) (hx0_lt : x_0 < x_right) (hxR_hi : x_right ≤ Real.log (t / 4))
    (hB_nn : 0 ≤ B_uts)
    (hB_small : pstarSCDepthFactor M_sh N_α (1 / (64000 * C₁bar)) * B_uts ≤ 1 / (40000000 * C₁bar))
    (huts_base : ∀ x ∈ Icc x_0 x_right,
      -sublinearSepSeparation u_g ((x : ℂ) + (-(3 * Real.pi) : ℂ) * I) ≤ B_uts * Real.exp x)
    (k : ℕ) :
    let Ω_g := almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (-(2 * Real.pi * (N : ℝ))) N
    let c := pstarSCSlope M_sh
    let δ_EP : ℝ := 1 / (32000 * C₁bar)
    let Δφ : ℝ := δ_EP / 4
    let T_k : Set ℂ := {z : ℂ | x_0 ≤ z.re ∧ z.re ≤ x_right ∧
      -(2 * Real.pi * (N : ℝ) - 2) ≤ z.im ∧ z.im ≤ -Real.pi + (k : ℝ) * Δφ ∧
      z.im ≤ c * (z.re - x_0)}
    let U_k : Set ℂ := ⋃ w ∈ T_k, ball w δ_EP
    ∃ (Φ_k : ℂ → V₀) (u_k : ℂ → ℝ),
      (∀ z ∈ U_k, T_sc (Y (ιV (Φ_k z)) - Y y) = logarithmicGraph u_k z) ∧
      SublinearSepMinimalGraph u_k U_k ∧
      (∀ z ∈ U_k, z + logarithmicGraphStep ∈ U_k → sublinearSepSeparation u_k z < 0) ∧
      (∀ z ∈ U_k, z ∈ Ω_g → Φ_k z = Ψ_gV z ∧ u_k z = u_g z) ∧
      (∀ z ∈ U_k, 0 ≤ z.im → ιV (Φ_k z) ∈ oh.SigmaMinus ∧ ιV (Φ_k z) ∉ oh.Ehat) := by
  intro Ω_g c δ_EP Δφ
  change ∃ (Φ_k : ℂ → V₀) (u_k : ℂ → ℝ),
    (∀ z ∈ pstarSCU x_0 x_right c δ_EP N k, T_sc (Y (ιV (Φ_k z)) - Y y) = logarithmicGraph u_k z) ∧
    SublinearSepMinimalGraph u_k (pstarSCU x_0 x_right c δ_EP N k) ∧
    (∀ z ∈ pstarSCU x_0 x_right c δ_EP N k, z + logarithmicGraphStep ∈ pstarSCU x_0 x_right c δ_EP N k →
      sublinearSepSeparation u_k z < 0) ∧
    (∀ z ∈ pstarSCU x_0 x_right c δ_EP N k, z ∈ Ω_g → Φ_k z = Ψ_gV z ∧ u_k z = u_g z) ∧
    (∀ z ∈ pstarSCU x_0 x_right c δ_EP N k, 0 ≤ z.im → ιV (Φ_k z) ∈ oh.SigmaMinus ∧ ιV (Φ_k z) ∉ oh.Ehat)
  have hpi := Real.pi_pos
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  have hC₁_pos : 0 < C₁bar := by linarith only [hC₁bar]
  have hδ_pos : 0 < δ_EP := by dsimp only [δ_EP]; positivity
  have hδ_le : δ_EP ≤ 1 / 32000 := by
    dsimp only [δ_EP]; exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith only [hC₁bar])
  have hN4 : 4 ≤ N := by
    have : (4 : ℝ) ≤ (N : ℝ) := by linarith only [hN, utsGrowthSheets_gt_ten]
    exact_mod_cast this
  have hN_ge24 : (24 : ℝ) ≤ (N : ℝ) := by linarith only [hN, utsGrowthSheets_gt_ten]
  have h100s_lt_t4 : 100 * s < t / 4 := by
    have h1 := Real.exp_lt_exp.mpr (hx0_lo.trans_lt (hx0_lt.trans_le hxR_hi))
    rwa [Real.exp_log (by positivity), Real.exp_log (by positivity)] at h1
  have hRloc_100 : 100 * C₂ * s < R_loc := by nlinarith only [h100s_lt_t4, hRloc_t, hC₂_pos, hs]
  have hΩ_open : IsOpen Ω_g :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt Complex.continuous_re continuous_const).inter
        ((isOpen_lt continuous_const Complex.continuous_im).inter
          (isOpen_lt Complex.continuous_im continuous_const)))
  have hΩ_conv : Convex ℝ Ω_g := by
    intro a ha b hb t₁ t₂ ht₁ ht₂ hsum
    simp only [Ω_g, almostFlatLogRegion, Set.mem_ofPred_eq] at ha hb ⊢
    simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    have hlt : ∀ {p q b₀ : ℝ}, b₀ < p → b₀ < q → b₀ < t₁ * p + t₂ * q := fun {p q b₀} hp hq => by
      rcases eq_or_lt_of_le ht₁ with rfl | h1
      · have h2 : t₂ = 1 := by linarith only [hsum]
        rw [h2]; linarith only [hq]
      · have hp1 := mul_lt_mul_of_pos_left hp h1
        have hq2 := mul_le_mul_of_nonneg_left hq.le ht₂
        have hb0 : (t₁ + t₂) * b₀ = b₀ := by rw [hsum, one_mul]
        linarith only [hp1, hq2, hb0]
    have hgt : ∀ {p q b₀ : ℝ}, p < b₀ → q < b₀ → t₁ * p + t₂ * q < b₀ := fun {p q b₀} hp hq => by
      rcases eq_or_lt_of_le ht₁ with rfl | h1
      · have h2 : t₂ = 1 := by linarith only [hsum]
        rw [h2]; linarith only [hq]
      · have hp1 := mul_lt_mul_of_pos_left hp h1
        have hq2 := mul_le_mul_of_nonneg_left hq.le ht₂
        have hb0 : (t₁ + t₂) * b₀ = b₀ := by rw [hsum, one_mul]
        linarith only [hp1, hq2, hb0]
    exact ⟨hlt ha.1 hb.1, hgt ha.2.1 hb.2.1, hlt ha.2.2.1 hb.2.2.1, hgt ha.2.2.2 hb.2.2.2⟩
  have hre_in_Ω : ∀ x : ℝ, x_0 - 1 ≤ x → x ≤ x_right + 1 →
      Real.log (s / 4) < x ∧ x < Real.log (R_loc / (2 * C₂)) := by
    intro x hlo hhi
    have he3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    constructor
    · have h1 : s / 4 * Real.exp 1 < 100 * s := by nlinarith only [he3, hs]
      have h2 := Real.log_lt_log (by positivity) h1
      rw [Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp] at h2
      linarith only [h2, hx0_lo, hlo]
    · have h1 : t / 4 * Real.exp 1 < R_loc / (2 * C₂) := by
        rw [lt_div_iff₀ (by positivity : 0 < 2 * C₂)]
        have hCt : 0 < C₂ * t := mul_pos hC₂_pos ht_pos
        nlinarith only [he3, hRloc_t, hCt]
      have h2 := Real.log_lt_log (by positivity) h1
      rw [Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp] at h2
      linarith only [h2, hxR_hi, hhi]
  let z_base : ℂ := (x_0 : ℂ) + (-(3 * Real.pi) : ℂ) * I
  have hz_base_in : z_base ∈ pstarSCT x_0 x_right c (δ_EP / 4) N 0 :=
    ⟨by simp [z_base], by simp [z_base]; exact hx0_lt.le, by simp [z_base]; nlinarith only [hN_ge24, hpi3],
     by simp [z_base]; linarith only [hpi], by simp [z_base]; linarith only [hpi]⟩
  have hz_base_step : z_base + logarithmicGraphStep ∈ pstarSCT x_0 x_right c (δ_EP / 4) N 0 :=
    ⟨by simp [z_base, logarithmicGraphStep], by simp [z_base, logarithmicGraphStep]; exact hx0_lt.le,
     by simp [z_base, logarithmicGraphStep]; nlinarith only [hN_ge24, hpi3],
     by simp [z_base, logarithmicGraphStep]; linarith only [hpi],
     by simp [z_base, logarithmicGraphStep]; linarith only [hpi]⟩
  induction k with
  | zero =>
    have hU0_sub : pstarSCU x_0 x_right c δ_EP N 0 ⊆ Ω_g := by
      intro z hz
      simp only [pstarSCU, mem_iUnion, exists_prop] at hz
      obtain ⟨w, hw, hzw⟩ := hz
      have hre_d : |z.re - w.re| < δ_EP := (Complex.abs_re_le_norm (z - w)).trans_lt (mem_ball_iff_norm.mp hzw)
      have him_d : |z.im - w.im| < δ_EP := (Complex.abs_im_le_norm (z - w)).trans_lt (mem_ball_iff_norm.mp hzw)
      have hre_b := hre_in_Ω z.re (by linarith only [hw.1, (abs_lt.mp hre_d).1, hδ_le])
        (by linarith only [hw.2.1, (abs_lt.mp hre_d).2, hδ_le])
      refine ⟨hre_b.1, hre_b.2, by linarith only [hw.2.2.1, (abs_lt.mp him_d).1, hδ_le], ?_⟩
      have h1 : w.im ≤ -Real.pi := by simpa using hw.2.2.2.1
      have h2 : -(2 * Real.pi * (N : ℝ)) + 2 * Real.pi * (N : ℝ) = 0 := by ring
      linarith only [h1, (abs_lt.mp him_d).2, hδ_le, hpi3, h2]
    refine ⟨Ψ_gV, u_g, fun z hz => hΨ_gr z (hU0_sub hz),
      ⟨fun z hz => hΨ_mg.smooth z (hU0_sub hz), fun z hz => hΨ_mg.minimal z (hU0_sub hz),
       fun z hz => hΨ_mg.gradient z (hU0_sub hz)⟩,
      fun z hz hzs => hΨ_neg z (hU0_sub hz) (hU0_sub hzs),
      fun _ _ _ => ⟨rfl, rfl⟩, fun z hz hzim => ?_⟩
    exfalso
    simp only [pstarSCU, mem_iUnion, exists_prop] at hz
    obtain ⟨w, hw, hzw⟩ := hz
    have him_d : |z.im - w.im| < δ_EP := (Complex.abs_im_le_norm (z - w)).trans_lt (mem_ball_iff_norm.mp hzw)
    have h1 : w.im ≤ -Real.pi := by simpa using hw.2.2.2.1
    linarith only [h1, (abs_lt.mp him_d).2, hδ_le, hpi3, hzim]
  | succ n ih =>
    obtain ⟨Φ_n, u_n, hgr_n, hmg_n, hneg_n, hagree_n, hpos_n⟩ := ih
    have hdepth_w := fun (w : ℂ) (hw : w ∈ pstarSCT x_0 x_right c (δ_EP / 4) N (n + 1)) (hw_im : -(Real.pi / 2) ≤ w.im) =>
      pstar_sc_step_depth hN_ge24 hN4 hs hε1000 hC₁bar hM hNα hx0_lo hB_nn hB_small hre_in_Ω
        hTsc_orth hΨ_ht hrot huts_base hgr_n hmg_n hneg_n hagree_n hw hw_im
    have hEP_w := fun (w : ℂ) (hw : w ∈ pstarSCT x_0 x_right c (δ_EP / 4) N (n + 1)) (hw_im : -(Real.pi / 2) ≤ w.im) => by
      obtain ⟨hw₁_Ω, -, hw₁_lo, hw₁_hi, hdiff_le, -, hdw_ge, hdw_le⟩ := hdepth_w w hw hw_im
      exact pstar_sc_step_ep_local d hN hs hε0 hε1000 hNε hC₂ hC₁bar hRloc_ball ht_pos hRloc_t hRloc_100
        hx0_lo hxR_hi hre_in_Ω g oh g_m ιV yV hιV_y hEmbV hSmV hIsoV hRegV hMinV hN_cont hN_unit hN_perp
        hCurvV hPropV hEdistV hcurv_amb hTsc_orth hΨ_inj hΨ_gr hΨ_sl hΨ_mg hΨ_ht hΨ_curv hΨ_buf
        hgr_n hagree_n hpos_n hw hw_im hw₁_Ω hw₁_lo hw₁_hi hdiff_le hdw_ge hdw_le
    -- Step C: Glue all local balls `{ball w δ_EP | w ∈ T_{n+1}}` onto `(Φ_n, u_n)`.
    have hloc_all : ∀ w ∈ pstarSCT x_0 x_right c (δ_EP / 4) N (n + 1), ∃ (Φ_w : ℂ → V₀) (u_w : ℂ → ℝ),
        Φ_w w = Φ_n w ∧
        (∀ z ∈ ball w δ_EP, T_sc ((Y ∘ ιV) (Φ_w z) - (Y ∘ ιV) yV) = logarithmicGraph u_w z) ∧
        SublinearSepMinimalGraph u_w (ball w δ_EP) := by
      intro w hw
      by_cases hlow : w.im < -(Real.pi / 2)
      · have hB_Ω : ball w δ_EP ⊆ Ω_g := by
          intro z hz
          have hre_d : |z.re - w.re| < δ_EP := (Complex.abs_re_le_norm (z - w)).trans_lt (mem_ball_iff_norm.mp hz)
          have him_d : |z.im - w.im| < δ_EP := (Complex.abs_im_le_norm (z - w)).trans_lt (mem_ball_iff_norm.mp hz)
          have hrb := hre_in_Ω z.re (by linarith only [hw.1, (abs_lt.mp hre_d).1, hδ_le])
            (by linarith only [hw.2.1, (abs_lt.mp hre_d).2, hδ_le])
          refine ⟨hrb.1, hrb.2, by linarith only [hw.2.2.1, (abs_lt.mp him_d).1, hδ_le], ?_⟩
          have : -(2 * Real.pi * (N : ℝ)) + 2 * Real.pi * (N : ℝ) = 0 := by ring
          linarith only [hlow, (abs_lt.mp him_d).2, hδ_le, hpi3, this]
        exact ⟨Ψ_gV, u_g, (hagree_n w (pstarSCT_succ_subset hN_ge24 hδ_pos hδ_le hw) (hB_Ω (mem_ball_self hδ_pos))).1.symm,
          fun z hz => by simp only [Function.comp_apply, hιV_y]; exact hΨ_gr z (hB_Ω hz),
          ⟨fun z hz => hΨ_mg.smooth z (hB_Ω hz), fun z hz => hΨ_mg.minimal z (hB_Ω hz),
           fun z hz => hΨ_mg.gradient z (hB_Ω hz)⟩⟩
      · push Not at hlow
        obtain ⟨Φ_loc, u_loc, h1, h2, h3, -⟩ := hEP_w w hw hlow
        exact ⟨Φ_loc, u_loc, h1, fun z hz => by simp only [Function.comp_apply, hιV_y]; exact h2 z hz, h3⟩
    have hU_ext_eq : pstarSCU x_0 x_right c δ_EP N n ∪ ⋃ w ∈ pstarSCT x_0 x_right c (δ_EP / 4) N (n + 1), ball w δ_EP =
        pstarSCU x_0 x_right c δ_EP N (n + 1) :=
      union_eq_right.mpr (biUnion_subset_biUnion_left (pstarSCT_mono (by positivity) (Nat.le_succ n)))
    obtain ⟨Φ_next, u_next, -, hagree_prev, hgr_next', hmg_next', -⟩ :=
      pstar_surface_convex_ball_glue g_m hEmbV hSmV hIsoV hRegV yV hTsc_orth hδ_pos
        (pstarSCU_isOpen _ _ _ _ _ _) (pstarSCU_convex _ _ _ _ _ _)
        (pstarSCT_succ_subset hN_ge24 hδ_pos hδ_le) (pstarSCT_convex _ _ _ _ _ _)
        (fun z hz => by simp only [Function.comp_apply, hιV_y]; exact hgr_n z hz) hmg_n hloc_all
    rw [hU_ext_eq] at hgr_next' hmg_next'
    have hgr_next : ∀ z ∈ pstarSCU x_0 x_right c δ_EP N (n + 1), T_sc (Y (ιV (Φ_next z)) - Y y) = logarithmicGraph u_next z :=
      fun z hz => by have := hgr_next' z hz; simp only [Function.comp_apply, hιV_y] at this; exact this
    -- Step D: Invariants 4 (`Φ_next = Ψ_gV` on `Ω_g`) and 3 (`sublinearSepSeparation u_next < 0`).
    have hagree_next : ∀ z ∈ pstarSCU x_0 x_right c δ_EP N (n + 1), z ∈ Ω_g → Φ_next z = Ψ_gV z ∧ u_next z = u_g z := by
      have hdisj := pstar_surface_log_graph_unique_or_disjoint g_m hEmbV hSmV hIsoV hRegV yV hTsc_orth
        ((pstarSCU_isOpen _ _ _ _ _ _).inter hΩ_open) ((pstarSCU_convex _ _ _ _ _ _).inter hΩ_conv).isPreconnected
        (fun z hz => hmg_next'.smooth z hz.1) (fun z hz => hΨ_mg.smooth z hz.2)
        (fun z hz => by simp only [Function.comp_apply, hιV_y]; exact hgr_next z hz.1)
        (fun z hz => by simp only [Function.comp_apply, hιV_y]; exact hΨ_gr z hz.2)
      have hbase_Un : z_base ∈ pstarSCU x_0 x_right c δ_EP N n := by
        simp only [pstarSCU, mem_iUnion, exists_prop]
        exact ⟨z_base, pstarSCT_mono (by positivity) (Nat.zero_le n) hz_base_in, mem_ball_self hδ_pos⟩
      have hbase_Ω : z_base ∈ Ω_g := by
        have hrb := hre_in_Ω x_0 (by linarith) (by linarith only [hx0_lt])
        exact ⟨by simp [z_base]; exact hrb.1, by simp [z_base]; exact hrb.2,
          by simp [z_base]; nlinarith only [hN_ge24, hpi3],
          by simp [z_base]; linarith only [hpi]⟩
      have hbase_Un1 : z_base ∈ pstarSCU x_0 x_right c δ_EP N (n + 1) := by
        simp only [pstarSCU, mem_iUnion, exists_prop]
        exact ⟨z_base, pstarSCT_mono (by positivity) (Nat.zero_le (n + 1)) hz_base_in, mem_ball_self hδ_pos⟩
      have hbase_eq : Φ_next z_base = Ψ_gV z_base :=
        (hagree_prev z_base hbase_Un).1.trans (hagree_n z_base hbase_Un hbase_Ω).1
      rcases hdisj with hall | hne
      · exact fun z hz1 hz2 => hall z ⟨hz1, hz2⟩
      · exact absurd hbase_eq (hne z_base ⟨hbase_Un1, hbase_Ω⟩).1
    have hneg_next : ∀ z ∈ pstarSCU x_0 x_right c δ_EP N (n + 1),
        z + logarithmicGraphStep ∈ pstarSCU x_0 x_right c δ_EP N (n + 1) → sublinearSepSeparation u_next z < 0 := by
      let V_sep : Set ℂ := pstarSCU x_0 x_right c δ_EP N (n + 1) ∩
        ((fun z => z + logarithmicGraphStep) ⁻¹' pstarSCU x_0 x_right c δ_EP N (n + 1))
      have hV_open : IsOpen V_sep :=
        (pstarSCU_isOpen _ _ _ _ _ _).inter ((pstarSCU_isOpen _ _ _ _ _ _).preimage (continuous_id.add continuous_const))
      have hV_conv : Convex ℝ V_sep := by
        refine (pstarSCU_convex _ _ _ _ _ _).inter fun a ha b hb t₁ t₂ ht₁ ht₂ hsum => ?_
        change t₁ • a + t₂ • b + logarithmicGraphStep ∈ pstarSCU x_0 x_right c δ_EP N (n + 1)
        have heq : t₁ • a + t₂ • b + logarithmicGraphStep =
            t₁ • (a + logarithmicGraphStep) + t₂ • (b + logarithmicGraphStep) := by
          apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.real_smul,
            Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
          · linear_combination -logarithmicGraphStep.re * hsum
          · linear_combination -logarithmicGraphStep.im * hsum
        rw [heq]; exact pstarSCU_convex _ _ _ _ _ _ ha hb ht₁ ht₂ hsum
      have hbase_V : z_base ∈ V_sep := by
        refine ⟨?_, ?_⟩ <;> simp only [pstarSCU, mem_iUnion, exists_prop, mem_preimage]
        · exact ⟨z_base, pstarSCT_mono (by positivity) (Nat.zero_le (n + 1)) hz_base_in, mem_ball_self hδ_pos⟩
        · exact ⟨z_base + logarithmicGraphStep, pstarSCT_mono (by positivity) (Nat.zero_le (n + 1)) hz_base_step, mem_ball_self hδ_pos⟩
      have hbase_neg : sublinearSepSeparation u_next z_base < 0 := by
        have hrb := hre_in_Ω x_0 (by linarith) (by linarith only [hx0_lt])
        have h0 : -(2 * Real.pi * (N : ℝ)) + 2 * Real.pi * (N : ℝ) = 0 := by ring
        have hΩ1 : z_base ∈ Ω_g := ⟨by simp [z_base]; exact hrb.1, by simp [z_base]; exact hrb.2,
          by simp [z_base]; nlinarith only [hN_ge24, hpi3], by simp [z_base]; linarith only [hpi, h0]⟩
        have hΩ2 : z_base + logarithmicGraphStep ∈ Ω_g :=
          ⟨by simp [z_base, logarithmicGraphStep]; exact hrb.1, by simp [z_base, logarithmicGraphStep]; exact hrb.2,
           by simp [z_base, logarithmicGraphStep]; nlinarith only [hN_ge24, hpi3],
           by simp [z_base, logarithmicGraphStep]; linarith only [hpi, h0]⟩
        unfold sublinearSepSeparation
        rw [(hagree_next _ hbase_V.1 hΩ1).2, (hagree_next _ hbase_V.2 hΩ2).2]
        exact hΨ_neg z_base hΩ1 hΩ2
      have hdisj := pstar_surface_log_graph_unique_or_disjoint g_m hEmbV hSmV hIsoV hRegV yV hTsc_orth
        hV_open hV_conv.isPreconnected
        (fun z hz => hmg_next'.smooth z hz.1)
        (fun z hz => (hmg_next'.smooth _ hz.2).comp z (contDiffAt_id.add contDiffAt_const))
        (fun z hz => by simp only [Function.comp_apply, hιV_y]; exact hgr_next z hz.1)
        (fun z hz => by
          simp only [Function.comp_apply, hιV_y]; rw [hgr_next _ hz.2]
          unfold logarithmicGraph; ext i; fin_cases i
          · simp [logarithmicGraphStep, Complex.exp_add, Complex.exp_two_pi_mul_I]
          · simp [logarithmicGraphStep, Complex.exp_add, Complex.exp_two_pi_mul_I]
          · rfl)
      have hne_sep : ∀ z ∈ V_sep, sublinearSepSeparation u_next z ≠ 0 := by
        rcases hdisj with hall | hne
        · exfalso; have h2 := (hall z_base hbase_V).2
          dsimp only [Function.comp_apply, id_eq] at h2
          unfold sublinearSepSeparation at hbase_neg; linarith only [hbase_neg, h2]
        · intro z hz h0; exact (hne z hz).2 (by
            dsimp only [Function.comp_apply, id_eq]; unfold sublinearSepSeparation at h0; linarith only [h0])
      have hcont_sep : ContinuousOn (sublinearSepSeparation u_next) V_sep := fun z hz =>
        (((hmg_next'.smooth _ hz.2).comp z (contDiffAt_id.add contDiffAt_const)).continuousAt.sub
          (hmg_next'.smooth z hz.1).continuousAt).continuousWithinAt
      have hsub_neg : V_sep ⊆ {z : ℂ | sublinearSepSeparation u_next z < 0} := by
        intro z hz; change sublinearSepSeparation u_next z < 0; by_contra hge; push Not at hge
        have hpos : 0 < sublinearSepSeparation u_next z := lt_of_le_of_ne hge (hne_sep z hz).symm
        obtain ⟨z₀, hz₀, hz₀_eq⟩ := hV_conv.isPreconnected.intermediate_value hbase_V hz hcont_sep ⟨hbase_neg.le, hpos.le⟩
        exact hne_sep z₀ hz₀ hz₀_eq
      exact fun z hz1 hz2 => hsub_neg ⟨hz1, hz2⟩
    -- Step E: Invariant 5 (`oh.SigmaMinus \ oh.Ehat` for `0 ≤ z.im`).
    have hnotEhat_next := pstar_sc_step_avoid_ehat d hN_ge24 hs hC₂ hC₁bar ht_pos hRloc_t hx0_lo hxR_hi hre_in_Ω
      g oh g_m ιV yV hιV_y hEmbV hSmV hIsoV hRegV hTsc_orth hΨ_avoid hagree_prev hgr_next hmg_next'
      hneg_next hagree_next (fun w hw hw_im => (hdepth_w w hw hw_im).2.2.2.2.2.1)
    have hpos_next : ∀ z ∈ pstarSCU x_0 x_right c δ_EP N (n + 1), 0 ≤ z.im →
        ιV (Φ_next z) ∈ oh.SigmaMinus ∧ ιV (Φ_next z) ∉ oh.Ehat := by
      intro z hz hzim
      have hnE := hnotEhat_next z hz hzim
      refine ⟨?_, hnE⟩
      simp only [pstarSCU, mem_iUnion, exists_prop] at hz
      obtain ⟨w, hw, hzw⟩ := hz
      have him_d : |z.im - w.im| < δ_EP := (Complex.abs_im_le_norm (z - w)).trans_lt (mem_ball_iff_norm.mp hzw)
      have hw_im : -(Real.pi / 2) ≤ w.im := by linarith only [hzim, (abs_lt.mp him_d).2, hδ_le, hpi3]
      obtain ⟨Φ_loc, u_loc, hΦ_w, hΦ_gr, hΦ_mg, hΦ_dist⟩ := hEP_w w hw hw_im
      have hdisj := pstar_surface_log_graph_unique_or_disjoint g_m hEmbV hSmV hIsoV hRegV yV hTsc_orth
        isOpen_ball (convex_ball w δ_EP).isPreconnected
        (fun ζ hζ => hmg_next'.smooth ζ (by simp only [pstarSCU, mem_iUnion, exists_prop]; exact ⟨w, hw, hζ⟩))
        hΦ_mg.smooth
        (fun ζ hζ => by simp only [Function.comp_apply, hιV_y]; exact hgr_next ζ (by simp only [pstarSCU, mem_iUnion, exists_prop]; exact ⟨w, hw, hζ⟩))
        (fun ζ hζ => by simp only [Function.comp_apply, hιV_y]; exact hΦ_gr ζ hζ)
      have hΦ_eq : Φ_next z = Φ_loc z := by
        rcases hdisj with hall | hne
        · exact (hall z hzw).1
        · exfalso; exact (hne w (mem_ball_self hδ_pos)).1
            ((hagree_prev w (pstarSCT_succ_subset hN_ge24 hδ_pos hδ_le hw)).1.trans hΦ_w.symm)
      have hdist_z : riemannianEDistOf g_m (Φ_n w) (Φ_next z) ≤ ENNReal.ofReal ((1 / (2000 * C₁bar)) * Real.exp w.re) := by
        rw [hΦ_eq]; exact hΦ_dist z hzw
      obtain ⟨-, -, -, -, -, -, hdw_ge, hdw_le⟩ := hdepth_w w hw hw_im
      set r_w : ℝ := (1 / (2000 * C₁bar)) * Real.exp w.re
      have hrw_pos : 0 < r_w := by dsimp only [r_w]; positivity
      have hrw_le : r_w ≤ Real.exp w.re / 2000 := by
        dsimp only [r_w]
        have h1 : 1 / (2000 * C₁bar) ≤ (1 / 2000 : ℝ) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith only [hC₁bar])
        nlinarith only [h1, Real.exp_pos w.re]
      have hexp_100 : 100 * s ≤ Real.exp w.re := by
        rw [← Real.exp_log (by positivity : 0 < 100 * s)]; exact Real.exp_le_exp.mpr (hx0_lo.trans hw.1)
      have hexp_t4 : Real.exp w.re ≤ t / 4 := by
        rw [← Real.exp_log (by positivity : 0 < t / 4)]; exact Real.exp_le_exp.mpr (hw.2.1.trans hxR_hi)
      have hinside : dist (coordinateToEuclidean (Y (ιV (Φ_n w)))) 0 + 2 * r_w < 2 * r := by
        have htri := dist_triangle (coordinateToEuclidean (Y (ιV (Φ_n w)))) (coordinateToEuclidean (Y y)) 0
        nlinarith only [htri, hdw_le, hrw_le, hexp_t4, hRloc_t, hC₂, hRloc_ball, ht_pos]
      have hdist_M : thinSlabIntrinsicEDist d (ιV (Φ_n w)) (ιV (Φ_next z)) < ENNReal.ofReal (2 * r_w) :=
        (hEdistV (Φ_n w) (by positivity) hinside (Φ_next z)).mp
          (hdist_z.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith only [hrw_pos])))
      by_cases hneg_im : w.im < 0
      · have hw_buf : w ∈ almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) (-(2 * Real.pi)) 1 := by
          have h1 : 5 * s < Real.exp w.re := by linarith only [hexp_100, hs]
          have h2 : Real.exp w.re < R_loc / (6 * C₂) := by
            rw [lt_div_iff₀ (by positivity : 0 < 6 * C₂)]; nlinarith only [hexp_t4, hRloc_t, hC₂_pos, ht_pos]
          exact ⟨by rw [← Real.log_exp w.re]; exact Real.log_lt_log (by positivity) h1,
            by rw [← Real.log_exp w.re]; exact Real.log_lt_log (Real.exp_pos _) h2,
            by linarith only [hw_im, hpi], by simpa using hneg_im⟩
        have hw_Ω : w ∈ Ω_g := by
          have hrb := hre_in_Ω w.re (by linarith only [hw.1]) (by linarith only [hw.2.1])
          refine ⟨hrb.1, hrb.2, by nlinarith only [hw_im, hN_ge24, hpi3], ?_⟩
          have : -(2 * Real.pi * (N : ℝ)) + 2 * Real.pi * (N : ℝ) = 0 := by ring
          linarith only [hneg_im, this]
        have hp2_S : ιV (Φ_n w) ∈ oh.SigmaMinus := by
          rw [(hagree_n w (pstarSCT_succ_subset hN_ge24 hδ_pos hδ_le hw) hw_Ω).1]; exact hΨ_buf w hw_buf
        have hp2_hi : dist (coordinateToEuclidean (Y (ιV (Φ_n w)))) (coordinateToEuclidean (Y y)) <
            R_loc / (16 * C₂) := by
          rw [lt_div_iff₀ (by positivity : 0 < 16 * C₂)]
          nlinarith only [hdw_le, hexp_t4, hRloc_t, hC₂_pos, ht_pos]
        rcases pstar_surface_ball_sub_SigmaMinus_union_Ehat d g oh hN hs hε0 hε1000 hNε hC₂ hRloc_100
            hp2_S (by linarith only [hdw_ge, hexp_100, hs]) hp2_hi (by positivity)
            (by linarith only [hrw_le, hdw_ge, Real.exp_pos w.re]) (ιV (Φ_next z)) hdist_M.le with hS | hE
        · exact hS
        · exact absurd hE hnE
      · push Not at hneg_im
        obtain ⟨hp2_S, hp2_nE⟩ := hpos_n w (pstarSCT_succ_subset hN_ge24 hδ_pos hδ_le hw) hneg_im
        have h32 : dist (coordinateToEuclidean (Y (ιV (Φ_n w)))) (coordinateToEuclidean (Y y)) * 3 / 2 <
            R_loc / (5 * C₂) := by
          rw [lt_div_iff₀ (by positivity : 0 < 5 * C₂)]
          nlinarith only [hdw_le, hexp_t4, hRloc_t, hC₂_pos, ht_pos]
        exact oh.intrinsic_ball_in_SigmaMinus _ hp2_S hp2_nE (by linarith only [hdw_ge, hexp_100, hs]) h32
          (hdist_M.le.trans (ENNReal.ofReal_le_ofReal (by linarith only [hrw_le, hdw_ge, Real.exp_pos w.re])))
    exact ⟨Φ_next, u_next, hgr_next, hmg_next', hneg_next, hagree_next, hpos_next⟩

end PStarSurfaceSCInduction
end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.pstar_sc_trapezoid_induction
