import TwoAxisHelicoid.PStarSurfaceSCInduction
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

/-- The angular extension part of the CM trapezoid induction on a single material manifold. A nearby uniform local chart at the same planar foot replaces all references to the topology of the opposite sector. The initial ordered graph supplies the depth estimate and is preserved throughout. -/
theorem the_full_material_logarithmic_trapezoid_is_generated_from_one_initial_ordered_multigraph_and_uniform_local_graphical_continuation_alone
    {M : Type} {Y : M → Fin 3→ℝ}
    {y : M} {s R_loc t : ℝ} {N : ℕ} {ε C₂ C₁bar M_sh N_α x_0 x_right B_uts : ℝ}
    (hN : 2 * utsGrowthSheets + 24 ≤ (N : ℝ))
    (hs : 0 < s) (hε1000 : ε ≤ 1 / 1000)
    (hC₂ : 8 ≤ C₂) (hC₁bar : 1 ≤ C₁bar) (hM : 1 ≤ M_sh) (hNα : 10 < N_α)
    (ht_pos : 0 < t) (hRloc_t : 64 * C₂ * t < R_loc)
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
    {T_sc : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} {Ψ_gV : ℂ → V₀} {u_g : ℂ → ℝ}
    (hTsc_orth : ∀ a b, T_sc a ⬝ᵥ T_sc b = a ⬝ᵥ b)
    (hΨ_gr : ∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (-(2 * Real.pi * (N : ℝ))) N,
      T_sc (Y (ιV (Ψ_gV w)) - Y y) = logarithmicGraph u_g w)
    (hΨ_mg : SublinearSepMinimalGraph u_g
      (almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (-(2 * Real.pi * (N : ℝ))) N))
    (hΨ_ht : ∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (-(2 * Real.pi * (N : ℝ))) N,
      |u_g w| ≤ 3 * s + ε * Real.exp w.re)
    (hΨ_neg : ∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (-(2 * Real.pi * (N : ℝ))) N,
      w + logarithmicGraphStep ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (-(2 * Real.pi * (N : ℝ))) N →
      sublinearSepSeparation u_g w < 0)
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

    (lift : ∀ (w : ℂ) (p : V₀) (H : ℝ), x_0 ≤ w.re → w.re ≤ x_right →
      let j := Nat.floor ((w.im+3*Real.pi)/(2*Real.pi))
      let b := w-((j:ℝ):ℂ)*logarithmicGraphStep
      b ∈ almostFlatLogRegion (s/4) (R_loc/(2*C₂)) (-(2*Real.pi*(N:ℝ))) N →
      T_sc (Y (ιV p)-Y y)=![(Complex.exp w).re,(Complex.exp w).im,H] →
      |H-u_g b| ≤ (1/(40000000*C₁bar))*Real.exp w.re →
      ∃ (F : ℂ→V₀) (u : ℂ→ℝ), F w=p ∧
        (∀z ∈ ball w (1/(32000*C₁bar)), T_sc (Y (ιV (F z))-Y y)=logarithmicGraph u z) ∧
        SublinearSepMinimalGraph u (ball w (1/(32000*C₁bar))))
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
      (∀ z ∈ U_k, z ∈ Ω_g → Φ_k z = Ψ_gV z ∧ u_k z = u_g z)  := by
  intro Ω_g c δ_EP Δφ
  change ∃ (Φ_k : ℂ → V₀) (u_k : ℂ → ℝ),
    (∀ z ∈ pstarSCU x_0 x_right c δ_EP N k, T_sc (Y (ιV (Φ_k z)) - Y y) = logarithmicGraph u_k z) ∧
    SublinearSepMinimalGraph u_k (pstarSCU x_0 x_right c δ_EP N k) ∧
    (∀ z ∈ pstarSCU x_0 x_right c δ_EP N k, z + logarithmicGraphStep ∈ pstarSCU x_0 x_right c δ_EP N k →
      sublinearSepSeparation u_k z < 0) ∧
    (∀ z ∈ pstarSCU x_0 x_right c δ_EP N k, z ∈ Ω_g → Φ_k z = Ψ_gV z ∧ u_k z = u_g z) 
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
      fun _ _ _ => ⟨rfl,rfl⟩⟩
  | succ n ih =>
    obtain ⟨Φ_n, u_n, hgr_n, hmg_n, hneg_n, hagree_n⟩ := ih
    have hdepth_w := fun (w : ℂ) (hw : w ∈ pstarSCT x_0 x_right c (δ_EP / 4) N (n + 1)) (hw_im : -(Real.pi / 2) ≤ w.im) =>
      pstar_sc_step_depth hN_ge24 hN4 hs hε1000 hC₁bar hM hNα hx0_lo hB_nn hB_small hre_in_Ω
        hTsc_orth hΨ_ht hrot huts_base hgr_n hmg_n hneg_n hagree_n hw hw_im
    have hEP_w := fun (w : ℂ) (hw : w ∈ pstarSCT x_0 x_right c (δ_EP / 4) N (n + 1)) (hw_im : -(Real.pi / 2) ≤ w.im) => by
      obtain ⟨hw₁_Ω, -, hw₁_lo, hw₁_hi, hdiff_le, -, hdw_ge, hdw_le⟩ := hdepth_w w hw hw_im

      exact lift w (Φ_n w) (u_n w) hw.1 hw.2.1 hw₁_Ω
        (hgr_n w (pstarSCT_succ_subset hN_ge24 hδ_pos hδ_le hw)) hdiff_le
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
        obtain ⟨Φ_loc, u_loc, h1, h2, h3⟩ := hEP_w w hw hlow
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
    exact ⟨Φ_next,u_next,hgr_next,hmg_next',hneg_next,hagree_next⟩
end PStarSurfaceSCInduction
end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.the_full_material_logarithmic_trapezoid_is_generated_from_one_initial_ordered_multigraph_and_uniform_local_graphical_continuation_alone
