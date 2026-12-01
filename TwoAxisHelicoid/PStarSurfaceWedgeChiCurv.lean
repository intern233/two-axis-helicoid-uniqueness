import TwoAxisHelicoid.PStarSurfaceWedgeChiEnergy

/-!
# Surface Bridge Module 3B-3B3b½: Lateral Cutoff Support Helpers & Curvature Strip Bound

Helper theorems for `PStarSurfaceWedgeChi`:
1. `pstar_wedge_chi_zero_and_re`: local vanishing of `χ_raw` outside `U_w`, plus sheet-target
   membership and `re`-range extraction for points of `U_w \ ιV⁻¹(SigmaMinus)`.
2. `pstar_wedge_chi_curv_bound`: curvature `lintegral` bound on `{q ∈ W_t | r_in + 2s < d ∧ χ q < 1}`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
section PStarSurfaceWedgeChiCurv

open Set Function Bundle Manifold Complex Filter Metric MeasureTheory Topology Matrix
  InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
  DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis
open scoped Manifold ContDiff Topology ENNReal Matrix RealInnerProductSpace Classical

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem pstar_wedge_chi_zero_and_re
    {M : Type} [TopologicalSpace M]
    {V₀ : Type} [TopologicalSpace V₀] [T2Space V₀] [ChartedSpace ℂ V₀]
    [IsManifold 𝓘(ℝ,ℂ) ∞ V₀] [T2Space (TangentBundle 𝓘(ℝ,ℂ) V₀)]
    (g_m : SmoothRiemannianMetric 𝓘(ℝ,ℂ) V₀)
    (ιV : V₀ → M) (hιV_inj : Function.Injective ιV) (yV : V₀)
    {s R_loc t r_in lam R₀ α₁ α₂ θ₁ θ₂ : ℝ} {N : ℕ} {C₂ : ℝ}
    {u₁ u₂ : ℂ} {L₁ L₂ a₄_1 a₄_2 : ℝ} {φ₁ φ₂ : ℝ → ℝ}
    {Ψ₁ Ψ₂ : ℂ → M} {SigmaMinus : Set M}
    {P_bot₁ P_top₁ P_bot₂ P_top₂ : Prop}
    (hRin_pos : 0 < r_in) (ht_pos : 0 < t)
    (hlog_lo_lt : Real.log (5 * s) < Real.log (4 * lam * R₀))
    (hlog_hi_lt : Real.log (2 * t) < Real.log (R_loc / (6 * C₂)))
    (hmid₁_m : α₁ + 8 * Real.pi ≤ pstarMidAngle α₁ N ∧
      pstarMidAngle α₁ N + 8 * Real.pi ≤ α₁ + 2 * Real.pi * (N : ℝ))
    (hmid₂_m : α₂ + 8 * Real.pi ≤ pstarMidAngle α₂ (N - 2) ∧
      pstarMidAngle α₂ (N - 2) + 8 * Real.pi ≤ α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ))
    (hnorm3 : IsNormalIntrinsicBall g_m yV (3 * t))
    (hW2t_opp_open : IsOpen (pstarPolarWedge g_m yV θ₂ (θ₁ + 2 * Real.pi) (2 * t)))
    (hW2t_disj_opp : Disjoint (pstarPolarWedge g_m yV θ₁ θ₂ (2 * t))
      (pstarPolarWedge g_m yV θ₂ (θ₁ + 2 * Real.pi) (2 * t)))
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1)
    (hL₁_ge : 2 * t ≤ L₁) (hL₂_ge : 2 * t ≤ L₂)
    (ha₄_1_lt : a₄_1 < r_in) (ha₄_2_lt : a₄_2 < r_in)
    (hcover_rays : ∀ z ∈ ball (0 : ℂ) (2 * t), z ≠ 0 →
      (∀ τ : ℝ, 0 < τ → z ≠ τ • u₁) → (∀ τ : ℝ, 0 < τ → z ≠ τ • u₂) →
      z ∈ pstarPolarWedgePlane θ₁ θ₂ (2 * t) ∨
      z ∈ pstarPolarWedgePlane θ₂ (θ₁ + 2 * Real.pi) (2 * t))
    (hw₁_out : ∀ τ ∈ Icc a₄_1 L₁, ∃ w : ℂ,
      Real.log (4 * lam * R₀) ≤ w.re ∧ w.re ≤ Real.log (2 * t) ∧
      w.im = φ₁ w.re ∧ |w.im - pstarMidAngle α₁ N| < Real.pi + 1 / 10 ∧
      ιV (framedExpMap g_m yV (τ • u₁)) = Ψ₁ w)
    (hw₂_out : ∀ τ ∈ Icc a₄_2 L₂, ∃ w : ℂ,
      Real.log (4 * lam * R₀) ≤ w.re ∧ w.re ≤ Real.log (2 * t) ∧
      w.im = φ₂ w.re ∧ |w.im - pstarMidAngle α₂ (N - 2)| < Real.pi + 1 / 10 ∧
      ιV (framedExpMap g_m yV (τ • u₂)) = Ψ₂ w)
    (hφ₁_bd : ∀ x ∈ Icc (Real.log (4 * lam * R₀)) (Real.log (2 * t)),
      |φ₁ x - pstarMidAngle α₁ N| < Real.pi + 1 / 10)
    (hφ₂_bd : ∀ x ∈ Icc (Real.log (4 * lam * R₀)) (Real.log (2 * t)),
      |φ₂ x - pstarMidAngle α₂ (N - 2)| < Real.pi + 1 / 10)
    (Φ₁V Φ₂V : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ V₀ ∞)
    (hΦ₁src : Φ₁V.source = almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) α₁ N)
    (hΦ₂src : Φ₂V.source = almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) α₂ (N - 2))
    (hΦ₁eq : ∀ w ∈ almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) α₁ N, ιV (Φ₁V w) = Ψ₁ w)
    (hΦ₂eq : ∀ w ∈ almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) α₂ (N - 2), ιV (Φ₂V w) = Ψ₂ w)
    (hdisj_tgt : Disjoint Φ₁V.target Φ₂V.target)
    (hdisj_graphs : Disjoint (Ψ₁ '' almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) α₁ N)
      (Ψ₂ '' almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) α₂ (N - 2)))
    (hinj₁ : Set.InjOn Ψ₁ (almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) α₁ N))
    (hinj₂ : Set.InjOn Ψ₂ (almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) α₂ (N - 2)))
    (hcontain : ∀ q ∈ pstarPolarWedge g_m yV θ₁ θ₂ (2 * t),
      ENNReal.ofReal r_in < riemannianEDistOf g_m yV q →
      riemannianEDistOf g_m yV q < ENNReal.ofReal (2 * t) →
      ιV q ∈ SigmaMinus ∨
      (P_bot₁ ∧ ∃ w : ℂ, Real.log (4 * lam * R₀) < w.re ∧ w.re < Real.log (2 * t) ∧
          α₁ + Real.pi < w.im ∧ w.im < φ₁ w.re ∧ ιV q = Ψ₁ w) ∨
      (P_top₁ ∧ ∃ w : ℂ, Real.log (4 * lam * R₀) < w.re ∧ w.re < Real.log (2 * t) ∧
          φ₁ w.re < w.im ∧ w.im < α₁ + 2 * Real.pi * (N : ℝ) - Real.pi ∧ ιV q = Ψ₁ w) ∨
      (P_bot₂ ∧ ∃ w : ℂ, Real.log (4 * lam * R₀) < w.re ∧ w.re < Real.log (2 * t) ∧
          α₂ + Real.pi < w.im ∧ w.im < φ₂ w.re ∧ ιV q = Ψ₂ w) ∨
      (P_top₂ ∧ ∃ w : ℂ, Real.log (4 * lam * R₀) < w.re ∧ w.re < Real.log (2 * t) ∧
          φ₂ w.re < w.im ∧ w.im < α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi ∧ ιV q = Ψ₂ w)) :
    let Ann : Set V₀ := {q : V₀ | ENNReal.ofReal r_in < riemannianEDistOf g_m yV q ∧
      riemannianEDistOf g_m yV q < ENNReal.ofReal (2 * t)}
    let U_w : Set V₀ := pstarPolarWedge g_m yV θ₁ θ₂ (2 * t) ∩ Ann
    let χ_raw : V₀ → ℝ := pstarWedgeChiRaw U_w Φ₁V Φ₂V α₁ α₂ N P_bot₁ P_top₁ P_bot₂ P_top₂
    (∀ q ∈ Ann, q ∉ U_w → χ_raw =ᶠ[𝓝 q] fun _ => (0 : ℝ)) ∧
    (∀ q ∈ U_w, q ∉ Φ₁V.target → q ∉ Φ₂V.target → ιV q ∈ SigmaMinus) ∧
    (∀ q ∈ U_w, q ∈ Φ₁V.target → ιV q ∉ SigmaMinus →
      Real.log (4 * lam * R₀) < (Φ₁V.symm q).re ∧ (Φ₁V.symm q).re < Real.log (2 * t)) ∧
    (∀ q ∈ U_w, q ∈ Φ₂V.target → ιV q ∉ SigmaMinus →
      Real.log (4 * lam * R₀) < (Φ₂V.symm q).re ∧ (Φ₂V.symm q).re < Real.log (2 * t)) := by
  intro Ann U_w χ_raw
  have hpi := Real.pi_pos
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  let Ω₁ := almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) α₁ N
  let Ω₂ := almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) α₂ (N - 2)
  have hopen_img1 : ∀ W : Set ℂ, IsOpen W → W ⊆ Ω₁ → IsOpen (Φ₁V '' W) :=
    fun W hWo hWsub => Φ₁V.toOpenPartialHomeomorph.isOpen_image_of_subset_source hWo (hΦ₁src ▸ hWsub)
  have hopen_img2 : ∀ W : Set ℂ, IsOpen W → W ⊆ Ω₂ → IsOpen (Φ₂V '' W) :=
    fun W hWo hWsub => Φ₂V.toOpenPartialHomeomorph.isOpen_image_of_subset_source hWo (hΦ₂src ▸ hWsub)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q hqAnn hq_notU
    have hq_notW : q ∉ pstarPolarWedge g_m yV θ₁ θ₂ (2 * t) := fun h => hq_notU ⟨h, hqAnn⟩
    obtain ⟨z, hz_b, hz_eq⟩ := hnorm3.surjective q
      (hqAnn.2.trans ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith only [ht_pos])))
    have hz_norm : riemannianEDistOf g_m yV q = ENNReal.ofReal ‖z‖ := by rw [← hz_eq]; exact hnorm3.distance z hz_b
    have hz_gt : r_in < ‖z‖ := by by_contra hle; push Not at hle; exact not_lt_of_ge (ENNReal.ofReal_le_ofReal hle) (hz_norm ▸ hqAnn.1)
    have hz_lt : ‖z‖ < 2 * t := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp (hz_norm ▸ hqAnn.2)
    have hz0 : z ≠ 0 := norm_pos_iff.mp (lt_trans hRin_pos hz_gt)
    by_cases hr1 : ∃ τ : ℝ, 0 < τ ∧ z = τ • u₁
    · obtain ⟨τ, hτ0, rfl⟩ := hr1
      have hτ_eq : τ = ‖τ • u₁‖ := by rw [norm_smul, hu₁, mul_one, Real.norm_of_nonneg hτ0.le]
      obtain ⟨w, hw1, hw2, -, hwang, hweq⟩ := hw₁_out τ ⟨by linarith only [hτ_eq, hz_gt, ha₄_1_lt], by linarith only [hτ_eq, hz_lt, hL₁_ge]⟩
      have hw_in : w ∈ Ω₁ := ⟨hlog_lo_lt.trans_le hw1, hw2.trans_lt hlog_hi_lt,
        by linarith only [(abs_lt.mp hwang).1, hmid₁_m.1, hpi3], by linarith only [(abs_lt.mp hwang).2, hmid₁_m.2, hpi3]⟩
      let N_mid : Set ℂ := {ζ : ℂ | Real.log (5 * s) < ζ.re ∧ ζ.re < Real.log (R_loc / (6 * C₂)) ∧
        pstarMidAngle α₁ N - 2 * Real.pi < ζ.im ∧ ζ.im < pstarMidAngle α₁ N + 2 * Real.pi}
      have hN_sub : N_mid ⊆ Ω₁ := fun ζ hζ => ⟨hζ.1, hζ.2.1, by linarith only [hζ.2.2.1, hmid₁_m.1, hpi3], by linarith only [hζ.2.2.2, hmid₁_m.2, hpi3]⟩
      have hq_N : q ∈ Φ₁V '' N_mid := ⟨w, ⟨hw_in.1, hw_in.2.1, by linarith only [(abs_lt.mp hwang).1, hpi3],
        by linarith only [(abs_lt.mp hwang).2, hpi3]⟩, hιV_inj (by rw [hΦ₁eq w hw_in, ← hweq, hz_eq])⟩
      filter_upwards [(hopen_img1 N_mid (pstar_open_rect _ _ _ _) hN_sub).mem_nhds hq_N] with x ⟨ζ, hζ, heqx⟩
      subst heqx
      have hxt : Φ₁V ζ ∈ Φ₁V.target := Φ₁V.map_source (hΦ₁src ▸ hN_sub hζ)
      have hxs : Φ₁V.symm (Φ₁V ζ) = ζ := Φ₁V.toPartialEquiv.left_inv (hΦ₁src ▸ hN_sub hζ)
      dsimp only [χ_raw, pstarWedgeChiRaw]
      by_cases hU : Φ₁V ζ ∉ U_w
      · simp only [hU, not_false_eq_true, ↓reduceIte]
      · simp only [hU, hxt, ↓reduceIte]
        split_ifs
        · exact Real.smoothTransition.zero_of_nonpos (by rw [hxs]; linarith only [hζ.2.2.1, hmid₁_m.1, hpi3])
        · rfl
        · exact Real.smoothTransition.zero_of_nonpos (by rw [hxs]; linarith only [hζ.2.2.2, hmid₁_m.2, hpi3])
        · rfl
    · by_cases hr2 : ∃ τ : ℝ, 0 < τ ∧ z = τ • u₂
      · obtain ⟨τ, hτ0, rfl⟩ := hr2
        have hτ_eq : τ = ‖τ • u₂‖ := by rw [norm_smul, hu₂, mul_one, Real.norm_of_nonneg hτ0.le]
        obtain ⟨w, hw1, hw2, -, hwang, hweq⟩ := hw₂_out τ ⟨by linarith only [hτ_eq, hz_gt, ha₄_2_lt], by linarith only [hτ_eq, hz_lt, hL₂_ge]⟩
        have hw_in : w ∈ Ω₂ := ⟨hlog_lo_lt.trans_le hw1, hw2.trans_lt hlog_hi_lt,
          by linarith only [(abs_lt.mp hwang).1, hmid₂_m.1, hpi3], by linarith only [(abs_lt.mp hwang).2, hmid₂_m.2, hpi3]⟩
        let N_mid : Set ℂ := {ζ : ℂ | Real.log (5 * s) < ζ.re ∧ ζ.re < Real.log (R_loc / (6 * C₂)) ∧
          pstarMidAngle α₂ (N - 2) - 2 * Real.pi < ζ.im ∧ ζ.im < pstarMidAngle α₂ (N - 2) + 2 * Real.pi}
        have hN_sub : N_mid ⊆ Ω₂ := fun ζ hζ => ⟨hζ.1, hζ.2.1, by linarith only [hζ.2.2.1, hmid₂_m.1, hpi3], by linarith only [hζ.2.2.2, hmid₂_m.2, hpi3]⟩
        have hq_N : q ∈ Φ₂V '' N_mid := ⟨w, ⟨hw_in.1, hw_in.2.1, by linarith only [(abs_lt.mp hwang).1, hpi3],
          by linarith only [(abs_lt.mp hwang).2, hpi3]⟩, hιV_inj (by rw [hΦ₂eq w hw_in, ← hweq, hz_eq])⟩
        filter_upwards [(hopen_img2 N_mid (pstar_open_rect _ _ _ _) hN_sub).mem_nhds hq_N] with x ⟨ζ, hζ, heqx⟩
        subst heqx
        have hxt : Φ₂V ζ ∈ Φ₂V.target := Φ₂V.map_source (hΦ₂src ▸ hN_sub hζ)
        have hxn1 : Φ₂V ζ ∉ Φ₁V.target := Set.disjoint_right.mp hdisj_tgt hxt
        have hxs : Φ₂V.symm (Φ₂V ζ) = ζ := Φ₂V.toPartialEquiv.left_inv (hΦ₂src ▸ hN_sub hζ)
        dsimp only [χ_raw, pstarWedgeChiRaw]
        by_cases hU : Φ₂V ζ ∉ U_w
        · simp only [hU, not_false_eq_true, ↓reduceIte]
        · simp only [hU, hxn1, hxt, ↓reduceIte]
          split_ifs
          · exact Real.smoothTransition.zero_of_nonpos (by rw [hxs]; linarith only [hζ.2.2.1, hmid₂_m.1, hpi3])
          · rfl
          · exact Real.smoothTransition.zero_of_nonpos (by rw [hxs]; linarith only [hζ.2.2.2, hmid₂_m.2, hpi3])
          · rfl
      · push Not at hr1 hr2
        rcases hcover_rays z (mem_ball_zero_iff.mpr hz_lt) hz0 hr1 hr2 with hW | hOpp
        · exact absurd ⟨z, hW, hz_eq⟩ hq_notW
        · filter_upwards [hW2t_opp_open.mem_nhds ⟨z, hOpp, hz_eq⟩] with x hx
          dsimp only [χ_raw, pstarWedgeChiRaw]
          have hnot : x ∉ U_w := fun h => Set.disjoint_left.mp hW2t_disj_opp h.1 hx
          simp only [hnot, not_false_eq_true, ↓reduceIte]
  · intro q hqU h1 h2
    rcases hcontain q hqU.1 hqU.2.1 hqU.2.2 with hS | ⟨-, w, hw1, hw2, hw3, hw4, hweq⟩ |
        ⟨-, w, hw1, hw2, hw3, hw4, hweq⟩ | ⟨-, w, hw1, hw2, hw3, hw4, hweq⟩ | ⟨-, w, hw1, hw2, hw3, hw4, hweq⟩
    · exact hS
    · exfalso; apply h1
      have hw_in : w ∈ Ω₁ := ⟨hlog_lo_lt.trans hw1, hw2.trans hlog_hi_lt, by linarith only [hw3, hpi],
        by linarith only [hw4, (abs_lt.mp (hφ₁_bd w.re ⟨hw1.le, hw2.le⟩)).2, hmid₁_m.2, hpi3]⟩
      have hq_eq : Φ₁V w = q := hιV_inj (by rw [hΦ₁eq w hw_in, ← hweq])
      exact hq_eq ▸ Φ₁V.map_source (hΦ₁src ▸ hw_in)
    · exfalso; apply h1
      have hw_in : w ∈ Ω₁ := ⟨hlog_lo_lt.trans hw1, hw2.trans hlog_hi_lt,
        by linarith only [hw3, (abs_lt.mp (hφ₁_bd w.re ⟨hw1.le, hw2.le⟩)).1, hmid₁_m.1, hpi3], by linarith only [hw4, hpi]⟩
      have hq_eq : Φ₁V w = q := hιV_inj (by rw [hΦ₁eq w hw_in, ← hweq])
      exact hq_eq ▸ Φ₁V.map_source (hΦ₁src ▸ hw_in)
    · exfalso; apply h2
      have hw_in : w ∈ Ω₂ := ⟨hlog_lo_lt.trans hw1, hw2.trans hlog_hi_lt, by linarith only [hw3, hpi],
        by linarith only [hw4, (abs_lt.mp (hφ₂_bd w.re ⟨hw1.le, hw2.le⟩)).2, hmid₂_m.2, hpi3]⟩
      have hq_eq : Φ₂V w = q := hιV_inj (by rw [hΦ₂eq w hw_in, ← hweq])
      exact hq_eq ▸ Φ₂V.map_source (hΦ₂src ▸ hw_in)
    · exfalso; apply h2
      have hw_in : w ∈ Ω₂ := ⟨hlog_lo_lt.trans hw1, hw2.trans hlog_hi_lt,
        by linarith only [hw3, (abs_lt.mp (hφ₂_bd w.re ⟨hw1.le, hw2.le⟩)).1, hmid₂_m.1, hpi3], by linarith only [hw4, hpi]⟩
      have hq_eq : Φ₂V w = q := hιV_inj (by rw [hΦ₂eq w hw_in, ← hweq])
      exact hq_eq ▸ Φ₂V.map_source (hΦ₂src ▸ hw_in)
  · intro q hqU h1 hnS
    set w := Φ₁V.symm q
    have hw1 : w ∈ Ω₁ := by dsimp only [Ω₁]; rw [← hΦ₁src]; exact Φ₁V.toPartialEquiv.map_target h1
    have hq_eq : ιV q = Ψ₁ w := by rw [← hΦ₁eq w hw1]; exact congrArg ιV (Φ₁V.toPartialEquiv.right_inv h1).symm
    rcases hcontain q hqU.1 hqU.2.1 hqU.2.2 with hS | ⟨-, w', h1', h2', h3', h4', heq'⟩ |
        ⟨-, w', h1', h2', h3', h4', heq'⟩ | ⟨-, w', h1', h2', h3', h4', heq'⟩ | ⟨-, w', h1', h2', h3', h4', heq'⟩
    · exact absurd hS hnS
    · have hw' : w' ∈ Ω₁ := ⟨hlog_lo_lt.trans h1', h2'.trans hlog_hi_lt, by linarith only [h3', hpi],
        by linarith only [h4', (abs_lt.mp (hφ₁_bd w'.re ⟨h1'.le, h2'.le⟩)).2, hmid₁_m.2, hpi3]⟩
      rw [hinj₁ hw1 hw' (hq_eq.symm.trans heq')]; exact ⟨h1', h2'⟩
    · have hw' : w' ∈ Ω₁ := ⟨hlog_lo_lt.trans h1', h2'.trans hlog_hi_lt,
        by linarith only [h3', (abs_lt.mp (hφ₁_bd w'.re ⟨h1'.le, h2'.le⟩)).1, hmid₁_m.1, hpi3], by linarith only [h4', hpi]⟩
      rw [hinj₁ hw1 hw' (hq_eq.symm.trans heq')]; exact ⟨h1', h2'⟩
    · exfalso
      have hw' : w' ∈ Ω₂ := ⟨hlog_lo_lt.trans h1', h2'.trans hlog_hi_lt, by linarith only [h3', hpi],
        by linarith only [h4', (abs_lt.mp (hφ₂_bd w'.re ⟨h1'.le, h2'.le⟩)).2, hmid₂_m.2, hpi3]⟩
      exact Set.disjoint_left.mp hdisj_graphs ⟨w, hw1, hq_eq.symm⟩ ⟨w', hw', heq'.symm⟩
    · exfalso
      have hw' : w' ∈ Ω₂ := ⟨hlog_lo_lt.trans h1', h2'.trans hlog_hi_lt,
        by linarith only [h3', (abs_lt.mp (hφ₂_bd w'.re ⟨h1'.le, h2'.le⟩)).1, hmid₂_m.1, hpi3], by linarith only [h4', hpi]⟩
      exact Set.disjoint_left.mp hdisj_graphs ⟨w, hw1, hq_eq.symm⟩ ⟨w', hw', heq'.symm⟩
  · intro q hqU h2 hnS
    set w := Φ₂V.symm q
    have hw2 : w ∈ Ω₂ := by dsimp only [Ω₂]; rw [← hΦ₂src]; exact Φ₂V.toPartialEquiv.map_target h2
    have hq_eq : ιV q = Ψ₂ w := by rw [← hΦ₂eq w hw2]; exact congrArg ιV (Φ₂V.toPartialEquiv.right_inv h2).symm
    rcases hcontain q hqU.1 hqU.2.1 hqU.2.2 with hS | ⟨-, w', h1', h2', h3', h4', heq'⟩ |
        ⟨-, w', h1', h2', h3', h4', heq'⟩ | ⟨-, w', h1', h2', h3', h4', heq'⟩ | ⟨-, w', h1', h2', h3', h4', heq'⟩
    · exact absurd hS hnS
    · exfalso
      have hw' : w' ∈ Ω₁ := ⟨hlog_lo_lt.trans h1', h2'.trans hlog_hi_lt, by linarith only [h3', hpi],
        by linarith only [h4', (abs_lt.mp (hφ₁_bd w'.re ⟨h1'.le, h2'.le⟩)).2, hmid₁_m.2, hpi3]⟩
      exact Set.disjoint_left.mp hdisj_graphs ⟨w', hw', heq'.symm⟩ ⟨w, hw2, hq_eq.symm⟩
    · exfalso
      have hw' : w' ∈ Ω₁ := ⟨hlog_lo_lt.trans h1', h2'.trans hlog_hi_lt,
        by linarith only [h3', (abs_lt.mp (hφ₁_bd w'.re ⟨h1'.le, h2'.le⟩)).1, hmid₁_m.1, hpi3], by linarith only [h4', hpi]⟩
      exact Set.disjoint_left.mp hdisj_graphs ⟨w', hw', heq'.symm⟩ ⟨w, hw2, hq_eq.symm⟩
    · have hw' : w' ∈ Ω₂ := ⟨hlog_lo_lt.trans h1', h2'.trans hlog_hi_lt, by linarith only [h3', hpi],
        by linarith only [h4', (abs_lt.mp (hφ₂_bd w'.re ⟨h1'.le, h2'.le⟩)).2, hmid₂_m.2, hpi3]⟩
      rw [hinj₂ hw2 hw' (hq_eq.symm.trans heq')]; exact ⟨h1', h2'⟩
    · have hw' : w' ∈ Ω₂ := ⟨hlog_lo_lt.trans h1', h2'.trans hlog_hi_lt,
        by linarith only [h3', (abs_lt.mp (hφ₂_bd w'.re ⟨h1'.le, h2'.le⟩)).1, hmid₂_m.1, hpi3], by linarith only [h4', hpi]⟩
      rw [hinj₂ hw2 hw' (hq_eq.symm.trans heq')]; exact ⟨h1', h2'⟩

theorem pstar_wedge_chi_curv_bound
    {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ}
    {V₀ : Type} [TopologicalSpace V₀] [T2Space V₀] [ChartedSpace ℂ V₀]
    [IsManifold 𝓘(ℝ,ℂ) ∞ V₀] [SigmaCompactSpace V₀] [T2Space (TangentBundle 𝓘(ℝ,ℂ) V₀)]
    (g_m : SmoothRiemannianMetric 𝓘(ℝ,ℂ) V₀)
    (ιV : V₀ → M) (hιV_inj : Function.Injective ιV) (yV : V₀)
    (hSmV : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ (Y ∘ ιV))
    (hIsoV : ∀ (q : V₀) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ (Y ∘ ιV)) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ (Y ∘ ιV)) q w⟫ =
      g_m.inner q v w)
    (hRegV : ∀ q : V₀, RegularImmersionChart (Y ∘ ιV) (chartAt ℂ q))
    (hMinV : ∀ q : V₀, coordinateMeanCurvature ((Y ∘ ιV) ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (hCurvV : ∀ q : V₀, surfaceCurvatureScale (Y ∘ ιV) q = surfaceCurvatureScale Y (ιV q))
    {s R_loc t r_in lam R₀ α₁ α₂ θ₁ θ₂ : ℝ} {N : ℕ} {C₂ : ℝ}
    {φ₁ φ₂ : ℝ → ℝ} {Ψ₁ Ψ₂ : ℂ → M} {u₁ u₂ : ℂ → ℝ} {SigmaMinus : Set M}
    {P_bot₁ P_top₁ P_bot₂ P_top₂ : Prop}
    {η_rad χ_raw : V₀ → ℝ}
    (hs : 0 < s) (hRin_pos : 0 < r_in) (ht_pos : 0 < t)
    (hN : 2 * utsGrowthSheets + 24 ≤ (N : ℝ)) (hN20 : (20 : ℝ) ≤ ((N - 2 : ℕ) : ℝ))
    (hlog_order : Real.log (4 * lam * R₀) ≤ Real.log (2 * t))
    (hlog_span_le : Real.log (2 * t) - Real.log (4 * lam * R₀) ≤ Real.log (t / s))
    (hlog_lo_lt : Real.log (5 * s) < Real.log (4 * lam * R₀))
    (hlog_hi_lt : Real.log (2 * t) < Real.log (R_loc / (6 * C₂)))
    (hlog_pad_lo : Real.log (5 * s) + 2 * (1 / 4 : ℝ) < Real.log (4 * lam * R₀))
    (hlog_pad_hi : Real.log (2 * t) + 2 * (1 / 4 : ℝ) < Real.log (R_loc / (6 * C₂)))
    (hmid₁_m : α₁ + 8 * Real.pi ≤ pstarMidAngle α₁ N ∧
      pstarMidAngle α₁ N + 8 * Real.pi ≤ α₁ + 2 * Real.pi * (N : ℝ))
    (hmid₂_m : α₂ + 8 * Real.pi ≤ pstarMidAngle α₂ (N - 2) ∧
      pstarMidAngle α₂ (N - 2) + 8 * Real.pi ≤ α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ))
    (hnorm3 : IsNormalIntrinsicBall g_m yV (3 * t))
    (hφ₁_bd : ∀ x ∈ Icc (Real.log (4 * lam * R₀)) (Real.log (2 * t)),
      |φ₁ x - pstarMidAngle α₁ N| < Real.pi + 1 / 10)
    (hφ₂_bd : ∀ x ∈ Icc (Real.log (4 * lam * R₀)) (Real.log (2 * t)),
      |φ₂ x - pstarMidAngle α₂ (N - 2)| < Real.pi + 1 / 10)
    (Φ₁V Φ₂V : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ V₀ ∞)
    (hΦ₁src : Φ₁V.source = almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) α₁ N)
    (hΦ₂src : Φ₂V.source = almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) α₂ (N - 2))
    (hΦ₁eq : ∀ w ∈ almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) α₁ N, ιV (Φ₁V w) = Ψ₁ w)
    (hΦ₂eq : ∀ w ∈ almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) α₂ (N - 2), ιV (Φ₂V w) = Ψ₂ w)
    (hu₁_sm : ∀ z ∈ almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) α₁ N, ContDiffAt ℝ ∞ u₁ z)
    (hu₂_sm : ∀ z ∈ almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) α₂ (N - 2), ContDiffAt ℝ ∞ u₂ z)
    (hslope1 : ∀ z ∈ almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) α₁ N, ‖utsMgSlope u₁ z‖ ≤ 1)
    (hslope2 : ∀ z ∈ almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) α₂ (N - 2), ‖utsMgSlope u₂ z‖ ≤ 1)
    (hΦ₁dens : ∀ z ∈ almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) α₁ N,
      metricCartesianAreaDensity (pullbackMetricCoefficients g_m (Φ₁V : ℂ → V₀)) z =
        Real.exp (2 * z.re) * Real.sqrt (1 + ‖utsMgSlope u₁ z‖ ^ 2))
    (hΦ₂dens : ∀ z ∈ almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) α₂ (N - 2),
      metricCartesianAreaDensity (pullbackMetricCoefficients g_m (Φ₂V : ℂ → V₀)) z =
        Real.exp (2 * z.re) * Real.sqrt (1 + ‖utsMgSlope u₂ z‖ ^ 2))
    (hcurv1 : ∀ w ∈ almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) α₁ N,
      Real.sqrt 2 * surfaceCurvatureScale Y (Ψ₁ w) * Real.exp w.re ≤ 1)
    (hcurv2 : ∀ w ∈ almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) α₂ (N - 2),
      Real.sqrt 2 * surfaceCurvatureScale Y (Ψ₂ w) * Real.exp w.re ≤ 1)
    (hη_one : ∀ q : V₀, ENNReal.ofReal (r_in + 2 * s) ≤ riemannianEDistOf g_m yV q →
      riemannianEDistOf g_m yV q ≤ ENNReal.ofReal (3 * t / 2) → η_rad q = 1)
    (hχraw_one_on_S : ∀ q ∈ pstarPolarWedge g_m yV θ₁ θ₂ (2 * t) ∩
        {q : V₀ | ENNReal.ofReal r_in < riemannianEDistOf g_m yV q ∧
          riemannianEDistOf g_m yV q < ENNReal.ofReal (2 * t)},
      ιV q ∈ SigmaMinus → χ_raw q = 1)
    (hcontain : ∀ q ∈ pstarPolarWedge g_m yV θ₁ θ₂ (2 * t),
      ENNReal.ofReal r_in < riemannianEDistOf g_m yV q →
      riemannianEDistOf g_m yV q < ENNReal.ofReal (2 * t) →
      ιV q ∈ SigmaMinus ∨
      (P_bot₁ ∧ ∃ w : ℂ, Real.log (4 * lam * R₀) < w.re ∧ w.re < Real.log (2 * t) ∧
          α₁ + Real.pi < w.im ∧ w.im < φ₁ w.re ∧ ιV q = Ψ₁ w) ∨
      (P_top₁ ∧ ∃ w : ℂ, Real.log (4 * lam * R₀) < w.re ∧ w.re < Real.log (2 * t) ∧
          φ₁ w.re < w.im ∧ w.im < α₁ + 2 * Real.pi * (N : ℝ) - Real.pi ∧ ιV q = Ψ₁ w) ∨
      (P_bot₂ ∧ ∃ w : ℂ, Real.log (4 * lam * R₀) < w.re ∧ w.re < Real.log (2 * t) ∧
          α₂ + Real.pi < w.im ∧ w.im < φ₂ w.re ∧ ιV q = Ψ₂ w) ∨
      (P_top₂ ∧ ∃ w : ℂ, Real.log (4 * lam * R₀) < w.re ∧ w.re < Real.log (2 * t) ∧
          φ₂ w.re < w.im ∧ w.im < α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi ∧ ιV q = Ψ₂ w)) :
    ∫⁻ q in {q ∈ pstarPolarWedge g_m yV θ₁ θ₂ t |
          ENNReal.ofReal (r_in + 2 * s) < riemannianEDistOf g_m yV q ∧ η_rad q * χ_raw q < 1},
        ENNReal.ofReal (-surfaceGaussianCurvature g_m q) ∂
        (riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := V₀) g_m) ≤
      ENNReal.ofReal (pstarWedgeChiCurvSlope N * Real.log (t / s)) := by
  have hpi := Real.pi_pos
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  let Ω₁ := almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) α₁ N
  let Ω₂ := almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) α₂ (N - 2)
  let Q1c : Set ℂ := {w : ℂ | Real.log (4 * lam * R₀) < w.re ∧ w.re < Real.log (2 * t) ∧
    α₁ + Real.pi < w.im ∧ w.im < α₁ + 2 * Real.pi * (N : ℝ) - Real.pi}
  let Q2c : Set ℂ := {w : ℂ | Real.log (4 * lam * R₀) < w.re ∧ w.re < Real.log (2 * t) ∧
    α₂ + Real.pi < w.im ∧ w.im < α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi}
  have hsub_curv : {q ∈ pstarPolarWedge g_m yV θ₁ θ₂ t |
      ENNReal.ofReal (r_in + 2 * s) < riemannianEDistOf g_m yV q ∧ η_rad q * χ_raw q < 1} ⊆
      (Φ₁V '' Q1c) ∪ (Φ₂V '' Q2c) := by
    rintro q ⟨hqWt, hqlo, hχlt⟩
    have hqW2t : q ∈ pstarPolarWedge g_m yV θ₁ θ₂ (2 * t) := by
      obtain ⟨z, ⟨ρ, ⟨hρ0, hρt⟩, a, ha, rfl⟩, rfl⟩ := hqWt
      exact ⟨polarCartesian (polarParameterCLM (ρ, a)), ⟨ρ, ⟨hρ0, by linarith only [hρt, ht_pos]⟩, a, ha, rfl⟩, rfl⟩
    have hqhi_t : riemannianEDistOf g_m yV q < ENNReal.ofReal t := by
      obtain ⟨z, hzW, rfl⟩ := hqWt
      have hz3 : z ∈ ball (0 : ℂ) (3 * t) := ball_subset_ball (by linarith only [ht_pos]) (pstarPolarWedgePlane_subset_ball _ _ _ hzW)
      rw [hnorm3.distance z hz3]
      exact (ENNReal.ofReal_lt_ofReal_iff ht_pos).mpr (mem_ball_zero_iff.mp (pstarPolarWedgePlane_subset_ball _ _ _ hzW))
    have hqAnn1 : ENNReal.ofReal r_in < riemannianEDistOf g_m yV q :=
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith only [hs])).trans hqlo
    have hqAnn2 : riemannianEDistOf g_m yV q < ENNReal.ofReal (2 * t) :=
      hqhi_t.trans ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith only [ht_pos]))
    have hη1 : η_rad q = 1 := hη_one q hqlo.le (hqhi_t.le.trans (ENNReal.ofReal_le_ofReal (by linarith only [ht_pos])))
    have hraw_lt : χ_raw q < 1 := by rw [hη1, one_mul] at hχlt; exact hχlt
    have hnS : ιV q ∉ SigmaMinus := fun hS => ne_of_lt hraw_lt (hχraw_one_on_S q ⟨hqW2t, hqAnn1, hqAnn2⟩ hS)
    rcases hcontain q hqW2t hqAnn1 hqAnn2 with hS | ⟨-, w, h1, h2, h3, h4, heq⟩ |
        ⟨-, w, h1, h2, h3, h4, heq⟩ | ⟨-, w, h1, h2, h3, h4, heq⟩ | ⟨-, w, h1, h2, h3, h4, heq⟩
    · exact absurd hS hnS
    · have hw_Q : w ∈ Q1c := ⟨h1, h2, h3, by linarith only [h4, (abs_lt.mp (hφ₁_bd w.re ⟨h1.le, h2.le⟩)).2, hmid₁_m.2, hpi3]⟩
      have hw1 : w ∈ Ω₁ := ⟨hlog_lo_lt.trans h1, h2.trans hlog_hi_lt, by linarith only [hw_Q.2.2.1, hpi], by linarith only [hw_Q.2.2.2, hpi]⟩
      exact Or.inl ⟨w, hw_Q, hιV_inj (by rw [hΦ₁eq w hw1, ← heq])⟩
    · have hw_Q : w ∈ Q1c := ⟨h1, h2, by linarith only [h3, (abs_lt.mp (hφ₁_bd w.re ⟨h1.le, h2.le⟩)).1, hmid₁_m.1, hpi3], h4⟩
      have hw1 : w ∈ Ω₁ := ⟨hlog_lo_lt.trans h1, h2.trans hlog_hi_lt, by linarith only [hw_Q.2.2.1, hpi], by linarith only [hw_Q.2.2.2, hpi]⟩
      exact Or.inl ⟨w, hw_Q, hιV_inj (by rw [hΦ₁eq w hw1, ← heq])⟩
    · have hw_Q : w ∈ Q2c := ⟨h1, h2, h3, by linarith only [h4, (abs_lt.mp (hφ₂_bd w.re ⟨h1.le, h2.le⟩)).2, hmid₂_m.2, hpi3]⟩
      have hw2 : w ∈ Ω₂ := ⟨hlog_lo_lt.trans h1, h2.trans hlog_hi_lt, by linarith only [hw_Q.2.2.1, hpi], by linarith only [hw_Q.2.2.2, hpi]⟩
      exact Or.inr ⟨w, hw_Q, hιV_inj (by rw [hΦ₂eq w hw2, ← heq])⟩
    · have hw_Q : w ∈ Q2c := ⟨h1, h2, by linarith only [h3, (abs_lt.mp (hφ₂_bd w.re ⟨h1.le, h2.le⟩)).1, hmid₂_m.1, hpi3], h4⟩
      have hw2 : w ∈ Ω₂ := ⟨hlog_lo_lt.trans h1, h2.trans hlog_hi_lt, by linarith only [hw_Q.2.2.1, hpi], by linarith only [hw_Q.2.2.2, hpi]⟩
      exact Or.inr ⟨w, hw_Q, hιV_inj (by rw [hΦ₂eq w hw2, ← heq])⟩
  have hc1 := pstar_wedge_sheet_curv_strip g_m ιV hSmV hIsoV hRegV hMinV hCurvV Φ₁V (pstar_open_rect _ _ _ _)
    hΦ₁src hΦ₁eq hu₁_sm hslope1 hΦ₁dens hcurv1
    (θ₁ := α₁ + Real.pi) (θ₂ := α₁ + 2 * Real.pi * (N : ℝ) - Real.pi)
    hlog_order (by nlinarith only [hN, utsGrowthSheets_gt_ten, hpi3]) (by norm_num : (0 : ℝ) < 1 / 4)
    (fun w hw => ⟨by linarith only [hw.1, hlog_pad_lo], by linarith only [hw.2.1, hlog_pad_hi],
      by linarith only [hw.2.2.1, hpi3], by linarith only [hw.2.2.2, hpi3]⟩)
  have hc2 := pstar_wedge_sheet_curv_strip g_m ιV hSmV hIsoV hRegV hMinV hCurvV Φ₂V (pstar_open_rect _ _ _ _)
    hΦ₂src hΦ₂eq hu₂_sm hslope2 hΦ₂dens hcurv2
    (θ₁ := α₂ + Real.pi) (θ₂ := α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi)
    hlog_order (by nlinarith only [hN20, hpi3]) (by norm_num : (0 : ℝ) < 1 / 4)
    (fun w hw => ⟨by linarith only [hw.1, hlog_pad_lo], by linarith only [hw.2.1, hlog_pad_hi],
      by linarith only [hw.2.2.1, hpi3], by linarith only [hw.2.2.2, hpi3]⟩)
  refine ((MeasureTheory.lintegral_mono_set hsub_curv).trans (MeasureTheory.lintegral_union_le _ _ _)).trans ?_
  refine (add_le_add hc1 hc2).trans ?_
  have hlog_nn : 0 ≤ Real.log (2 * t) - Real.log (4 * lam * R₀) := sub_nonneg.mpr hlog_order
  have hsp1_nn : 0 ≤ α₁ + 2 * Real.pi * (N : ℝ) - Real.pi - (α₁ + Real.pi) := by
    nlinarith only [hN, utsGrowthSheets_gt_ten, hpi3]
  have hsp2_nn : 0 ≤ α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi - (α₂ + Real.pi) := by
    nlinarith only [hN20, hpi3]
  rw [← ENNReal.ofReal_add (mul_nonneg (by linarith only [hlog_nn]) hsp1_nn)
    (mul_nonneg (by linarith only [hlog_nn]) hsp2_nn)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hN2_le : ((N - 2 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 2
  have h1 : 2 * (Real.log (2 * t) - Real.log (4 * lam * R₀)) * (α₁ + 2 * Real.pi * (N : ℝ) - Real.pi - (α₁ + Real.pi)) ≤
      4 * Real.pi * (N : ℝ) * Real.log (t / s) := by
    have hspan : α₁ + 2 * Real.pi * (N : ℝ) - Real.pi - (α₁ + Real.pi) ≤ 2 * Real.pi * (N : ℝ) := by linarith only [hpi]
    have hmul := mul_le_mul (show 2 * (Real.log (2 * t) - Real.log (4 * lam * R₀)) ≤ 2 * Real.log (t / s) by linarith only [hlog_span_le])
      hspan hsp1_nn (by linarith only [hlog_nn, hlog_span_le])
    linarith only [hmul, show 2 * Real.log (t / s) * (2 * Real.pi * (N : ℝ)) = 4 * Real.pi * (N : ℝ) * Real.log (t / s) by ring]
  have h2 : 2 * (Real.log (2 * t) - Real.log (4 * lam * R₀)) * (α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi - (α₂ + Real.pi)) ≤
      4 * Real.pi * (N : ℝ) * Real.log (t / s) := by
    have hspan : α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi - (α₂ + Real.pi) ≤ 2 * Real.pi * (N : ℝ) := by
      nlinarith only [hN2_le, hpi]
    have hmul := mul_le_mul (show 2 * (Real.log (2 * t) - Real.log (4 * lam * R₀)) ≤ 2 * Real.log (t / s) by linarith only [hlog_span_le])
      hspan hsp2_nn (by linarith only [hlog_nn, hlog_span_le])
    linarith only [hmul, show 2 * Real.log (t / s) * (2 * Real.pi * (N : ℝ)) = 4 * Real.pi * (N : ℝ) * Real.log (t / s) by ring]
  unfold pstarWedgeChiCurvSlope; linarith only [h1, h2]

end PStarSurfaceWedgeChiCurv
end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.pstar_wedge_chi_zero_and_re
#print axioms TwoAxisHelicoid.pstar_wedge_chi_curv_bound
