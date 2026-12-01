import TwoAxisHelicoid.PStarSurfaceWedgeGeom

/-!
# Surface Bridge Module 3B-3B3a: Helpers for Global `C^∞` Lateral Cutoff `χ`

Self-contained helpers for `PStarSurfaceWedgeChi`:
* `pstarWedgeRadCutoff` & `pstar_wedge_rad_cutoff_props` (`C^∞` radial bump `η_rad` + Gauss-lemma
  gradient bound on `B_{3 t / 2}`),
* `pstar_wedge_strip_weighted_integral` (Bochner + `lintegral` bound for `C / e^{2 w.re}` on a
  log-graph rectangle, requiring only `ContinuousOn` on the closed image),
* `pstar_wedge_disjoint_opp` (openness and disjointness of `W_{2 t}` and its complementary wedge),
* `pstar_wedge_sheet_one_on_S` (sheetwise `χ_raw ≡ 1` on `oh.SigmaMinus`),
* `pstar_wedge_sheet_curv_strip` (`lintegral` curvature bound on an almost-flat log-graph rectangle).
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
section PStarSurfaceWedgeChiHelpers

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

/-! ## 1. Radial Annulus Bump `η_rad` & Gauss-Lemma Gradient Bound -/

/-- Global `C^∞` radial cutoff supported in `{r_in + s < d < 3 t / 2 + s}`, equal to `1` on
`{r_in + 2 s ≤ d ≤ 3 t / 2}`. -/
def pstarWedgeRadCutoff {V₀ : Type*} [TopologicalSpace V₀] [ChartedSpace ℂ V₀]
    (Φ3 : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ V₀ ∞) (r_in s t : ℝ) (q : V₀) : ℝ :=
  if q ∈ Φ3.target then pstarSmoothIntervalBump (r_in + 2 * s) (3 * t / 2) s ‖Φ3.symm q‖ else 0

theorem pstar_wedge_rad_cutoff_props
    {V₀ : Type*} [TopologicalSpace V₀] [T2Space V₀] [ChartedSpace ℂ V₀] [IsManifold 𝓘(ℝ,ℂ) ∞ V₀]
    [T2Space (TangentBundle 𝓘(ℝ,ℂ) V₀)] [PreconnectedSpace V₀]
    (g_m : SmoothRiemannianMetric 𝓘(ℝ,ℂ) V₀) (yV : V₀) {r_in s t : ℝ}
    (hs : 0 < s) (hrin : 4 * s ≤ r_in) (ht : 8 * r_in ≤ t)
    (hdom3 : ∀ w ∈ ball (0 : ℂ) (3 * t), normalFrame g_m yV w ∈ expDomain g_m yV)
    (hnorm3 : IsNormalIntrinsicBall g_m yV (3 * t))
    (Φ3 : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ V₀ ∞)
    (hΦ3coe : (Φ3 : ℂ → V₀) = framedExpMap g_m yV)
    (hΦ3src : Φ3.source = ball (0 : ℂ) (3 * t))
    (hΦ3tgt : Φ3.target = {q : V₀ | riemannianEDistOf g_m yV q < ENNReal.ofReal (3 * t)}) :
    let η := pstarWedgeRadCutoff Φ3 r_in s t
    ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ η ∧
    (∀ q, 0 ≤ η q ∧ η q ≤ 1) ∧
    (∀ q, riemannianEDistOf g_m yV q ≤ ENNReal.ofReal (r_in + s) → η q = 0) ∧
    (∀ q, ENNReal.ofReal (3 * t / 2 + s) ≤ riemannianEDistOf g_m yV q → η q = 0) ∧
    (∀ q, ENNReal.ofReal (r_in + 2 * s) ≤ riemannianEDistOf g_m yV q →
      riemannianEDistOf g_m yV q ≤ ENNReal.ofReal (3 * t / 2) → η q = 1) ∧
    (∀ q, riemannianEDistOf g_m yV q < ENNReal.ofReal (3 * t / 2) →
      normGradSqFun (I := 𝓘(ℝ,ℂ)) g_m η q ≤ (pstarSmoothTransBound / s) ^ 2) ∧
    (∀ q, ENNReal.ofReal (r_in + 2 * s) < riemannianEDistOf g_m yV q →
      riemannianEDistOf g_m yV q < ENNReal.ofReal (3 * t / 2) →
      normGradSqFun (I := 𝓘(ℝ,ℂ)) g_m η q = 0) := by
  intro η
  have hrin_pos : 0 < r_in := by linarith only [hs, hrin]
  have ht_pos : 0 < t := by linarith only [hrin_pos, ht]
  have h3t2s_lt : 3 * t / 2 + s < 2 * t := by linarith only [hs, hrin, ht]
  have hprof_sm : ContDiff ℝ ∞ (fun w : ℂ => pstarSmoothIntervalBump (r_in + 2 * s) (3 * t / 2) s ‖w‖) := by
    rw [contDiff_iff_contDiffAt]; intro w
    by_cases hw0 : ‖w‖ < r_in + s
    · have hev : (fun z : ℂ => pstarSmoothIntervalBump (r_in + 2 * s) (3 * t / 2) s ‖z‖) =ᶠ[𝓝 w] fun _ => (0 : ℝ) := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hw0)] with z hz
        unfold pstarSmoothIntervalBump
        have h1 : (‖z‖ - (r_in + 2 * s - s)) / s ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith only [mem_ball_zero_iff.mp hz]) hs.le
        rw [Real.smoothTransition.zero_of_nonpos h1, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hne : w ≠ 0 := norm_pos_iff.mp (by linarith only [not_lt.mp hw0, hrin_pos, hs])
      have hnsm : ContDiffAt ℝ ∞ (fun z : ℂ => ‖z‖) w := contDiffAt_id.norm ℝ hne
      unfold pstarSmoothIntervalBump
      exact (Real.smoothTransition.contDiff.contDiffAt.comp w ((hnsm.sub contDiffAt_const).div_const s)).mul
        (Real.smoothTransition.contDiff.contDiffAt.comp w ((contDiffAt_const.sub hnsm).div_const s))
  have hbd : ∀ q, 0 ≤ η q ∧ η q ≤ 1 := fun q => by
    dsimp only [η, pstarWedgeRadCutoff]; split_ifs
    · unfold pstarSmoothIntervalBump
      have h1 := Real.smoothTransition.nonneg ((‖Φ3.symm q‖ - (r_in + 2 * s - s)) / s)
      have h2 := Real.smoothTransition.le_one ((‖Φ3.symm q‖ - (r_in + 2 * s - s)) / s)
      have h3 := Real.smoothTransition.nonneg ((3 * t / 2 + s - ‖Φ3.symm q‖) / s)
      have h4 := Real.smoothTransition.le_one ((3 * t / 2 + s - ‖Φ3.symm q‖) / s)
      exact ⟨mul_nonneg h1 h3, by nlinarith only [h1, h2, h3, h4]⟩
    · norm_num
  have hnorm_eq : ∀ q ∈ Φ3.target, riemannianEDistOf g_m yV q = ENNReal.ofReal ‖Φ3.symm q‖ := fun q hq => by
    have hsrc : Φ3.symm q ∈ ball (0 : ℂ) (3 * t) := hΦ3src ▸ Φ3.map_target hq
    have hinv : framedExpMap g_m yV (Φ3.symm q) = q := by rw [← hΦ3coe]; exact Φ3.toPartialEquiv.right_inv hq
    conv_lhs => rw [← hinv]
    exact hnorm3.distance _ hsrc
  have hzero_lo : ∀ q, riemannianEDistOf g_m yV q ≤ ENNReal.ofReal (r_in + s) → η q = 0 := fun q hq => by
    dsimp only [η, pstarWedgeRadCutoff]; split_ifs with htgt
    · rw [hnorm_eq q htgt] at hq
      have hle : ‖Φ3.symm q‖ ≤ r_in + s := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hq
      unfold pstarSmoothIntervalBump
      rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith only [hle]) hs.le), zero_mul]
    · rfl
  have hzero_hi : ∀ q, ENNReal.ofReal (3 * t / 2 + s) ≤ riemannianEDistOf g_m yV q → η q = 0 := fun q hq => by
    dsimp only [η, pstarWedgeRadCutoff]; split_ifs with htgt
    · rw [hnorm_eq q htgt] at hq
      have hge : 3 * t / 2 + s ≤ ‖Φ3.symm q‖ := (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp hq
      unfold pstarSmoothIntervalBump
      have h0 : Real.smoothTransition ((3 * t / 2 + s - ‖Φ3.symm q‖) / s) = 0 :=
        Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith only [hge]) hs.le)
      rw [h0, mul_zero]
    · rfl
  have hone : ∀ q, ENNReal.ofReal (r_in + 2 * s) ≤ riemannianEDistOf g_m yV q →
      riemannianEDistOf g_m yV q ≤ ENNReal.ofReal (3 * t / 2) → η q = 1 := fun q h1 h2 => by
    have htgt : q ∈ Φ3.target := by
      rw [hΦ3tgt]; exact h2.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith only [ht_pos]))
    dsimp only [η, pstarWedgeRadCutoff]; simp only [htgt, ↓reduceIte]
    rw [hnorm_eq q htgt] at h1 h2
    have hlo : r_in + 2 * s ≤ ‖Φ3.symm q‖ := (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp h1
    have hhi : ‖Φ3.symm q‖ ≤ 3 * t / 2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h2
    unfold pstarSmoothIntervalBump
    rw [Real.smoothTransition.one_of_one_le ((one_le_div hs).mpr (by linarith only [hlo])),
      Real.smoothTransition.one_of_one_le ((one_le_div hs).mpr (by linarith only [hhi])), mul_one]
  have hsm : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ η := by
    intro q
    by_cases htgt : q ∈ Φ3.target
    · have hev : η =ᶠ[𝓝 q] fun x => pstarSmoothIntervalBump (r_in + 2 * s) (3 * t / 2) s ‖Φ3.symm x‖ := by
        filter_upwards [Φ3.open_target.mem_nhds htgt] with x hx
        dsimp only [η, pstarWedgeRadCutoff]; simp only [hx, ↓reduceIte]
      have hsymm := Φ3.contMDiffOn_invFun.contMDiffAt (Φ3.open_target.mem_nhds htgt)
      exact ((hprof_sm.contMDiff.contMDiffAt.comp q hsymm).congr_of_eventuallyEq hev).contMDiffWithinAt
    · have hopen_far : IsOpen {x : V₀ | ENNReal.ofReal (2 * t) < riemannianEDistOf g_m yV x} := by
        have heq : {x : V₀ | ENNReal.ofReal (2 * t) < riemannianEDistOf g_m yV x} =
            {x : V₀ | riemannianEDistOf g_m yV x ≤ ENNReal.ofReal (2 * t)}ᶜ := by ext x; simp [not_le]
        rw [heq]; exact (intrinsic_surface_closed_ball_isClosed g_m yV (by positivity)).isOpen_compl
      have hfar : ENNReal.ofReal (2 * t) < riemannianEDistOf g_m yV q := by
        rw [hΦ3tgt] at htgt
        exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith only [ht_pos])).trans_le (not_lt.mp htgt)
      have hev : η =ᶠ[𝓝 q] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (hopen_far.mem_nhds hfar) fun x hx =>
          hzero_hi x ((ENNReal.ofReal_le_ofReal h3t2s_lt.le).trans hx.le)
      exact (contMDiffAt_const.congr_of_eventuallyEq hev).contMDiffWithinAt
  have hgrad_zero : ∀ q, ENNReal.ofReal (r_in + 2 * s) < riemannianEDistOf g_m yV q →
      riemannianEDistOf g_m yV q < ENNReal.ofReal (3 * t / 2) →
      normGradSqFun (I := 𝓘(ℝ,ℂ)) g_m η q = 0 := by
    intro q h1 h2
    have htgt : q ∈ Φ3.target := by
      rw [hΦ3tgt]; exact h2.trans ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith only [ht_pos]))
    have hlo_o : IsOpen {x : V₀ | ENNReal.ofReal (r_in + 2 * s) < riemannianEDistOf g_m yV x} := by
      have heq : {x : V₀ | ENNReal.ofReal (r_in + 2 * s) < riemannianEDistOf g_m yV x} =
          {x : V₀ | riemannianEDistOf g_m yV x ≤ ENNReal.ofReal (r_in + 2 * s)}ᶜ := by ext x; simp [not_le]
      rw [heq]; exact (intrinsic_surface_closed_ball_isClosed g_m yV (by positivity)).isOpen_compl
    have hhi_o : IsOpen (Φ3.target ∩ Φ3.symm ⁻¹' ball (0 : ℂ) (3 * t / 2)) :=
      Φ3.contMDiffOn_invFun.continuousOn.isOpen_inter_preimage Φ3.open_target isOpen_ball
    have hq_hi : q ∈ Φ3.target ∩ Φ3.symm ⁻¹' ball (0 : ℂ) (3 * t / 2) :=
      ⟨htgt, by rw [mem_preimage, mem_ball_zero_iff]; rw [hnorm_eq q htgt] at h2; exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp h2⟩
    have hev : η =ᶠ[𝓝 q] fun _ => (1 : ℝ) := by
      filter_upwards [(hlo_o.inter hhi_o).mem_nhds ⟨h1, hq_hi⟩] with x ⟨hx1, hx_tgt, hx_b⟩
      refine hone x hx1.le ?_
      rw [hnorm_eq x hx_tgt]; exact ENNReal.ofReal_le_ofReal (mem_ball_zero_iff.mp hx_b).le
    have hgf : gradFun (I := 𝓘(ℝ,ℂ)) g_m η q = 0 := pstar_gradFun_eq_of_inner g_m fun v => by
      rw [map_zero, _root_.zero_apply, hev.mfderiv_eq, mfderiv_const]; rfl
    rw [normGradSqFun_def, hgf, map_zero]
  have hgrad_le : ∀ q, riemannianEDistOf g_m yV q < ENNReal.ofReal (3 * t / 2) →
      normGradSqFun (I := 𝓘(ℝ,ℂ)) g_m η q ≤ (pstarSmoothTransBound / s) ^ 2 := by
    intro q hq
    have htgt : q ∈ Φ3.target := by
      rw [hΦ3tgt]; exact hq.trans ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith only [ht_pos]))
    set w : ℂ := Φ3.symm q
    have hwsrc : w ∈ ball (0 : ℂ) (3 * t) := hΦ3src ▸ Φ3.map_target htgt
    have hΦw : Φ3 w = q := Φ3.toPartialEquiv.right_inv htgt
    have hwnorm : ‖w‖ < 3 * t / 2 := by
      rw [hnorm_eq q htgt] at hq; exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hq
    by_cases hsmall : ‖w‖ < r_in + s
    · have ho := Φ3.contMDiffOn_invFun.continuousOn.isOpen_inter_preimage Φ3.open_target (isOpen_ball (x := (0 : ℂ)) (ε := r_in + s))
      have hev : η =ᶠ[𝓝 q] fun _ => (0 : ℝ) := by
        filter_upwards [ho.mem_nhds ⟨htgt, mem_ball_zero_iff.mpr hsmall⟩] with x ⟨hx_t, hx_b⟩
        refine hzero_lo x ?_; rw [hnorm_eq x hx_t]; exact ENNReal.ofReal_le_ofReal (mem_ball_zero_iff.mp hx_b).le
      have hgf : gradFun (I := 𝓘(ℝ,ℂ)) g_m η q = 0 := pstar_gradFun_eq_of_inner g_m fun v => by
        rw [map_zero, _root_.zero_apply, hev.mfderiv_eq, mfderiv_const]; rfl
      rw [normGradSqFun_def, hgf, map_zero]; change (0 : ℝ) ≤ _; positivity
    · push Not at hsmall
      have hw0 : w ≠ 0 := norm_pos_iff.mp (by linarith only [hsmall, hrin_pos, hs])
      let f_in : ℝ → ℝ := fun r => Real.smoothTransition ((r - (r_in + s)) / s)
      set d_val : ℝ := deriv f_in ‖w‖
      set c_val : ℝ := d_val / ‖w‖
      have hfd_f : HasDerivAt f_in d_val ‖w‖ :=
        (((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable (by simp)).comp
          ((differentiable_id.sub_const _).div_const s) ‖w‖).hasDerivAt
      have hfd_n : HasFDerivAt (fun z : ℂ => ‖z‖) ((‖w‖⁻¹ : ℝ) • innerSL ℝ w) w := by
        have h1 : HasFDerivAt (fun z : ℂ => ‖z‖ ^ 2) ((2 : ℝ) • innerSL ℝ w) w := by
          rw [hasFDerivAt_iff_isLittleO_nhds_zero]
          have hrem : (fun h : ℂ => ‖w + h‖ ^ 2 - ‖w‖ ^ 2 - ((2 : ℝ) • innerSL ℝ w) h) = fun h => ‖h‖ ^ 2 := by
            funext h; rw [norm_add_sq_real]; simp only [_root_.smul_apply, innerSL_apply_apply, smul_eq_mul]; ring
          rw [hrem, Asymptotics.isLittleO_iff]; intro ε hε
          filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hε] with h hh
          rw [mem_ball_zero_iff] at hh; rw [Real.norm_of_nonneg (sq_nonneg _), sq]
          exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)
        have hsq : HasDerivAt Real.sqrt (1 / (2 * ‖w‖)) (‖w‖ ^ 2) := by
          simpa [Real.sqrt_sq (norm_nonneg w)] using Real.hasDerivAt_sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hw0))
        have hcomp := hsq.comp_hasFDerivAt w h1
        have heq : (Real.sqrt ∘ fun z : ℂ => ‖z‖ ^ 2) = fun z : ℂ => ‖z‖ := funext fun z => Real.sqrt_sq (norm_nonneg z)
        rw [heq] at hcomp; convert hcomp using 1; ext u
        simp only [_root_.smul_apply, innerSL_apply_apply, smul_eq_mul]; field_simp [norm_ne_zero_iff.mpr hw0]
      have hfc : HasFDerivAt (fun z : ℂ => f_in ‖z‖) (c_val • innerSL ℝ w) w := by
        have hcomp := hfd_f.comp_hasFDerivAt w hfd_n
        have heq_clm : c_val • innerSL ℝ w = d_val • ‖w‖⁻¹ • innerSL ℝ w := by
          dsimp only [c_val]; rw [smul_smul, div_eq_mul_inv]
        rw [heq_clm]; exact hcomp
      suffices h_at : normGradSqFun (I := 𝓘(ℝ,ℂ)) g_m η (Φ3 w) ≤ (pstarSmoothTransBound / s) ^ 2 by rwa [hΦw] at h_at
      have ht' : Φ3 w ∈ Φ3.target := hΦw.symm ▸ htgt
      have hmdΦ : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Φ3 : ℂ → V₀) w :=
        (Φ3.contMDiffOn_toFun.contMDiffAt (Φ3.open_source.mem_nhds (Φ3.map_target htgt))).mdifferentiableAt (by simp)
      have hmdSymm' : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Φ3.symm : V₀ → ℂ) (Φ3 w) :=
        (Φ3.contMDiffOn_invFun.contMDiffAt (Φ3.open_target.mem_nhds ht')).mdifferentiableAt (by simp)
      have hsymm_w : Φ3.symm (Φ3 w) = w := Φ3.toPartialEquiv.left_inv (Φ3.map_target htgt)
      let v₀ : TangentSpace 𝓘(ℝ,ℂ) (Φ3 w) := mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Φ3 : ℂ → V₀) w (c_val • w)
      have hcomp_id : (Φ3 : ℂ → V₀) ∘ Φ3.symm =ᶠ[𝓝 (Φ3 w)] id := by
        filter_upwards [Φ3.open_target.mem_nhds ht'] with x hx; exact Φ3.toPartialEquiv.right_inv hx
      have hmf_inv : ∀ v : TangentSpace 𝓘(ℝ,ℂ) (Φ3 w),
          mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Φ3 : ℂ → V₀) w (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Φ3.symm : V₀ → ℂ) (Φ3 w) v) = v := by
        intro v
        have hmdΦ' : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Φ3 : ℂ → V₀) (Φ3.symm (Φ3 w)) := hsymm_w.symm ▸ hmdΦ
        have hc := mfderiv_comp (Φ3 w) hmdΦ' hmdSymm'
        have hid := hcomp_id.mfderiv_eq (I := 𝓘(ℝ,ℂ)) (I' := 𝓘(ℝ,ℂ))
        rw [mfderiv_id, ContinuousLinearMap.comp_id] at hid
        have hv : ((tangentSpaceCast 𝓘(ℝ,ℂ) (Φ3 w) (Φ3 (Φ3.symm (Φ3 w))) :
            TangentSpace 𝓘(ℝ,ℂ) (Φ3 w) →L[ℝ] TangentSpace 𝓘(ℝ,ℂ) (Φ3 (Φ3.symm (Φ3 w)))) v) =
            mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Φ3 : ℂ → V₀) (Φ3.symm (Φ3 w))
              (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Φ3.symm : V₀ → ℂ) (Φ3 w) v) :=
          congrArg (fun L : TangentSpace 𝓘(ℝ,ℂ) (Φ3 w) →L[ℝ]
              TangentSpace 𝓘(ℝ,ℂ) (((Φ3 : ℂ → V₀) ∘ Φ3.symm) (Φ3 w)) => L v) (hid.symm.trans hc)
        have hmain : ∀ (z' : ℂ) (_ : z' = w) (u : ℂ),
            (tangentSpaceCast 𝓘(ℝ,ℂ) (Φ3 w) (Φ3 z') :
              TangentSpace 𝓘(ℝ,ℂ) (Φ3 w) →L[ℝ] TangentSpace 𝓘(ℝ,ℂ) (Φ3 z')) v =
              mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Φ3 : ℂ → V₀) z' u →
            mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Φ3 : ℂ → V₀) w u = v := by rintro z' rfl u h; exact h.symm
        exact hmain (Φ3.symm (Φ3 w)) hsymm_w _ hv
      have hev_in : η =ᶠ[𝓝 (Φ3 w)] (fun z : ℂ => f_in ‖z‖) ∘ Φ3.symm := by
        have ho := Φ3.contMDiffOn_invFun.continuousOn.isOpen_inter_preimage Φ3.open_target (isOpen_ball (x := (0 : ℂ)) (ε := 3 * t / 2))
        filter_upwards [ho.mem_nhds ⟨ht', by change Φ3.symm (Φ3 w) ∈ ball 0 (3 * t / 2); rw [hsymm_w, mem_ball_zero_iff]; exact hwnorm⟩] with x ⟨hx_t, hx_b⟩
        have hxb' : ‖Φ3.symm x‖ < 3 * t / 2 := mem_ball_zero_iff.mp hx_b
        dsimp only [η, pstarWedgeRadCutoff, Function.comp_apply, f_in, pstarSmoothIntervalBump]
        simp only [hx_t, ↓reduceIte]
        have h1 : Real.smoothTransition ((3 * t / 2 + s - ‖Φ3.symm x‖) / s) = 1 :=
          Real.smoothTransition.one_of_one_le ((one_le_div hs).mpr (by linarith only [hxb']))
        rw [h1, mul_one, show r_in + 2 * s - s = r_in + s by ring]
      have hsm_mf : mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (framedExpMap g_m yV) w (c_val • w) =
          c_val • mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (framedExpMap g_m yV) w w :=
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (framedExpMap g_m yV) w).map_smul c_val w
      have hpair : ∀ v : TangentSpace 𝓘(ℝ,ℂ) (Φ3 w), g_m.inner (Φ3 w) v₀ v = mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) η (Φ3 w) v := by
        intro v
        set u : ℂ := mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Φ3.symm : V₀ → ℂ) (Φ3 w) v
        have hinner_eq : g_m.inner (Φ3 w) v₀ v = c_val * ⟪w, u⟫ := by
          rw [(hmf_inv v).symm]; dsimp only [v₀]
          change g_m.inner (Φ3 w) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Φ3 : ℂ → V₀) w (c_val • w))
            (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Φ3 : ℂ → V₀) w u) = c_val * ⟪w, u⟫
          rw [hΦ3coe, hsm_mf, map_smul, _root_.smul_apply, smul_eq_mul,
            gauss_lemma_framedExpMap g_m yV u (hdom3 w hwsrc)]
        rw [hinner_eq]
        have hmdR : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) (fun z : ℂ => f_in ‖z‖) (Φ3.symm (Φ3 w)) :=
          hsymm_w.symm ▸ hfc.differentiableAt.mdifferentiableAt
        have hchain := mfderiv_comp (Φ3 w) hmdR hmdSymm'
        have hstep : ∀ (z' : ℂ) (_ : z' = w),
            (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) (fun z : ℂ => f_in ‖z‖) z' u : ℝ) = fderiv ℝ (fun z : ℂ => f_in ‖z‖) w u := by
          rintro z' rfl; exact congrArg (fun L : ℂ →L[ℝ] ℝ => L u) mfderiv_eq_fderiv
        have hdv : (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ((fun z : ℂ => f_in ‖z‖) ∘ Φ3.symm) (Φ3 w) v : ℝ) = c_val * ⟪w, u⟫ := by
          have h1 := congrArg (fun L : TangentSpace 𝓘(ℝ,ℂ) (Φ3 w) →L[ℝ]
              TangentSpace 𝓘(ℝ,ℝ) (((fun z : ℂ => f_in ‖z‖) ∘ Φ3.symm) (Φ3 w)) => (L v : ℝ)) hchain
          have h2 : (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) (fun z : ℂ => f_in ‖z‖) (Φ3.symm (Φ3 w))
              (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Φ3.symm : V₀ → ℂ) (Φ3 w) v) : ℝ) = fderiv ℝ (fun z : ℂ => f_in ‖z‖) w u :=
            hstep _ hsymm_w
          refine h1.trans (h2.trans ?_); rw [hfc.fderiv]; simp only [_root_.smul_apply, innerSL_apply_apply, smul_eq_mul]; rfl
        exact hdv.symm.trans (by rw [hev_in.mfderiv_eq, hev_in.eq_of_nhds, ContinuousLinearMap.comp_apply]; rfl)
      have hgf : gradFun (I := 𝓘(ℝ,ℂ)) g_m η (Φ3 w) = v₀ := pstar_gradFun_eq_of_inner g_m hpair
      rw [normGradSqFun_def, hgf]
      have hself : g_m.inner (Φ3 w) v₀ v₀ = d_val ^ 2 := by
        dsimp only [v₀]; rw [hΦ3coe, hsm_mf, map_smul, smul_eq_mul, map_smul, _root_.smul_apply, smul_eq_mul,
          gauss_lemma_framedExpMap g_m yV w (hdom3 w hwsrc), real_inner_self_eq_norm_sq]
        dsimp only [c_val]; field_simp [norm_ne_zero_iff.mpr hw0]
      rw [hself, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (pstar_smoothTrans_affine_deriv_le (r_in + s) 0 s ‖w‖ hs).1 2
  exact ⟨hsm, hbd, hzero_lo, hzero_hi, hone, hgrad_le, hgrad_zero⟩

/-! ## 2. Weighted Strip Integral Helper -/

theorem pstar_wedge_strip_weighted_integral
    {V₀ : Type*} [TopologicalSpace V₀] [T2Space V₀] [ChartedSpace ℂ V₀] [IsManifold 𝓘(ℝ,ℂ) ∞ V₀]
    [SigmaCompactSpace V₀]
    (g_m : SmoothRiemannianMetric 𝓘(ℝ,ℂ) V₀)
    (Φ : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ V₀ ∞)
    {u : ℂ → ℝ} {U : Set ℂ} (hU_open : IsOpen U) (hΦsrc : Φ.source = U)
    (hsm : ∀ z ∈ U, ContDiffAt ℝ ∞ u z)
    (hsl : ∀ z ∈ U, ‖utsMgSlope u z‖ ≤ 1)
    (hΦdens : ∀ z ∈ U, metricCartesianAreaDensity (pullbackMetricCoefficients g_m (Φ : ℂ → V₀)) z =
      Real.exp (2 * z.re) * Real.sqrt (1 + ‖utsMgSlope u z‖ ^ 2))
    {x₁ x₂ θ₁ θ₂ δ C : ℝ} (hx : x₁ ≤ x₂) (hθ : θ₁ ≤ θ₂) (hδ : 0 < δ) (_hC : 0 ≤ C)
    (hsrc : {w : ℂ | x₁ - 2 * δ < w.re ∧ w.re < x₂ + 2 * δ ∧ θ₁ - 2 * δ < w.im ∧ w.im < θ₂ + 2 * δ} ⊆ U)
    {F : V₀ → ℝ}
    (hF_cont : ContinuousOn F (Φ '' {w : ℂ | x₁ ≤ w.re ∧ w.re ≤ x₂ ∧ θ₁ ≤ w.im ∧ w.im ≤ θ₂}))
    (hF_nn : ∀ q ∈ Φ '' {w : ℂ | x₁ < w.re ∧ w.re < x₂ ∧ θ₁ < w.im ∧ w.im < θ₂}, 0 ≤ F q)
    (hF_le : ∀ w, x₁ < w.re → w.re < x₂ → θ₁ < w.im → w.im < θ₂ → F (Φ w) ≤ C / Real.exp (2 * w.re)) :
    let Q := {w : ℂ | x₁ < w.re ∧ w.re < x₂ ∧ θ₁ < w.im ∧ w.im < θ₂}
    let μ := riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := V₀) g_m
    (∫ q in Φ '' Q, F q ∂μ ≤ 2 * C * (x₂ - x₁) * (θ₂ - θ₁)) ∧
    (∫⁻ q in Φ '' Q, ENNReal.ofReal (F q) ∂μ ≤ ENNReal.ofReal (2 * C * (x₂ - x₁) * (θ₂ - θ₁))) := by
  intro Q μ
  let : MeasurableSpace V₀ := borel V₀
  have : BorelSpace V₀ := ⟨rfl⟩
  have : IsFiniteMeasureOnCompacts μ :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := 𝓘(ℝ,ℂ)) (M := V₀) g_m
  have hQ_open : IsOpen Q := pstar_open_rect x₁ x₂ θ₁ θ₂
  let Q_cl : Set ℂ := {w : ℂ | x₁ ≤ w.re ∧ w.re ≤ x₂ ∧ θ₁ ≤ w.im ∧ w.im ≤ θ₂}
  have hQcl_comp : IsCompact Q_cl := pstar_complex_closedRect_compact x₁ x₂ θ₁ θ₂
  have hQ_sub_cl : Q ⊆ Q_cl := fun w hw => ⟨hw.1.le, hw.2.1.le, hw.2.2.1.le, hw.2.2.2.le⟩
  have hQcl_sub : Q_cl ⊆ U := fun w hw =>
    hsrc ⟨by linarith only [hw.1, hδ], by linarith only [hw.2.1, hδ],
          by linarith only [hw.2.2.1, hδ], by linarith only [hw.2.2.2, hδ]⟩
  have hint_Q : IntegrableOn F (Φ '' Q) μ :=
    (hF_cont.integrableOn_compact
      (hQcl_comp.image_of_continuousOn (Φ.contMDiffOn_toFun.continuousOn.mono (hΦsrc ▸ hQcl_sub)))).mono_set
      (image_mono hQ_sub_cl)
  have hboch : ∫ q in Φ '' Q, F q ∂μ ≤ 2 * C * (x₂ - x₁) * (θ₂ - θ₁) := by
    rw [pstar_surface_log_graph_rect_setIntegral g_m Φ hδ (hΦsrc ▸ hsrc) F hQ_open.measurableSet (subset_refl Q)]
    have hsm2 : ContDiffOn ℝ 2 u U := fun z hz => ((hsm z hz).of_le (by simp)).contDiffWithinAt
    have hfd_cont : ContinuousOn (fderiv ℝ u) U := (hsm2.fderiv_of_isOpen (m := 1) hU_open (by norm_num)).continuousOn
    have hsl_cont : ContinuousOn (fun z => ‖utsMgSlope u z‖ ^ 2) U := by
      have heq : ∀ z : ℂ, ‖utsMgSlope u z‖ ^ 2 = Real.exp (-2 * z.re) * (fderiv ℝ u z 1 ^ 2 + fderiv ℝ u z I ^ 2) := fun z => by
        rw [uts_mg_slope_norm, mul_pow, uts_mg_grad_norm_sq, ← Real.exp_nat_mul]; congr 2; ring
      simp_rw [heq]
      exact ((Real.continuous_exp.comp (continuous_const.mul Complex.continuous_re)).continuousOn).mul
        (((hfd_cont.clm_apply continuousOn_const).pow 2).add ((hfd_cont.clm_apply continuousOn_const).pow 2))
    have hcont_pb : ContinuousOn (fun z : ℂ =>
        Real.exp (2 * z.re) * Real.sqrt (1 + ‖utsMgSlope u z‖ ^ 2) * F (Φ z)) Q_cl :=
      ((((Real.continuous_exp.comp (continuous_const.mul Complex.continuous_re)).continuousOn).mul
        (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.add hsl_cont))).mono hQcl_sub).mul
        (hF_cont.comp (Φ.contMDiffOn_toFun.continuousOn.mono (hΦsrc ▸ hQcl_sub)) (mapsTo_image _ _))
    have hint_lhs : IntegrableOn (fun z : ℂ =>
        metricCartesianAreaDensity (pullbackMetricCoefficients g_m (Φ : ℂ → V₀)) z * F (Φ z)) Q volume :=
      ((hcont_pb.integrableOn_compact hQcl_comp).mono_set hQ_sub_cl).congr_fun
        (fun z hz => by rw [hΦdens z (hQcl_sub (hQ_sub_cl hz))]) hQ_open.measurableSet
    have hint_rhs : IntegrableOn (fun _ : ℂ => 2 * C) Q volume :=
      (continuousOn_const.integrableOn_compact hQcl_comp).mono_set hQ_sub_cl
    have hpw : ∀ z ∈ Q, metricCartesianAreaDensity (pullbackMetricCoefficients g_m (Φ : ℂ → V₀)) z * F (Φ z) ≤ 2 * C := by
      intro z hz
      rw [hΦdens z (hQcl_sub (hQ_sub_cl hz))]
      have hsq : Real.sqrt (1 + ‖utsMgSlope u z‖ ^ 2) ≤ 2 := by
        have h1 : 1 + ‖utsMgSlope u z‖ ^ 2 ≤ 4 := by
          have hs2 : ‖utsMgSlope u z‖ ^ 2 ≤ 1 := by
            have := hsl z (hQcl_sub (hQ_sub_cl hz)); nlinarith only [this, norm_nonneg (utsMgSlope u z)]
          linarith only [hs2]
        exact (Real.sqrt_le_sqrt h1).trans (by norm_num)
      have hdens_le : Real.exp (2 * z.re) * Real.sqrt (1 + ‖utsMgSlope u z‖ ^ 2) ≤ 2 * Real.exp (2 * z.re) := by
        nlinarith only [hsq, Real.exp_pos (2 * z.re)]
      have hF_bd := hF_le z hz.1 hz.2.1 hz.2.2.1 hz.2.2.2
      have hmul := mul_le_mul hdens_le hF_bd (hF_nn _ ⟨z, hz, rfl⟩) (by positivity)
      refine hmul.trans ?_
      rw [show 2 * Real.exp (2 * z.re) * (C / Real.exp (2 * z.re)) = 2 * C by
        field_simp [(Real.exp_pos (2 * z.re)).ne']]
    have hmono := setIntegral_mono_on hint_lhs hint_rhs hQ_open.measurableSet hpw
    rw [pstar_rect_const_integral hx hθ] at hmono
    linarith only [hmono]
  refine ⟨hboch, ?_⟩
  have hQ_img_meas : MeasurableSet (Φ '' Q) :=
    (Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source hQ_open
      (hΦsrc ▸ hQ_sub_cl.trans hQcl_sub)).measurableSet
  have hae : 0 ≤ᵐ[μ.restrict (Φ '' Q)] F :=
    (ae_restrict_iff' hQ_img_meas).mpr (Eventually.of_forall hF_nn)
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_Q hae]
  exact ENNReal.ofReal_le_ofReal hboch

/-! ## 3. Polar Wedge Openness & Disjointness -/

theorem pstar_wedge_disjoint_opp
    {V₀ : Type*} [TopologicalSpace V₀] [T2Space V₀] [ChartedSpace ℂ V₀] [IsManifold 𝓘(ℝ,ℂ) ∞ V₀]
    (g_m : SmoothRiemannianMetric 𝓘(ℝ,ℂ) V₀) (yV : V₀) {θ₁ θ₂ t : ℝ}
    (hθlt : θ₁ < θ₂) (hθ2pi : θ₂ < θ₁ + 2 * Real.pi) (ht : 0 < t)
    (hnorm3 : IsNormalIntrinsicBall g_m yV (3 * t))
    (Φ3 : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ V₀ ∞)
    (hΦ3coe : (Φ3 : ℂ → V₀) = framedExpMap g_m yV)
    (hΦ3src : Φ3.source = ball (0 : ℂ) (3 * t)) :
    IsOpen (pstarPolarWedge g_m yV θ₁ θ₂ (2 * t)) ∧
    IsOpen (pstarPolarWedge g_m yV θ₂ (θ₁ + 2 * Real.pi) (2 * t)) ∧
    Disjoint (pstarPolarWedge g_m yV θ₁ θ₂ (2 * t))
      (pstarPolarWedge g_m yV θ₂ (θ₁ + 2 * Real.pi) (2 * t)) := by
  have hpi := Real.pi_pos
  have hW2t_open : IsOpen (pstarPolarWedge g_m yV θ₁ θ₂ (2 * t)) := by
    unfold pstarPolarWedge; rw [← hΦ3coe]
    exact Φ3.toOpenPartialHomeomorph.isOpen_image_of_subset_source (pstarPolarWedgePlane_isOpen hθlt hθ2pi)
      ((pstarPolarWedgePlane_subset_ball θ₁ θ₂ (2 * t)).trans (show ball 0 (2 * t) ⊆ Φ3.source by rw [hΦ3src]; exact ball_subset_ball (by linarith only [ht])))
  have hW2t_opp_open : IsOpen (pstarPolarWedge g_m yV θ₂ (θ₁ + 2 * Real.pi) (2 * t)) := by
    unfold pstarPolarWedge; rw [← hΦ3coe]
    exact Φ3.toOpenPartialHomeomorph.isOpen_image_of_subset_source (pstarPolarWedgePlane_isOpen hθ2pi (by linarith only [hθlt]))
      ((pstarPolarWedgePlane_subset_ball θ₂ (θ₁ + 2 * Real.pi) (2 * t)).trans (show ball 0 (2 * t) ⊆ Φ3.source by rw [hΦ3src]; exact ball_subset_ball (by linarith only [ht])))
  have hdisj : Disjoint (pstarPolarWedge g_m yV θ₁ θ₂ (2 * t))
      (pstarPolarWedge g_m yV θ₂ (θ₁ + 2 * Real.pi) (2 * t)) := by
    rw [Set.disjoint_left]; rintro q ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, heq⟩
    have h1 := ball_subset_ball (by linarith only [ht] : 2 * t ≤ 3 * t) (pstarPolarWedgePlane_subset_ball _ _ _ hz₁)
    have h2 := ball_subset_ball (by linarith only [ht] : 2 * t ≤ 3 * t) (pstarPolarWedgePlane_subset_ball _ _ _ hz₂)
    have hzeq := hnorm3.injective h2 h1 heq; rw [hzeq] at hz₂
    obtain ⟨ρ₁, ⟨hρ₁, _⟩, a₁, ⟨ha₁, ha₂⟩, rfl⟩ := hz₁
    obtain ⟨ρ₂, ⟨hρ₂, _⟩, a₂, ⟨hb₁, hb₂⟩, heq2⟩ := hz₂
    have hρeq : ρ₁ = ρ₂ := by
      have := congrArg (fun z : ℂ => ‖z‖) heq2
      rw [polarCartesian_parameter_norm hρ₁.le a₁, polarCartesian_parameter_norm hρ₂.le a₂] at this; exact this
    subst hρeq
    have hexp : Complex.exp ((a₁ : ℂ) * I) = Complex.exp ((a₂ : ℂ) * I) := by
      have hpc : ∀ a : ℝ, polarCartesian (polarParameterCLM (ρ₁, a)) = (ρ₁ : ℂ) * Complex.exp ((a : ℂ) * I) := fun a => by
        apply Complex.ext <;> simp [polarCartesian, polarParameterCLM, polarUnitDirection, Complex.exp_mul_I]
      rw [hpc, hpc] at heq2; exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hρ₁.ne') heq2
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
    have hk_eq : a₁ = a₂ + (k : ℝ) * (2 * Real.pi) := by
      have := congrArg Complex.im hk; simp at this; linarith only [this]
    have hlo : -2 < (k : ℝ) := by nlinarith only [hk_eq, ha₁, ha₂, hb₁, hb₂, hθlt, hθ2pi, hpi]
    have hhi : (k : ℝ) < 0 := by nlinarith only [hk_eq, ha₁, ha₂, hb₁, hb₂, hθlt, hθ2pi, hpi]
    have hk1 : (-2 : ℤ) < k := by exact_mod_cast hlo
    have hk2 : k < 0 := by exact_mod_cast hhi
    have hkeq : k = -1 := by omega
    subst hkeq; push_cast at hk_eq; linarith only [hk_eq, ha₁, hb₂]
  exact ⟨hW2t_open, hW2t_opp_open, hdisj⟩

/-! ## 4. Sheetwise `χ_raw ≡ 1` on `oh.SigmaMinus` & Curvature Strip Integral -/

theorem pstar_wedge_sheet_one_on_S
    {M V₀ : Type*} [TopologicalSpace M] [TopologicalSpace V₀] [ChartedSpace ℂ V₀]
    {Sm E : Set M} (hSm_open : IsOpen Sm) (hdisj_ES : Disjoint E Sm)
    (ιV : V₀ → M) {Ψ : ℂ → M} {a₁ a₂ α' θ_mid : ℝ} {K : ℕ}
    (hK : 4 ≤ K)
    (hmid_lo : α' + 8 * Real.pi ≤ θ_mid)
    (hmid_hi : θ_mid + 8 * Real.pi ≤ α' + 2 * Real.pi * (K : ℝ))
    (Φ : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ V₀ ∞)
    (hΦsrc : Φ.source = almostFlatLogRegion a₁ a₂ α' K)
    (hΦι : ∀ w ∈ almostFlatLogRegion a₁ a₂ α' K, ιV (Φ w) = Ψ w)
    (hΨ_cont : ContinuousOn Ψ (almostFlatLogRegion a₁ a₂ α' K))
    (hgraph_E : ∀ w ∈ almostFlatLogRegion a₁ a₂ α' K,
      α' + 2 * Real.pi < w.im → w.im < α' + 2 * Real.pi * ((K - 1 : ℕ) : ℝ) → Ψ w ∈ E)
    (hdich_bot : (∀ w ∈ almostFlatLogRegion a₁ a₂ α' 1, Ψ w ∈ Sm) ∨
      Disjoint (Ψ '' almostFlatLogRegion a₁ a₂ α' 1) Sm)
    (hdich_top : (∀ w ∈ almostFlatLogRegion a₁ a₂ (α' + 2 * Real.pi * ((K - 1 : ℕ) : ℝ)) 1, Ψ w ∈ Sm) ∨
      Disjoint (Ψ '' almostFlatLogRegion a₁ a₂ (α' + 2 * Real.pi * ((K - 1 : ℕ) : ℝ)) 1) Sm)
    {q : V₀} (hq1 : q ∈ Φ.target) (hqS : ιV q ∈ Sm) :
    let P_bot : Prop := ∀ w ∈ almostFlatLogRegion a₁ a₂ α' 1, Ψ w ∈ Sm
    let P_top : Prop := ∀ w ∈ almostFlatLogRegion a₁ a₂ (α' + 2 * Real.pi * ((K - 1 : ℕ) : ℝ)) 1, Ψ w ∈ Sm
    (if (Φ.symm q).im < θ_mid then
      (if P_bot then Real.smoothTransition ((α' + 3 * Real.pi + 1) - (Φ.symm q).im) else 0)
    else
      (if P_top then Real.smoothTransition ((Φ.symm q).im - (α' + 2 * Real.pi * (K : ℝ) - 3 * Real.pi - 1)) else 0)) = 1 := by
  classical
  intro P_bot P_top
  have hpi := Real.pi_pos
  have hK1_eq : α' + 2 * Real.pi * ((K - 1 : ℕ) : ℝ) + 2 * Real.pi = α' + 2 * Real.pi * (K : ℝ) := by
    have : ((K - 1 : ℕ) : ℝ) + 1 = (K : ℝ) := by exact_mod_cast (by omega : K - 1 + 1 = K)
    nlinarith only [this, hpi]
  set w := Φ.symm q
  have hw : w ∈ almostFlatLogRegion a₁ a₂ α' K := hΦsrc ▸ Φ.map_target hq1
  have hw_eq : ιV q = Ψ w := by rw [← hΦι w hw]; exact congrArg ιV (Φ.toPartialEquiv.right_inv hq1).symm
  split_ifs with hmid hPb hPt
  · have hw_le : w.im ≤ α' + 2 * Real.pi := by
      by_contra hgt; push Not at hgt
      exact Set.disjoint_left.mp hdisj_ES
        (hw_eq ▸ hgraph_E w hw hgt (by linarith only [hmid, hmid_hi, hK1_eq, hpi])) hqS
    exact Real.smoothTransition.one_of_one_le (by linarith only [hw_le, hpi])
  · exfalso
    rcases hdich_bot with hP | hdisj
    · exact hPb hP
    · have hwS : w ∈ Ψ ⁻¹' Sm := by rw [mem_preimage, ← hw_eq]; exact hqS
      obtain ⟨δ, hδ0, hδ⟩ := Metric.isOpen_iff.mp
        (hΨ_cont.isOpen_inter_preimage (pstar_open_rect _ _ _ _) hSm_open) w ⟨hw, hwS⟩
      let z' : ℂ := if w.im = α' + 2 * Real.pi then w - ((δ / 2 : ℝ) : ℂ) * I else w
      have hz'_in : z' ∈ almostFlatLogRegion a₁ a₂ α' K ∩ Ψ ⁻¹' Sm := by
        dsimp only [z']; split_ifs
        · exact hδ (by rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_mul,
            Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith only [hδ0])
        · exact ⟨hw, hwS⟩
      have hz'_ne : z'.im ≠ α' + 2 * Real.pi := by
        dsimp only [z']; split_ifs with h
        · simp [h]; linarith only [hδ0]
        · exact h
      rcases lt_or_gt_of_ne hz'_ne with hlt | hgt
      · exact Set.disjoint_left.mp hdisj ⟨z', ⟨hz'_in.1.1, hz'_in.1.2.1, hz'_in.1.2.2.1,
          by simp only [Nat.cast_one, mul_one]; exact hlt⟩, rfl⟩ hz'_in.2
      · have hzeq : z' = w := by
          dsimp only [z']; split_ifs with h
          · exfalso; dsimp only [z'] at hgt; simp only [h, ↓reduceIte] at hgt; simp [h] at hgt; linarith only [hgt, hδ0]
          · rfl
        exact Set.disjoint_left.mp hdisj_ES
          (hgraph_E z' hz'_in.1 hgt (by rw [hzeq]; linarith only [hmid, hmid_hi, hK1_eq, hpi])) hz'_in.2
  · have hw_ge : α' + 2 * Real.pi * ((K - 1 : ℕ) : ℝ) ≤ w.im := by
      by_contra hlt; push Not at hlt
      exact Set.disjoint_left.mp hdisj_ES
        (hw_eq ▸ hgraph_E w hw (by linarith only [not_lt.mp hmid, hmid_lo, hpi]) hlt) hqS
    exact Real.smoothTransition.one_of_one_le (by linarith only [hw_ge, hK1_eq, hpi])
  · exfalso
    rcases hdich_top with hP | hdisj
    · exact hPt hP
    · have hwS : w ∈ Ψ ⁻¹' Sm := by rw [mem_preimage, ← hw_eq]; exact hqS
      obtain ⟨δ, hδ0, hδ⟩ := Metric.isOpen_iff.mp
        (hΨ_cont.isOpen_inter_preimage (pstar_open_rect _ _ _ _) hSm_open) w ⟨hw, hwS⟩
      let z' : ℂ := if w.im = α' + 2 * Real.pi * ((K - 1 : ℕ) : ℝ) then w + ((δ / 2 : ℝ) : ℂ) * I else w
      have hz'_in : z' ∈ almostFlatLogRegion a₁ a₂ α' K ∩ Ψ ⁻¹' Sm := by
        dsimp only [z']; split_ifs
        · exact hδ (by rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul,
            Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith only [hδ0])
        · exact ⟨hw, hwS⟩
      have hz'_ne : z'.im ≠ α' + 2 * Real.pi * ((K - 1 : ℕ) : ℝ) := by
        dsimp only [z']; split_ifs with h
        · simp [h]; linarith only [hδ0]
        · exact h
      rcases lt_or_gt_of_ne hz'_ne with hlt | hgt
      · have hzeq : z' = w := by
          dsimp only [z']; split_ifs with h
          · exfalso; dsimp only [z'] at hlt; simp only [h, ↓reduceIte] at hlt; simp [h] at hlt; linarith only [hlt, hδ0]
          · rfl
        exact Set.disjoint_left.mp hdisj_ES
          (hgraph_E z' hz'_in.1 (by rw [hzeq]; linarith only [not_lt.mp hmid, hmid_lo, hpi]) hlt) hz'_in.2
      · exact Set.disjoint_left.mp hdisj ⟨z', ⟨hz'_in.1.1, hz'_in.1.2.1, hgt,
          by simp only [Nat.cast_one, mul_one]; linarith only [hz'_in.1.2.2.2, hK1_eq]⟩, rfl⟩ hz'_in.2

theorem pstar_wedge_sheet_curv_strip
    {M V₀ : Type} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    [TopologicalSpace V₀] [T2Space V₀] [ChartedSpace ℂ V₀] [IsManifold 𝓘(ℝ,ℂ) ∞ V₀]
    [SigmaCompactSpace V₀]
    {Y : M → Fin 3 → ℝ} (g_m : SmoothRiemannianMetric 𝓘(ℝ,ℂ) V₀)
    (ιV : V₀ → M)
    (hSmV : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ (Y ∘ ιV))
    (hIsoV : ∀ (q : V₀) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ (Y ∘ ιV)) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ (Y ∘ ιV)) q w⟫ =
      g_m.inner q v w)
    (hRegV : ∀ q : V₀, RegularImmersionChart (Y ∘ ιV) (chartAt ℂ q))
    (hMinV : ∀ q : V₀, coordinateMeanCurvature ((Y ∘ ιV) ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (hCurvV : ∀ q : V₀, surfaceCurvatureScale (Y ∘ ιV) q = surfaceCurvatureScale Y (ιV q))
    (Φ : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ V₀ ∞)
    {Ψ : ℂ → M} {u : ℂ → ℝ} {U : Set ℂ} (hU_open : IsOpen U) (hΦsrc : Φ.source = U)
    (hΦι : ∀ w ∈ U, ιV (Φ w) = Ψ w)
    (hsm : ∀ z ∈ U, ContDiffAt ℝ ∞ u z)
    (hsl : ∀ z ∈ U, ‖utsMgSlope u z‖ ≤ 1)
    (hΦdens : ∀ z ∈ U, metricCartesianAreaDensity (pullbackMetricCoefficients g_m (Φ : ℂ → V₀)) z =
      Real.exp (2 * z.re) * Real.sqrt (1 + ‖utsMgSlope u z‖ ^ 2))
    (hcurv : ∀ w ∈ U, Real.sqrt 2 * surfaceCurvatureScale Y (Ψ w) * Real.exp w.re ≤ 1)
    {x₁ x₂ θ₁ θ₂ δ : ℝ} (hx : x₁ ≤ x₂) (hθ : θ₁ ≤ θ₂) (hδ : 0 < δ)
    (hsrc : {w : ℂ | x₁ - 2 * δ < w.re ∧ w.re < x₂ + 2 * δ ∧ θ₁ - 2 * δ < w.im ∧ w.im < θ₂ + 2 * δ} ⊆ U) :
    ∫⁻ q in Φ '' {w : ℂ | x₁ < w.re ∧ w.re < x₂ ∧ θ₁ < w.im ∧ w.im < θ₂},
        ENNReal.ofReal (-surfaceGaussianCurvature g_m q) ∂(riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := V₀) g_m) ≤
      ENNReal.ofReal (2 * (x₂ - x₁) * (θ₂ - θ₁)) := by
  have hcont : Continuous (fun q : V₀ => -surfaceGaussianCurvature g_m q) :=
    (surfaceGaussianCurvature_continuous g_m).neg
  have hnn : ∀ q : V₀, 0 ≤ -surfaceGaussianCurvature g_m q := fun q =>
    neg_nonneg.mpr (minimal_nonpos_curv_gaussian g_m hSmV hIsoV hRegV hMinV q)
  have hle : ∀ w, x₁ < w.re → w.re < x₂ → θ₁ < w.im → w.im < θ₂ →
      -surfaceGaussianCurvature g_m (Φ w) ≤ 1 / Real.exp (2 * w.re) := by
    intro w h1 h2 h3 h4
    have hwU : w ∈ U := hsrc ⟨by linarith only [h1, hδ], by linarith only [h2, hδ],
      by linarith only [h3, hδ], by linarith only [h4, hδ]⟩
    rw [← minimal_nonpos_curv_scale_sq g_m hSmV hIsoV hRegV hMinV (Φ w), hCurvV, hΦι w hwU]
    have hκ_nn : 0 ≤ surfaceCurvatureScale Y (Ψ w) := by
      rw [← hΦι w hwU, ← hCurvV (Φ w), minimal_nonpos_curv_scale_eq g_m hSmV hIsoV (Φ w) (hRegV (Φ w))]
      exact Real.sqrt_nonneg _
    have hc := hcurv w hwU
    have hsq : (Real.sqrt 2 * surfaceCurvatureScale Y (Ψ w) * Real.exp w.re) ^ 2 ≤ 1 ^ 2 :=
      pow_le_pow_left₀ (by positivity) hc 2
    have heq : (Real.sqrt 2 * surfaceCurvatureScale Y (Ψ w) * Real.exp w.re) ^ 2 =
        2 * surfaceCurvatureScale Y (Ψ w) ^ 2 * Real.exp (2 * w.re) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), ← Real.exp_nat_mul]
      have : ((2 : ℕ) : ℝ) * w.re = 2 * w.re := by norm_num
      rw [this]
    rw [heq, one_pow] at hsq
    rw [le_div_iff₀ (Real.exp_pos (2 * w.re))]
    nlinarith only [hsq, sq_nonneg (surfaceCurvatureScale Y (Ψ w)), Real.exp_pos (2 * w.re)]
  simpa only [mul_one] using (pstar_wedge_strip_weighted_integral g_m Φ hU_open hΦsrc hsm hsl hΦdens
    hx hθ hδ zero_le_one hsrc hcont.continuousOn (fun q _ => hnn q) hle).2

end PStarSurfaceWedgeChiHelpers
end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.pstar_wedge_rad_cutoff_props
#print axioms TwoAxisHelicoid.pstar_wedge_strip_weighted_integral
#print axioms TwoAxisHelicoid.pstar_wedge_disjoint_opp
#print axioms TwoAxisHelicoid.pstar_wedge_sheet_one_on_S
#print axioms TwoAxisHelicoid.pstar_wedge_sheet_curv_strip
