import TwoAxisHelicoid.PStarSurfaceWedgeChiHelpers

/-!
# Surface Bridge Module 3B-3B3b: Raw Lateral Cutoff `χ_raw` & Energy Bound Helper

Exports `pstarWedgeChiEnergySlope`, `pstarWedgeChiCurvSlope`, `pstarWedgeChiRaw`,
`pstar_wedge_chi_raw_sheet_props`, and `pstar_wedge_chi_energy_bound` for `PStarSurfaceWedgeChi`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
section PStarSurfaceWedgeChiEnergy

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

/-- Uniform lateral cutoff energy logarithmic slope `64 * pstarSmoothTransBound ^ 2`. -/
def pstarWedgeChiEnergySlope : ℝ := 64 * pstarSmoothTransBound ^ 2

/-- Uniform lateral cutoff curvature logarithmic slope `8 * π * N`. -/
def pstarWedgeChiCurvSlope (N : ℕ) : ℝ := 8 * Real.pi * (N : ℝ)

theorem pstarWedgeChiEnergySlope_nonneg : 0 ≤ pstarWedgeChiEnergySlope := by
  unfold pstarWedgeChiEnergySlope; have := pstarSmoothTransBound_pos; positivity

theorem pstarWedgeChiCurvSlope_nonneg (N : ℕ) : 0 ≤ pstarWedgeChiCurvSlope N := by
  unfold pstarWedgeChiCurvSlope; positivity

/-- Raw lateral cutoff `χ_raw` on `V₀`, vanishing outside `U_w`, equal to `1` on `oh.SigmaMinus`,
and tapering smoothly to `0` over a 1-radian strip inside each permitted buffer turn. -/
def pstarWedgeChiRaw {V₀ : Type*} [TopologicalSpace V₀] [ChartedSpace ℂ V₀]
    (U_w : Set V₀)
    (Φ₁V Φ₂V : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ V₀ ∞)
    (α₁ α₂ : ℝ) (N : ℕ) (P_bot₁ P_top₁ P_bot₂ P_top₂ : Prop) (q : V₀) : ℝ :=
  if q ∉ U_w then 0
  else if q ∈ Φ₁V.target then
    if (Φ₁V.symm q).im < pstarMidAngle α₁ N then
      (if P_bot₁ then Real.smoothTransition ((α₁ + 3 * Real.pi + 1) - (Φ₁V.symm q).im) else 0)
    else (if P_top₁ then Real.smoothTransition ((Φ₁V.symm q).im - (α₁ + 2 * Real.pi * (N : ℝ) - 3 * Real.pi - 1)) else 0)
  else if q ∈ Φ₂V.target then
    if (Φ₂V.symm q).im < pstarMidAngle α₂ (N - 2) then
      (if P_bot₂ then Real.smoothTransition ((α₂ + 3 * Real.pi + 1) - (Φ₂V.symm q).im) else 0)
    else (if P_top₂ then Real.smoothTransition ((Φ₂V.symm q).im - (α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - 3 * Real.pi - 1)) else 0)
  else 1

/-- Sheetwise smoothness, `tsupport` angle bound, and local gradient bound for `χ_raw` on one graph. -/
theorem pstar_wedge_chi_raw_sheet_props
    {V₀ : Type*} [TopologicalSpace V₀] [T2Space V₀] [ChartedSpace ℂ V₀] [IsManifold 𝓘(ℝ,ℂ) ∞ V₀]
    [T2Space (TangentBundle 𝓘(ℝ,ℂ) V₀)]
    (g_m : SmoothRiemannianMetric 𝓘(ℝ,ℂ) V₀)
    {U_w : Set V₀} (hUw_open : IsOpen U_w)
    (Φ : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ V₀ ∞)
    {u : ℂ → ℝ} {a₁ a₂ α' θ_mid : ℝ} {K : ℕ}
    (hΦsrc : Φ.source = almostFlatLogRegion a₁ a₂ α' K)
    (hΦpb : ∀ z ∈ almostFlatLogRegion a₁ a₂ α' K, ∀ a b : ℂ,
      pullbackMetricCoefficients g_m (Φ : ℂ → V₀) z a b =
        Real.exp (2 * z.re) * ⟪a, b⟫ + (fderiv ℝ u z a) * (fderiv ℝ u z b))
    (hsl : ∀ z ∈ almostFlatLogRegion a₁ a₂ α' K, ‖utsMgSlope u z‖ ≤ 1)
    (hmid_lo : α' + 8 * Real.pi ≤ θ_mid)
    (hmid_hi : θ_mid + 8 * Real.pi ≤ α' + 2 * Real.pi * (K : ℝ))
    {P_bot P_top : Prop} {χ_raw : V₀ → ℝ}
    (hχ_on : ∀ q ∈ U_w, q ∈ Φ.target → χ_raw q =
      if (Φ.symm q).im < θ_mid then (if P_bot then Real.smoothTransition ((α' + 3 * Real.pi + 1) - (Φ.symm q).im) else 0)
      else (if P_top then Real.smoothTransition ((Φ.symm q).im - (α' + 2 * Real.pi * (K : ℝ) - 3 * Real.pi - 1)) else 0))
    {q : V₀} (hqU : q ∈ U_w) (hq1 : q ∈ Φ.target) :
    let w := Φ.symm q
    ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ χ_raw q ∧
    (q ∈ tsupport χ_raw →
      (P_bot ∧ w.im < α' + 3 * Real.pi + 2) ∨ (P_top ∧ α' + 2 * Real.pi * (K : ℝ) - 3 * Real.pi - 2 < w.im)) ∧
    (normGradSqFun (I := 𝓘(ℝ,ℂ)) g_m χ_raw q = 0 ∨
      (((P_bot ∧ α' + 3 * Real.pi - 1 / 2 < w.im ∧ w.im < α' + 3 * Real.pi + 3 / 2) ∨
        (P_top ∧ α' + 2 * Real.pi * (K : ℝ) - 3 * Real.pi - 3 / 2 < w.im ∧
          w.im < α' + 2 * Real.pi * (K : ℝ) - 3 * Real.pi + 1 / 2)) ∧
       normGradSqFun (I := 𝓘(ℝ,ℂ)) g_m χ_raw q ≤ 2 * pstarSmoothTransBound ^ 2 / Real.exp (2 * w.re))) := by
  intro w
  have hpi := Real.pi_pos
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hw : w ∈ almostFlatLogRegion a₁ a₂ α' K := hΦsrc ▸ Φ.map_target hq1
  have hΦw : Φ w = q := Φ.toPartialEquiv.right_inv hq1
  have hopen_img : ∀ W : Set ℂ, IsOpen W → W ⊆ almostFlatLogRegion a₁ a₂ α' K → IsOpen (Φ '' W) :=
    fun W hWo hWsub => Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source hWo (hΦsrc ▸ hWsub)
  have hsymm := Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hq1)
  have him_sm : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ (fun x => (Φ.symm x).im) q :=
    Complex.imCLM.contDiff.contMDiff.contMDiffAt.comp q hsymm
  have hgrad_zero_of_ev : ∀ {c : ℝ}, χ_raw =ᶠ[𝓝 q] (fun _ => c) → normGradSqFun (I := 𝓘(ℝ,ℂ)) g_m χ_raw q = 0 := by
    intro c hev
    have hgf : gradFun (I := 𝓘(ℝ,ℂ)) g_m χ_raw q = 0 := pstar_gradFun_eq_of_inner g_m fun v => by
      rw [map_zero, _root_.zero_apply, hev.mfderiv_eq, mfderiv_const]; rfl
    rw [normGradSqFun_def, hgf, map_zero]
  have hnot_tsupp : χ_raw =ᶠ[𝓝 q] (fun _ => (0 : ℝ)) → q ∉ tsupport χ_raw :=
    fun hev => notMem_tsupport_iff_eventuallyEq.mpr hev
  rcases lt_trichotomy w.im θ_mid with hlt | heq | hgt
  · have ho : IsOpen (U_w ∩ Φ '' {ζ : ℂ | ζ ∈ almostFlatLogRegion a₁ a₂ α' K ∧ ζ.im < θ_mid}) :=
      hUw_open.inter (hopen_img _ ((pstar_open_rect _ _ _ _).inter (isOpen_lt Complex.continuous_im continuous_const)) fun _ h => h.1)
    have hev : χ_raw =ᶠ[𝓝 q] fun x => if P_bot then Real.smoothTransition ((α' + 3 * Real.pi + 1) - (Φ.symm x).im) else 0 := by
      filter_upwards [ho.mem_nhds ⟨hqU, w, ⟨hw, hlt⟩, hΦw⟩] with x ⟨hxU, ζ, ⟨hζ, hζlt⟩, heqx⟩
      subst heqx
      have hxs : Φ.symm (Φ ζ) = ζ := Φ.toPartialEquiv.left_inv (hΦsrc ▸ hζ)
      rw [hχ_on _ hxU (Φ.map_source (hΦsrc ▸ hζ)), hxs]; simp only [hζlt, ↓reduceIte]
    by_cases hPb : P_bot
    · have hev' : χ_raw =ᶠ[𝓝 q] fun x => Real.smoothTransition ((α' + 3 * Real.pi + 1) - (Φ.symm x).im) := by
        simpa only [hPb, ↓reduceIte] using hev
      have hsm : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ χ_raw q :=
        ((Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)).contMDiff.contMDiffAt.comp q him_sm).congr_of_eventuallyEq hev'
      have hts_imp : q ∈ tsupport χ_raw → (P_bot ∧ w.im < α' + 3 * Real.pi + 2) ∨ (P_top ∧ α' + 2 * Real.pi * (K : ℝ) - 3 * Real.pi - 2 < w.im) := by
        intro hts; refine Or.inl ⟨hPb, ?_⟩; by_contra hge; push Not at hge
        have ho2 : IsOpen (U_w ∩ Φ '' {ζ : ℂ | ζ ∈ almostFlatLogRegion a₁ a₂ α' K ∧ α' + 3 * Real.pi + 1 < ζ.im ∧ ζ.im < θ_mid}) :=
          hUw_open.inter (hopen_img _ ((pstar_open_rect _ _ _ _).inter ((isOpen_lt continuous_const Complex.continuous_im).inter
            (isOpen_lt Complex.continuous_im continuous_const))) fun _ h => h.1)
        have hev0 : χ_raw =ᶠ[𝓝 q] fun _ => (0 : ℝ) := by
          filter_upwards [ho2.mem_nhds ⟨hqU, w, ⟨hw, by linarith only [hge], hlt⟩, hΦw⟩] with x ⟨hxU, ζ, ⟨hζ, hζ1, hζ2⟩, heqx⟩
          subst heqx
          have hxs : Φ.symm (Φ ζ) = ζ := Φ.toPartialEquiv.left_inv (hΦsrc ▸ hζ)
          rw [hχ_on _ hxU (Φ.map_source (hΦsrc ▸ hζ)), hxs]; simp only [hζ2, hPb, ↓reduceIte]
          exact Real.smoothTransition.zero_of_nonpos (by linarith only [hζ1])
        exact hnot_tsupp hev0 hts
      refine ⟨hsm, hts_imp, ?_⟩
      by_cases hband : α' + 3 * Real.pi - 1 / 2 < w.im ∧ w.im < α' + 3 * Real.pi + 3 / 2
      · right; refine ⟨Or.inl ⟨hPb, hband⟩, ?_⟩
        rw [← hΦw]
        have hβ_diff : DifferentiableAt ℝ (fun y : ℝ => Real.smoothTransition ((α' + 3 * Real.pi + 1) - y)) w.im :=
          ((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable (by simp)).comp (differentiable_const _ |>.sub differentiable_id) w.im
        have hbd := pstar_surface_log_graph_im_grad_le g_m Φ (hΦsrc ▸ hw) (hΦpb w hw) hβ_diff (hΦw.symm ▸ hev')
        have hd_le : |deriv (fun y : ℝ => Real.smoothTransition ((α' + 3 * Real.pi + 1) - y)) w.im| ≤ pstarSmoothTransBound := by
          have := (pstar_smoothTrans_affine_deriv_le 0 (α' + 3 * Real.pi + 1) 1 w.im zero_lt_one).2
          simpa only [div_one] using this
        have hnum : (deriv (fun y : ℝ => Real.smoothTransition ((α' + 3 * Real.pi + 1) - y)) w.im) ^ 2 *
            (1 + ‖utsMgSlope u w‖ ^ 2) ≤ 2 * pstarSmoothTransBound ^ 2 := by
          have hd2 : (deriv (fun y : ℝ => Real.smoothTransition ((α' + 3 * Real.pi + 1) - y)) w.im) ^ 2 ≤ pstarSmoothTransBound ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd_le 2
          have hs2 : ‖utsMgSlope u w‖ ^ 2 ≤ 1 := by have := hsl w hw; nlinarith only [this, norm_nonneg (utsMgSlope u w)]
          nlinarith only [hd2, hs2, sq_nonneg (deriv (fun y : ℝ => Real.smoothTransition ((α' + 3 * Real.pi + 1) - y)) w.im)]
        exact hbd.trans (div_le_div_of_nonneg_right hnum (Real.exp_pos _).le)
      · left; rw [not_and_or] at hband; push Not at hband
        rcases hband with hle | hge
        · have ho2 : IsOpen (U_w ∩ Φ '' {ζ : ℂ | ζ ∈ almostFlatLogRegion a₁ a₂ α' K ∧ ζ.im < α' + 3 * Real.pi}) :=
            hUw_open.inter (hopen_img _ ((pstar_open_rect _ _ _ _).inter (isOpen_lt Complex.continuous_im continuous_const)) fun _ h => h.1)
          exact hgrad_zero_of_ev (Filter.eventually_of_mem (ho2.mem_nhds ⟨hqU, w, ⟨hw, by linarith only [hle]⟩, hΦw⟩)
            fun x ⟨hxU, ζ, ⟨hζ, hζlt⟩, heqx⟩ => by
              subst heqx
              have hxs : Φ.symm (Φ ζ) = ζ := Φ.toPartialEquiv.left_inv (hΦsrc ▸ hζ)
              rw [hχ_on _ hxU (Φ.map_source (hΦsrc ▸ hζ)), hxs]
              have hlt' : ζ.im < θ_mid := by linarith only [hζlt, hmid_lo, hpi]
              simp only [hlt', hPb, ↓reduceIte]; exact Real.smoothTransition.one_of_one_le (by linarith only [hζlt]))
        · have ho2 : IsOpen (U_w ∩ Φ '' {ζ : ℂ | ζ ∈ almostFlatLogRegion a₁ a₂ α' K ∧ α' + 3 * Real.pi + 1 < ζ.im ∧ ζ.im < θ_mid}) :=
            hUw_open.inter (hopen_img _ ((pstar_open_rect _ _ _ _).inter ((isOpen_lt continuous_const Complex.continuous_im).inter
              (isOpen_lt Complex.continuous_im continuous_const))) fun _ h => h.1)
          exact hgrad_zero_of_ev (Filter.eventually_of_mem (ho2.mem_nhds ⟨hqU, w, ⟨hw, by linarith only [hge], hlt⟩, hΦw⟩)
            fun x ⟨hxU, ζ, ⟨hζ, hζ1, hζ2⟩, heqx⟩ => by
              subst heqx
              have hxs : Φ.symm (Φ ζ) = ζ := Φ.toPartialEquiv.left_inv (hΦsrc ▸ hζ)
              rw [hχ_on _ hxU (Φ.map_source (hΦsrc ▸ hζ)), hxs]
              simp only [hζ2, hPb, ↓reduceIte]; exact Real.smoothTransition.zero_of_nonpos (by linarith only [hζ1]))
    · have hev0 : χ_raw =ᶠ[𝓝 q] fun _ => (0 : ℝ) := by simpa only [hPb, ↓reduceIte] using hev
      exact ⟨contMDiffAt_const.congr_of_eventuallyEq hev0, fun hts => absurd hts (hnot_tsupp hev0), Or.inl (hgrad_zero_of_ev hev0)⟩
  · let N_mid : Set ℂ := {ζ : ℂ | Real.log a₁ < ζ.re ∧ ζ.re < Real.log a₂ ∧ θ_mid - 2 * Real.pi < ζ.im ∧ ζ.im < θ_mid + 2 * Real.pi}
    have hN_sub : N_mid ⊆ almostFlatLogRegion a₁ a₂ α' K := fun ζ hζ =>
      ⟨hζ.1, hζ.2.1, by linarith only [hζ.2.2.1, hmid_lo, hpi3], by linarith only [hζ.2.2.2, hmid_hi, hpi3]⟩
    have hev0 : χ_raw =ᶠ[𝓝 q] fun _ => (0 : ℝ) := by
      filter_upwards [(hUw_open.inter (hopen_img N_mid (pstar_open_rect _ _ _ _) hN_sub)).mem_nhds
        ⟨hqU, w, ⟨hw.1, hw.2.1, by linarith only [heq, hpi], by linarith only [heq, hpi]⟩, hΦw⟩] with x ⟨hxU, ζ, hζ, heqx⟩
      subst heqx
      have hxs : Φ.symm (Φ ζ) = ζ := Φ.toPartialEquiv.left_inv (hΦsrc ▸ hN_sub hζ)
      rw [hχ_on _ hxU (Φ.map_source (hΦsrc ▸ hN_sub hζ)), hxs]
      split_ifs
      · exact Real.smoothTransition.zero_of_nonpos (by linarith only [hζ.2.2.1, hmid_lo, hpi3])
      · rfl
      · exact Real.smoothTransition.zero_of_nonpos (by linarith only [hζ.2.2.2, hmid_hi, hpi3])
      · rfl
    exact ⟨contMDiffAt_const.congr_of_eventuallyEq hev0, fun hts => absurd hts (hnot_tsupp hev0), Or.inl (hgrad_zero_of_ev hev0)⟩
  · have ho : IsOpen (U_w ∩ Φ '' {ζ : ℂ | ζ ∈ almostFlatLogRegion a₁ a₂ α' K ∧ θ_mid < ζ.im}) :=
      hUw_open.inter (hopen_img _ ((pstar_open_rect _ _ _ _).inter (isOpen_lt continuous_const Complex.continuous_im)) fun _ h => h.1)
    have hev : χ_raw =ᶠ[𝓝 q] fun x => if P_top then Real.smoothTransition ((Φ.symm x).im - (α' + 2 * Real.pi * (K : ℝ) - 3 * Real.pi - 1)) else 0 := by
      filter_upwards [ho.mem_nhds ⟨hqU, w, ⟨hw, hgt⟩, hΦw⟩] with x ⟨hxU, ζ, ⟨hζ, hζgt⟩, heqx⟩
      subst heqx
      have hxs : Φ.symm (Φ ζ) = ζ := Φ.toPartialEquiv.left_inv (hΦsrc ▸ hζ)
      rw [hχ_on _ hxU (Φ.map_source (hΦsrc ▸ hζ)), hxs]
      simp only [not_lt.mpr hζgt.le, ↓reduceIte]
    by_cases hPt : P_top
    · have hev' : χ_raw =ᶠ[𝓝 q] fun x => Real.smoothTransition ((Φ.symm x).im - (α' + 2 * Real.pi * (K : ℝ) - 3 * Real.pi - 1)) := by
        simpa only [hPt, ↓reduceIte] using hev
      have hsm : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ χ_raw q :=
        ((Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff.contMDiffAt.comp q him_sm).congr_of_eventuallyEq hev'
      have hts_imp : q ∈ tsupport χ_raw → (P_bot ∧ w.im < α' + 3 * Real.pi + 2) ∨ (P_top ∧ α' + 2 * Real.pi * (K : ℝ) - 3 * Real.pi - 2 < w.im) := by
        intro hts; refine Or.inr ⟨hPt, ?_⟩; by_contra hle; push Not at hle
        have ho2 : IsOpen (U_w ∩ Φ '' {ζ : ℂ | ζ ∈ almostFlatLogRegion a₁ a₂ α' K ∧ θ_mid < ζ.im ∧ ζ.im < α' + 2 * Real.pi * (K : ℝ) - 3 * Real.pi - 1}) :=
          hUw_open.inter (hopen_img _ ((pstar_open_rect _ _ _ _).inter ((isOpen_lt continuous_const Complex.continuous_im).inter
            (isOpen_lt Complex.continuous_im continuous_const))) fun _ h => h.1)
        have hev0 : χ_raw =ᶠ[𝓝 q] fun _ => (0 : ℝ) := by
          filter_upwards [ho2.mem_nhds ⟨hqU, w, ⟨hw, hgt, by linarith only [hle]⟩, hΦw⟩] with x ⟨hxU, ζ, ⟨hζ, hζ1, hζ2⟩, heqx⟩
          subst heqx
          have hxs : Φ.symm (Φ ζ) = ζ := Φ.toPartialEquiv.left_inv (hΦsrc ▸ hζ)
          rw [hχ_on _ hxU (Φ.map_source (hΦsrc ▸ hζ)), hxs]
          simp only [not_lt.mpr hζ1.le, hPt, ↓reduceIte]; exact Real.smoothTransition.zero_of_nonpos (by linarith only [hζ2])
        exact hnot_tsupp hev0 hts
      refine ⟨hsm, hts_imp, ?_⟩
      by_cases hband : α' + 2 * Real.pi * (K : ℝ) - 3 * Real.pi - 3 / 2 < w.im ∧ w.im < α' + 2 * Real.pi * (K : ℝ) - 3 * Real.pi + 1 / 2
      · right; refine ⟨Or.inr ⟨hPt, hband⟩, ?_⟩
        rw [← hΦw]
        have hβ_diff : DifferentiableAt ℝ (fun y : ℝ => Real.smoothTransition (y - (α' + 2 * Real.pi * (K : ℝ) - 3 * Real.pi - 1))) w.im :=
          ((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable (by simp)).comp (differentiable_id.sub_const _) w.im
        have hbd := pstar_surface_log_graph_im_grad_le g_m Φ (hΦsrc ▸ hw) (hΦpb w hw) hβ_diff (hΦw.symm ▸ hev')
        have hd_le : |deriv (fun y : ℝ => Real.smoothTransition (y - (α' + 2 * Real.pi * (K : ℝ) - 3 * Real.pi - 1))) w.im| ≤ pstarSmoothTransBound := by
          have := (pstar_smoothTrans_affine_deriv_le (α' + 2 * Real.pi * (K : ℝ) - 3 * Real.pi - 1) 0 1 w.im zero_lt_one).1
          simpa only [div_one] using this
        have hnum : (deriv (fun y : ℝ => Real.smoothTransition (y - (α' + 2 * Real.pi * (K : ℝ) - 3 * Real.pi - 1))) w.im) ^ 2 *
            (1 + ‖utsMgSlope u w‖ ^ 2) ≤ 2 * pstarSmoothTransBound ^ 2 := by
          have hd2 : (deriv (fun y : ℝ => Real.smoothTransition (y - (α' + 2 * Real.pi * (K : ℝ) - 3 * Real.pi - 1))) w.im) ^ 2 ≤ pstarSmoothTransBound ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd_le 2
          have hs2 : ‖utsMgSlope u w‖ ^ 2 ≤ 1 := by have := hsl w hw; nlinarith only [this, norm_nonneg (utsMgSlope u w)]
          nlinarith only [hd2, hs2, sq_nonneg (deriv (fun y : ℝ => Real.smoothTransition (y - (α' + 2 * Real.pi * (K : ℝ) - 3 * Real.pi - 1))) w.im)]
        exact hbd.trans (div_le_div_of_nonneg_right hnum (Real.exp_pos _).le)
      · left; rw [not_and_or] at hband; push Not at hband
        rcases hband with hle | hge
        · have ho2 : IsOpen (U_w ∩ Φ '' {ζ : ℂ | ζ ∈ almostFlatLogRegion a₁ a₂ α' K ∧ θ_mid < ζ.im ∧ ζ.im < α' + 2 * Real.pi * (K : ℝ) - 3 * Real.pi - 1}) :=
            hUw_open.inter (hopen_img _ ((pstar_open_rect _ _ _ _).inter ((isOpen_lt continuous_const Complex.continuous_im).inter
              (isOpen_lt Complex.continuous_im continuous_const))) fun _ h => h.1)
          exact hgrad_zero_of_ev (Filter.eventually_of_mem (ho2.mem_nhds ⟨hqU, w, ⟨hw, hgt, by linarith only [hle]⟩, hΦw⟩)
            fun x ⟨hxU, ζ, ⟨hζ, hζ1, hζ2⟩, heqx⟩ => by
              subst heqx
              have hxs : Φ.symm (Φ ζ) = ζ := Φ.toPartialEquiv.left_inv (hΦsrc ▸ hζ)
              rw [hχ_on _ hxU (Φ.map_source (hΦsrc ▸ hζ)), hxs]
              simp only [not_lt.mpr hζ1.le, hPt, ↓reduceIte]; exact Real.smoothTransition.zero_of_nonpos (by linarith only [hζ2]))
        · have ho2 : IsOpen (U_w ∩ Φ '' {ζ : ℂ | ζ ∈ almostFlatLogRegion a₁ a₂ α' K ∧ α' + 2 * Real.pi * (K : ℝ) - 3 * Real.pi < ζ.im}) :=
            hUw_open.inter (hopen_img _ ((pstar_open_rect _ _ _ _).inter (isOpen_lt continuous_const Complex.continuous_im)) fun _ h => h.1)
          exact hgrad_zero_of_ev (Filter.eventually_of_mem (ho2.mem_nhds ⟨hqU, w, ⟨hw, by linarith only [hge]⟩, hΦw⟩)
            fun x ⟨hxU, ζ, ⟨hζ, hζgt⟩, heqx⟩ => by
              subst heqx
              have hxs : Φ.symm (Φ ζ) = ζ := Φ.toPartialEquiv.left_inv (hΦsrc ▸ hζ)
              rw [hχ_on _ hxU (Φ.map_source (hΦsrc ▸ hζ)), hxs]
              have hge' : ¬(ζ.im < θ_mid) := not_lt.mpr (by linarith only [hζgt, hmid_hi, hpi])
              simp only [hge', hPt, ↓reduceIte]; exact Real.smoothTransition.one_of_one_le (by linarith only [hζgt]))
    · have hev0 : χ_raw =ᶠ[𝓝 q] fun _ => (0 : ℝ) := by simpa only [hPt, ↓reduceIte] using hev
      exact ⟨contMDiffAt_const.congr_of_eventuallyEq hev0, fun hts => absurd hts (hnot_tsupp hev0), Or.inl (hgrad_zero_of_ev hev0)⟩

/-- Bochner energy integral bound on `B_t` by summing the core radial annulus `E_in` and the
four width-`2` angular transition strips. -/
theorem pstar_wedge_chi_energy_bound
    {M V₀ : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    [TopologicalSpace V₀] [T2Space V₀] [ChartedSpace ℂ V₀] [IsManifold 𝓘(ℝ,ℂ) ∞ V₀]
    [SigmaCompactSpace V₀] [PreconnectedSpace V₀] [T2Space (TangentBundle 𝓘(ℝ,ℂ) V₀)]
    (V₀_homeo : V₀ ≃ₜ ℂ)
    {Y : M → Fin 3 → ℝ} (g_m : SmoothRiemannianMetric 𝓘(ℝ,ℂ) V₀)
    (ιV : V₀ → M) (yV : V₀)
    (hιV_cont : Continuous ιV)
    (hSmV : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ (Y ∘ ιV))
    (hIsoV : ∀ (q : V₀) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ (Y ∘ ιV)) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ (Y ∘ ιV)) q w⟫ =
      g_m.inner q v w)
    (hRegV : ∀ q : V₀, RegularImmersionChart (Y ∘ ιV) (chartAt ℂ q))
    (hMinV : ∀ q : V₀, coordinateMeanCurvature ((Y ∘ ιV) ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {s r_in t a₀ R_hi α₁ α₂ C_A_in : ℝ} {N : ℕ}
    (hs : 0 < s) (hrin_4s : 4 * s ≤ r_in) (h8rin : 8 * r_in ≤ t)
    (hN : 2 * utsGrowthSheets + 24 ≤ (N : ℝ)) (hN20 : (20 : ℝ) ≤ ((N - 2 : ℕ) : ℝ))
    (hCA_nn : 0 ≤ C_A_in) (hlog_order : Real.log a₀ ≤ Real.log (2 * t))
    (hlog_span : Real.log (2 * t) - Real.log a₀ ≤ Real.log (t / s))
    (hlog_pad_lo : Real.log (5 * s) + 2 * (1 / 4 : ℝ) < Real.log a₀)
    (hlog_pad_hi : Real.log (2 * t) + 2 * (1 / 4 : ℝ) < Real.log R_hi)
    (hcomp_t : IsCompact {q : V₀ | riemannianEDistOf g_m yV q ≤ ENNReal.ofReal t})
    (hcomp9 : IsCompact {q : V₀ | riemannianEDistOf g_m yV q ≤ ENNReal.ofReal (3 * (3 * t))})
    (hA_in : riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := V₀) g_m
      {q : V₀ | riemannianEDistOf g_m yV q < ENNReal.ofReal (r_in + 3 * s)} ≤ ENNReal.ofReal (C_A_in * s ^ 2))
    {Sm E : Set M} (hSm_open : IsOpen Sm) (hdisj_ES : Disjoint E Sm)
    {U_w : Set V₀} (hUw_open : IsOpen U_w)
    (Φ₁V Φ₂V : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ V₀ ∞)
    {Ψ₁ Ψ₂ : ℂ → M} {u₁ u₂ : ℂ → ℝ}
    (hΦ₁src : Φ₁V.source = almostFlatLogRegion (5 * s) R_hi α₁ N)
    (hΦ₂src : Φ₂V.source = almostFlatLogRegion (5 * s) R_hi α₂ (N - 2))
    (hΦ₁ι : ∀ w ∈ almostFlatLogRegion (5 * s) R_hi α₁ N, ιV (Φ₁V w) = Ψ₁ w)
    (hΦ₂ι : ∀ w ∈ almostFlatLogRegion (5 * s) R_hi α₂ (N - 2), ιV (Φ₂V w) = Ψ₂ w)
    (hdisj_tgt : Disjoint Φ₁V.target Φ₂V.target)
    (hsm1 : ∀ z ∈ almostFlatLogRegion (5 * s) R_hi α₁ N, ContDiffAt ℝ ∞ u₁ z)
    (hsm2 : ∀ z ∈ almostFlatLogRegion (5 * s) R_hi α₂ (N - 2), ContDiffAt ℝ ∞ u₂ z)
    (hsl1 : ∀ z ∈ almostFlatLogRegion (5 * s) R_hi α₁ N, ‖utsMgSlope u₁ z‖ ≤ 1)
    (hsl2 : ∀ z ∈ almostFlatLogRegion (5 * s) R_hi α₂ (N - 2), ‖utsMgSlope u₂ z‖ ≤ 1)
    (hΦ₁pb : ∀ z ∈ almostFlatLogRegion (5 * s) R_hi α₁ N, ∀ a b : ℂ,
      pullbackMetricCoefficients g_m (Φ₁V : ℂ → V₀) z a b = Real.exp (2 * z.re) * ⟪a, b⟫ + (fderiv ℝ u₁ z a) * (fderiv ℝ u₁ z b))
    (hΦ₂pb : ∀ z ∈ almostFlatLogRegion (5 * s) R_hi α₂ (N - 2), ∀ a b : ℂ,
      pullbackMetricCoefficients g_m (Φ₂V : ℂ → V₀) z a b = Real.exp (2 * z.re) * ⟪a, b⟫ + (fderiv ℝ u₂ z a) * (fderiv ℝ u₂ z b))
    (hΦ₁dens : ∀ z ∈ almostFlatLogRegion (5 * s) R_hi α₁ N,
      metricCartesianAreaDensity (pullbackMetricCoefficients g_m (Φ₁V : ℂ → V₀)) z = Real.exp (2 * z.re) * Real.sqrt (1 + ‖utsMgSlope u₁ z‖ ^ 2))
    (hΦ₂dens : ∀ z ∈ almostFlatLogRegion (5 * s) R_hi α₂ (N - 2),
      metricCartesianAreaDensity (pullbackMetricCoefficients g_m (Φ₂V : ℂ → V₀)) z = Real.exp (2 * z.re) * Real.sqrt (1 + ‖utsMgSlope u₂ z‖ ^ 2))
    (hgraph1_E : ∀ w ∈ almostFlatLogRegion (5 * s) R_hi α₁ N, α₁ + 2 * Real.pi < w.im → w.im < α₁ + 2 * Real.pi * (N : ℝ) - 2 * Real.pi → Ψ₁ w ∈ E)
    (hgraph2_E : ∀ w ∈ almostFlatLogRegion (5 * s) R_hi α₂ (N - 2), α₂ + 2 * Real.pi < w.im → w.im < α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - 2 * Real.pi → Ψ₂ w ∈ E)
    (hmid₁_m : α₁ + 8 * Real.pi ≤ pstarMidAngle α₁ N ∧ pstarMidAngle α₁ N + 8 * Real.pi ≤ α₁ + 2 * Real.pi * (N : ℝ))
    (hmid₂_m : α₂ + 8 * Real.pi ≤ pstarMidAngle α₂ (N - 2) ∧ pstarMidAngle α₂ (N - 2) + 8 * Real.pi ≤ α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ))
    {P_bot₁ P_top₁ P_bot₂ P_top₂ : Prop}
    {η_rad : V₀ → ℝ} (hη_sm : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ η_rad)
    (hη_bd : ∀ q, 0 ≤ η_rad q ∧ η_rad q ≤ 1)
    (hη_zero_lo : ∀ q, riemannianEDistOf g_m yV q ≤ ENNReal.ofReal (r_in + s) → η_rad q = 0)
    (hη_grad_le : ∀ q, riemannianEDistOf g_m yV q < ENNReal.ofReal (3 * t / 2) → normGradSqFun (I := 𝓘(ℝ,ℂ)) g_m η_rad q ≤ (pstarSmoothTransBound / s) ^ 2)
    (hη_grad_zero : ∀ q, ENNReal.ofReal (r_in + 2 * s) < riemannianEDistOf g_m yV q → riemannianEDistOf g_m yV q < ENNReal.ofReal (3 * t / 2) → normGradSqFun (I := 𝓘(ℝ,ℂ)) g_m η_rad q = 0)
    (hχ_sm : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ (fun q => η_rad q * pstarWedgeChiRaw U_w Φ₁V Φ₂V α₁ α₂ N P_bot₁ P_top₁ P_bot₂ P_top₂ q))
    (hχraw_sm_Ann : ∀ q, ENNReal.ofReal r_in < riemannianEDistOf g_m yV q → riemannianEDistOf g_m yV q < ENNReal.ofReal (2 * t) →
      ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ (pstarWedgeChiRaw U_w Φ₁V Φ₂V α₁ α₂ N P_bot₁ P_top₁ P_bot₂ P_top₂) q)
    (hχraw_one_on_S : ∀ q ∈ U_w, ιV q ∈ Sm → pstarWedgeChiRaw U_w Φ₁V Φ₂V α₁ α₂ N P_bot₁ P_top₁ P_bot₂ P_top₂ q = 1)
    (hχraw_zero_outside : ∀ q, ENNReal.ofReal r_in < riemannianEDistOf g_m yV q → riemannianEDistOf g_m yV q < ENNReal.ofReal (2 * t) →
      q ∉ U_w → pstarWedgeChiRaw U_w Φ₁V Φ₂V α₁ α₂ N P_bot₁ P_top₁ P_bot₂ P_top₂ =ᶠ[𝓝 q] fun _ => (0 : ℝ))
    (hnot_tgt_S : ∀ q ∈ U_w, q ∉ Φ₁V.target → q ∉ Φ₂V.target → ιV q ∈ Sm)
    (hre_of_notS1 : ∀ q ∈ U_w, q ∈ Φ₁V.target → ιV q ∉ Sm → Real.log a₀ < (Φ₁V.symm q).re ∧ (Φ₁V.symm q).re < Real.log (2 * t))
    (hre_of_notS2 : ∀ q ∈ U_w, q ∈ Φ₂V.target → ιV q ∉ Sm → Real.log a₀ < (Φ₂V.symm q).re ∧ (Φ₂V.symm q).re < Real.log (2 * t)) :
    let χ := fun q => η_rad q * pstarWedgeChiRaw U_w Φ₁V Φ₂V α₁ α₂ N P_bot₁ P_top₁ P_bot₂ P_top₂ q
    let μ := riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := V₀) g_m
    IntegrableOn (normGradSqFun (I := 𝓘(ℝ,ℂ)) g_m χ) {q : V₀ | riemannianEDistOf g_m yV q < ENNReal.ofReal t} μ ∧
    ∫ q in {q : V₀ | riemannianEDistOf g_m yV q < ENNReal.ofReal t}, normGradSqFun (I := 𝓘(ℝ,ℂ)) g_m χ q ∂μ ≤
      2 * pstarSmoothTransBound ^ 2 * C_A_in + pstarWedgeChiEnergySlope * Real.log (t / s) := by
  intro χ μ
  let : MeasurableSpace V₀ := borel V₀
  have : BorelSpace V₀ := ⟨rfl⟩
  have : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := 𝓘(ℝ,ℂ)) (M := V₀) g_m
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hRin_pos : 0 < r_in := by linarith only [hs, hrin_4s]
  have ht_pos : 0 < t := by linarith only [h8rin, hRin_pos]
  let χ_raw := pstarWedgeChiRaw U_w Φ₁V Φ₂V α₁ α₂ N P_bot₁ P_top₁ P_bot₂ P_top₂
  have hχraw_bd : ∀ q, 0 ≤ χ_raw q ∧ χ_raw q ≤ 1 := fun q => by
    dsimp only [χ_raw, pstarWedgeChiRaw]; split_ifs
    all_goals first | (norm_num; done) | exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  let B_t : Set V₀ := {q : V₀ | riemannianEDistOf g_m yV q < ENNReal.ofReal t}
  have hBt_open : IsOpen B_t := pstar_open_intrinsic_ball_isOpen g_m hSmV hIsoV hRegV hMinV V₀_homeo yV
    ht_pos (by linarith only [ht_pos] : t < 3 * t) hcomp9
  have hgrad_cont : Continuous (normGradSqFun (I := 𝓘(ℝ,ℂ)) g_m χ) :=
    (normGradSqFun_contMDiff (I := 𝓘(ℝ,ℂ)) g_m (hχ_sm.of_le (by simp))).continuous
  have hint_Bt : IntegrableOn (normGradSqFun (I := 𝓘(ℝ,ℂ)) g_m χ) B_t μ :=
    (hgrad_cont.continuousOn.integrableOn_compact hcomp_t).mono_set
      (fun q (hq : riemannianEDistOf g_m yV q < ENNReal.ofReal t) => hq.le)
  refine ⟨hint_Bt, ?_⟩
  let E_in : Set V₀ := {q : V₀ | riemannianEDistOf g_m yV q < ENNReal.ofReal (r_in + 3 * s)}
  have hEin_open : IsOpen E_in := pstar_open_intrinsic_ball_isOpen g_m hSmV hIsoV hRegV hMinV V₀_homeo yV
    (by positivity) (by linarith only [h8rin, hrin_4s, hs] : r_in + 3 * s < 3 * t) hcomp9
  let Ω₁ := almostFlatLogRegion (5 * s) R_hi α₁ N
  let Ω₂ := almostFlatLogRegion (5 * s) R_hi α₂ (N - 2)
  let S1b_d : Set ℂ := {w : ℂ | Real.log a₀ < w.re ∧ w.re < Real.log (2 * t) ∧ α₁ + 3 * Real.pi - 1 / 2 < w.im ∧ w.im < α₁ + 3 * Real.pi + 3 / 2}
  let S1t_d : Set ℂ := {w : ℂ | Real.log a₀ < w.re ∧ w.re < Real.log (2 * t) ∧ α₁ + 2 * Real.pi * (N : ℝ) - 3 * Real.pi - 3 / 2 < w.im ∧ w.im < α₁ + 2 * Real.pi * (N : ℝ) - 3 * Real.pi + 1 / 2}
  let S2b_d : Set ℂ := {w : ℂ | Real.log a₀ < w.re ∧ w.re < Real.log (2 * t) ∧ α₂ + 3 * Real.pi - 1 / 2 < w.im ∧ w.im < α₂ + 3 * Real.pi + 3 / 2}
  let S2t_d : Set ℂ := {w : ℂ | Real.log a₀ < w.re ∧ w.re < Real.log (2 * t) ∧ α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - 3 * Real.pi - 3 / 2 < w.im ∧ w.im < α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - 3 * Real.pi + 1 / 2}
  have hS1b_pad : {w : ℂ | Real.log a₀ - 2 * (1 / 4 : ℝ) < w.re ∧ w.re < Real.log (2 * t) + 2 * (1 / 4 : ℝ) ∧
      α₁ + 3 * Real.pi - 1 / 2 - 2 * (1 / 4 : ℝ) < w.im ∧ w.im < α₁ + 3 * Real.pi + 3 / 2 + 2 * (1 / 4 : ℝ)} ⊆ Ω₁ :=
    fun w hw => ⟨by linarith only [hw.1, hlog_pad_lo], by linarith only [hw.2.1, hlog_pad_hi],
      by linarith only [hw.2.2.1, hpi3], by nlinarith only [hw.2.2.2, hN, utsGrowthSheets_gt_ten, hpi3]⟩
  have hS1t_pad : {w : ℂ | Real.log a₀ - 2 * (1 / 4 : ℝ) < w.re ∧ w.re < Real.log (2 * t) + 2 * (1 / 4 : ℝ) ∧
      α₁ + 2 * Real.pi * (N : ℝ) - 3 * Real.pi - 3 / 2 - 2 * (1 / 4 : ℝ) < w.im ∧ w.im < α₁ + 2 * Real.pi * (N : ℝ) - 3 * Real.pi + 1 / 2 + 2 * (1 / 4 : ℝ)} ⊆ Ω₁ :=
    fun w hw => ⟨by linarith only [hw.1, hlog_pad_lo], by linarith only [hw.2.1, hlog_pad_hi],
      by nlinarith only [hw.2.2.1, hN, utsGrowthSheets_gt_ten, hpi3], by linarith only [hw.2.2.2, hpi3]⟩
  have hS2b_pad : {w : ℂ | Real.log a₀ - 2 * (1 / 4 : ℝ) < w.re ∧ w.re < Real.log (2 * t) + 2 * (1 / 4 : ℝ) ∧
      α₂ + 3 * Real.pi - 1 / 2 - 2 * (1 / 4 : ℝ) < w.im ∧ w.im < α₂ + 3 * Real.pi + 3 / 2 + 2 * (1 / 4 : ℝ)} ⊆ Ω₂ :=
    fun w hw => ⟨by linarith only [hw.1, hlog_pad_lo], by linarith only [hw.2.1, hlog_pad_hi],
      by linarith only [hw.2.2.1, hpi3], by nlinarith only [hw.2.2.2, hN20, hpi3]⟩
  have hS2t_pad : {w : ℂ | Real.log a₀ - 2 * (1 / 4 : ℝ) < w.re ∧ w.re < Real.log (2 * t) + 2 * (1 / 4 : ℝ) ∧
      α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - 3 * Real.pi - 3 / 2 - 2 * (1 / 4 : ℝ) < w.im ∧ w.im < α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - 3 * Real.pi + 1 / 2 + 2 * (1 / 4 : ℝ)} ⊆ Ω₂ :=
    fun w hw => ⟨by linarith only [hw.1, hlog_pad_lo], by linarith only [hw.2.1, hlog_pad_hi],
      by nlinarith only [hw.2.2.1, hN20, hpi3], by linarith only [hw.2.2.2, hpi3]⟩
  let S1b := Φ₁V '' S1b_d; let S1t := Φ₁V '' S1t_d; let S2b := Φ₂V '' S2b_d; let S2t := Φ₂V '' S2t_d
  let F₁ : V₀ → ℝ := fun q => 4 * pstarSmoothTransBound ^ 2 / Real.exp (2 * (Φ₁V.symm q).re)
  let F₂ : V₀ → ℝ := fun q => 4 * pstarSmoothTransBound ^ 2 / Real.exp (2 * (Φ₂V.symm q).re)
  have hF₁_cont : ContinuousOn F₁ Φ₁V.target :=
    continuousOn_const.div ((Real.continuous_exp.comp (continuous_const.mul Complex.continuous_re)).continuousOn.comp
      Φ₁V.contMDiffOn_invFun.continuousOn (mapsTo_univ _ _)) (fun _ _ => (Real.exp_pos _).ne')
  have hF₂_cont : ContinuousOn F₂ Φ₂V.target :=
    continuousOn_const.div ((Real.continuous_exp.comp (continuous_const.mul Complex.continuous_re)).continuousOn.comp
      Φ₂V.contMDiffOn_invFun.continuousOn (mapsTo_univ _ _)) (fun _ _ => (Real.exp_pos _).ne')
  have hpw : ∀ q ∈ B_t, normGradSqFun (I := 𝓘(ℝ,ℂ)) g_m χ q ≤
      E_in.indicator (fun _ => 2 * (pstarSmoothTransBound / s) ^ 2) q +
      S1b.indicator F₁ q + S1t.indicator F₁ q + S2b.indicator F₂ q + S2t.indicator F₂ q := by
    intro q hqBt
    have hnn_ind : ∀ (A : Set V₀) (G : V₀ → ℝ), (∀ x, 0 ≤ G x) → 0 ≤ A.indicator G q :=
      fun A G hG => Set.indicator_nonneg (fun x _ => hG x) q
    have hF1_nn : ∀ x, 0 ≤ F₁ x := fun x => by dsimp only [F₁]; positivity
    have hF2_nn : ∀ x, 0 ≤ F₂ x := fun x => by dsimp only [F₂]; positivity
    by_cases hlt_lo : riemannianEDistOf g_m yV q < ENNReal.ofReal (r_in + s)
    · have ho := pstar_open_intrinsic_ball_isOpen g_m hSmV hIsoV hRegV hMinV V₀_homeo yV
        (by positivity) (by linarith only [h8rin, hrin_4s, hs] : r_in + s < 3 * t) hcomp9
      have hev : χ =ᶠ[𝓝 q] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (ho.mem_nhds hlt_lo) fun x hx => by dsimp only [χ]; rw [hη_zero_lo x hx.le, zero_mul]
      have hgf : gradFun (I := 𝓘(ℝ,ℂ)) g_m χ q = 0 := pstar_gradFun_eq_of_inner g_m fun v => by
        rw [map_zero, _root_.zero_apply, hev.mfderiv_eq, mfderiv_const]; rfl
      rw [normGradSqFun_def, hgf, map_zero]
      have h0 := hnn_ind E_in (fun _ => 2 * (pstarSmoothTransBound / s) ^ 2) (fun _ => by positivity)
      have h1 := hnn_ind S1b F₁ hF1_nn; have h2 := hnn_ind S1t F₁ hF1_nn
      have h3 := hnn_ind S2b F₂ hF2_nn; have h4 := hnn_ind S2t F₂ hF2_nn
      linarith only [h0, h1, h2, h3, h4]
    · push Not at hlt_lo
      have hqAnn1 : ENNReal.ofReal r_in < riemannianEDistOf g_m yV q :=
        ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith only [hs])).trans_le hlt_lo
      have hqAnn2 : riemannianEDistOf g_m yV q < ENNReal.ofReal (2 * t) :=
        hqBt.trans ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith only [ht_pos]))
      have hprod := pstar_normGradSqFun_mul_le_weighted g_m (t := 1)
        ((hη_sm q).contMDiffAt Filter.univ_mem |>.mdifferentiableAt (by simp))
        ((hχraw_sm_Ann q hqAnn1 hqAnn2).mdifferentiableAt (by simp)) zero_lt_one
      have hχ2 : χ_raw q ^ 2 ≤ 1 := by have := hχraw_bd q; nlinarith only [this]
      have hη2 : η_rad q ^ 2 ≤ 1 := by have := hη_bd q; nlinarith only [this]
      have hgn1 : 0 ≤ normGradSqFun (I := 𝓘(ℝ,ℂ)) g_m η_rad q := by
        rw [normGradSqFun_def]
        by_cases hv : gradFun (I := 𝓘(ℝ,ℂ)) g_m η_rad q = 0
        · rw [hv, map_zero]
        · exact (g_m.pos q _ hv).le
      have hgn2 : 0 ≤ normGradSqFun (I := 𝓘(ℝ,ℂ)) g_m χ_raw q := by
        rw [normGradSqFun_def]
        by_cases hv : gradFun (I := 𝓘(ℝ,ℂ)) g_m χ_raw q = 0
        · rw [hv, map_zero]
        · exact (g_m.pos q _ hv).le
      have hsum_le : normGradSqFun (I := 𝓘(ℝ,ℂ)) g_m χ q ≤
          2 * normGradSqFun (I := 𝓘(ℝ,ℂ)) g_m η_rad q + 2 * normGradSqFun (I := 𝓘(ℝ,ℂ)) g_m χ_raw q := by
        change normGradSqFun (I := 𝓘(ℝ,ℂ)) g_m (fun x => η_rad x * χ_raw x) q ≤
          (1 + 1) * χ_raw q ^ 2 * normGradSqFun (I := 𝓘(ℝ,ℂ)) g_m η_rad q +
          (1 + 1 / 1) * η_rad q ^ 2 * normGradSqFun (I := 𝓘(ℝ,ℂ)) g_m χ_raw q at hprod
        change normGradSqFun (I := 𝓘(ℝ,ℂ)) g_m (fun x => η_rad x * χ_raw x) q ≤ _
        nlinarith only [hprod, hχ2, hη2, hgn1, hgn2]
      have hterm1 : 2 * normGradSqFun (I := 𝓘(ℝ,ℂ)) g_m η_rad q ≤ E_in.indicator (fun _ => 2 * (pstarSmoothTransBound / s) ^ 2) q := by
        by_cases hqE : q ∈ E_in
        · rw [Set.indicator_of_mem hqE]
          have hle := hη_grad_le q (hqBt.trans ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith only [ht_pos])))
          linarith only [hle]
        · rw [Set.indicator_of_notMem hqE]
          have h0 := hη_grad_zero q (((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith only [hs])).trans_le (not_lt.mp hqE))
            (hqBt.trans ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith only [ht_pos])))
          rw [h0, mul_zero]
      have hterm2 : 2 * normGradSqFun (I := 𝓘(ℝ,ℂ)) g_m χ_raw q ≤
          S1b.indicator F₁ q + S1t.indicator F₁ q + S2b.indicator F₂ q + S2t.indicator F₂ q := by
        have h1 := hnn_ind S1b F₁ hF1_nn; have h2 := hnn_ind S1t F₁ hF1_nn
        have h3 := hnn_ind S2b F₂ hF2_nn; have h4 := hnn_ind S2t F₂ hF2_nn
        by_cases hqU : q ∈ U_w
        · by_cases h1t : q ∈ Φ₁V.target
          · rcases (pstar_wedge_chi_raw_sheet_props g_m hUw_open Φ₁V hΦ₁src hΦ₁pb hsl1 hmid₁_m.1 hmid₁_m.2
              (χ_raw := χ_raw) (P_bot := P_bot₁) (P_top := P_top₁)
              (fun x hxU hx1 => by dsimp only [χ_raw, pstarWedgeChiRaw]; simp only [not_not.mpr hxU, hx1, ↓reduceIte]) hqU h1t).2.2 with h0 | ⟨hband, hle⟩
            · rw [h0, mul_zero]; linarith only [h1, h2, h3, h4]
            · set w := Φ₁V.symm q
              have hw1 : w ∈ Ω₁ := by dsimp only [Ω₁]; rw [← hΦ₁src]; exact Φ₁V.toPartialEquiv.map_target h1t
              have hq_eq : ιV q = Ψ₁ w := by rw [← hΦ₁ι w hw1]; exact congrArg ιV (Φ₁V.toPartialEquiv.right_inv h1t).symm
              have hnS : ιV q ∉ Sm := fun hS => Set.disjoint_left.mp hdisj_ES
                (hq_eq ▸ hgraph1_E w hw1
                  (by rcases hband with ⟨-, ha, hb⟩ | ⟨-, ha, hb⟩ <;> nlinarith only [ha, hb, hN, utsGrowthSheets_gt_ten, hpi3])
                  (by rcases hband with ⟨-, ha, hb⟩ | ⟨-, ha, hb⟩ <;> nlinarith only [ha, hb, hN, utsGrowthSheets_gt_ten, hpi3])) hS
              have hre := hre_of_notS1 q hqU h1t hnS
              have hF1_eq : 2 * (2 * pstarSmoothTransBound ^ 2 / Real.exp (2 * w.re)) = F₁ q := by dsimp only [F₁]; ring
              rcases hband with ⟨-, ha, hb⟩ | ⟨-, ha, hb⟩
              · have hqS : q ∈ S1b := ⟨w, ⟨hre.1, hre.2, ha, hb⟩, Φ₁V.toPartialEquiv.right_inv h1t⟩
                rw [Set.indicator_of_mem hqS]; linarith only [hle, hF1_eq, h2, h3, h4]
              · have hqS : q ∈ S1t := ⟨w, ⟨hre.1, hre.2, ha, hb⟩, Φ₁V.toPartialEquiv.right_inv h1t⟩
                rw [Set.indicator_of_mem hqS]; linarith only [hle, hF1_eq, h1, h3, h4]
          · by_cases h2t : q ∈ Φ₂V.target
            · rcases (pstar_wedge_chi_raw_sheet_props g_m hUw_open Φ₂V hΦ₂src hΦ₂pb hsl2 hmid₂_m.1 hmid₂_m.2
                (χ_raw := χ_raw) (P_bot := P_bot₂) (P_top := P_top₂)
                (fun x hxU hx2 => by
                  dsimp only [χ_raw, pstarWedgeChiRaw]
                  simp only [not_not.mpr hxU, Set.disjoint_right.mp hdisj_tgt hx2, hx2, ↓reduceIte]) hqU h2t).2.2 with h0 | ⟨hband, hle⟩
              · rw [h0, mul_zero]; linarith only [h1, h2, h3, h4]
              · set w := Φ₂V.symm q
                have hw2 : w ∈ Ω₂ := by dsimp only [Ω₂]; rw [← hΦ₂src]; exact Φ₂V.toPartialEquiv.map_target h2t
                have hq_eq : ιV q = Ψ₂ w := by rw [← hΦ₂ι w hw2]; exact congrArg ιV (Φ₂V.toPartialEquiv.right_inv h2t).symm
                have hnS : ιV q ∉ Sm := fun hS => Set.disjoint_left.mp hdisj_ES
                  (hq_eq ▸ hgraph2_E w hw2
                    (by rcases hband with ⟨-, ha, hb⟩ | ⟨-, ha, hb⟩ <;> nlinarith only [ha, hb, hN20, hpi3])
                    (by rcases hband with ⟨-, ha, hb⟩ | ⟨-, ha, hb⟩ <;> nlinarith only [ha, hb, hN20, hpi3])) hS
                have hre := hre_of_notS2 q hqU h2t hnS
                have hF2_eq : 2 * (2 * pstarSmoothTransBound ^ 2 / Real.exp (2 * w.re)) = F₂ q := by dsimp only [F₂]; ring
                rcases hband with ⟨-, ha, hb⟩ | ⟨-, ha, hb⟩
                · have hqS : q ∈ S2b := ⟨w, ⟨hre.1, hre.2, ha, hb⟩, Φ₂V.toPartialEquiv.right_inv h2t⟩
                  rw [Set.indicator_of_mem hqS]; linarith only [hle, hF2_eq, h1, h2, h4]
                · have hqS : q ∈ S2t := ⟨w, ⟨hre.1, hre.2, ha, hb⟩, Φ₂V.toPartialEquiv.right_inv h2t⟩
                  rw [Set.indicator_of_mem hqS]; linarith only [hle, hF2_eq, h1, h2, h3]
            · have hev : χ_raw =ᶠ[𝓝 q] fun _ => (1 : ℝ) :=
                Filter.eventually_of_mem ((hUw_open.inter (hSm_open.preimage hιV_cont)).mem_nhds
                  ⟨hqU, hnot_tgt_S q hqU h1t h2t⟩) fun x hx => hχraw_one_on_S x hx.1 hx.2
              have hgf : gradFun (I := 𝓘(ℝ,ℂ)) g_m χ_raw q = 0 := pstar_gradFun_eq_of_inner g_m fun v => by
                rw [map_zero, _root_.zero_apply, hev.mfderiv_eq, mfderiv_const]; rfl
              rw [normGradSqFun_def, hgf, map_zero, mul_zero]; linarith only [h1, h2, h3, h4]
        · have hev := hχraw_zero_outside q hqAnn1 hqAnn2 hqU
          have hgf : gradFun (I := 𝓘(ℝ,ℂ)) g_m χ_raw q = 0 := pstar_gradFun_eq_of_inner g_m fun v => by
            rw [map_zero, _root_.zero_apply, hev.mfderiv_eq, mfderiv_const]; rfl
          rw [normGradSqFun_def, hgf, map_zero, mul_zero]; linarith only [h1, h2, h3, h4]
      linarith only [hsum_le, hterm1, hterm2]
  have hBt_fin : μ B_t < ⊤ :=
    (measure_mono (fun q (hq : riemannianEDistOf g_m yV q < ENNReal.ofReal t) => hq.le)).trans_lt
      hcomp_t.measure_lt_top
  have hint_E : IntegrableOn (E_in.indicator fun _ => 2 * (pstarSmoothTransBound / s) ^ 2) B_t μ :=
    (integrableOn_const (hs := hBt_fin.ne)).indicator hEin_open.measurableSet
  have hE_int : ∫ q in B_t, E_in.indicator (fun _ => 2 * (pstarSmoothTransBound / s) ^ 2) q ∂μ ≤
      2 * pstarSmoothTransBound ^ 2 * C_A_in := by
    rw [setIntegral_indicator hEin_open.measurableSet, setIntegral_const, smul_eq_mul, MeasureTheory.Measure.real_def]
    have hmeas_le : (μ (B_t ∩ E_in)).toReal ≤ C_A_in * s ^ 2 := by
      have h1 : μ (B_t ∩ E_in) ≤ ENNReal.ofReal (C_A_in * s ^ 2) := (measure_mono inter_subset_right).trans hA_in
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h1).trans (by rw [ENNReal.toReal_ofReal (by positivity)])
    have hfac_nn : 0 ≤ 2 * (pstarSmoothTransBound / s) ^ 2 := by positivity
    calc (μ (B_t ∩ E_in)).toReal * (2 * (pstarSmoothTransBound / s) ^ 2)
        ≤ (C_A_in * s ^ 2) * (2 * (pstarSmoothTransBound / s) ^ 2) := mul_le_mul_of_nonneg_right hmeas_le hfac_nn
      _ = 2 * pstarSmoothTransBound ^ 2 * C_A_in := by field_simp [hs.ne']
  have hC4_nn : 0 ≤ 4 * pstarSmoothTransBound ^ 2 := by positivity
  have hstrip_int : ∀ (Φ : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ V₀ ∞) (u : ℂ → ℝ) (U : Set ℂ)
      (hU_o : IsOpen U) (hsrc : Φ.source = U) (hsm : ∀ z ∈ U, ContDiffAt ℝ ∞ u z) (hsl : ∀ z ∈ U, ‖utsMgSlope u z‖ ≤ 1)
      (hdens : ∀ z ∈ U, metricCartesianAreaDensity (pullbackMetricCoefficients g_m (Φ : ℂ → V₀)) z = Real.exp (2 * z.re) * Real.sqrt (1 + ‖utsMgSlope u z‖ ^ 2))
      (θ_lo θ_hi : ℝ) (hθ : θ_hi - θ_lo = 2)
      (hpad : {w : ℂ | Real.log a₀ - 2 * (1 / 4 : ℝ) < w.re ∧ w.re < Real.log (2 * t) + 2 * (1 / 4 : ℝ) ∧
        θ_lo - 2 * (1 / 4 : ℝ) < w.im ∧ w.im < θ_hi + 2 * (1 / 4 : ℝ)} ⊆ U)
      (F : V₀ → ℝ) (hF_c : ContinuousOn F Φ.target)
      (hF_eq : ∀ w ∈ U, F (Φ w) = 4 * pstarSmoothTransBound ^ 2 / Real.exp (2 * w.re)),
      let S := Φ '' {w : ℂ | Real.log a₀ < w.re ∧ w.re < Real.log (2 * t) ∧ θ_lo < w.im ∧ w.im < θ_hi}
      IntegrableOn (S.indicator F) B_t μ ∧
      ∫ q in B_t, S.indicator F q ∂μ ≤ 16 * pstarSmoothTransBound ^ 2 * Real.log (t / s) := by
    intro Φ u U hU_o hsrc hsm hsl hdens θ_lo θ_hi hθ hpad F hF_c hF_eq S
    let Q_cl : Set ℂ := {w : ℂ | Real.log a₀ ≤ w.re ∧ w.re ≤ Real.log (2 * t) ∧ θ_lo ≤ w.im ∧ w.im ≤ θ_hi}
    have hQ_sub : Q_cl ⊆ U := fun w hw => hpad ⟨by linarith only [hw.1], by linarith only [hw.2.1], by linarith only [hw.2.2.1], by linarith only [hw.2.2.2]⟩
    have hSo : IsOpen S := Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source (pstar_open_rect _ _ _ _)
      (hsrc ▸ fun w hw => hQ_sub ⟨hw.1.le, hw.2.1.le, hw.2.2.1.le, hw.2.2.2.le⟩)
    have hF_cl_c : ContinuousOn F (Φ '' Q_cl) := hF_c.mono (by rintro _ ⟨w, hw, rfl⟩; exact Φ.map_source (hsrc ▸ hQ_sub hw))
    have hint_S : IntegrableOn F S μ :=
      (hF_cl_c.integrableOn_compact ((pstar_complex_closedRect_compact _ _ _ _).image_of_continuousOn
        (Φ.contMDiffOn_toFun.continuousOn.mono (hsrc ▸ hQ_sub)))).mono_set
        (image_mono fun w hw => ⟨hw.1.le, hw.2.1.le, hw.2.2.1.le, hw.2.2.2.le⟩)
    have hint_ind : IntegrableOn (S.indicator F) B_t μ :=
      ((integrable_indicator_iff hSo.measurableSet).mpr hint_S).integrableOn
    refine ⟨hint_ind, ?_⟩
    rw [setIntegral_indicator hSo.measurableSet]
    have hnn_S : ∀ q ∈ S, 0 ≤ F q := by
      rintro _ ⟨w, hw, rfl⟩
      rw [hF_eq w (hQ_sub ⟨hw.1.le, hw.2.1.le, hw.2.2.1.le, hw.2.2.2.le⟩)]; positivity
    have hmono : ∫ q in B_t ∩ S, F q ∂μ ≤ ∫ q in S, F q ∂μ :=
      setIntegral_mono_set hint_S ((ae_restrict_iff' hSo.measurableSet).mpr (Eventually.of_forall hnn_S))
        (Eventually.of_forall inter_subset_right)
    have hbd := (pstar_wedge_strip_weighted_integral g_m Φ hU_o hsrc hsm hsl hdens hlog_order (by linarith only [hθ])
      (by norm_num : (0 : ℝ) < 1 / 4) hC4_nn hpad hF_cl_c hnn_S
      (fun w h1 h2 h3 h4 => by rw [hF_eq w (hQ_sub ⟨h1.le, h2.le, h3.le, h4.le⟩)])).1
    exact hmono.trans (hbd.trans (by rw [hθ]; nlinarith only [hlog_span, hC4_nn]))
  obtain ⟨hint_1b, hI1b⟩ := hstrip_int Φ₁V u₁ Ω₁ (pstar_open_rect _ _ _ _) hΦ₁src hsm1 hsl1 hΦ₁dens
    (α₁ + 3 * Real.pi - 1 / 2) (α₁ + 3 * Real.pi + 3 / 2) (by ring) hS1b_pad F₁ hF₁_cont
    (fun w hw => by dsimp only [F₁]; have hli : Φ₁V.symm (Φ₁V w) = w := Φ₁V.toPartialEquiv.left_inv (hΦ₁src ▸ hw); rw [hli])
  obtain ⟨hint_1t, hI1t⟩ := hstrip_int Φ₁V u₁ Ω₁ (pstar_open_rect _ _ _ _) hΦ₁src hsm1 hsl1 hΦ₁dens
    (α₁ + 2 * Real.pi * (N : ℝ) - 3 * Real.pi - 3 / 2) (α₁ + 2 * Real.pi * (N : ℝ) - 3 * Real.pi + 1 / 2) (by ring) hS1t_pad F₁ hF₁_cont
    (fun w hw => by dsimp only [F₁]; have hli : Φ₁V.symm (Φ₁V w) = w := Φ₁V.toPartialEquiv.left_inv (hΦ₁src ▸ hw); rw [hli])
  obtain ⟨hint_2b, hI2b⟩ := hstrip_int Φ₂V u₂ Ω₂ (pstar_open_rect _ _ _ _) hΦ₂src hsm2 hsl2 hΦ₂dens
    (α₂ + 3 * Real.pi - 1 / 2) (α₂ + 3 * Real.pi + 3 / 2) (by ring) hS2b_pad F₂ hF₂_cont
    (fun w hw => by dsimp only [F₂]; have hli : Φ₂V.symm (Φ₂V w) = w := Φ₂V.toPartialEquiv.left_inv (hΦ₂src ▸ hw); rw [hli])
  obtain ⟨hint_2t, hI2t⟩ := hstrip_int Φ₂V u₂ Ω₂ (pstar_open_rect _ _ _ _) hΦ₂src hsm2 hsl2 hΦ₂dens
    (α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - 3 * Real.pi - 3 / 2) (α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - 3 * Real.pi + 1 / 2) (by ring) hS2t_pad F₂ hF₂_cont
    (fun w hw => by dsimp only [F₂]; have hli : Φ₂V.symm (Φ₂V w) = w := Φ₂V.toPartialEquiv.left_inv (hΦ₂src ▸ hw); rw [hli])
  have hmono := setIntegral_mono_on hint_Bt ((((hint_E.add hint_1b).add hint_1t).add hint_2b).add hint_2t) hBt_open.measurableSet hpw
  have h4 := integral_add (((hint_E.add hint_1b).add hint_1t).add hint_2b) hint_2t
  have h3 := integral_add ((hint_E.add hint_1b).add hint_1t) hint_2b
  have h2 := integral_add (hint_E.add hint_1b) hint_1t
  have h1 := integral_add hint_E hint_1b
  dsimp only [Pi.add_apply] at hmono h4 h3 h2 h1
  unfold pstarWedgeChiEnergySlope; linarith only [hmono, h4, h3, h2, h1, hE_int, hI1b, hI1t, hI2b, hI2t]

end PStarSurfaceWedgeChiEnergy
end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.pstar_wedge_chi_raw_sheet_props
#print axioms TwoAxisHelicoid.pstar_wedge_chi_energy_bound
