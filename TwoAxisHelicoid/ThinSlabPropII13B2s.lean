import TwoAxisHelicoid.ThinSlabPropII13Normal
import TwoAxisHelicoid.ThinSlabPropII13CM1Bridge

/-!
# Thin-slab CM IV Prop II.1.3 constants, log-graph openness, and inner `B_{2s}` entry

Contains the universal/per-parameter constants for Track 2 (`ThinSlabPropII13Data`) together with
the two geometric primitives used across the double-spiral and disk-splitting modules:

* `thinSlabOtherHalfUExt`, `thinSlabPropII13C0`, `thinSlabPropII13Beta`,
  `thinSlabPropII13Eps0`, `thinSlabPropII13C2Min`
* `thinSlab_log_graph_image_isOpen`: any smooth logarithmic graph on an open set `U ⊆ ℂ` has
  open image in `M`.
* `thinSlab_radial_dist_sq_monotone`: for an `AlmostFlatMultigraph` (`ε ≤ 1 / 1000`) with
  `|u| ≤ (176 / 100) * s`, `ρ ↦ ρ^2 + u(log ρ + θ i)^2` is monotone on `Icc a b` (`(4 / 5) * s ≤ a`).
* `thinSlab_pairGraph_enters_B2s`: `g.Ψ (log ((4 / 5) * s) + θ i) ∈ Σ_{y, 2 * s}` for every
  `θ ∈ Ioo g.α (g.α + 2π N)`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Metric Matrix Topology Filter Function InnerProductSpace Manifold Bundle
open scoped Matrix RealInnerProductSpace ContDiff Manifold ENNReal

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ## 1. Universal & per-parameter constants and extended strip domain -/

/-- Extended log-polar strip `U_ext = ((21/32) s, (7/24) R_loc / C₂) × (α + π/2, α + 2π(N - 1) - π/2)`
on which the other-half sheet `Ψ₂` is constructed by `otherHalf_propII13_complete`. -/
def thinSlabOtherHalfUExt (s R_loc C₂ α : ℝ) (N : ℕ) : Set ℂ :=
  {w : ℂ | Real.log ((21 / 32 : ℝ) * s) < w.re ∧ w.re < Real.log ((7 / 24 : ℝ) * R_loc / C₂) ∧
    α + Real.pi / 2 < w.im ∧ w.im < α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ) - Real.pi / 2}

/-- Scale factor `C₀ ≥ 100` ensuring `otherHalfCs * (4 * s) ≤ ρ*/4` when `8 * C₂ * C₀ * s < R_loc`. -/
def thinSlabPropII13C0 : ℝ := max 100 (16 * otherHalfCs)

/-- Slab-thickness tolerance `β_II13(C₂) > 0` for `otherHalf_propII13_complete`. -/
def thinSlabPropII13Beta (C₂ : ℝ) : ℝ :=
  min (otherHalfLemmaBHMax 1 * (7 / (96 * C₂))) (otherHalfLemmaBTiltMax / (40 * C₂))

/-- Universal flatness threshold `ε₀ > 0` for `ThinSlabPropII13Data`. -/
def thinSlabPropII13Eps0 (d₂ : ℝ) : ℝ :=
  min thinSlabLocalGraphEpsMax
    (min (d₂ / 100) (min (otherHalfEpsS / 100) (otherHalfLemmaBTiltMax / (10 * Real.pi))))

/-- Universal outer-scale factor `C₂_min ≥ 8` for `ThinSlabPropII13Data`. -/
def thinSlabPropII13C2Min (d₁ : ℝ) : ℝ := max 8 (2 * d₁)

theorem thinSlabPropII13C0_ge_100 : 100 ≤ thinSlabPropII13C0 := le_max_left _ _

theorem thinSlabPropII13C0_ge_one : 1 ≤ thinSlabPropII13C0 :=
  le_trans (by norm_num) thinSlabPropII13C0_ge_100

theorem thinSlabPropII13Beta_pos {C₂ : ℝ} (hC₂ : 0 < C₂) : 0 < thinSlabPropII13Beta C₂ := by
  unfold thinSlabPropII13Beta otherHalfLemmaBTiltMax
  have h1 := otherHalfLemmaBHMax_pos zero_lt_one
  exact lt_min (by positivity) (by positivity)

theorem thinSlabPropII13Eps0_pos {d₂ : ℝ} (hd₂ : 0 < d₂) : 0 < thinSlabPropII13Eps0 d₂ := by
  unfold thinSlabPropII13Eps0 otherHalfLemmaBTiltMax
  have h1 := thinSlabLocalGraphEpsMax_pos
  have h2 := otherHalfEpsS_pos
  exact lt_min h1 (lt_min (by positivity) (lt_min (by positivity) (by positivity)))

theorem thinSlabPropII13C2Min_ge_eight (d₁ : ℝ) : 8 ≤ thinSlabPropII13C2Min d₁ := le_max_left _ _

/-! ## 2. Openness of smooth logarithmic graph images in `M` -/

/-- Any smooth logarithmic graph `Ψ : U → M` (`Y (Ψ w) = logarithmicGraph u w`, `ContDiffAt ℝ ∞ u w`)
on an open set `U ⊆ ℂ` has open image `Ψ '' U` in `M`. -/
theorem thinSlab_log_graph_image_isOpen {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (embedded : IsClosedEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    {U : Set ℂ} (hU : IsOpen U) {Ψ : ℂ → M} {u : ℂ → ℝ}
    (hΨ_cont : ContinuousOn Ψ U)
    (hgraph : ∀ w ∈ U, Y (Ψ w) = logarithmicGraph u w ∧ ContDiffAt ℝ ∞ u w) :
    IsOpen (Ψ '' U) := by
  rw [isOpen_iff_forall_mem_open]
  rintro p ⟨a, ha, rfl⟩
  let s := logarithmicGraphBranch a
  have hR₀ : 0 < ‖Complex.exp a‖ / 16 := div_pos (norm_pos_iff.mpr (Complex.exp_ne_zero a)) (by norm_num)
  have hs0 : s 0 = a := logarithmicGraphBranch_center a
  have hs_cont0 : ContinuousAt s 0 :=
    (thinSlab_logarithmicGraphBranch_small_control (mem_ball_self hR₀)).2.2.2.continuousAt
  obtain ⟨δ, hδ_pos, hball_U⟩ := Metric.isOpen_iff.mp hU a ha
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhds_iff.mp
    (hs_cont0.preimage_mem_nhds (by rw [hs0]; exact Metric.ball_mem_nhds a hδ_pos))
  set R : ℝ := min (‖Complex.exp a‖ / 16) r₁
  have hR_pos : 0 < R := lt_min hR₀ hr₁_pos
  have hs_sub : ∀ w ∈ ball (0 : ℂ) R, s w ∈ U ∧ w ∈ ball (0 : ℂ) (‖Complex.exp a‖ / 16) := fun w hw =>
    ⟨hball_U (hr₁_sub (ball_subset_ball (min_le_right _ _) hw)),
     ball_subset_ball (min_le_left _ _) hw⟩
  let y₀ : ℂ := Complex.exp a
  let σ : ℂ → M := fun z => Ψ (s (z - y₀))
  let v : ℂ → ℝ := fun z => u (s (z - y₀))
  have hshift : ∀ z ∈ ball y₀ R, z - y₀ ∈ ball (0 : ℂ) R := fun z hz => by
    simpa only [mem_ball, dist_eq_norm, sub_zero] using hz
  have hs_contOn : ContinuousOn s (ball (0 : ℂ) R) := fun w hw =>
    (thinSlab_logarithmicGraphBranch_small_control (hs_sub w hw).2).2.2.2.continuousAt.continuousWithinAt
  have hσ_cont : ContinuousOn σ (ball y₀ R) :=
    hΨ_cont.comp (hs_contOn.comp (continuous_id.sub continuous_const).continuousOn hshift)
      (fun z hz => (hs_sub (z - y₀) (hshift z hz)).1)
  have hσ_graph : ∀ z ∈ ball y₀ R, Y (σ z) = euclideanGraph v z ∧ ContDiffAt ℝ ∞ v z := by
    intro z hz
    have hsw := hs_sub (z - y₀) (hshift z hz)
    have hctrl := thinSlab_logarithmicGraphBranch_small_control hsw.2
    have hgr := hgraph (s (z - y₀)) hsw.1
    refine ⟨?_, ?_⟩
    · rw [show Y (σ z) = Y (Ψ (s (z - y₀))) from rfl, hgr.1]
      have hexp_s : Complex.exp (s (z - y₀)) = z := by
        dsimp only [s, y₀]; rw [hctrl.2.2.1]; ring
      ext j; fin_cases j
      · simp [logarithmicGraph, euclideanGraph, hexp_s]
      · simp [logarithmicGraph, euclideanGraph, hexp_s]
      · simp [logarithmicGraph, euclideanGraph, v]
    · have hs_smooth : ContDiffAt ℝ ∞ s (z - y₀) := hctrl.2.1.contDiffAt.restrict_scalars ℝ
      have hsub_smooth : ContDiffAt ℝ ∞ (fun w : ℂ => w - y₀) z := contDiffAt_id.sub contDiffAt_const
      exact hgr.2.comp z (ContDiffAt.comp (g := s) (f := fun w : ℂ => w - y₀) z hs_smooth hsub_smooth)
  refine ⟨σ '' ball y₀ R, ?_, thinSlab_smooth_graph_image_isOpen embedded regular hσ_cont hσ_graph, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨s (z - y₀), (hs_sub (z - y₀) (hshift z hz)).1, rfl⟩
  · exact ⟨y₀, mem_ball_self hR_pos, by simp [σ, hs0]⟩

/-! ## 3. Radial monotonicity and inner entry of `g.Ψ` into `Σ_{y, 2 * s}` -/

/-- Radial monotonicity helper: for an `AlmostFlatMultigraph` with gradient `≤ 1 / 1000` and
`|u| ≤ (176 / 100) * s` on `Icc a b` (`(4 / 5) * s ≤ a`), `ρ ↦ ρ^2 + u(log ρ + θ i)^2` is
monotone on `Icc a b`. -/
theorem thinSlab_radial_dist_sq_monotone {P : Type*} [TopologicalSpace P]
    {X : P → Fin 3 → ℝ} {κ : P → ℝ} {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)}
    {Ψ : ℂ → P} {u : ℂ → ℝ} {r₁ r₂ α ε s a b θ : ℝ} {N : ℕ}
    (hs_pos : 0 < s) (hr₁ : 0 < r₁) (hε_pos : 0 < ε) (hε_milli : ε ≤ 1 / 1000)
    (ha_lo : r₁ < a) (ha_s : (4 / 5 : ℝ) * s ≤ a) (hb_hi : b < r₂)
    (hθ : θ ∈ Ioo α (α + 2 * Real.pi * (N : ℝ)))
    (mg : AlmostFlatMultigraph X κ T Ψ u r₁ r₂ α N ε)
    (hheight : ∀ ρ ∈ Icc a b, |u ((Real.log ρ : ℂ) + (θ : ℂ) * I)| ≤ (176 / 100 : ℝ) * s) :
    MonotoneOn (fun ρ : ℝ => ρ ^ 2 + u ((Real.log ρ : ℂ) + (θ : ℂ) * I) ^ 2) (Icc a b) := by
  have hmem_Icc : ∀ ρ ∈ Icc a b, (Real.log ρ : ℂ) + (θ : ℂ) * I ∈ almostFlatLogRegion r₁ r₂ α N := by
    intro ρ hρ
    have hρ_pos : 0 < ρ := hr₁.trans (ha_lo.trans_le hρ.1)
    refine ⟨by simp; exact Real.log_lt_log hr₁ (ha_lo.trans_le hρ.1),
            by simp; exact Real.log_lt_log hρ_pos (hρ.2.trans_lt hb_hi),
            by simp; exact hθ.1, by simp; exact hθ.2⟩
  have hderiv : ∀ ρ ∈ Icc a b,
      HasDerivAt (fun t : ℝ => t ^ 2 + u ((Real.log t : ℂ) + (θ : ℂ) * I) ^ 2)
        (2 * ρ + 2 * u ((Real.log ρ : ℂ) + (θ : ℂ) * I) *
          (ρ⁻¹ * fderiv ℝ u ((Real.log ρ : ℂ) + (θ : ℂ) * I) 1)) ρ := by
    intro ρ hρ
    have hρ_pos : 0 < ρ := hr₁.trans (ha_lo.trans_le hρ.1)
    have hdu := (mg.smooth _ (hmem_Icc ρ hρ)).differentiableAt (by simp)
    have hγd : HasDerivAt (fun t : ℝ => (Real.log t : ℂ) + (θ : ℂ) * I) ((ρ⁻¹ : ℝ) • (1 : ℂ)) ρ := by
      simpa [Complex.real_smul] using (Real.hasDerivAt_log hρ_pos.ne').ofReal_comp.add_const ((θ : ℂ) * I)
    have hud : HasDerivAt (fun t : ℝ => u ((Real.log t : ℂ) + (θ : ℂ) * I))
        (ρ⁻¹ * fderiv ℝ u ((Real.log ρ : ℂ) + (θ : ℂ) * I) 1) ρ := by
      have hc := hdu.hasFDerivAt.comp_hasDerivAt ρ hγd
      rw [map_smul, smul_eq_mul] at hc
      exact hc
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * ρ) ρ := by simpa using hasDerivAt_pow 2 ρ
    have h2 : HasDerivAt (fun t : ℝ => u ((Real.log t : ℂ) + (θ : ℂ) * I) ^ 2)
        (2 * u ((Real.log ρ : ℂ) + (θ : ℂ) * I) *
          (ρ⁻¹ * fderiv ℝ u ((Real.log ρ : ℂ) + (θ : ℂ) * I) 1)) ρ := by
      have hp := hud.mul hud
      have hsq_fun : (fun t : ℝ => u ((Real.log t : ℂ) + (θ : ℂ) * I) ^ 2) =
          fun t => u ((Real.log t : ℂ) + (θ : ℂ) * I) * u ((Real.log t : ℂ) + (θ : ℂ) * I) := by
        funext t; ring
      rw [hsq_fun]
      convert hp using 1; ring
    exact h1.add h2
  refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun ρ hρ => (hderiv ρ hρ).continuousAt.continuousWithinAt)
    (fun ρ hρ => (hderiv ρ (interior_subset hρ)).differentiableAt.differentiableWithinAt) ?_
  intro ρ hρ_int
  have hρ := interior_subset hρ_int
  have hρ_pos : 0 < ρ := hr₁.trans (ha_lo.trans_le hρ.1)
  rw [(hderiv ρ hρ).deriv]
  have hgr := mg.gradient _ (hmem_Icc ρ hρ)
  have hre : ((Real.log ρ : ℂ) + (θ : ℂ) * I).re = Real.log ρ := by simp
  have hexp : Real.exp (2 * Real.log ρ) = ρ ^ 2 := by
    rw [show 2 * Real.log ρ = Real.log ρ * 2 by ring, Real.exp_mul, Real.exp_log hρ_pos]; norm_num
  rw [hre, hexp] at hgr
  have hfd_abs : |fderiv ℝ u ((Real.log ρ : ℂ) + (θ : ℂ) * I) 1| ≤ ε * ρ := by
    apply abs_le_of_sq_le_sq _ (mul_nonneg hε_pos.le hρ_pos.le)
    nlinarith only [hgr, sq_nonneg (fderiv ℝ u ((Real.log ρ : ℂ) + (θ : ℂ) * I) I)]
  have hslope_le : |ρ⁻¹ * fderiv ℝ u ((Real.log ρ : ℂ) + (θ : ℂ) * I) 1| ≤ 1 / 1000 := by
    rw [abs_mul, abs_inv, abs_of_pos hρ_pos]
    calc ρ⁻¹ * |fderiv ℝ u ((Real.log ρ : ℂ) + (θ : ℂ) * I) 1|
        ≤ ρ⁻¹ * (ε * ρ) := mul_le_mul_of_nonneg_left hfd_abs (inv_nonneg.mpr hρ_pos.le)
      _ = ε := by field_simp [hρ_pos.ne']
      _ ≤ 1 / 1000 := hε_milli
  have hu_abs := hheight ρ hρ
  have hprod_le : |u ((Real.log ρ : ℂ) + (θ : ℂ) * I) *
      (ρ⁻¹ * fderiv ℝ u ((Real.log ρ : ℂ) + (θ : ℂ) * I) 1)| ≤ ((176 / 100 : ℝ) * s) * (1 / 1000) := by
    rw [abs_mul]
    exact mul_le_mul hu_abs hslope_le (abs_nonneg _) (by positivity)
  have hlow := (abs_le.mp hprod_le).1
  linarith only [hlow, hρ.1, ha_s, hs_pos]

/-- Every point `g.Ψ (log ((4 / 5) * s) + θ i)` lies in the inner ball component `Σ_{y, 2 * s}`. -/
theorem thinSlab_pairGraph_enters_B2s
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀)
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s)
    (hB : dist (coordinateToEuclidean (Y y)) 0 + R_loc < 2 * r)
    (hε_pos : 0 < ε) (hε_milli : ε ≤ 1 / 1000)
    (h4s_lt : 4 * s < R_loc) (h3s_out : 3 * s < R_loc / (2 * C₂))
    (g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃)
    {L_norm : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} {u_norm : ℂ → ℝ}
    (hL_orth : ∀ a b, L_norm a ⬝ᵥ L_norm b = a ⬝ᵥ b)
    (hmg_norm : AlmostFlatMultigraph (fun q => Y q - Y y) (surfaceCurvatureScale Y) L_norm
      g.Ψ u_norm (s / 4) (R_loc / (2 * C₂)) g.α N ε)
    (hheight_3s : ∀ ρ ∈ Icc (3 * s / 4) (3 * s), ∀ θ ∈ Ioo g.α (g.α + 2 * Real.pi * (N : ℝ)),
      |u_norm ((Real.log ρ : ℂ) + (θ : ℂ) * I)| ≤ (176 / 100 : ℝ) * s) :
    ∀ θ ∈ Ioo g.α (g.α + 2 * Real.pi * (N : ℝ)),
      g.Ψ ((Real.log ((4 / 5 : ℝ) * s) : ℂ) + (θ : ℂ) * I) ∈
        thinSlabExtrinsicBallComponent Y V y (2 * s) := by
  have hs_pos : 0 < s := hp.s_pos
  let X : M → 𝔼 := coordinateToEuclidean ∘ Y
  let Y_norm : M → Fin 3 → ℝ := fun q => L_norm (Y q - Y y)
  have hXemb : IsClosedEmbedding X :=
    surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp d.closedEmbedding
  have hdist_norm_eq : ∀ q : M,
      dist (X q) (X y) = ‖coordinateToEuclidean (Y_norm q)‖ := fun q => by
    change dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) =
      ‖coordinateToEuclidean (L_norm (Y q - Y y))‖
    rw [orthogonal_coord_norm_eq hL_orth, map_sub, dist_eq_norm]
  obtain ⟨θ₀, hθ₀_lo, hθ₀_hi, hθ₀_edist⟩ := g.near_center
  let q₀ : M := g.Ψ ((Real.log s : ℂ) + (θ₀ : ℂ) * I)
  let B2 : Set M := thinSlabExtrinsicBallComponent Y V y (2 * s)
  have hq₀_cl : q₀ ∈ closure B2 := by
    have hX_cl : IsClosed (X '' closure B2) := hXemb.isClosedMap _ isClosed_closure
    suffices hmemX : X q₀ ∈ X '' closure B2 by
      obtain ⟨p, hp_cl, hp_eq⟩ := hmemX
      exact (hXemb.injective hp_eq) ▸ hp_cl
    rw [← hX_cl.closure_eq, Metric.mem_closure_iff]
    intro δ hδ_pos
    set δ' : ℝ := min δ (R_loc - 2 * s)
    have hδ'_pos : 0 < δ' := lt_min hδ_pos (by linarith only [h4s_lt, hs_pos])
    have hL_pos : 0 < 2 * s + δ' := by positivity
    let instT3 : T3Space M := d.closedEmbedding.isEmbedding.t3Space
    let instRB : Bundle.RiemannianBundle (TangentSpace 𝓘(ℝ,ℂ) : M → Type _) :=
      ⟨(euclideanImmersionMetric (coordinateToEuclidean ∘ Y)
        (thinSlabEuclideanSmooth d) (thinSlabEuclideanImmersion d)).toRiemannianMetric⟩
    have hθ₀_edist' : riemannianEDist 𝓘(ℝ,ℂ) y q₀ ≤ ENNReal.ofReal (2 * s) := hθ₀_edist
    have hlt_r : riemannianEDist 𝓘(ℝ,ℂ) y q₀ < ENNReal.ofReal (2 * s + δ') :=
      hθ₀_edist'.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hL_pos).mpr (by linarith only [hδ'_pos]))
    obtain ⟨γ, hγ0, hγ1, hγ, hlen, -, -⟩ :=
      exists_lt_locally_constant_of_riemannianEDist_lt hlt_r (a := (0 : ℝ)) (b := 1) zero_lt_one
    have hed_bound : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ 1 →
        edist (X (γ a)) (X (γ b)) ≤ pathELength 𝓘(ℝ,ℂ) γ a b := by
      intro a b ha hab hb
      have h1 : edist (X (γ a)) (X (γ b)) ≤ riemannianEDist 𝓘(ℝ,ℂ) (γ a) (γ b) :=
        edist_le_riemannianEDist_of_differential_bound (thinSlabEuclideanSmooth d)
          (fun u v => (euclideanImmersionMetric_norm (coordinateToEuclidean ∘ Y)
            (thinSlabEuclideanSmooth d) (thinSlabEuclideanImmersion d) u v).symm.le) (γ a) (γ b)
      have h2 : riemannianEDist 𝓘(ℝ,ℂ) (γ a) (γ b) ≤ pathELength 𝓘(ℝ,ℂ) γ a b :=
        riemannianEDist_le_pathELength (hγ.contMDiffOn.mono (Icc_subset_Icc ha hb)) rfl rfl hab
      exact h1.trans h2
    have hγ_dist_lt : ∀ τ ∈ Icc (0 : ℝ) 1, dist (X (γ τ)) (X y) < 2 * s + δ' := by
      intro τ hτ
      have hle_0τ := hed_bound le_rfl hτ.1 hτ.2
      have hmono : pathELength 𝓘(ℝ,ℂ) γ 0 τ ≤ pathELength 𝓘(ℝ,ℂ) γ 0 1 := by
        rw [← Manifold.pathELength_add hτ.1 hτ.2]; exact le_self_add
      have hlt' : edist (X y) (X (γ τ)) < ENNReal.ofReal (2 * s + δ') := by
        rw [← hγ0]; exact (hle_0τ.trans hmono).trans_lt hlen
      rw [edist_comm, edist_dist] at hlt'
      exact (ENNReal.ofReal_lt_ofReal_iff hL_pos).mp hlt'
    have hγV : ∀ τ ∈ Icc (0 : ℝ) 1, γ τ ∈ V := by
      have hno_fr : ∀ τ ∈ Icc (0 : ℝ) 1, γ τ ∉ frontier V := by
        intro τ hτ hfr
        have hsph : dist (X (γ τ)) 0 = 2 * r := mem_sphere.mp (d.frontierOnSphere _ hfr)
        have htri := dist_triangle (X (γ τ)) (X y) 0
        have hd := hγ_dist_lt τ hτ
        have hδ'_le : δ' ≤ R_loc - 2 * s := min_le_right _ _
        change dist (X y) 0 + R_loc < 2 * r at hB
        linarith only [hsph, htri, hd, hδ'_le, hB]
      let S₀ : Set (Icc (0 : ℝ) 1) := {u | γ u.1 ∈ V}
      have hcont : Continuous (fun u : Icc (0 : ℝ) 1 => γ u.1) :=
        hγ.continuous.comp continuous_subtype_val
      have hclopen : IsClopen S₀ := by
        refine ⟨?_, d.openV.preimage hcont⟩
        have heq : S₀ = {u : Icc (0 : ℝ) 1 | γ u.1 ∈ closure V} := by
          ext u; constructor
          · exact fun h => subset_closure h
          · intro hcl; by_contra hnot
            exact hno_fr u.1 u.2 ⟨hcl, by rw [d.openV.interior_eq]; exact hnot⟩
        rw [heq]; exact isClosed_closure.preimage hcont
      have instConn : ConnectedSpace (Icc (0 : ℝ) 1) :=
        Subtype.connectedSpace ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩, isPreconnected_Icc⟩
      have hall : S₀ = univ :=
        hclopen.eq_univ ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩, by simp [S₀, hγ0, hp.memV]⟩
      intro τ hτ
      have : (⟨τ, hτ⟩ : Icc (0 : ℝ) 1) ∈ S₀ := by rw [hall]; trivial
      exact this
    by_cases hall : ∀ τ ∈ Icc (0 : ℝ) 1, dist (X (γ τ)) (X y) < 2 * s
    · have hq₀_B2 : q₀ ∈ B2 := by
        have hsub : γ '' Icc 0 1 ⊆ V ∩ X ⁻¹' ball (X y) (2 * s) := by
          rintro _ ⟨τ, hτ, rfl⟩; exact ⟨hγV τ hτ, mem_ball.mpr (hall τ hτ)⟩
        exact (isPreconnected_Icc.image γ hγ.continuous.continuousOn).subset_connectedComponentIn
          ⟨0, left_mem_Icc.mpr zero_le_one, hγ0⟩ hsub ⟨1, right_mem_Icc.mpr zero_le_one, hγ1⟩
      exact ⟨X q₀, ⟨q₀, subset_closure hq₀_B2, rfl⟩, by simpa using hδ_pos⟩
    · push Not at hall
      let S : Set ℝ := {τ ∈ Icc (0 : ℝ) 1 | 2 * s ≤ dist (X (γ τ)) (X y)}
      have hS_cl : IsClosed S :=
        isClosed_Icc.inter (isClosed_le continuous_const ((hXemb.continuous.comp hγ.continuous).dist continuous_const))
      have hS_bdd : BddBelow S := ⟨0, fun _ h => h.1.1⟩
      set t : ℝ := sInf S
      have ht_mem : t ∈ S := hS_cl.csInf_mem hall hS_bdd
      have ht_pos : 0 < t := by
        refine lt_of_le_of_ne ht_mem.1.1 (fun h0 => ?_)
        have h2 := ht_mem.2
        rw [← h0, hγ0, dist_self] at h2
        linarith only [h2, hs_pos]
      have hγt_cl : γ t ∈ closure B2 := by
        have hsub_ico : γ '' Ico 0 t ⊆ B2 := by
          have hsub_ball : γ '' Ico 0 t ⊆ V ∩ X ⁻¹' ball (X y) (2 * s) := by
            rintro _ ⟨u, hu, rfl⟩
            refine ⟨hγV u ⟨hu.1, hu.2.le.trans ht_mem.1.2⟩, mem_ball.mpr ?_⟩
            by_contra hge; push Not at hge
            exact not_le.mpr hu.2 (csInf_le hS_bdd ⟨⟨hu.1, hu.2.le.trans ht_mem.1.2⟩, hge⟩)
          exact (isPreconnected_Ico.image γ hγ.continuous.continuousOn).subset_connectedComponentIn
            ⟨0, left_mem_Ico.mpr ht_pos, hγ0⟩ hsub_ball
        have ht_cl_ico : t ∈ closure (Ico 0 t) := by
          rw [closure_Ico ht_pos.ne]; exact right_mem_Icc.mpr ht_pos.le
        exact closure_mono hsub_ico (image_closure_subset_closure_image hγ.continuous ⟨t, ht_cl_ico, rfl⟩)
      have hdist_q₀ : dist (X q₀) (X (γ t)) < δ := by
        have h1 : edist (X y) (X (γ t)) ≤ pathELength 𝓘(ℝ,ℂ) γ 0 t := by
          rw [← hγ0]; exact hed_bound le_rfl ht_mem.1.1 ht_mem.1.2
        have h2 : edist (X (γ t)) (X q₀) ≤ pathELength 𝓘(ℝ,ℂ) γ t 1 := by
          rw [← hγ1]; exact hed_bound ht_mem.1.1 ht_mem.1.2 le_rfl
        have hsum : edist (X y) (X (γ t)) + edist (X (γ t)) (X q₀) <
            ENNReal.ofReal (2 * s) + ENNReal.ofReal δ' := by
          rw [← ENNReal.ofReal_add (by positivity) hδ'_pos.le]
          calc edist (X y) (X (γ t)) + edist (X (γ t)) (X q₀)
              ≤ pathELength 𝓘(ℝ,ℂ) γ 0 t + pathELength 𝓘(ℝ,ℂ) γ t 1 := add_le_add h1 h2
            _ = pathELength 𝓘(ℝ,ℂ) γ 0 1 := Manifold.pathELength_add ht_mem.1.1 ht_mem.1.2
            _ < ENNReal.ofReal (2 * s + δ') := hlen
        have hge : ENNReal.ofReal (2 * s) ≤ edist (X y) (X (γ t)) := by
          rw [edist_comm, edist_dist]; exact ENNReal.ofReal_le_ofReal ht_mem.2
        have hlt_ed : edist (X (γ t)) (X q₀) < ENNReal.ofReal δ' := by
          have h3 : ENNReal.ofReal (2 * s) + edist (X (γ t)) (X q₀) <
              ENNReal.ofReal (2 * s) + ENNReal.ofReal δ' :=
            lt_of_le_of_lt (add_le_add hge le_rfl) hsum
          exact (ENNReal.add_lt_add_iff_left ENNReal.ofReal_ne_top).mp h3
        rw [edist_comm, edist_dist] at hlt_ed
        exact ((ENNReal.ofReal_lt_ofReal_iff hδ'_pos).mp hlt_ed).trans_le (min_le_left _ _)
      exact ⟨X (γ t), ⟨γ t, hγt_cl, rfl⟩, hdist_q₀⟩
  let U_box : Set ℂ := almostFlatLogRegion ((4 / 5 : ℝ) * s) ((3 / 2 : ℝ) * s) g.α N
  have hU_sub : U_box ⊆ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N := fun w hw =>
    ⟨lt_trans (Real.log_lt_log (by positivity) (by linarith only [hs_pos])) hw.1,
     lt_trans hw.2.1 (Real.log_lt_log (by positivity) (by linarith only [h3s_out, hs_pos])),
     hw.2.2.1, hw.2.2.2⟩
  have hU_open : IsOpen U_box := by
    have h1 : U_box = {w : ℂ | Real.log ((4 / 5 : ℝ) * s) < w.re} ∩ {w : ℂ | w.re < Real.log ((3 / 2 : ℝ) * s)} ∩
        {w : ℂ | g.α < w.im} ∩ {w : ℂ | w.im < g.α + 2 * Real.pi * (N : ℝ)} := by
      ext w; simp [U_box, almostFlatLogRegion, and_assoc]
    rw [h1]
    exact (((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)).inter
      (isOpen_lt continuous_const Complex.continuous_im)).inter
      (isOpen_lt Complex.continuous_im continuous_const)
  have hY_norm_emb : IsClosedEmbedding Y_norm :=
    L_norm.toHomeomorph.isClosedEmbedding.comp
      ((Homeomorph.subRight (Y y)).isClosedEmbedding.comp d.closedEmbedding)
  have hY_norm_reg : ∀ q : M, RegularImmersionChart Y_norm (chartAt ℂ q) := by
    intro q z hz
    obtain ⟨hsm, hinj⟩ := d.regular q z hz
    refine ⟨L_norm.contDiff.contDiffAt.comp _ (hsm.sub contDiffAt_const), ?_⟩
    have hfd : fderiv ℝ (Y_norm ∘ (chartAt ℂ q).symm) z =
        L_norm.toContinuousLinearMap.comp (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) z) :=
      (L_norm.hasFDerivAt.comp z ((hsm.differentiableAt (by simp)).hasFDerivAt.sub_const (Y y))).fderiv
    rw [hfd]; exact L_norm.injective.comp hinj
  have hImg_open : IsOpen (g.Ψ '' U_box) :=
    thinSlab_log_graph_image_isOpen hY_norm_emb hY_norm_reg hU_open
      (hmg_norm.continuous.mono hU_sub) (fun w hw => ⟨hmg_norm.graph w (hU_sub hw), hmg_norm.smooth w (hU_sub hw)⟩)
  have hq₀_in : q₀ ∈ g.Ψ '' U_box :=
    ⟨(Real.log s : ℂ) + (θ₀ : ℂ) * I,
     ⟨by simp; exact Real.log_lt_log (by positivity) (by linarith only [hs_pos]),
      by simp; exact Real.log_lt_log hs_pos (by linarith only [hs_pos]),
      by simp; exact hθ₀_lo, by simp; exact hθ₀_hi⟩, rfl⟩
  obtain ⟨p_star, hp_img, hp_B2⟩ := mem_closure_iff.mp hq₀_cl (g.Ψ '' U_box) hImg_open hq₀_in
  obtain ⟨w_star, hw_star, rfl⟩ := hp_img
  have hdist_sq_formula : ∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N,
      dist (X (g.Ψ w)) (X y) ^ 2 = Real.exp w.re ^ 2 + u_norm w ^ 2 := by
    intro w hw
    rw [hdist_norm_eq, ← real_inner_self_eq_norm_sq]
    change ⟪coordinateToEuclidean (L_norm (Y (g.Ψ w) - Y y)),
            coordinateToEuclidean (L_norm (Y (g.Ψ w) - Y y))⟫ = _
    rw [hmg_norm.graph w hw, coordinateToEuclidean_apply, EuclideanSpace.inner_toLp_toLp, star_trivial]
    simp only [dotProduct, Fin.sum_univ_three, logarithmicGraph, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have h1 : (Complex.exp w).re ^ 2 + (Complex.exp w).im ^ 2 = Real.exp w.re ^ 2 := by
      have h2 : (Complex.exp w).re ^ 2 + (Complex.exp w).im ^ 2 = ‖Complex.exp w‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [h2, Complex.norm_exp]
    nlinarith only [h1]
  set ρ_star : ℝ := Real.exp w_star.re
  have hρ_star_Ioo : ρ_star ∈ Ioo ((4 / 5 : ℝ) * s) ((3 / 2 : ℝ) * s) :=
    ⟨by rw [← Real.exp_log (by positivity : (0 : ℝ) < (4 / 5 : ℝ) * s)]; exact Real.exp_lt_exp.mpr hw_star.1,
     by rw [← Real.exp_log (by positivity : (0 : ℝ) < (3 / 2 : ℝ) * s)]; exact Real.exp_lt_exp.mpr hw_star.2.1⟩
  have hρ_star_dist : dist (X (g.Ψ w_star)) (X y) < 2 * s :=
    mem_ball.mp (connectedComponentIn_subset _ _ hp_B2).2
  have hbase_in_B2 : g.Ψ ((Real.log ((4 / 5 : ℝ) * s) : ℂ) + (w_star.im : ℂ) * I) ∈ B2 := by
    let seg : ℝ → M := fun ρ => g.Ψ ((Real.log ρ : ℂ) + (w_star.im : ℂ) * I)
    have hseg_dom : ∀ ρ ∈ Icc ((4 / 5 : ℝ) * s) ρ_star,
        (Real.log ρ : ℂ) + (w_star.im : ℂ) * I ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N := by
      intro ρ hρ
      have hρ_pos : 0 < ρ := by linarith only [hρ.1, hs_pos]
      refine ⟨by simp; exact Real.log_lt_log (by positivity) (by linarith only [hρ.1, hs_pos]),
              by simp; exact Real.log_lt_log hρ_pos (by linarith only [hρ.2, hρ_star_Ioo.2, h3s_out, hs_pos]),
              by simp; exact hw_star.2.2.1, by simp; exact hw_star.2.2.2⟩
    have hseg_cont : ContinuousOn seg (Icc ((4 / 5 : ℝ) * s) ρ_star) := by
      refine hmg_norm.continuous.comp ?_ hseg_dom
      intro ρ hρ
      have hρ_pos : 0 < ρ := by linarith only [hρ.1, hs_pos]
      exact (ContinuousAt.comp Complex.continuous_ofReal.continuousAt (Real.continuousAt_log hρ_pos.ne')).add
        continuousAt_const |>.continuousWithinAt
    have hmono := thinSlab_radial_dist_sq_monotone hs_pos (by positivity) hε_pos hε_milli
      (a := (4 / 5 : ℝ) * s) (b := (3 / 2 : ℝ) * s)
      (by linarith only [hs_pos]) le_rfl (by linarith only [h3s_out, hs_pos])
      ⟨hw_star.2.2.1, hw_star.2.2.2⟩ hmg_norm
      (fun ρ hρ => hheight_3s ρ ⟨by linarith only [hρ.1, hs_pos], by linarith only [hρ.2, hs_pos]⟩ _
        ⟨hw_star.2.2.1, hw_star.2.2.2⟩)
    have hseg_sub : seg '' Icc ((4 / 5 : ℝ) * s) ρ_star ⊆ V ∩ X ⁻¹' ball (X y) (2 * s) := by
      rintro _ ⟨ρ, hρ, rfl⟩
      have hρ_pos : 0 < ρ := by linarith only [hρ.1, hs_pos]
      refine ⟨(connectedComponentIn_subset _ _ (g.mapsTo_comp _ (hseg_dom ρ hρ))).1, mem_ball.mpr ?_⟩
      have hle_sq := hmono ⟨hρ.1, hρ.2.trans hρ_star_Ioo.2.le⟩ ⟨hρ_star_Ioo.1.le, hρ_star_Ioo.2.le⟩ hρ.2
      dsimp only at hle_sq
      have hw_eq : (Real.log ρ_star : ℂ) + (w_star.im : ℂ) * I = w_star := by
        rw [Real.log_exp]; exact Complex.re_add_im w_star
      rw [hw_eq] at hle_sq
      have hsq_ρ := hdist_sq_formula _ (hseg_dom ρ hρ)
      have hsq_st := hdist_sq_formula w_star (hU_sub hw_star)
      have hre_ρ : ((Real.log ρ : ℂ) + (w_star.im : ℂ) * I).re = Real.log ρ := by simp
      rw [hre_ρ, Real.exp_log hρ_pos] at hsq_ρ
      have hlt_sq : dist (X (seg ρ)) (X y) ^ 2 < (2 * s) ^ 2 := by
        have hst_sq : dist (X (g.Ψ w_star)) (X y) ^ 2 < (2 * s) ^ 2 :=
          sq_lt_sq' (by linarith only [dist_nonneg (x := X (g.Ψ w_star)) (y := X y), hs_pos]) hρ_star_dist
        dsimp [seg]; rw [hsq_ρ]; dsimp [ρ_star] at hle_sq; linarith only [hle_sq, hsq_st, hst_sq]
      nlinarith only [hlt_sq, dist_nonneg (x := X (seg ρ)) (y := X y), hs_pos]
    have hseg_end : seg ρ_star = g.Ψ w_star := by
      dsimp [seg, ρ_star]; rw [Real.log_exp, Complex.re_add_im]
    have hcomp_eq : connectedComponentIn (V ∩ X ⁻¹' ball (X y) (2 * s)) (g.Ψ w_star) = B2 :=
      (connectedComponentIn_eq (show g.Ψ w_star ∈ connectedComponentIn (V ∩ X ⁻¹' ball (X y) (2 * s)) y from hp_B2)).symm
    rw [← hcomp_eq]
    exact (isPreconnected_Icc.image seg hseg_cont).subset_connectedComponentIn
      ⟨ρ_star, right_mem_Icc.mpr hρ_star_Ioo.1.le, hseg_end⟩ hseg_sub
      ⟨(4 / 5 : ℝ) * s, left_mem_Icc.mpr hρ_star_Ioo.1.le, rfl⟩
  intro θ hθ
  let a_lo : ℝ := min w_star.im θ
  let a_hi : ℝ := max w_star.im θ
  let arc : ℝ → M := fun τ => g.Ψ ((Real.log ((4 / 5 : ℝ) * s) : ℂ) + (τ : ℂ) * I)
  have harc_dom : ∀ τ ∈ Icc a_lo a_hi,
      (Real.log ((4 / 5 : ℝ) * s) : ℂ) + (τ : ℂ) * I ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N := by
    intro τ hτ
    refine ⟨by simp; exact Real.log_lt_log (by positivity) (by linarith only [hs_pos]),
            by simp; exact Real.log_lt_log (by positivity) (by linarith only [h3s_out, hs_pos]),
            by simp; exact lt_of_lt_of_le (lt_min hw_star.2.2.1 hθ.1) hτ.1,
            by simp; exact lt_of_le_of_lt hτ.2 (max_lt hw_star.2.2.2 hθ.2)⟩
  have harc_cont : ContinuousOn arc (Icc a_lo a_hi) :=
    hmg_norm.continuous.comp
      ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn) harc_dom
  have harc_sub : arc '' Icc a_lo a_hi ⊆ V ∩ X ⁻¹' ball (X y) (2 * s) := by
    rintro _ ⟨τ, hτ, rfl⟩
    refine ⟨(connectedComponentIn_subset _ _ (g.mapsTo_comp _ (harc_dom τ hτ))).1, mem_ball.mpr ?_⟩
    have hsq := hdist_sq_formula _ (harc_dom τ hτ)
    have hre_τ : ((Real.log ((4 / 5 : ℝ) * s) : ℂ) + (τ : ℂ) * I).re = Real.log ((4 / 5 : ℝ) * s) := by simp
    rw [hre_τ, Real.exp_log (by positivity : (0 : ℝ) < (4 / 5 : ℝ) * s)] at hsq
    have hu := hheight_3s ((4 / 5 : ℝ) * s) ⟨by linarith only [hs_pos], by linarith only [hs_pos]⟩ τ
      ⟨lt_of_lt_of_le (lt_min hw_star.2.2.1 hθ.1) hτ.1, lt_of_le_of_lt hτ.2 (max_lt hw_star.2.2.2 hθ.2)⟩
    have hu_sq : u_norm ((Real.log ((4 / 5 : ℝ) * s) : ℂ) + (τ : ℂ) * I) ^ 2 ≤ ((176 / 100 : ℝ) * s) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu 2
    have hlt_sq : dist (X (arc τ)) (X y) ^ 2 < (2 * s) ^ 2 := by
      dsimp [arc]; rw [hsq]; nlinarith only [hu_sq, sq_pos_of_pos hs_pos]
    nlinarith only [hlt_sq, dist_nonneg (x := X (arc τ)) (y := X y), hs_pos]
  have hcomp_eq : connectedComponentIn (V ∩ X ⁻¹' ball (X y) (2 * s)) (arc w_star.im) = B2 :=
    (connectedComponentIn_eq (show arc w_star.im ∈ connectedComponentIn (V ∩ X ⁻¹' ball (X y) (2 * s)) y from hbase_in_B2)).symm
  change arc θ ∈ B2
  rw [← hcomp_eq]
  exact (isPreconnected_Icc.image arc harc_cont).subset_connectedComponentIn
    ⟨w_star.im, ⟨min_le_left _ _, le_max_left _ _⟩, rfl⟩ harc_sub
    ⟨θ, ⟨min_le_right _ _, le_max_right _ _⟩, rfl⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.thinSlab_log_graph_image_isOpen
#print axioms TwoAxisHelicoid.thinSlab_radial_dist_sq_monotone
#print axioms TwoAxisHelicoid.thinSlab_pairGraph_enters_B2s
