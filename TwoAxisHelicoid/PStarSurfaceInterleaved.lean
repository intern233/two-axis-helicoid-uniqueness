import TwoAxisHelicoid.PStarSurfaceUTS
import TwoAxisHelicoid.PStarSheetCount
import TwoAxisHelicoid.CM1GraphCurvature
import TwoAxisHelicoid.SectorHarnackChain
import TwoAxisHelicoid.ThinSlabPart3Interfaces
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Metric.Euclidean
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Metric.Pullback.Immersion

/-!
# Surface Bridge Module 3B-2b: Harnack Separation Transfer & Interleaved `r^{1/4}` Curvature Decay

Bridges the `1 / 1000`-tolerance other-half graph `oh.Ψ₂` of v4.1 `ThinSlabOtherHalfData` to
`r^{1/4}` curvature decay on its middle `±2π` turns without calling `almostFlatMultigraph_uts_window`
directly on `oh.mg₂`:

* `pstarThinSlabSmoothMetric`: canonical induced `SmoothRiemannianMetric` on any
  `ThinSlabVerticalDisk`.
* `pstar_surface_harnack_sep_transfer`: transfers `|sublinearSepSeparation u|` between any two
  interior points of an injective `AlmostFlatMultigraph` via `pstar_log_polar_harnack_chain`
  (handling both signs via `uts_mg_flip_graph`).
* `pstar_surface_interleaved_curvature_decay`: using `oh.interleaved_inner`, `oh.disjoint_graphs`,
  `pstar_surface_uts_curvature_and_sep` (on `g`'s middle wall `u_mid`), `pstar_surface_harnack_sep_transfer`,
  and `cm1_trapped_sheet_curvature_of_wall`, proves `r^{1/4}` curvature decay on the middle `±2π`
  turns of `oh.Ψ₂` (and `pstar_surface_uts_fourth_root_curvature` gives the exact same bound on `g.Ψ`).
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
section PStarSurfaceInterleaved

open Set Function Bundle Manifold Complex Filter Metric MeasureTheory Topology Matrix
  InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Analysis
open scoped Manifold ContDiff Topology ENNReal Matrix RealInnerProductSpace Interval

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-! ## 1. Induced Smooth Riemannian Metric on `ThinSlabVerticalDisk` -/

theorem pstar_thinSlab_smoothY {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀) :
    ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y := by
  intro p
  rw [contMDiffAt_iff]
  refine ⟨d.closedEmbedding.continuous.continuousAt, ?_⟩
  have hp : (chartAt ℂ p) p ∈ (chartAt ℂ p).target := (chartAt ℂ p).map_source (mem_chart_source ℂ p)
  have hsm : ContDiffAt ℝ ∞ (Y ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p) := (d.regular p _ hp).1
  simpa [writtenInExtChartAt, extChartAt, modelWithCornersSelf_coe, Function.comp_assoc] using
    hsm.contDiffWithinAt

theorem pstar_thinSlab_smoothX {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀) :
    ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) ∞ (coordinateToEuclidean ∘ Y) :=
  coordinateToEuclidean.contDiff.contMDiff.comp (pstar_thinSlab_smoothY d)

theorem pstar_thinSlab_mfderiv_injective {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀) (p : M) :
    Function.Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p) := by
  intro v w hvw
  apply thinSlabEuclideanImmersion d p
  change (NormedSpace.fromTangentSpace (𝕜 := ℝ) (coordinateToEuclidean (Y p)))
    (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v) =
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (coordinateToEuclidean (Y p)))
    (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w)
  rw [hvw]

/-- Canonical smooth induced Riemannian metric on a `ThinSlabVerticalDisk`. -/
def pstarThinSlabSmoothMetric {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀) : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M :=
  (euclideanMetric (E := SurfaceEuclideanSpace)).pullback (coordinateToEuclidean ∘ Y)
    (pstar_thinSlab_smoothX d) (pstar_thinSlab_mfderiv_injective d)

theorem pstar_thinSlab_isometric {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀) (q : M) (v w : TangentSpace 𝓘(ℝ,ℂ) q) :
    ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q v,
      mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q w⟫ =
      (pstarThinSlabSmoothMetric d).inner q v w := rfl

/-! ## 2. Harnack Separation Transfer Inside an `AlmostFlatMultigraph` -/

/-- Transfers `|sublinearSepSeparation u|` between any two interior points `a, b` of an injective
`AlmostFlatMultigraph` (with `1`-unit log-polar margin from the boundary) along a `k`-step
straight-line Harnack chain, uniformly across both separation signs. -/
theorem pstar_surface_harnack_sep_transfer {P : Type*} [TopologicalSpace P]
    {X : P → Fin 3 → ℝ} {κ : P → ℝ} {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)}
    {Ψ : ℂ → P} {u : ℂ → ℝ} {ρ₁ ρ₂ α : ℝ} {N : ℕ} {ε : ℝ}
    (mg : AlmostFlatMultigraph X κ T Ψ u ρ₁ ρ₂ α N ε)
    (hXinj : Injective X) (hinj : InjOn Ψ (almostFlatLogRegion ρ₁ ρ₂ α N))
    (hN2 : 2 ≤ N) (hε0 : 0 ≤ ε) (hε2 : ε ≤ 1 / 2)
    {a b : ℂ} {k : ℕ} (hlen : ‖b - a‖ ≤ (k : ℝ) / 8)
    (ha_re1 : Real.log ρ₁ + 1 < a.re) (ha_re2 : a.re < Real.log ρ₂ - 1)
    (ha_im1 : α + 1 < a.im) (ha_im2 : a.im + 2 * Real.pi < α + 2 * Real.pi * (N : ℝ) - 1)
    (hb_re1 : Real.log ρ₁ + 1 < b.re) (hb_re2 : b.re < Real.log ρ₂ - 1)
    (hb_im1 : α + 1 < b.im) (hb_im2 : b.im + 2 * Real.pi < α + 2 * Real.pi * (N : ℝ) - 1) :
    |sublinearSepSeparation u b| ≤
      minimalGraphSeparationHarnackConstant ^ k * |sublinearSepSeparation u a| := by
  have hCH1 : 1 ≤ minimalGraphSeparationHarnackConstant := sector_harnack_constant_one_le
  have hsign := pstar_multigraph_constant_sep_sign mg hXinj hinj hN2
  have hseg_balls : ∀ t ∈ Icc (0 : ℝ) 1,
      let c := a + (t : ℂ) * (b - a)
      (∀ y ∈ ball c 1, y ∈ almostFlatLogRegion ρ₁ ρ₂ α N ∧
        y + logarithmicGraphStep ∈ almostFlatLogRegion ρ₁ ρ₂ α N) ∧
      (∀ y ∈ ball c 1 ∪ ball (c + logarithmicGraphStep) 1, y ∈ almostFlatLogRegion ρ₁ ρ₂ α N) := by
    intro t ht c
    have hcre : c.re = (1 - t) * a.re + t * b.re := by
      dsimp [c]; simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.sub_re, Complex.sub_im, zero_mul, sub_zero]; ring
    have hcim : c.im = (1 - t) * a.im + t * b.im := by
      dsimp [c]; simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.sub_re, Complex.sub_im, zero_mul, add_zero]; ring
    have hcomb_lt : ∀ {p q r : ℝ}, r < p → r < q → r < (1 - t) * p + t * q := fun {p q r} hp hq => by
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · linarith only [hp]
      · have h1 : (1 - t) * r ≤ (1 - t) * p := mul_le_mul_of_nonneg_left hp.le (by linarith only [ht.2])
        have h2 : t * r < t * q := mul_lt_mul_of_pos_left hq ht0
        linarith only [h1, h2]
    have hcomb_gt : ∀ {p q r : ℝ}, p < r → q < r → (1 - t) * p + t * q < r := fun {p q r} hp hq => by
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · linarith only [hp]
      · have h1 : (1 - t) * p ≤ (1 - t) * r := mul_le_mul_of_nonneg_left hp.le (by linarith only [ht.2])
        have h2 : t * q < t * r := mul_lt_mul_of_pos_left hq ht0
        linarith only [h1, h2]
    have hc_re1 : Real.log ρ₁ + 1 < c.re := hcre ▸ hcomb_lt ha_re1 hb_re1
    have hc_re2 : c.re < Real.log ρ₂ - 1 := hcre ▸ hcomb_gt ha_re2 hb_re2
    have hc_im1 : α + 1 < c.im := hcim ▸ hcomb_lt ha_im1 hb_im1
    have hc_im2 : c.im + 2 * Real.pi < α + 2 * Real.pi * (N : ℝ) - 1 := by
      have h1 : (1 - t) * (a.im + 2 * Real.pi) + t * (b.im + 2 * Real.pi) <
          α + 2 * Real.pi * (N : ℝ) - 1 := hcomb_gt ha_im2 hb_im2
      have h2 : c.im + 2 * Real.pi = (1 - t) * (a.im + 2 * Real.pi) + t * (b.im + 2 * Real.pi) := by
        rw [hcim]; ring
      linarith only [h1, h2]
    have hball1 : ∀ y ∈ ball c 1, y ∈ almostFlatLogRegion ρ₁ ρ₂ α N ∧
        y + logarithmicGraphStep ∈ almostFlatLogRegion ρ₁ ρ₂ α N := by
      intro y hy
      have hd : ‖y - c‖ < 1 := mem_ball_iff_norm.mp hy
      have hre := abs_lt.mp ((Complex.abs_re_le_norm (y - c)).trans_lt hd)
      have him := abs_lt.mp ((Complex.abs_im_le_norm (y - c)).trans_lt hd)
      simp only [Complex.sub_re, Complex.sub_im] at hre him
      have hpi := Real.pi_pos
      have hre_st : (y + logarithmicGraphStep).re = y.re := by simp [logarithmicGraphStep]
      have him_st : (y + logarithmicGraphStep).im = y.im + 2 * Real.pi := by simp [logarithmicGraphStep]
      refine ⟨⟨by linarith only [hc_re1, hre.1], by linarith only [hc_re2, hre.2],
          by linarith only [hc_im1, him.1], by linarith only [hc_im2, him.2, hpi]⟩,
        ⟨by rw [hre_st]; linarith only [hc_re1, hre.1],
          by rw [hre_st]; linarith only [hc_re2, hre.2],
          by rw [him_st]; linarith only [hc_im1, him.1, hpi],
          by rw [him_st]; linarith only [hc_im2, him.2]⟩⟩
    refine ⟨hball1, ?_⟩
    rintro y (hy | hy)
    · exact (hball1 y hy).1
    · have hy' : y - logarithmicGraphStep ∈ ball c 1 := by
        rw [mem_ball_iff_norm] at hy ⊢
        simpa only [sub_sub, add_comm] using hy
      simpa only [sub_add_cancel] using (hball1 (y - logarithmicGraphStep) hy').2
  have hgraph_seg : ∀ t ∈ Icc (0 : ℝ) 1,
      let c := a + (t : ℂ) * (b - a)
      SublinearSepMinimalGraph u (ball c 1 ∪ ball (c + logarithmicGraphStep) 1) := by
    intro t ht c
    refine ⟨fun z hz => mg.smooth z ((hseg_balls t ht).2 z hz),
      fun z hz => mg.minimal z ((hseg_balls t ht).2 z hz),
      fun z hz => ?_⟩
    have hg := mg.gradient z ((hseg_balls t ht).2 z hz)
    have hεsq : ε ^ 2 ≤ 1 / 4 := by nlinarith only [hε0, hε2]
    have hexp : 0 ≤ Real.exp (2 * z.re) := (Real.exp_pos _).le
    calc fderiv ℝ u z 1 ^ 2 + fderiv ℝ u z I ^ 2
        ≤ ε ^ 2 * Real.exp (2 * z.re) := hg
      _ ≤ (1 / 4) * Real.exp (2 * z.re) := mul_le_mul_of_nonneg_right hεsq hexp
      _ = Real.exp (2 * z.re) / 4 := by ring
  have ha_mem := (hseg_balls 0 (left_mem_Icc.mpr zero_le_one)).1 a (by simp)
  have hb_mem := (hseg_balls 1 (right_mem_Icc.mpr zero_le_one)).1 b (by simp)
  rcases hsign with hpos | hneg
  · let u' : ℂ → ℝ := fun z => -u z
    have hchain := pstar_log_polar_harnack_chain (u := u') hCH1 hlen fun t ht => by
      refine ⟨uts_mg_flip_graph (hgraph_seg t ht), fun y hy => ?_⟩
      rw [uts_mg_flip_separation]
      have hmy := (hseg_balls t ht).1 y hy
      linarith only [hpos y hmy.1 hmy.2]
    simp only [u', uts_mg_flip_separation, neg_neg] at hchain
    rw [abs_of_pos (hpos b hb_mem.1 hb_mem.2), abs_of_pos (hpos a ha_mem.1 ha_mem.2)]
    exact hchain
  · have hchain := pstar_log_polar_harnack_chain (u := u) hCH1 hlen fun t ht => by
      refine ⟨hgraph_seg t ht, fun y hy => ?_⟩
      have hmy := (hseg_balls t ht).1 y hy
      exact hneg y hmy.1 hmy.2
    rw [abs_of_neg (hneg b hb_mem.1 hb_mem.2), abs_of_neg (hneg a ha_mem.1 ha_mem.2)]
    exact hchain

/-! ## 3. Interleaved `r^{1/4}` Curvature Decay on `oh.Ψ₂` (and `g.Ψ`) -/

/-- Uniform Harnack-amplified multi-sheet gap factor across `≤ N` sheets of `g`. -/
def pstarInterleavedGapFactor (N : ℕ) (ε : ℝ) : ℝ :=
  (N : ℝ) * minimalGraphSeparationHarnackConstant ^ (64 * N + 8) *
    (2 * Real.pi * utsPairFactor * ε)

theorem pstarInterleavedGapFactor_pos {N : ℕ} {ε : ℝ} (hN : 1 ≤ N) (hε : 0 < ε) :
    0 < pstarInterleavedGapFactor N ε := by
  unfold pstarInterleavedGapFactor
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hCH : 0 < minimalGraphSeparationHarnackConstant :=
    lt_of_lt_of_le zero_lt_one sector_harnack_constant_one_le
  have hpf := utsPairFactor_pos
  have hpi := Real.pi_pos
  positivity

/-- Uniform `r^{1/4}` curvature decay constant valid simultaneously on the middle `±2π` turns of
BOTH `g.Ψ` and the `1/1000`-tolerance interleaved other-half graph `oh.Ψ₂`. -/
def pstarInterleavedCurvConst (N : ℕ) (ε : ℝ) : ℝ :=
  10752 * pstarUTSConst * ε + 1740800 * Real.sqrt (2 * pstarInterleavedGapFactor N ε)

theorem pstarInterleavedCurvConst_pos {N : ℕ} {ε : ℝ} (hN : 1 ≤ N) (hε : 0 < ε) :
    0 < pstarInterleavedCurvConst N ε := by
  unfold pstarInterleavedCurvConst
  have h1 := pstarUTSConst_pos
  have h2 := pstarInterleavedGapFactor_pos hN hε
  positivity

private theorem pstar_sqrt_le_fourth_root {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.sqrt x ≤ x ^ (1 / 4 : ℝ) := by
  rw [Real.sqrt_eq_rpow]
  rcases eq_or_lt_of_le hx0 with rfl | hpos
  · simp
  · exact Real.rpow_le_rpow_of_exponent_ge hpos hx1 (by norm_num)

private theorem pstar_sqrt_add_sqrt_le_fourth_roots {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (Real.sqrt a + Real.sqrt b) ≤ a ^ (1 / 4 : ℝ) + b ^ (1 / 4 : ℝ) := by
  have ha4 : (a ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt a := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num
  have hb4 : (b ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt b := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hb]; norm_num
  have hsq : Real.sqrt a + Real.sqrt b ≤ (a ^ (1 / 4 : ℝ) + b ^ (1 / 4 : ℝ)) ^ 2 := by
    have h1 : 0 ≤ a ^ (1 / 4 : ℝ) := Real.rpow_nonneg ha _
    have h2 : 0 ≤ b ^ (1 / 4 : ℝ) := Real.rpow_nonneg hb _
    nlinarith only [ha4, hb4, h1, h2]
  calc Real.sqrt (Real.sqrt a + Real.sqrt b)
      ≤ Real.sqrt ((a ^ (1 / 4 : ℝ) + b ^ (1 / 4 : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = a ^ (1 / 4 : ℝ) + b ^ (1 / 4 : ℝ) :=
        Real.sqrt_sq (add_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _))

private theorem pstar_telescope_nat (u : ℂ → ℝ) (z : ℂ) (n : ℕ) :
    u (z + ((2 * Real.pi * (n : ℝ)) : ℂ) * I) - u z =
      ∑ j ∈ Finset.range n, sublinearSepSeparation u (z + ((2 * Real.pi * (j : ℝ)) : ℂ) * I) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    have heq : z + ((2 * Real.pi * ((k + 1 : ℕ) : ℝ)) : ℂ) * I =
        z + ((2 * Real.pi * (k : ℝ)) : ℂ) * I + logarithmicGraphStep := by
      unfold logarithmicGraphStep; push_cast; ring
    rw [heq]; unfold sublinearSepSeparation; ring

/-- Helper: telescoping `|u (z + 2π m I) - u z|` across `|m|` turns of `u`. -/
private theorem pstar_telescope_turns_bound {u : ℂ → ℝ} {z : ℂ} {m : ℤ} {B : ℝ}
    (hstep : ∀ j : ℕ, j < m.natAbs →
      let w := if 0 ≤ m then z + ((2 * Real.pi * (j : ℝ)) : ℂ) * I
               else z - ((2 * Real.pi * ((m.natAbs - j : ℕ) : ℝ)) : ℂ) * I
      |sublinearSepSeparation u w| ≤ B) :
    |u (z + ((2 * Real.pi * (m : ℝ)) : ℂ) * I) - u z| ≤ (m.natAbs : ℝ) * B := by
  by_cases hm : 0 ≤ m
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    rw [Int.natAbs_natCast, Int.cast_natCast, pstar_telescope_nat]
    calc |∑ j ∈ Finset.range n, sublinearSepSeparation u (z + ((2 * Real.pi * (j : ℝ)) : ℂ) * I)|
        ≤ ∑ j ∈ Finset.range n, |sublinearSepSeparation u (z + ((2 * Real.pi * (j : ℝ)) : ℂ) * I)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range n, B := Finset.sum_le_sum fun j hj => by
          have := hstep j (by simpa [Int.natAbs_natCast] using Finset.mem_range.mp hj)
          simpa [hm] using this
      _ = (n : ℝ) * B := by simp [Finset.sum_const, nsmul_eq_mul]
  · push Not at hm
    set n : ℕ := m.natAbs
    have hm_eq : (m : ℝ) = -(n : ℝ) := by
      have h2 : (n : ℤ) = -m := by omega
      have h3 : ((n : ℤ) : ℝ) = (-m : ℤ) := congrArg Int.cast h2
      rw [Int.cast_natCast, Int.cast_neg] at h3; linarith only [h3]
    let z₀ : ℂ := z - ((2 * Real.pi * (n : ℝ)) : ℂ) * I
    have hz_eq : z + ((2 * Real.pi * (m : ℝ)) : ℂ) * I = z₀ := by
      have hmc : (m : ℂ) = -(n : ℂ) := by
        have h2 : (n : ℤ) = -m := by omega
        have h3 : (m : ℤ) = -(n : ℤ) := by omega
        exact_mod_cast h3
      dsimp [z₀]; rw [hmc]; ring
    have hz_back : z = z₀ + ((2 * Real.pi * (n : ℝ)) : ℂ) * I := by
      dsimp [z₀]; ring
    rw [hz_eq, abs_sub_comm, hz_back, pstar_telescope_nat]
    calc |∑ j ∈ Finset.range n, sublinearSepSeparation u (z₀ + ((2 * Real.pi * (j : ℝ)) : ℂ) * I)|
        ≤ ∑ j ∈ Finset.range n, |sublinearSepSeparation u (z₀ + ((2 * Real.pi * (j : ℝ)) : ℂ) * I)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range n, B := Finset.sum_le_sum fun j hj => by
          have hj_lt : j < m.natAbs := Finset.mem_range.mp hj
          have h1 := hstep j hj_lt
          have hnot : ¬ (0 ≤ m) := not_le.mpr hm
          simp only [hnot, ↓reduceIte] at h1
          have hw_eq : z₀ + ((2 * Real.pi * (j : ℝ)) : ℂ) * I =
              z - ((2 * Real.pi * ((m.natAbs - j : ℕ) : ℝ)) : ℂ) * I := by
            dsimp [z₀, n]
            rw [Nat.cast_sub hj_lt.le]; ring
          rwa [hw_eq]
      _ = (n : ℝ) * B := by simp [Finset.sum_const, nsmul_eq_mul]

/-- **Interleaved `r^{1/4}` Curvature Decay on `oh.Ψ₂`**:
Even though v4.1 `oh.mg₂` only carries gradient/`r|A|` tolerance `1 / 1000`, every point `ζ` on
the middle `±2π` turns of `oh.Ψ₂` (`|ζ.im - pstarMidAngle oh.α₂ (N - 2)| ≤ 2π`) is sandwiched
via `oh.interleaved_inner` between two inner sheets of `g.Ψ`, and therefore sits within distance
`w₀ = O_{N, ε}((√(r/R₂) + √(R₀/r)) r)` of `g`'s UTS-controlled middle sheet `u_mid`. Applying
`cm1_trapped_sheet_curvature_of_wall` yields unified `r^{1/4}` curvature decay on `oh.Ψ₂`! -/
theorem pstar_surface_interleaved_curvature_decay
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀)
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₂ C₃ : ℝ}
    (g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃)
    (oh : ThinSlabOtherHalfData d g)
    {R₀ : ℝ} {k : ℕ}
    (hN : 2 * utsGrowthSheets + 24 ≤ (N : ℝ))
    (hs : 0 < s) (hR₀ : 0 < R₀) (hC₂ : 0 < C₂) (hRloc : 0 < R_loc)
    (hε0 : 0 < ε) (hε1000 : ε ≤ 1 / 1000) (htiny : ε ^ 2 * utsMgTinyConstant ≤ 1 / 2)
    (hlong : Real.log R₀ + 4 ≤ Real.log (2 ^ (k + 1) * R₀))
    (hlow : s / 4 ≤ Real.exp (-(utsGrowthSheets + 1)) * R₀)
    (hhigh : Real.exp (utsGrowthSheets + 1) * (2 ^ k * R₀) ≤ R_loc / (2 * C₂)) :
    let R₂ := 2 ^ (k + 1) * R₀
    ∀ ζ : ℂ, Real.log R₀ + 3 ≤ ζ.re → ζ.re ≤ Real.log R₂ - 3 →
      |ζ.im - pstarMidAngle oh.α₂ (N - 2)| ≤ 2 * Real.pi →
      surfaceCurvatureScale Y (oh.Ψ₂ ζ) ≤
        pstarInterleavedCurvConst N ε *
          ((Real.exp ζ.re / R₂) ^ (1 / 4 : ℝ) + (R₀ / Real.exp ζ.re) ^ (1 / 4 : ℝ)) /
          Real.exp ζ.re := by
  intro R₂ ζ hζ_lo hζ_hi hζ_im
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have hpi4 := Real.pi_lt_four
  have hR₂_pos : 0 < R₂ := by dsimp [R₂]; positivity
  have huts10 := utsGrowthSheets_gt_ten
  have hN44 : 44 ≤ N := by
    have h1 : (44 : ℝ) ≤ (N : ℝ) := by linarith only [hN, huts10]
    exact_mod_cast h1
  have hN1 : 1 ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  have hε3 : ε ≤ 1 / 3 := hε1000.trans (by norm_num)
  have hε2 : ε ≤ 1 / 2 := hε1000.trans (by norm_num)
  have hXinj : Injective (fun q : M => Y q - Y y) := fun a b hab =>
    d.closedEmbedding.injective (sub_left_inj.mp hab)
  set rζ : ℝ := Real.exp ζ.re
  have hrζ_pos : 0 < rζ := Real.exp_pos _
  -- Check `rζ ∈ [R₀, R₂]`.
  have hR₀_le_rζ : R₀ ≤ rζ := by
    rw [← Real.exp_log hR₀]; exact Real.exp_le_exp.mpr (by linarith only [hζ_lo])
  have hrζ_le_R₂ : rζ ≤ R₂ := by
    rw [← Real.exp_log hR₂_pos]; exact Real.exp_le_exp.mpr (by linarith only [hζ_hi])
  -- Radial log margin inequalities for both `g.Ψ` and `oh.Ψ₂`.
  have hlog_s4 : Real.log (s / 4) + 11 ≤ Real.log R₀ := by
    have h1 := Real.log_le_log (by positivity) hlow
    rw [Real.log_mul (Real.exp_pos _).ne' hR₀.ne', Real.log_exp] at h1
    linarith only [h1, huts10]
  have hlog_3s4 : Real.log (3 * s / 4) < Real.log R₀ := by
    have h3 : Real.log (3 * s / 4) = Real.log 3 + Real.log (s / 4) := by
      rw [show 3 * s / 4 = 3 * (s / 4) by ring, Real.log_mul (by norm_num) (by positivity)]
    have hlog3 : Real.log 3 < 2 := by
      have h1 : (3 : ℝ) < Real.exp 2 := by
        have := Real.exp_one_gt_d9
        have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith only [this, h2]
      rw [← Real.log_exp 2]; exact Real.log_lt_log (by norm_num) h1
    linarith only [hlog_s4, h3, hlog3]
  have hlog_R₂_hi : Real.log R₂ + 10 ≤ Real.log (R_loc / (2 * C₂)) := by
    have h1 := Real.log_le_log (by positivity) hhigh
    rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp] at h1
    have h2k : Real.log R₂ = Real.log 2 + Real.log (2 ^ k * R₀) := by
      dsimp [R₂]
      rw [pow_succ, mul_comm ((2 : ℝ) ^ k) 2, mul_assoc,
        Real.log_mul (by norm_num) (by positivity)]
    linarith only [h1, h2k, Real.log_two_lt_d9, huts10]
  have hlog_R₄_hi : Real.log R₂ + 9 ≤ Real.log (R_loc / (4 * C₂)) := by
    have h1 : Real.log (R_loc / (2 * C₂)) = Real.log 2 + Real.log (R_loc / (4 * C₂)) := by
      rw [show R_loc / (2 * C₂) = 2 * (R_loc / (4 * C₂)) by field_simp [hC₂.ne']; ring,
        Real.log_mul (by norm_num) (by positivity)]
    linarith only [hlog_R₂_hi, h1, Real.log_two_lt_d9]
  -- Apply UTS on `g.mg`.
  have huts := pstar_surface_uts_curvature_and_sep (pstarThinSlabSmoothMetric d)
    d.closedEmbedding.isEmbedding (pstar_thinSlab_smoothY d) (pstar_thinSlab_isometric d)
    d.regular d.minimal y g.mg g.injOn hN (by positivity) hR₀ hε0 hε3 htiny hlong hlow hhigh
  set θ_mid : ℝ := pstarMidAngle g.α N
  obtain ⟨_, _, hm_lo, hm_hi⟩ := pstar_midAngle_margins (α := g.α) (N := N) hN
  -- Check `ζ ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) (oh.α₂ + 4π) (N - 6)` and
  -- `ball ζ 1 ⊆ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) oh.α₂ (N - 2)`.
  have hN2_sub : ((N - 2 : ℕ) : ℝ) = (N : ℝ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ N)]; norm_num
  have hN6_sub : ((N - 6 : ℕ) : ℝ) = (N : ℝ) - 6 := by rw [Nat.cast_sub (by omega : 6 ≤ N)]; norm_num
  have hN2_sub' : ((N - 2 : ℕ) : ℝ) = (N : ℝ) - 2 := hN2_sub
  set θ_mid₂ : ℝ := pstarMidAngle oh.α₂ (N - 2)
  have hmid₂_lo : oh.α₂ + Real.pi * ((N - 2 : ℕ) : ℝ) - 2 * Real.pi < θ_mid₂ := by
    have h2pi : 0 < 2 * Real.pi := by positivity
    set m : ℤ := Int.floor ((oh.α₂ + Real.pi * ((N - 2 : ℕ) : ℝ)) / (2 * Real.pi))
    have hm_gt := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one ((oh.α₂ + Real.pi * ((N - 2 : ℕ) : ℝ)) / (2 * Real.pi)))
    have heq : θ_mid₂ = (m : ℝ) * (2 * Real.pi) := by
      dsimp [θ_mid₂, pstarMidAngle, pstarMidTurnIndex, m]; push_cast; ring
    rw [heq]; linarith only [hm_gt]
  have hmid₂_hi : θ_mid₂ ≤ oh.α₂ + Real.pi * ((N - 2 : ℕ) : ℝ) := by
    have h2pi : 0 < 2 * Real.pi := by positivity
    set m : ℤ := Int.floor ((oh.α₂ + Real.pi * ((N - 2 : ℕ) : ℝ)) / (2 * Real.pi))
    have hm_le := (le_div_iff₀ h2pi).mp (Int.floor_le ((oh.α₂ + Real.pi * ((N - 2 : ℕ) : ℝ)) / (2 * Real.pi)))
    have heq : θ_mid₂ = (m : ℝ) * (2 * Real.pi) := by
      dsimp [θ_mid₂, pstarMidAngle, pstarMidTurnIndex, m]; push_cast; ring
    rw [heq]; exact hm_le
  have hζ_inner : ζ ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) (oh.α₂ + 4 * Real.pi) (N - 6) := by
    have him := abs_le.mp hζ_im
    refine ⟨by linarith only [hlog_3s4, hζ_lo], by linarith only [hlog_R₄_hi, hζ_hi], ?_, ?_⟩
    · rw [hN2_sub] at hmid₂_lo
      have hN44' : (44 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN44
      nlinarith only [him.1, hmid₂_lo, hN44', hpi3]
    · rw [hN2_sub] at hmid₂_hi; rw [hN6_sub]
      have hN44' : (44 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN44
      nlinarith only [him.2, hmid₂_hi, hN44', hpi3]
  have hball_ζ : ∀ z ∈ ball ζ 1, z ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) oh.α₂ (N - 2) := by
    intro z hz
    have hd : ‖z - ζ‖ < 1 := mem_ball_iff_norm.mp hz
    have hre := abs_lt.mp ((Complex.abs_re_le_norm (z - ζ)).trans_lt hd)
    have him := abs_lt.mp ((Complex.abs_im_le_norm (z - ζ)).trans_lt hd)
    simp only [Complex.sub_re, Complex.sub_im] at hre him
    have hζim := abs_le.mp hζ_im
    rw [almostFlatLogRegion, Set.mem_ofPred_eq]
    rw [hN2_sub] at hmid₂_lo hmid₂_hi ⊢
    have hN44' : (44 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN44
    refine ⟨by linarith only [hlog_3s4, hζ_lo, hre.1], by linarith only [hlog_R₄_hi, hζ_hi, hre.2],
      by nlinarith only [hmid₂_lo, hζim.1, him.1, hN44', hpi3],
      by nlinarith only [hmid₂_hi, hζim.2, him.2, hN44', hpi3]⟩
  -- Interleave `ζ` between `w_lo, w_hi` in `g`'s inner `(g.α + 2π, N - 2)` turns, and pick `w_mid` on `g`'s middle turn.
  obtain ⟨w_lo, hw_lo_in, w_hi, hw_hi_in, hexp_lo, hexp_hi, hu_lo_lt, hu_hi_gt⟩ :=
    oh.interleaved_inner ζ hζ_inner
  set k_shift : ℤ := Int.floor ((θ_mid + Real.pi - ζ.im) / (2 * Real.pi))
  let w_mid : ℂ := ζ + ((2 * Real.pi * (k_shift : ℝ)) : ℂ) * I
  have hw_mid_re : w_mid.re = ζ.re := by simp [w_mid]
  have hw_mid_im_range : θ_mid - Real.pi < w_mid.im ∧ w_mid.im ≤ θ_mid + Real.pi := by
    have h2pi : 0 < 2 * Real.pi := by positivity
    have hle := (le_div_iff₀ h2pi).mp (Int.floor_le ((θ_mid + Real.pi - ζ.im) / (2 * Real.pi)))
    have hgt := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one ((θ_mid + Real.pi - ζ.im) / (2 * Real.pi)))
    have him : w_mid.im = ζ.im + 2 * Real.pi * (k_shift : ℝ) := by simp [w_mid]
    rw [him]; constructor <;> linarith only [hle, hgt]
  have hexp_mid : Complex.exp w_mid = Complex.exp ζ := by
    dsimp [w_mid]
    rw [Complex.exp_add,
      show 2 * (Real.pi : ℂ) * (k_shift : ℂ) * I = (k_shift : ℂ) * (2 * Real.pi * I) by ring,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hw_mid_in : w_mid ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (g.α + 2 * Real.pi) (N - 2) := by
    rw [almostFlatLogRegion, Set.mem_ofPred_eq, hw_mid_re, hN2_sub']
    refine ⟨by linarith only [hlog_s4, hζ_lo], by linarith only [hlog_R₂_hi, hζ_hi],
      by nlinarith only [hw_mid_im_range.1, hm_lo, huts10, hpi3],
      by nlinarith only [hw_mid_im_range.2, hm_hi, huts10, hpi3]⟩
  -- Helper: any `w₁` in `g`'s inner `(g.α + 2π, N - 2)` turns with `exp w₁ = exp ζ` has `ball w₁ 1 ⊆ g.mg`'s region.
  have hinner_ball : ∀ w₁ : ℂ, w₁ ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (g.α + 2 * Real.pi) (N - 2) →
      Complex.exp w₁ = Complex.exp ζ →
      w₁.re = ζ.re ∧ ∀ z ∈ ball w₁ 1, z ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N := by
    intro w₁ hw₁ hexp₁
    have hre_eq : w₁.re = ζ.re := by
      have h1 : Real.exp w₁.re = Real.exp ζ.re := by
        simpa only [Complex.norm_exp] using congrArg norm hexp₁
      exact Real.exp_injective h1
    refine ⟨hre_eq, fun z hz => ?_⟩
    have hd : ‖z - w₁‖ < 1 := mem_ball_iff_norm.mp hz
    have hre := abs_lt.mp ((Complex.abs_re_le_norm (z - w₁)).trans_lt hd)
    have him := abs_lt.mp ((Complex.abs_im_le_norm (z - w₁)).trans_lt hd)
    simp only [Complex.sub_re, Complex.sub_im] at hre him
    rcases hw₁ with ⟨_, _, him1, him2⟩
    rw [hN2_sub'] at him2
    exact ⟨by linarith only [hlog_s4, hζ_lo, hre_eq, hre.1],
      by linarith only [hlog_R₂_hi, hζ_hi, hre_eq, hre.2],
      by linarith only [him1, him.1, hpi3],
      by linarith only [him2, him.2, hpi3]⟩
  have hlo_b := hinner_ball w_lo hw_lo_in hexp_lo
  have hhi_b := hinner_ball w_hi hw_hi_in hexp_hi
  have hmid_b := hinner_ball w_mid hw_mid_in hexp_mid
  -- Cartesian branches on `ball 0 R` where `R = rζ / 2`.
  set R : ℝ := rζ / 2
  have hR_pos : 0 < R := by positivity
  have hR_eq_ζ : ‖Complex.exp ζ‖ / 2 = R := by rw [Complex.norm_exp]
  have hR_eq_lo : ‖Complex.exp w_lo‖ / 2 = R := by rw [hexp_lo, hR_eq_ζ]
  have hR_eq_hi : ‖Complex.exp w_hi‖ / 2 = R := by rw [hexp_hi, hR_eq_ζ]
  have hR_eq_mid : ‖Complex.exp w_mid‖ / 2 = R := by rw [hexp_mid, hR_eq_ζ]
  -- Define `v` (from `oh.u₂` at `ζ`) and `u_lo, u_hi, u_mid` (from `g.u` at `w_lo, w_hi, w_mid`).
  let v : ℂ → ℝ := oh.u₂ ∘ logarithmicGraphBranch ζ
  let u_lo : ℂ → ℝ := g.u ∘ logarithmicGraphBranch w_lo
  let u_hi : ℂ → ℝ := g.u ∘ logarithmicGraphBranch w_hi
  let u_mid : ℂ → ℝ := g.u ∘ logarithmicGraphBranch w_mid
  -- Branch data for `v` and `u_mid`.
  have hbr_v := logarithmic_minimal_graph_cartesian_branch (u := oh.u₂) (a := ζ)
    (fun z hz => oh.mg₂.smooth z (hball_ζ z hz))
    (fun z hz => oh.mg₂.minimal z (hball_ζ z hz))
  have hbr_mid := logarithmic_minimal_graph_cartesian_branch (u := g.u) (a := w_mid)
    (fun z hz => g.mg.smooth z (hmid_b.2 z hz))
    (fun z hz => g.mg.minimal z (hmid_b.2 z hz))
  -- Define `W := √(rζ / R₂) + √(R₀ / rζ)` and `W₄ := (rζ / R₂)^{1/4} + (R₀ / rζ)^{1/4}`.
  set W : ℝ := Real.sqrt (rζ / R₂) + Real.sqrt (R₀ / rζ)
  set W₄ : ℝ := (rζ / R₂) ^ (1 / 4 : ℝ) + (R₀ / rζ) ^ (1 / 4 : ℝ)
  have hW_nn : 0 ≤ W := by positivity
  have hW_le_W₄ : W ≤ W₄ :=
    add_le_add (pstar_sqrt_le_fourth_root (by positivity) ((div_le_one hR₂_pos).mpr hrζ_le_R₂))
      (pstar_sqrt_le_fourth_root (by positivity) ((div_le_one hrζ_pos).mpr hR₀_le_rζ))
  have hsqrtW_le_W₄ : Real.sqrt W ≤ W₄ :=
    pstar_sqrt_add_sqrt_le_fourth_roots (by positivity) (by positivity)
  set A : ℝ := pstarInterleavedGapFactor N ε
  have hA_pos : 0 < A := pstarInterleavedGapFactor_pos hN1 hε0
  set w₀ : ℝ := A * W * rζ
  have hw₀_nn : 0 ≤ w₀ := by positivity
  -- Split on whether `w₀ ≤ 5376 * R`: if not, `oh.mg₂.curvature` already closes trivially!
  by_cases hw₀_small : w₀ ≤ 5376 * R
  · -- Case 1: `w₀ ≤ 5376 * R`. Apply `cm1_trapped_sheet_curvature_of_wall` with wall `u_mid`!
    -- Step 1a: `u_lo x < v x < u_hi x` for all `x ∈ ball 0 R` by `oh.disjoint_graphs` + connectedness.
    have hbr_exp_eq : ∀ {w₁ : ℂ}, Complex.exp w₁ = Complex.exp ζ → ∀ x ∈ ball (0 : ℂ) R,
        Complex.exp (logarithmicGraphBranch w₁ x) = Complex.exp (logarithmicGraphBranch ζ x) := by
      intro w₁ hw₁ x hx
      have hx₁ : x ∈ ball (0 : ℂ) (‖Complex.exp w₁‖ / 2) := by rwa [hw₁, hR_eq_ζ]
      have hxζ : x ∈ ball (0 : ℂ) (‖Complex.exp ζ‖ / 2) := by rwa [hR_eq_ζ]
      rw [(logarithmicGraphBranch_control hx₁).2.2, (logarithmicGraphBranch_control hxζ).2.2, hw₁]
    have hsep_order : ∀ {w₁ : ℂ} (hw₁ : w₁ ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (g.α + 2 * Real.pi) (N - 2))
        (hexp₁ : Complex.exp w₁ = Complex.exp ζ),
        (g.u w₁ < oh.u₂ ζ → ∀ x ∈ ball (0 : ℂ) R, g.u (logarithmicGraphBranch w₁ x) < v x) ∧
        (oh.u₂ ζ < g.u w₁ → ∀ x ∈ ball (0 : ℂ) R, v x < g.u (logarithmicGraphBranch w₁ x)) := by
      intro w₁ hw₁ hexp₁
      have hb₁ := hinner_ball w₁ hw₁ hexp₁
      have hne0 : ∀ x ∈ ball (0 : ℂ) R, v x - g.u (logarithmicGraphBranch w₁ x) ≠ 0 := by
        intro x hx h0
        have hu_eq : oh.u₂ (logarithmicGraphBranch ζ x) = g.u (logarithmicGraphBranch w₁ x) :=
          sub_eq_zero.mp h0
        have hx₁ : x ∈ ball (0 : ℂ) (‖Complex.exp w₁‖ / 2) := by rwa [hexp₁, hR_eq_ζ]
        have hxζ : x ∈ ball (0 : ℂ) (‖Complex.exp ζ‖ / 2) := by rwa [hR_eq_ζ]
        have hm₁ := hb₁.2 _ (logarithmicGraphBranch_control hx₁).1
        have hmζ := hball_ζ _ (logarithmicGraphBranch_control hxζ).1
        have hlog_eq : logarithmicGraph g.u (logarithmicGraphBranch w₁ x) =
            logarithmicGraph oh.u₂ (logarithmicGraphBranch ζ x) := by
          ext j; fin_cases j <;> simp [logarithmicGraph, hbr_exp_eq hexp₁ x hx, hu_eq]
        have hTX : g.T (Y (g.Ψ (logarithmicGraphBranch w₁ x)) - Y y) =
            g.T (Y (oh.Ψ₂ (logarithmicGraphBranch ζ x)) - Y y) := by
          rw [g.mg.graph _ hm₁, oh.mg₂.graph _ hmζ, hlog_eq]
        have hΨ_eq : g.Ψ (logarithmicGraphBranch w₁ x) = oh.Ψ₂ (logarithmicGraphBranch ζ x) :=
          hXinj (g.T.injective hTX)
        exact Set.disjoint_left.mp oh.disjoint_graphs ⟨_, hm₁, rfl⟩ ⟨_, hmζ, hΨ_eq.symm⟩
      have hcont : ContinuousOn (fun x => v x - g.u (logarithmicGraphBranch w₁ x)) (ball (0 : ℂ) R) := by
        have hbr₁ := logarithmic_minimal_graph_cartesian_branch (u := g.u) (a := w₁)
          (fun z hz => g.mg.smooth z (hb₁.2 z hz)) (fun z hz => g.mg.minimal z (hb₁.2 z hz))
        intro x hx
        have hx₁ : x ∈ ball (0 : ℂ) (‖Complex.exp w₁‖ / 2) := by rwa [hexp₁, hR_eq_ζ]
        have hxζ : x ∈ ball (0 : ℂ) (‖Complex.exp ζ‖ / 2) := by rwa [hR_eq_ζ]
        exact ((hbr_v x hxζ).1.continuousAt.sub (hbr₁ x hx₁).1.continuousAt).continuousWithinAt
      have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) R := mem_ball_self hR_pos
      have hval0 : v 0 - g.u (logarithmicGraphBranch w₁ 0) = oh.u₂ ζ - g.u w₁ := by
        simp [v, logarithmicGraphBranch_center]
      constructor
      · intro hlt x hx
        by_contra hnot; push Not at hnot
        have hnegx : v x - g.u (logarithmicGraphBranch w₁ x) < 0 :=
          lt_of_le_of_ne (sub_nonpos.mpr hnot) (hne0 x hx)
        have hpos0 : 0 < v 0 - g.u (logarithmicGraphBranch w₁ 0) := by rw [hval0]; linarith only [hlt]
        obtain ⟨c, hc, hc0⟩ := ((convex_ball (0 : ℂ) R).isPreconnected.image _ hcont).Icc_subset
          ⟨x, hx, rfl⟩ ⟨0, h0_mem, rfl⟩ ⟨hnegx.le, hpos0.le⟩
        exact hne0 c hc hc0
      · intro hgt x hx
        by_contra hnot; push Not at hnot
        have hposx : 0 < v x - g.u (logarithmicGraphBranch w₁ x) :=
          lt_of_le_of_ne (sub_nonneg.mpr hnot) (hne0 x hx).symm
        have hneg0 : v 0 - g.u (logarithmicGraphBranch w₁ 0) < 0 := by rw [hval0]; linarith only [hgt]
        obtain ⟨c, hc, hc0⟩ := ((convex_ball (0 : ℂ) R).isPreconnected.image _ hcont).Icc_subset
          ⟨0, h0_mem, rfl⟩ ⟨x, hx, rfl⟩ ⟨hneg0.le, hposx.le⟩
        exact hne0 c hc hc0
    have hlo_lt_all : ∀ x ∈ ball (0 : ℂ) R, u_lo x < v x :=
      (hsep_order hw_lo_in hexp_lo).1 hu_lo_lt
    have hhi_gt_all : ∀ x ∈ ball (0 : ℂ) R, v x < u_hi x :=
      (hsep_order hw_hi_in hexp_hi).2 hu_hi_gt
    -- Step 1b: Gap bound `|v x - u_mid x| ≤ w₀` on `ball 0 R` via Harnack transfer from `a_mid`.
    let a_mid : ℂ := ⟨ζ.re, θ_mid - Real.pi⟩
    have ha_uts : |sublinearSepSeparation g.u a_mid| ≤ 2 * Real.pi * utsPairFactor * ε * W * rζ := by
      have h := huts.2 a_mid (by simp [a_mid]; linarith only [hζ_lo])
        (by simp [a_mid]; linarith only [hζ_hi]) (by simp [a_mid])
      simpa [a_mid, W, rζ] using h
    have hgap_sheet : ∀ {w₁ : ℂ},
        w₁ ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (g.α + 2 * Real.pi) (N - 2) →
        Complex.exp w₁ = Complex.exp ζ →
        ∀ x ∈ ball (0 : ℂ) R, |g.u (logarithmicGraphBranch w₁ x) - u_mid x| ≤ w₀ := by
      intro w₁ hw₁ hexp₁ x hx
      have hexp_eq : Complex.exp w₁ = Complex.exp w_mid := hexp₁.trans hexp_mid.symm
      obtain ⟨m, hm_eq⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
      have hbr_shift : logarithmicGraphBranch w₁ x =
          logarithmicGraphBranch w_mid x + ((2 * Real.pi * (m : ℝ)) : ℂ) * I := by
        unfold logarithmicGraphBranch
        rw [hexp_eq, hm_eq]; push_cast; ring
      have hm_lt_N : m.natAbs ≤ N := by
        have him_diff : w₁.im - w_mid.im = 2 * Real.pi * (m : ℝ) := by
          have := congrArg Complex.im hm_eq; simp at this; linarith only [this]
        have h1 : |w₁.im - w_mid.im| < 2 * Real.pi * (N : ℝ) := by
          rcases hw₁ with ⟨_, _, ha1, ha2⟩
          rcases hw_mid_in with ⟨_, _, hb1, hb2⟩
          rw [hN2_sub'] at ha2 hb2
          rw [abs_lt]; constructor <;> nlinarith only [ha1, ha2, hb1, hb2, hpi]
        rw [him_diff, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at h1
        have h2 : |(m : ℝ)| < (N : ℝ) := by nlinarith only [h1, hpi]
        have h3 : (m.natAbs : ℝ) = |(m : ℝ)| := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        have h4 : (m.natAbs : ℝ) < (N : ℝ) := h3.symm ▸ h2
        exact Nat.le_of_lt (by exact_mod_cast h4)
      set B_harn : ℝ := minimalGraphSeparationHarnackConstant ^ (64 * N + 8) *
        |sublinearSepSeparation g.u a_mid|
      have hB_nn : 0 ≤ B_harn := by
        have := lt_of_lt_of_le zero_lt_one sector_harnack_constant_one_le; positivity
      have hxmid : x ∈ ball (0 : ℂ) (‖Complex.exp w_mid‖ / 2) := by rwa [hR_eq_mid]
      have hz_ctrl : ‖logarithmicGraphBranch w_mid x - w_mid‖ < 1 :=
        mem_ball_iff_norm.mp (logarithmicGraphBranch_control hxmid).1
      have hz_re := abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt hz_ctrl)
      have hz_im := abs_lt.mp ((Complex.abs_im_le_norm _).trans_lt hz_ctrl)
      simp only [Complex.sub_re, Complex.sub_im, hw_mid_re] at hz_re hz_im
      have htele := pstar_telescope_turns_bound (u := g.u) (z := logarithmicGraphBranch w_mid x)
        (m := m) (B := B_harn) fun j hj => by
        set wj : ℂ := if 0 ≤ m then logarithmicGraphBranch w_mid x + ((2 * Real.pi * (j : ℝ)) : ℂ) * I
                      else logarithmicGraphBranch w_mid x - ((2 * Real.pi * ((m.natAbs - j : ℕ) : ℝ)) : ℂ) * I
        -- Compute `wj.re` and `wj.im` bounds inside `(g.α + 2π - 1, g.α + 2π(N - 2) + 1)`.
        have hwj_re : wj.re = (logarithmicGraphBranch w_mid x).re := by
          by_cases hm0 : 0 ≤ m <;> simp [wj, hm0]
        have hwj_im_bounds : g.α + 1 < wj.im ∧ wj.im + 2 * Real.pi < g.α + 2 * Real.pi * (N : ℝ) - 1 := by
          rcases hw₁ with ⟨_, _, hw1_lo, hw1_hi⟩
          rcases hw_mid_in with ⟨_, _, hwm_lo, hwm_hi⟩
          rw [hN2_sub'] at hw1_hi hwm_hi
          have him_diff : w₁.im = w_mid.im + 2 * Real.pi * (m : ℝ) := by
            have := congrArg Complex.im hm_eq; simp at this; linarith only [this]
          by_cases hm0 : 0 ≤ m
          · have hj_le : (j : ℝ) + 1 ≤ (m : ℝ) := by
              have h1 : j + 1 ≤ m.natAbs := hj
              have h2 : (m.natAbs : ℝ) = (m : ℝ) := by
                have h2' : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg hm0
                have h2'' := congrArg (Int.cast (R := ℝ)) h2'
                rwa [Int.cast_natCast] at h2''
              have h3 : ((j + 1 : ℕ) : ℝ) ≤ (m.natAbs : ℝ) := Nat.cast_le.mpr h1
              push_cast at h3; linarith only [h2, h3]
            have hwj_im : wj.im = (logarithmicGraphBranch w_mid x).im + 2 * Real.pi * (j : ℝ) := by
              simp [wj, hm0]
            rw [hwj_im]
            have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
            constructor
            · nlinarith only [hwm_lo, hz_im.1, hj0, hpi3]
            · nlinarith only [hw1_hi, him_diff, hz_im.2, hj_le, hpi3]
          · have hmn : (m : ℝ) = -(m.natAbs : ℝ) := by
              have h1 : (m.natAbs : ℤ) = -m := by omega
              have h2 : ((m.natAbs : ℤ) : ℝ) = (-m : ℤ) := congrArg Int.cast h1
              rw [Int.cast_natCast, Int.cast_neg] at h2; linarith only [h2]
            have hj_ge1 : (1 : ℝ) ≤ ((m.natAbs - j : ℕ) : ℝ) := by
              have : 1 ≤ m.natAbs - j := by omega
              exact_mod_cast this
            have hj_le : ((m.natAbs - j : ℕ) : ℝ) ≤ (m.natAbs : ℝ) :=
              Nat.cast_le.mpr (Nat.sub_le _ _)
            have hwj_im : wj.im = (logarithmicGraphBranch w_mid x).im - 2 * Real.pi * ((m.natAbs - j : ℕ) : ℝ) := by
              simp [wj, hm0]
            rw [hwj_im]
            constructor
            · nlinarith only [hw1_lo, him_diff, hmn, hz_im.1, hj_le, hpi3]
            · nlinarith only [hwm_hi, hz_im.2, hj_ge1, hpi3]
        -- Distance `‖wj - a_mid‖ ≤ 1 + 2π N ≤ (64 N + 8) / 8`.
        have hdist_wj : ‖wj - a_mid‖ ≤ ((64 * N + 8 : ℕ) : ℝ) / 8 := by
          have hre_d : |(wj - a_mid).re| ≤ 1 := by
            simp only [Complex.sub_re, hwj_re, a_mid]
            exact abs_le.mpr ⟨hz_re.1.le, hz_re.2.le⟩
          have him_d : |(wj - a_mid).im| ≤ 2 * Real.pi * (N : ℝ) := by
            simp only [Complex.sub_im, a_mid]
            rw [abs_le]; constructor <;> nlinarith only [hwj_im_bounds.1, hwj_im_bounds.2, hm_lo, hm_hi, hpi3, huts10]
          have htri : ‖wj - a_mid‖ ≤ |(wj - a_mid).re| + |(wj - a_mid).im| :=
            Complex.norm_le_abs_re_add_abs_im (wj - a_mid)
          push_cast
          nlinarith only [htri, hre_d, him_d, hpi4]
        exact pstar_surface_harnack_sep_transfer g.mg hXinj g.injOn hN2 hε0.le hε2 hdist_wj
          (by simp [a_mid]; linarith only [hlog_s4, hζ_lo])
          (by simp [a_mid]; linarith only [hlog_R₂_hi, hζ_hi])
          (by simp [a_mid]; nlinarith only [hm_lo, huts10, hpi3])
          (by simp [a_mid]; nlinarith only [hm_hi, huts10, hpi3])
          (by rw [hwj_re]; linarith only [hlog_s4, hζ_lo, hz_re.1])
          (by rw [hwj_re]; linarith only [hlog_R₂_hi, hζ_hi, hz_re.2])
          hwj_im_bounds.1 hwj_im_bounds.2
      rw [hbr_shift]
      calc |g.u (logarithmicGraphBranch w_mid x + ((2 * Real.pi * (m : ℝ)) : ℂ) * I) - u_mid x|
          ≤ (m.natAbs : ℝ) * B_harn := htele
        _ ≤ (N : ℝ) * B_harn := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm_lt_N) hB_nn
        _ ≤ w₀ := by
            dsimp [w₀, A, pstarInterleavedGapFactor, B_harn]
            have hCH_nn : 0 ≤ minimalGraphSeparationHarnackConstant ^ (64 * N + 8) :=
              pow_nonneg (lt_of_lt_of_le zero_lt_one sector_harnack_constant_one_le).le _
            have h1 := mul_le_mul_of_nonneg_left ha_uts (mul_nonneg (Nat.cast_nonneg N) hCH_nn)
            linarith only [h1]
    have hgap_all : ∀ x ∈ ball (0 : ℂ) R, |v x - u_mid x| ≤ w₀ := by
      intro x hx
      have h1 : g.u (logarithmicGraphBranch w_lo x) < v x := hlo_lt_all x hx
      have h2 : v x < g.u (logarithmicGraphBranch w_hi x) := hhi_gt_all x hx
      have hg1 := hgap_sheet hw_lo_in hexp_lo x hx
      have hg2 := hgap_sheet hw_hi_in hexp_hi x hx
      rw [abs_le] at hg1 hg2 ⊢
      exact ⟨by linarith only [h1, hg1.1], by linarith only [h2, hg2.2]⟩
    -- Step 1c: Curvature bound `K₁` on the wall `u_mid` over `ball 0 R`.
    set K₁ : ℝ := 6 * pstarUTSConst * ε * W / rζ
    have hK₁_nn : 0 ≤ K₁ := by have := pstarUTSConst_pos; positivity
    -- Orthogonal affine map `W_map q := b₀ + g.T (Y q)` aligning `ball 0 R` with `euclideanGraph`.
    let c₀ : Fin 3 → ℝ := ![(Complex.exp ζ).re, (Complex.exp ζ).im, 0]
    let b₀ : Fin 3 → ℝ := -c₀ - g.T (Y y)
    let W_map : M → Fin 3 → ℝ := fun q => b₀ + g.T (Y q)
    have hW_emb : IsEmbedding W_map :=
      (Homeomorph.addLeft b₀).isEmbedding.comp (g.T.toHomeomorph.isEmbedding.comp d.closedEmbedding.isEmbedding)
    have hW_reg : ∀ p, RegularImmersionChart W_map (chartAt ℂ p) := by
      intro p z hz
      obtain ⟨hsm, hinj'⟩ := d.regular p z hz
      refine ⟨contDiffAt_const.add (g.T.contDiff.contDiffAt.comp z hsm), ?_⟩
      intro a b hab
      have hd : ∀ u' : ℂ, fderiv ℝ (W_map ∘ (chartAt ℂ p).symm) z u' =
          g.T (fderiv ℝ (Y ∘ (chartAt ℂ p).symm) z u') := fun u' => by
        change fderiv ℝ (fun t => b₀ + (g.T ∘ (Y ∘ (chartAt ℂ p).symm)) t) z u' = _
        rw [fderiv_const_add, g.T.comp_fderiv]; rfl
      rw [hd a, hd b] at hab; exact hinj' (g.T.injective hab)
    have hW_min : ∀ p, coordinateMeanCurvature (W_map ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p) = 0 :=
      fun p => coordinate_minimal_orthogonal_affine g.T g.mg.orthogonal b₀ (d.minimal p)
    have hW_mid_eq : ∀ x ∈ ball (0 : ℂ) R, W_map (g.Ψ (logarithmicGraphBranch w_mid x)) = euclideanGraph u_mid x := by
      intro x hx
      have hxmid : x ∈ ball (0 : ℂ) (‖Complex.exp w_mid‖ / 2) := by rwa [hR_eq_mid]
      have hgr := g.mg.graph _ (hmid_b.2 _ (logarithmicGraphBranch_control hxmid).1)
      have hbr_eq := (hbr_mid x hxmid).2.2
      have h1 : W_map (g.Ψ (logarithmicGraphBranch w_mid x)) =
          g.T (Y (g.Ψ (logarithmicGraphBranch w_mid x)) - Y y) - c₀ := by
        dsimp [W_map, b₀]; rw [map_sub]; abel
      rw [h1, hgr]
      have hc₀_eq : ![(Complex.exp w_mid).re, (Complex.exp w_mid).im, (0 : ℝ)] = c₀ := by
        dsimp [c₀]; rw [hexp_mid]
      change logarithmicGraph g.u (logarithmicGraphBranch w_mid x) - c₀ = euclideanGraph u_mid x
      change logarithmicGraph g.u (logarithmicGraphBranch w_mid x) =
        ![(Complex.exp w_mid).re, (Complex.exp w_mid).im, (0 : ℝ)] + euclideanGraph u_mid x at hbr_eq
      rw [hbr_eq, hc₀_eq]; abel
    have hW_v_eq : ∀ x ∈ ball (0 : ℂ) R, W_map (oh.Ψ₂ (logarithmicGraphBranch ζ x)) = euclideanGraph v x := by
      intro x hx
      have hxζ : x ∈ ball (0 : ℂ) (‖Complex.exp ζ‖ / 2) := by rwa [hR_eq_ζ]
      have hgr := oh.mg₂.graph _ (hball_ζ _ (logarithmicGraphBranch_control hxζ).1)
      have hbr_eq := (hbr_v x hxζ).2.2
      have h1 : W_map (oh.Ψ₂ (logarithmicGraphBranch ζ x)) =
          g.T (Y (oh.Ψ₂ (logarithmicGraphBranch ζ x)) - Y y) - c₀ := by
        dsimp [W_map, b₀]; rw [map_sub]; abel
      rw [h1, hgr]
      change logarithmicGraph oh.u₂ (logarithmicGraphBranch ζ x) - c₀ = euclideanGraph v x
      change logarithmicGraph oh.u₂ (logarithmicGraphBranch ζ x) = c₀ + euclideanGraph v x at hbr_eq
      rw [hbr_eq]; abel
    have hcurv_mid : ∀ x ∈ ball (0 : ℂ) R, chartCurvatureScale (euclideanGraph u_mid) x ≤ K₁ := by
      intro x hx
      have hxmid : x ∈ ball (0 : ℂ) (‖Complex.exp w_mid‖ / 2) := by rwa [hR_eq_mid]
      have hscale : chartCurvatureScale (euclideanGraph u_mid) x =
          surfaceCurvatureScale Y (g.Ψ (logarithmicGraphBranch w_mid x)) :=
        (embedded_actual_graph_curvature_scale hW_emb hW_reg hW_min isOpen_ball
          (fun z hz => (hbr_mid z (by rwa [hR_eq_mid])).1) hW_mid_eq hx).trans
          (pstar_surface_orth_affine_curvature_scale (pstarThinSlabSmoothMetric d)
            (pstar_thinSlab_smoothY d) (pstar_thinSlab_isometric d) d.regular d.minimal
            g.T g.mg.orthogonal b₀ _)
      rw [hscale]
      set z : ℂ := logarithmicGraphBranch w_mid x
      have hz_ctrl : ‖z - w_mid‖ < 1 := mem_ball_iff_norm.mp (logarithmicGraphBranch_control hxmid).1
      have hz_re := abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt hz_ctrl)
      have hz_im := abs_lt.mp ((Complex.abs_im_le_norm _).trans_lt hz_ctrl)
      simp only [Complex.sub_re, Complex.sub_im, hw_mid_re] at hz_re hz_im
      have hz_uts := huts.1 z (by linarith only [hζ_lo, hz_re.1]) (by linarith only [hζ_hi, hz_re.2])
        (abs_le.mpr ⟨by linarith only [hw_mid_im_range.1, hz_im.1, hpi3],
          by linarith only [hw_mid_im_range.2, hz_im.2, hpi3]⟩)
      -- Compare `exp z.re` to `rζ = exp ζ.re` (`e^{-1} ≤ exp(z.re - ζ.re) ≤ e^1 < 3`).
      have he1_le3 : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
      have hratio_hi : Real.exp z.re ≤ 3 * rζ := by
        have he : Real.exp z.re = Real.exp (z.re - ζ.re) * rζ := by
          dsimp [rζ]; rw [← Real.exp_add]; congr 1; ring
        rw [he]
        exact mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr hz_re.2.le).trans he1_le3) hrζ_pos.le
      have hratio_lo : rζ ≤ 3 * Real.exp z.re := by
        have he : rζ = Real.exp (ζ.re - z.re) * Real.exp z.re := by
          dsimp [rζ]; rw [← Real.exp_add]; congr 1; ring
        rw [he]
        exact mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr (by linarith only [hz_re.1])).trans he1_le3)
          (Real.exp_pos _).le
      have hs1 : Real.sqrt (Real.exp z.re / R₂) ≤ 2 * Real.sqrt (rζ / R₂) := by
        have h1 : Real.exp z.re / R₂ ≤ 4 * (rζ / R₂) := by
          rw [div_le_iff₀ hR₂_pos]
          have h2 : 4 * (rζ / R₂) * R₂ = 4 * rζ := by field_simp [hR₂_pos.ne']
          linarith only [hratio_hi, hrζ_pos, h2]
        calc Real.sqrt (Real.exp z.re / R₂) ≤ Real.sqrt (4 * (rζ / R₂)) := Real.sqrt_le_sqrt h1
          _ = 2 * Real.sqrt (rζ / R₂) := by rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
      have hs2 : Real.sqrt (R₀ / Real.exp z.re) ≤ 2 * Real.sqrt (R₀ / rζ) := by
        have h1 : R₀ / Real.exp z.re ≤ 4 * (R₀ / rζ) := by
          rw [div_le_iff₀ (Real.exp_pos _)]
          have h2 : 4 * (R₀ / rζ) * Real.exp z.re = R₀ * (4 * Real.exp z.re / rζ) := by ring
          rw [h2]; refine le_mul_of_one_le_right hR₀.le ?_
          rw [one_le_div hrζ_pos]; linarith only [hratio_lo, Real.exp_pos z.re]
        calc Real.sqrt (R₀ / Real.exp z.re) ≤ Real.sqrt (4 * (R₀ / rζ)) := Real.sqrt_le_sqrt h1
          _ = 2 * Real.sqrt (R₀ / rζ) := by rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
      have hinv : (Real.exp z.re)⁻¹ ≤ 3 * rζ⁻¹ := by
        rw [inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
        calc (1 : ℝ) = rζ * rζ⁻¹ := (mul_inv_cancel₀ hrζ_pos.ne').symm
          _ ≤ (3 * Real.exp z.re) * rζ⁻¹ := mul_le_mul_of_nonneg_right hratio_lo (inv_nonneg.mpr hrζ_pos.le)
          _ = 3 * rζ⁻¹ * Real.exp z.re := by ring
      have hc_nn : 0 ≤ pstarUTSConst * ε := mul_nonneg pstarUTSConst_pos.le hε0.le
      calc surfaceCurvatureScale Y (g.Ψ z)
          ≤ pstarUTSConst * ε * (Real.sqrt (Real.exp z.re / R₂) + Real.sqrt (R₀ / Real.exp z.re)) *
              (Real.exp z.re)⁻¹ := by simpa only [div_eq_mul_inv] using hz_uts
        _ ≤ pstarUTSConst * ε * (2 * W) * (3 * rζ⁻¹) := by
            apply mul_le_mul
            · exact mul_le_mul_of_nonneg_left (by dsimp [W]; linarith only [hs1, hs2]) hc_nn
            · exact hinv
            · exact inv_nonneg.mpr (Real.exp_pos _).le
            · positivity
        _ = K₁ := by dsimp [K₁]; ring
    -- Step 1d: Slopes `≤ 1 / 3` on `ball 0 R` for both `u_mid` and `v`.
    have hslope_of_mg : ∀ {Ψ' : ℂ → M} {u' : ℂ → ℝ} {ρ₁' ρ₂' α' ε' : ℝ} {N' : ℕ}
        (mg' : AlmostFlatMultigraph (fun q => Y q - Y y) (surfaceCurvatureScale Y) g.T Ψ' u' ρ₁' ρ₂' α' N' ε')
        (hε'0 : 0 ≤ ε') (hε'3 : ε' ≤ 1 / 3) {w₀ : ℂ} (hexp₀ : Complex.exp w₀ = Complex.exp ζ)
        (hball₀ : ∀ z ∈ ball w₀ 1, z ∈ almostFlatLogRegion ρ₁' ρ₂' α' N'),
        ∀ x ∈ ball (0 : ℂ) R, ‖utsMgGrad (u' ∘ logarithmicGraphBranch w₀) x‖ ≤ 1 / 3 := by
      intro Ψ' u' ρ₁' ρ₂' α' ε' N' mg' hε'0 hε'3 w₀ hexp₀ hball₀ x hx
      have hx₀ : x ∈ ball (0 : ℂ) (‖Complex.exp w₀‖ / 2) := by rwa [hexp₀, hR_eq_ζ]
      have hzx := (logarithmicGraphBranch_control hx₀).1
      rw [uts_mg_branch_slope hx₀ ((mg'.smooth _ (hball₀ _ hzx)).differentiableAt (by simp)),
        uts_mg_slope_norm]
      have hg := mg'.gradient _ (hball₀ _ hzx)
      have hgn : ‖utsMgGrad u' (logarithmicGraphBranch w₀ x)‖ ≤ ε' * Real.exp (logarithmicGraphBranch w₀ x).re := by
        have hsq : ‖utsMgGrad u' (logarithmicGraphBranch w₀ x)‖ ^ 2 ≤
            (ε' * Real.exp (logarithmicGraphBranch w₀ x).re) ^ 2 := by
          rw [uts_mg_grad_norm_sq, mul_pow, ← Real.exp_nat_mul]
          simpa [show (2 : ℕ) * (logarithmicGraphBranch w₀ x).re = 2 * (logarithmicGraphBranch w₀ x).re by ring] using hg
        exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
      calc Real.exp (-(logarithmicGraphBranch w₀ x).re) * ‖utsMgGrad u' (logarithmicGraphBranch w₀ x)‖
          ≤ Real.exp (-(logarithmicGraphBranch w₀ x).re) * (ε' * Real.exp (logarithmicGraphBranch w₀ x).re) :=
            mul_le_mul_of_nonneg_left hgn (Real.exp_pos _).le
        _ = ε' * (Real.exp (-(logarithmicGraphBranch w₀ x).re) * Real.exp (logarithmicGraphBranch w₀ x).re) := by ring
        _ = ε' := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        _ ≤ 1 / 3 := hε'3
    -- Step 1e: Apply `cm1_trapped_sheet_curvature_of_wall` at `0 ∈ ball 0 R`!
    have hcm1 := cm1_trapped_sheet_curvature_of_wall (u₁ := u_mid) (v := v) (a := 0) (R := R)
      (K₁ := K₁) (w₀ := w₀) hR_pos hK₁_nn hw₀_nn hw₀_small
      (fun x hx => (hbr_mid x (by rwa [hR_eq_mid])).1)
      (fun x hx => (hbr_v x (by rwa [hR_eq_ζ])).1)
      (fun x hx => (hbr_mid x (by rwa [hR_eq_mid])).2.1)
      (fun x hx => (hbr_v x (by rwa [hR_eq_ζ])).2.1)
      (hslope_of_mg g.mg hε0.le hε3 hexp_mid hmid_b.2)
      (hslope_of_mg oh.mg₂ (by norm_num) (by norm_num) rfl hball_ζ)
      hcurv_mid hgap_all
    have hscale_v : chartCurvatureScale (euclideanGraph v) 0 = surfaceCurvatureScale Y (oh.Ψ₂ ζ) := by
      have h1 := embedded_actual_graph_curvature_scale hW_emb hW_reg hW_min isOpen_ball
        (fun x hx => (hbr_v x (by rwa [hR_eq_ζ])).1) hW_v_eq (mem_ball_self hR_pos)
      rw [logarithmicGraphBranch_center] at h1
      exact h1.trans (pstar_surface_orth_affine_curvature_scale (pstarThinSlabSmoothMetric d)
        (pstar_thinSlab_smoothY d) (pstar_thinSlab_isometric d) d.regular d.minimal
        g.T g.mg.orthogonal b₀ _)
    rw [hscale_v] at hcm1
    have ht1 : 1792 * K₁ ≤ 10752 * pstarUTSConst * ε * W₄ / rζ := by
      have heq : 1792 * K₁ = 10752 * pstarUTSConst * ε * W / rζ := by dsimp [K₁]; ring
      rw [heq]
      have hc_nn : 0 ≤ 10752 * pstarUTSConst * ε := by have := pstarUTSConst_pos; positivity
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hW_le_W₄ hc_nn) hrζ_pos.le
    have ht2 : 870400 * Real.sqrt (w₀ / R) / R ≤ 1740800 * Real.sqrt (2 * A) * W₄ / rζ := by
      have hwR : w₀ / R = (2 * A) * W := by dsimp [w₀, R]; field_simp [hrζ_pos.ne']
      rw [hwR, Real.sqrt_mul (by positivity : 0 ≤ 2 * A)]
      have heq : 870400 * (Real.sqrt (2 * A) * Real.sqrt W) / R =
          1740800 * Real.sqrt (2 * A) * Real.sqrt W / rζ := by dsimp [R]; field_simp [hrζ_pos.ne']; ring
      rw [heq]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsqrtW_le_W₄ (by positivity)) hrζ_pos.le
    calc surfaceCurvatureScale Y (oh.Ψ₂ ζ)
        ≤ 1792 * K₁ + 870400 * Real.sqrt (w₀ / R) / R := hcm1
      _ ≤ 10752 * pstarUTSConst * ε * W₄ / rζ + 1740800 * Real.sqrt (2 * A) * W₄ / rζ :=
          add_le_add ht1 ht2
      _ = pstarInterleavedCurvConst N ε * W₄ / rζ := by
          dsimp [pstarInterleavedCurvConst]; ring
  · -- Case 2: `5376 * R < w₀`, i.e., `2688 < A * W`, so `1 < √(2 A) * W₄` and `oh.mg₂.curvature` wins trivially!
    push Not at hw₀_small
    have hbig : 1 ≤ Real.sqrt (2 * A) * W₄ := by
      have h1 : 2688 * rζ < A * W * rζ := by
        have hR2 : 5376 * R = 2688 * rζ := by dsimp [R]; ring
        linarith only [hw₀_small, hR2]
      have h2 : 1 ≤ (2 * A) * W := by
        have h3 : 2688 < A * W := lt_of_mul_lt_mul_right h1 hrζ_pos.le
        linarith only [h3]
      calc (1 : ℝ) = Real.sqrt 1 := by simp
        _ ≤ Real.sqrt ((2 * A) * W) := Real.sqrt_le_sqrt h2
        _ = Real.sqrt (2 * A) * Real.sqrt W := Real.sqrt_mul (by positivity) W
        _ ≤ Real.sqrt (2 * A) * W₄ := mul_le_mul_of_nonneg_left hsqrtW_le_W₄ (Real.sqrt_nonneg _)
    have hcurv2 := oh.mg₂.curvature ζ (hball_ζ ζ (mem_ball_self one_pos))
    have hcurv2' : surfaceCurvatureScale Y (oh.Ψ₂ ζ) ≤ (1 / 1000 : ℝ) / rζ := by
      rw [le_div_iff₀ hrζ_pos]
      have hsq2 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
      have hnn : 0 ≤ surfaceCurvatureScale Y (oh.Ψ₂ ζ) * rζ :=
        mul_nonneg (surfaceCurvatureScale_nonnegative Y _) hrζ_pos.le
      nlinarith only [hcurv2, hsq2, hnn]
    have hnum : (1 / 1000 : ℝ) ≤ pstarInterleavedCurvConst N ε * W₄ := by
      have hnn1 : 0 ≤ 10752 * pstarUTSConst * ε * W₄ := by
        have := pstarUTSConst_pos; positivity
      have hsplit : pstarInterleavedCurvConst N ε * W₄ =
          10752 * pstarUTSConst * ε * W₄ + 1740800 * (Real.sqrt (2 * A) * W₄) := by
        dsimp [pstarInterleavedCurvConst]; ring
      linarith only [hsplit, hnn1, hbig]
    exact hcurv2'.trans (div_le_div_of_nonneg_right hnum hrζ_pos.le)

/-- Companion `r^{1/4}` curvature decay on `g.Ψ`'s middle `±2π` turns with the EXACT same constant
`pstarInterleavedCurvConst N ε`, so both `γ₁` and `γ₂` share a single turning threshold! -/
theorem pstar_surface_uts_fourth_root_curvature
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀)
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₂ C₃ : ℝ}
    (g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃)
    {R₀ : ℝ} {k : ℕ}
    (hN : 2 * utsGrowthSheets + 24 ≤ (N : ℝ))
    (hs : 0 < s) (hR₀ : 0 < R₀)
    (hε0 : 0 < ε) (hε1000 : ε ≤ 1 / 1000) (htiny : ε ^ 2 * utsMgTinyConstant ≤ 1 / 2)
    (hlong : Real.log R₀ + 4 ≤ Real.log (2 ^ (k + 1) * R₀))
    (hlow : s / 4 ≤ Real.exp (-(utsGrowthSheets + 1)) * R₀)
    (hhigh : Real.exp (utsGrowthSheets + 1) * (2 ^ k * R₀) ≤ R_loc / (2 * C₂)) :
    let R₂ := 2 ^ (k + 1) * R₀
    ∀ ζ : ℂ, Real.log R₀ + 2 ≤ ζ.re → ζ.re ≤ Real.log R₂ - 2 →
      |ζ.im - pstarMidAngle g.α N| ≤ 2 * Real.pi →
      surfaceCurvatureScale Y (g.Ψ ζ) ≤
        pstarInterleavedCurvConst N ε *
          ((Real.exp ζ.re / R₂) ^ (1 / 4 : ℝ) + (R₀ / Real.exp ζ.re) ^ (1 / 4 : ℝ)) /
          Real.exp ζ.re := by
  intro R₂ ζ hζ_lo hζ_hi hζ_im
  have hR₂_pos : 0 < R₂ := by dsimp [R₂]; positivity
  have hrζ_pos : 0 < Real.exp ζ.re := Real.exp_pos _
  have hN1 : 1 ≤ N := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) := by linarith only [hN, utsGrowthSheets_gt_ten]
    exact_mod_cast h1
  have huts := pstar_surface_uts_curvature_and_sep (pstarThinSlabSmoothMetric d)
    d.closedEmbedding.isEmbedding (pstar_thinSlab_smoothY d) (pstar_thinSlab_isometric d)
    d.regular d.minimal y g.mg g.injOn hN (by positivity) hR₀ hε0 (hε1000.trans (by norm_num))
    htiny hlong hlow hhigh
  have h1 := huts.1 ζ hζ_lo hζ_hi hζ_im
  have hR₀_le : R₀ ≤ Real.exp ζ.re := by
    rw [← Real.exp_log hR₀]; exact Real.exp_le_exp.mpr (by linarith only [hζ_lo])
  have hr_le : Real.exp ζ.re ≤ R₂ := by
    rw [← Real.exp_log hR₂_pos]; exact Real.exp_le_exp.mpr (by linarith only [hζ_hi])
  have hW : Real.sqrt (Real.exp ζ.re / R₂) + Real.sqrt (R₀ / Real.exp ζ.re) ≤
      (Real.exp ζ.re / R₂) ^ (1 / 4 : ℝ) + (R₀ / Real.exp ζ.re) ^ (1 / 4 : ℝ) :=
    add_le_add (pstar_sqrt_le_fourth_root (by positivity) ((div_le_one hR₂_pos).mpr hr_le))
      (pstar_sqrt_le_fourth_root (by positivity) ((div_le_one hrζ_pos).mpr hR₀_le))
  have hc_le : pstarUTSConst * ε ≤ pstarInterleavedCurvConst N ε := by
    unfold pstarInterleavedCurvConst
    have hnn1 : 0 ≤ pstarUTSConst * ε := mul_nonneg pstarUTSConst_pos.le hε0.le
    have hnn2 : 0 ≤ 1740800 * Real.sqrt (2 * pstarInterleavedGapFactor N ε) := by positivity
    linarith only [hnn1, hnn2]
  refine h1.trans (div_le_div_of_nonneg_right ?_ hrζ_pos.le)
  exact mul_le_mul hc_le hW (by positivity) (pstarInterleavedCurvConst_pos hN1 hε0).le

end PStarSurfaceInterleaved
end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.pstar_surface_harnack_sep_transfer
#print axioms TwoAxisHelicoid.pstar_surface_interleaved_curvature_decay
#print axioms TwoAxisHelicoid.pstar_surface_uts_fourth_root_curvature
