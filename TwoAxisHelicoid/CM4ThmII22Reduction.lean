import TwoAxisHelicoid.ThinSlabPart3Interfaces
import TwoAxisHelicoid.ThinSlabConformalDisk
import TwoAxisHelicoid.ThinSlabStackingBasics
import TwoAxisHelicoid.MinimalSurfaceGenericRadii
import TwoAxisHelicoid.CM4LemmaII21
import TwoAxisHelicoid.CM2Thm04Assembly
import TwoAxisHelicoid.CM2Prop415Main
import TwoAxisHelicoid.SectorHarnackChain
import TwoAxisHelicoid.CurvatureScaleDilation

/-!
# CM IV Theorem II.2.2 reduction to CM I Theorem 0.3

Defines the clean, non-circular statement `CM1Theorem03Statement` (CM I Theorem 0.3, Annals 2004,
p. 359, on an embedded minimal disk `U ⊆ M` inside `ball (X p) R₀` with transverse boundary on
`sphere (X p) R₀`) and proves unconditionally:

* `cm4_thm_II_2_2_of_cm1_thm03 : CM1Theorem03Statement → ThinSlabThmII22Data`

using:
1. `ThinSlabConformalDisk` + `MinimalSurfaceGenericRadii` (`thin_slab_transverse_subball_closed_disk_generic`):
   conformal disk structures on both `V` and generic transverse subball disks `U_sm`, `U_big`;
2. `CM4LemmaII21` (`cm4_lemma_II_2_1_chord_arc`): scale-invariant chord-arc bound converting
   `ThinSlabPairIII11 d C₁ 8 y s` into uniform curvature control `-2 K ≤ 4 C² / r₀²` on all of `U_sm`;
3. `CM2Thm04Assembly` + `CM2Prop415Main`: initial `N_in`-valued `AlmostFlatMultigraph` over
   `(Rbar, ω₁ * Rbar)` with explicit `c_lo * r₀ ≤ Rbar ≤ c_hi * r₀`, center distance `≤ 4 Rbar`,
   and linear separation `β * Rbar ≤ |u(w + 2πi) - u w|`;
4. `CM1Theorem03Statement` (applied for `N + 2` sheets) + `SectorHarnackChain`
   (`sector_harnack_log_segment`) + radial intrinsic length integration: extends the graph to
   `(s / 2, R_loc / (2 * C₂))` inside `Σ_{y, R_loc}` with preserved inner linear separation
   `C₃ * s ≤ |u(w + 2πi) - u w|` and center distance `≤ 2 * s`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Metric Matrix Topology Filter MeasureTheory Bundle Manifold InnerProductSpace
  Function
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open scoped Matrix RealInnerProductSpace ContDiff Manifold ENNReal TwoAxisHelicoid.PlateauOperators

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-! ## 1. Statement of CM I Theorem 0.3 -/

/-- **CM I Theorem 0.3 (Colding–Minicozzi I, Annals 2004, p. 359)**:
given `N ≥ 1` and `ε > 0`, there exist `N_in ≥ N`, `d_in ≥ 1`, `ω₁ ≥ 4 * d_in`, `ε_in > 0`, and
`Ω > 1` such that on any closed embedded regular minimal surface `(M, Y)` containing a transverse
closed minimal disk `U ⊆ M` inside `ball (X p) R₀` (`p ∈ U`, `frontier U ⊆ sphere (X p) R₀`):
if `U` contains an injective `N_in`-valued `AlmostFlatMultigraph` `(T, Ψ₀, u₀, α₀)` over
`(r₀, ω₁ * r₀)` with gradient and `r |A|` at most `ε_in`, scale `2 * ω₁ * Ω * r₀ < R₀`, and
`∃ w₀ ∈ region, |u₀ w₀| ≤ 4 * r₀`, then a sub-multigraph extends inside `U` to an injective
`N`-valued `AlmostFlatMultigraph` `(T, Ψ, u, α)` over `(d_in * r₀, R₀ / Ω)` with gradient and
`r |A|` at most `ε`, agreeing with `(Ψ₀, u₀)` on the overlap `(d_in * r₀, ω₁ * r₀)`. -/
def CM1Theorem03Statement : Prop :=
  ∀ (N : ℕ) (ε : ℝ), 1 ≤ N → 0 < ε →
    ∃ (N_in : ℕ) (d_in ω₁ ε_in Ω : ℝ),
      N ≤ N_in ∧ 1 ≤ d_in ∧ 4 * d_in ≤ ω₁ ∧ 0 < ε_in ∧ 1 < Ω ∧
      ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
        [IsManifold 𝓘(ℝ,ℂ) ∞ M] (Y : M → Fin 3 → ℝ),
        IsClosedEmbedding Y →
        (∀ q, RegularImmersionChart Y (chartAt ℂ q)) →
        (∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0) →
        ∀ (U : Set M) (p : M) (R₀ r₀ : ℝ),
          IsOpen U → p ∈ U → 0 < R₀ → 0 < r₀ →
          (∃ D : closedBall (0 : ℂ) 1 ≃ₜ closure U, ∀ z, z.1 ∈ ball (0 : ℂ) 1 ↔ (D z).1 ∈ U) →
          MapsTo (coordinateToEuclidean ∘ Y) U (ball (coordinateToEuclidean (Y p)) R₀) →
          (∀ q ∈ frontier U,
            coordinateToEuclidean (Y q) ∈ sphere (coordinateToEuclidean (Y p)) R₀) →
          (∀ q : M, dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y p)) = R₀ →
            ∃ a : M, q ∈ (chartAt ℂ a).source ∧ ∃ v : ℂ,
              ⟪coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ a).symm) ((chartAt ℂ a) q) v),
                coordinateToEuclidean (Y p) - coordinateToEuclidean (Y q)⟫ ≠ 0) →
          2 * ω₁ * Ω * r₀ < R₀ →
          ∀ (T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (Ψ₀ : ℂ → M) (u₀ : ℂ → ℝ) (α₀ : ℝ),
            AlmostFlatMultigraph (fun q => Y q - Y p) (surfaceCurvatureScale Y) T Ψ₀ u₀
              r₀ (ω₁ * r₀) α₀ N_in ε_in →
            (∀ w ∈ almostFlatLogRegion r₀ (ω₁ * r₀) α₀ N_in, Ψ₀ w ∈ U) →
            InjOn Ψ₀ (almostFlatLogRegion r₀ (ω₁ * r₀) α₀ N_in) →
            (∃ w₀ ∈ almostFlatLogRegion r₀ (ω₁ * r₀) α₀ N_in, |u₀ w₀| ≤ 4 * r₀) →
            ∃ (Ψ : ℂ → M) (u : ℂ → ℝ) (α : ℝ),
              α₀ ≤ α ∧ α + 2 * Real.pi * (N : ℝ) ≤ α₀ + 2 * Real.pi * (N_in : ℝ) ∧
              AlmostFlatMultigraph (fun q => Y q - Y p) (surfaceCurvatureScale Y) T Ψ u
                (d_in * r₀) (R₀ / Ω) α N ε ∧
              (∀ w ∈ almostFlatLogRegion (d_in * r₀) (R₀ / Ω) α N, Ψ w ∈ U) ∧
              InjOn Ψ (almostFlatLogRegion (d_in * r₀) (R₀ / Ω) α N) ∧
              (∀ w ∈ almostFlatLogRegion (d_in * r₀) (ω₁ * r₀) α N, Ψ w = Ψ₀ w ∧ u w = u₀ w)

/-! ## 2. Translated subball disk and intrinsic distance helpers -/

/-- Translation by `- Y y` leaves `surfaceCurvatureScale` unchanged. -/
private theorem cm4ThmII22_curvatureScale_sub {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (y q : M) :
    surfaceCurvatureScale (fun m => Y m - Y y) q = surfaceCurvatureScale Y q := by
  have hfun : (fun m => Y m - Y y) = (fun m => (1 : ℝ) • (Y m - Y y)) := by
    funext m; simp
  have hq : (chartAt ℂ q) q ∈ (chartAt ℂ q).target :=
    (chartAt ℂ q).map_source (mem_chart_source ℂ q)
  have h := minimal_chart_curvature_scale_positive_dilation (regular q) hq (minimal q)
    zero_lt_one (Y y)
  simpa [surfaceCurvatureScale, hfun] using h

/-- Package a transverse subball component `U ⊆ V` centered at `Y y` of radius `R_sm` as a
`ThinSlabVerticalDisk` for the translated immersion `fun q => Y q - Y y`. -/
private theorem cm4ThmII22_subdisk_vertical {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀) (y : M) {U : Set M} {R_sm : ℝ}
    (hR_pos : 0 < R_sm) (hU_open : IsOpen U)
    (hU_maps : MapsTo (coordinateToEuclidean ∘ Y) U (ball (coordinateToEuclidean (Y y)) R_sm))
    (hU_fr : ∀ q ∈ frontier U, coordinateToEuclidean (Y q) ∈ sphere (coordinateToEuclidean (Y y)) R_sm)
    (hU_trans : ∀ q : M, dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) = R_sm →
      ∃ a : M, q ∈ (chartAt ℂ a).source ∧ ∃ v : ℂ,
        ⟪coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ a).symm) ((chartAt ℂ a) q) v),
          coordinateToEuclidean (Y y) - coordinateToEuclidean (Y q)⟫ ≠ 0)
    (hU_disk : ∃ D : closedBall (0 : ℂ) 1 ≃ₜ closure U, ∀ z, z.1 ∈ ball (0 : ℂ) 1 ↔ (D z).1 ∈ U) :
    ThinSlabVerticalDisk M (fun q => Y q - Y y) U (R_sm / 2) 2 := by
  have hfun : (fun q => Y q - Y y) = (fun q => (1 : ℝ) • (Y q - Y y)) := by funext q; simp
  have h2R : 2 * (R_sm / 2) = R_sm := by ring
  have hXsub : ∀ q : M, coordinateToEuclidean (Y q - Y y) =
      coordinateToEuclidean (Y q) - coordinateToEuclidean (Y y) := fun q => map_sub _ _ _
  refine
    { r_pos := half_pos hR_pos
      β₀_pos := by norm_num
      closedEmbedding := (Homeomorph.subRight (Y y)).isClosedEmbedding.comp d.closedEmbedding
      regular := fun p => by
        rw [hfun]; exact regular_chart_positive_dilation (d.regular p) zero_lt_one (Y y)
      minimal := fun p => by
        have hcomp : (fun q => Y q - Y y) ∘ (chartAt ℂ p).symm =
            fun w => (1 : ℝ) • ((Y ∘ (chartAt ℂ p).symm) w - Y y) := by funext w; simp
        rw [hcomp]
        exact coordinate_minimal_dilation_translation one_ne_zero (Y y) (d.minimal p)
      openV := hU_open
      mapsTo := fun q hq => by
        rw [mem_ball_zero_iff, h2R]
        change ‖coordinateToEuclidean (Y q - Y y)‖ < R_sm
        rw [hXsub q, ← dist_eq_norm]
        exact mem_ball.mp (hU_maps hq)
      frontierOnSphere := fun q hq => by
        rw [mem_sphere_zero_iff_norm, h2R]
        change ‖coordinateToEuclidean (Y q - Y y)‖ = R_sm
        rw [hXsub q, ← dist_eq_norm]
        exact mem_sphere.mp (hU_fr q hq)
      transverse := fun q hq => by
        have hdist : dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) = R_sm :=
          mem_sphere.mp (hU_fr q hq)
        obtain ⟨a, hqa, v, hv⟩ := hU_trans q hdist
        refine ⟨a, hqa, v, ?_⟩
        have hfd : fderiv ℝ ((fun m => Y m - Y y) ∘ (chartAt ℂ a).symm) ((chartAt ℂ a) q) =
            fderiv ℝ (Y ∘ (chartAt ℂ a).symm) ((chartAt ℂ a) q) := by
          have hdiff : DifferentiableAt ℝ (Y ∘ (chartAt ℂ a).symm) ((chartAt ℂ a) q) :=
            ((d.regular a _ ((chartAt ℂ a).map_source hqa)).1.differentiableAt (by simp))
          exact (hdiff.hasFDerivAt.sub_const (Y y)).fderiv
        rw [hfd]
        change ⟪coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ a).symm) ((chartAt ℂ a) q) v),
          -coordinateToEuclidean (Y q - Y y)⟫ ≠ 0
        rw [hXsub q, neg_sub]
        exact hv
      closedDisk := hU_disk
      slab := fun q hq => by
        rw [h2R]
        have hdist : dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) ≤ R_sm := by
          by_cases hqU : q ∈ U
          · exact (mem_ball.mp (hU_maps hqU)).le
          · exact (mem_sphere.mp (hU_fr q ⟨hq, by rw [hU_open.interior_eq]; exact hqU⟩)).le
        have hle : |(Y q - Y y) 2| ≤ ‖coordinateToEuclidean (Y q - Y y)‖ := by
          have h1 := PiLp.norm_apply_le (coordinateToEuclidean (Y q - Y y)) (2 : Fin 3)
          simpa [Real.norm_eq_abs] using h1
        rw [hXsub q, ← dist_eq_norm] at hle
        linarith only [hle, hdist, hR_pos] }

/-- Openness of `almostFlatLogRegion`. -/
private theorem cm4ThmII22_isOpen_almostFlatLogRegion (ρ₁ ρ₂ α : ℝ) (N : ℕ) :
    IsOpen (almostFlatLogRegion ρ₁ ρ₂ α N) := by
  have h1 : IsOpen {w : ℂ | Real.log ρ₁ < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2 : IsOpen {w : ℂ | w.re < Real.log ρ₂} := isOpen_lt Complex.continuous_re continuous_const
  have h3 : IsOpen {w : ℂ | α < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have h4 : IsOpen {w : ℂ | w.im < α + 2 * Real.pi * (N : ℝ)} :=
    isOpen_lt Complex.continuous_im continuous_const
  exact h1.inter (h2.inter (h3.inter h4))

/-- Smoothness of `logarithmicGraph u` at `w` from smoothness of `u`. -/
private theorem cm4ThmII22_contDiffAt_logarithmicGraph {u : ℂ → ℝ} {w : ℂ}
    (hu : ContDiffAt ℝ ∞ u w) : ContDiffAt ℝ ∞ (logarithmicGraph u) w := by
  rw [contDiffAt_pi]
  intro i; fin_cases i
  · exact Complex.reCLM.contDiff.contDiffAt.comp w
      ((Complex.contDiff_exp (𝕜 := ℂ) (n := ∞)).contDiffAt.restrict_scalars ℝ)
  · exact Complex.imCLM.contDiff.contDiffAt.comp w
      ((Complex.contDiff_exp (𝕜 := ℂ) (n := ∞)).contDiffAt.restrict_scalars ℝ)
  · exact hu

/-- Convex combination preserves strict lower bounds. -/
private theorem cm4ThmII22_convex_lt_left {a x y s t : ℝ} (hx : a < x) (hy : a < y)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) : a < s * x + t * y := by
  rcases eq_or_lt_of_le hs with rfl | hs'
  · have ht1 : t = 1 := by linarith
    rw [ht1, zero_mul, one_mul, zero_add]; exact hy
  · calc a = s * a + t * a := by rw [← add_mul, hst, one_mul]
      _ < s * x + t * y :=
          add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx hs')
            (mul_le_mul_of_nonneg_left hy.le ht)

/-- Convex combination preserves strict upper bounds. -/
private theorem cm4ThmII22_convex_lt_right {b x y s t : ℝ} (hx : x < b) (hy : y < b)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) : s * x + t * y < b := by
  rcases eq_or_lt_of_le hs with rfl | hs'
  · have ht1 : t = 1 := by linarith
    rw [ht1, zero_mul, one_mul, zero_add]; exact hy
  · calc s * x + t * y < s * b + t * b :=
          add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx hs')
            (mul_le_mul_of_nonneg_left hy.le ht)
      _ = b := by rw [← add_mul, hst, one_mul]

/-- For any smooth manifold `P` mapped smoothly into `M` via `ι` with pullback metric `gP` for
`fun u => Y (ι u) - Y y`, the ambient intrinsic distance `thinSlabIntrinsicEDist d (ι p) (ι q)`
is at most `riemannianEDistOf gP p q` (no radius bound required). -/
private theorem cm4ThmII22_edist_le_of_subdisk {M P : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    [TopologicalSpace P] [ChartedSpace ℂ P] [IsManifold 𝓘(ℝ,ℂ) ∞ P]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀) (y : M)
    (gP : SmoothRiemannianMetric 𝓘(ℝ,ℂ) P) (ι : P → M)
    (hSmoothP : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ (fun v : P => Y (ι v) - Y y))
    (hIsoP : ∀ (q : P) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ fun u : P => Y (ι u) - Y y) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ fun u : P => Y (ι u) - Y y) q w⟫ =
        gP.inner q v w)
    (p q : P) :
    thinSlabIntrinsicEDist d (ι p) (ι q) ≤ riemannianEDistOf gP p q := by
  let X : M → SurfaceEuclideanSpace := coordinateToEuclidean ∘ Y
  let X_sm : P → SurfaceEuclideanSpace := coordinateToEuclidean ∘ fun u => Y (ι u) - Y y
  have hXsmInf : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) ∞ X := thinSlabDiskEuclideanSmoothInf d
  have hX_sm_Inf : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) ∞ X_sm :=
    coordinateToEuclidean.contDiff.contMDiff.comp hSmoothP
  have hXimmMF : ∀ a : M, Function.Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) X a) :=
    thinSlab_mfderiv_injective_of_regular (thinSlabDiskEuclideanSmooth d) d.regular
  let gM : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M :=
    (euclideanMetric (E := SurfaceEuclideanSpace)).pullback X hXsmInf hXimmMF
  have hYιSmooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ (Y ∘ ι) := by
    have hadd : (Y ∘ ι) = (fun x : Fin 3 → ℝ => x + Y y) ∘ (fun v : P => Y (ι v) - Y y) := by
      funext v; simp
    rw [hadd]
    exact (contDiff_id.add contDiff_const).contMDiff.comp hSmoothP
  have hιSmooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ ι := by
    intro a
    have hcont : ContinuousAt ι a :=
      d.closedEmbedding.isEmbedding.isInducing.continuousAt_iff.mpr (hYιSmooth a).continuousAt
    rw [contMDiffAt_iff]
    refine ⟨hcont, ?_⟩
    have hYchart : ContDiffAt ℝ ∞ ((Y ∘ ι) ∘ (chartAt ℂ a).symm) ((chartAt ℂ a) a) := by
      have h1 := (contMDiffAt_iff.mp (hYιSmooth a)).2
      simpa [writtenInExtChartAt, extChartAt, modelWithCornersSelf_coe, Function.comp_assoc] using
        h1.contDiffAt (by simp [range_id])
    have hchart : ContDiffAt ℝ ∞ (chartAt ℂ (ι a) ∘ (ι ∘ (chartAt ℂ a).symm)) ((chartAt ℂ a) a) := by
      have heq : (ι ∘ (chartAt ℂ a).symm) ((chartAt ℂ a) a) = ι a :=
        congrArg ι ((chartAt ℂ a).left_inv (mem_chart_source ℂ a))
      have hsrc : (ι ∘ (chartAt ℂ a).symm) ((chartAt ℂ a) a) ∈ (chartAt ℂ (ι a)).source := by
        rw [heq]; exact mem_chart_source ℂ (ι a)
      exact embedded_surface_parameter_chart_smooth d.closedEmbedding.isEmbedding
        (d.regular (ι a)) hsrc hYchart
    simpa [writtenInExtChartAt, extChartAt, modelWithCornersSelf_coe, Function.comp_assoc] using
      hchart.contDiffWithinAt
  change riemannianEDistOf gM (ι p) (ι q) ≤ riemannianEDistOf gP p q
  refine le_of_forall_gt fun b hb => ?_
  let _ : RiemannianBundle (TangentSpace 𝓘(ℝ,ℂ) : P → Type _) := ⟨gP.toRiemannianMetric⟩
  obtain ⟨γ, hγ0, hγ1, hγC1, hpathLen⟩ := exists_lt_of_riemannianEDist_lt hb
  rw [← riemannianCurveELength_eq_pathELength gP] at hpathLen
  let γM : ℝ → M := ι ∘ γ
  have hγM_C1 : ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) 1 γM (Icc 0 1) :=
    (hιSmooth.of_le (by simp)).comp_contMDiffOn hγC1
  have hlen_eq : riemannianCurveELength gM γM 0 1 = riemannianCurveELength gP γ 0 1 := by
    unfold riemannianCurveELength
    rw [← restrict_Ioo_eq_restrict_Icc]
    refine MeasureTheory.lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hmem : Icc (0 : ℝ) 1 ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have hγt : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ t :=
      (hγC1 t ⟨ht.1.le, ht.2.le⟩).contMDiffAt hmem |>.mdifferentiableAt one_ne_zero
    have hγMt : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γM t :=
      (hγM_C1 t ⟨ht.1.le, ht.2.le⟩).contMDiffAt hmem |>.mdifferentiableAt one_ne_zero
    have h1 : mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) X (γM t)
        (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γM t 1) =
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) X_sm (γ t)
          (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ t 1) := by
      have hc1 := mfderiv_comp t ((hXsmInf (γM t)).mdifferentiableAt (by simp)) hγMt
      have hc2 := mfderiv_comp t ((hX_sm_Inf (γ t)).mdifferentiableAt (by simp)) hγt
      have hfun : (X_sm ∘ γ : ℝ → SurfaceEuclideanSpace) =
          fun s => (X ∘ γM) s - coordinateToEuclidean (Y y) := by
        funext s; change coordinateToEuclidean (Y (ι (γ s)) - Y y) = _; exact map_sub _ _ _
      have hfd1 : DifferentiableAt ℝ (X ∘ γM) t :=
        (((hXsmInf (γM t)).mdifferentiableAt (by simp)).comp t hγMt).differentiableAt
      have hmfEq : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,SurfaceEuclideanSpace) (X_sm ∘ γ) t =
          mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,SurfaceEuclideanSpace) (X ∘ γM) t := by
        rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv, hfun]
        exact (hfd1.hasFDerivAt.sub_const _).fderiv
      have hL := congrArg (fun L => L (1 : ℝ)) hc1
      have hR := congrArg (fun L => L (1 : ℝ)) hc2
      rw [hmfEq] at hR
      exact hL.symm.trans hR
    unfold riemannianCurveSpeed
    congr 2
    rw [← hIsoP (γ t)]
    exact congrArg (fun w : SurfaceEuclideanSpace => ⟪w, w⟫) h1
  have hle : riemannianEDistOf gM (ι p) (ι q) ≤ riemannianCurveELength gM γM 0 1 := by
    rw [riemannianCurveELength_eq_pathELength gM]
    let _ : RiemannianBundle (TangentSpace 𝓘(ℝ,ℂ) : M → Type _) := ⟨gM.toRiemannianMetric⟩
    exact Manifold.riemannianEDist_le_pathELength hγM_C1 (congrArg ι hγ0)
      (congrArg ι hγ1) zero_le_one
  exact hle.trans_lt (hlen_eq ▸ hpathLen)

/-- Radial intrinsic distance bound along an `AlmostFlatMultigraph`: for `ρ₁ < r₁ ≤ r₂ < ρ₂`,
`α < θ₀ < α + 2π N`, and `ε ≤ 1 / 1000`, the radial curve `r ↦ Ψ (log r + θ₀ * I)` has length
at most `(1001 / 1000) * (r₂ - r₁)`. -/
private theorem cm4ThmII22_radial_edist_le {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀) (y : M)
    {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} {Ψ : ℂ → M} {u : ℂ → ℝ}
    {ρ₁ ρ₂ α : ℝ} {N : ℕ} {ε : ℝ} (hρ₁ : 0 < ρ₁) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 1000)
    (mg : AlmostFlatMultigraph (fun q => Y q - Y y) (surfaceCurvatureScale Y) T Ψ u ρ₁ ρ₂ α N ε)
    {r₁ r₂ θ₀ : ℝ} (hr₁ : ρ₁ < r₁) (hr₁₂ : r₁ ≤ r₂) (hr₂ : r₂ < ρ₂)
    (hθlo : α < θ₀) (hθhi : θ₀ < α + 2 * Real.pi * (N : ℝ)) :
    thinSlabIntrinsicEDist d
        (Ψ ((Real.log r₁ : ℂ) + (θ₀ : ℂ) * I))
        (Ψ ((Real.log r₂ : ℂ) + (θ₀ : ℂ) * I)) ≤
      ENNReal.ofReal ((1001 / 1000 : ℝ) * (r₂ - r₁)) := by
  let X : M → SurfaceEuclideanSpace := coordinateToEuclidean ∘ Y
  have hXsmInf : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) ∞ X := thinSlabDiskEuclideanSmoothInf d
  have hXimmMF : ∀ a : M, Function.Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) X a) :=
    thinSlab_mfderiv_injective_of_regular (thinSlabDiskEuclideanSmooth d) d.regular
  let gM : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M :=
    (euclideanMetric (E := SurfaceEuclideanSpace)).pullback X hXsmInf hXimmMF
  change riemannianEDistOf gM _ _ ≤ _
  let R := almostFlatLogRegion ρ₁ ρ₂ α N
  have hRopen : IsOpen R := cm4ThmII22_isOpen_almostFlatLogRegion ρ₁ ρ₂ α N
  let seg : ℝ → ℂ := fun t => (Real.log t : ℂ) + (θ₀ : ℂ) * I
  let γ : ℝ → M := fun t => Ψ (seg t)
  have hr₁pos : 0 < r₁ := lt_trans hρ₁ hr₁
  have hsegIn : ∀ t ∈ Icc r₁ r₂, seg t ∈ R := fun t ht => by
    have htpos : 0 < t := lt_of_lt_of_le hr₁pos ht.1
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [seg, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
      exact Real.log_lt_log hρ₁ (lt_of_lt_of_le hr₁ ht.1)
    · simp only [seg, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
      exact Real.log_lt_log htpos (lt_of_le_of_lt ht.2 hr₂)
    · simp only [seg, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
      exact hθlo
    · simp only [seg, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
      exact hθhi
  have hsegSmooth : ∀ t ∈ Icc r₁ r₂, ContDiffAt ℝ ∞ seg t := fun t ht => by
    have htne : t ≠ 0 := (lt_of_lt_of_le hr₁pos ht.1).ne'
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp t (Real.contDiffAt_log.mpr htne)).add
      contDiffAt_const
  have hsegFDeriv : ∀ t ∈ Icc r₁ r₂,
      HasFDerivAt seg ((ContinuousLinearMap.id ℝ ℝ).smulRight ((t⁻¹ : ℝ) : ℂ)) t := fun t ht => by
    have htne : t ≠ 0 := (lt_of_lt_of_le hr₁pos ht.1).ne'
    have h1 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log htne
    have h2 : HasFDerivAt (fun x : ℝ => (Real.log x : ℂ))
        (Complex.ofRealCLM.comp (ContinuousLinearMap.toSpanSingleton ℝ t⁻¹)) t :=
      Complex.ofRealCLM.hasFDerivAt.comp t h1.hasFDerivAt
    have h3 : HasFDerivAt seg (Complex.ofRealCLM.comp (ContinuousLinearMap.toSpanSingleton ℝ t⁻¹)) t := by
      simpa [seg] using h2.add_const ((θ₀ : ℂ) * I)
    convert h3 using 1
    ext
    simp [mul_comm]
  have hYsegEq : ∀ t ∈ Icc r₁ r₂,
      (Y ∘ γ) =ᶠ[𝓝 t] (fun s => T.symm (logarithmicGraph u (seg s)) + Y y) := fun t ht => by
    filter_upwards [((hsegSmooth t ht).continuousAt).eventually (hRopen.mem_nhds (hsegIn t ht))] with s hs
    change Y (Ψ (seg s)) = T.symm (logarithmicGraph u (seg s)) + Y y
    have hgr := mg.graph (seg s) hs
    have hsub : Y (Ψ (seg s)) - Y y = T.symm (logarithmicGraph u (seg s)) := by
      rw [← hgr, ContinuousLinearEquiv.symm_apply_apply]
    rw [← hsub]
    abel
  have hYsegSmooth : ∀ t ∈ Icc r₁ r₂, ContDiffAt ℝ ∞ (Y ∘ γ) t := fun t ht =>
    ((T.symm.contDiff.contDiffAt.comp _
      ((cm4ThmII22_contDiffAt_logarithmicGraph (mg.smooth (seg t) (hsegIn t ht))).comp t
        (hsegSmooth t ht))).add contDiffAt_const).congr_of_eventuallyEq (hYsegEq t ht)
  have hγSmoothAt : ∀ t ∈ Icc r₁ r₂, ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) ∞ γ t := fun t ht => by
    have hcont : ContinuousAt γ t :=
      d.closedEmbedding.isEmbedding.isInducing.continuousAt_iff.mpr (hYsegSmooth t ht).continuousAt
    have hchart : ContDiffAt ℝ ∞ (chartAt ℂ (γ t) ∘ γ) t :=
      embedded_surface_parameter_chart_smooth d.closedEmbedding.isEmbedding (d.regular (γ t))
        (mem_chart_source ℂ (γ t)) (hYsegSmooth t ht)
    rw [contMDiffAt_iff]
    exact ⟨hcont, by simpa only [mfld_simps] using hchart.contDiffWithinAt⟩
  have hγC1 : ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) 1 γ (Icc r₁ r₂) := fun t ht =>
    ((hγSmoothAt t ht).of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contMDiffWithinAt
  have hspeed : ∀ t ∈ Icc r₁ r₂, riemannianCurveSpeed gM γ t ≤ 1001 / 1000 := by
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le hr₁pos ht.1
    have hchain := mfderiv_comp t (hXsmInf.mdifferentiable (by simp) (γ t))
      ((hγSmoothAt t ht).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at hchain
    have hval : fderiv ℝ (X ∘ γ) t 1 =
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) X (γ t)
          (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ t (1 : TangentSpace 𝓘(ℝ,ℝ) t)) :=
      congrArg (fun L : ℝ →L[ℝ] SurfaceEuclideanSpace => L 1) hchain
    unfold riemannianCurveSpeed
    have hinner :
        @inner ℝ SurfaceEuclideanSpace _
          (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) X (γ t)
            (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ t (1 : TangentSpace 𝓘(ℝ,ℝ) t)))
          (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) X (γ t)
            (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ t (1 : TangentSpace 𝓘(ℝ,ℝ) t))) =
        ‖fderiv ℝ (X ∘ γ) t 1‖ ^ 2 := by
      rw [← hval, real_inner_self_eq_norm_sq]
    change Real.sqrt
      (@inner ℝ SurfaceEuclideanSpace _
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) X (γ t)
          (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ t (1 : TangentSpace 𝓘(ℝ,ℝ) t)))
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) X (γ t)
          (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ t (1 : TangentSpace 𝓘(ℝ,ℝ) t)))) ≤ _
    rw [hinner, Real.sqrt_sq (norm_nonneg _)]
    have hdY : fderiv ℝ (Y ∘ γ) t 1 =
        T.symm (fderiv ℝ (logarithmicGraph u) (seg t) ((t⁻¹ : ℝ) : ℂ)) := by
      have hlogDiff : DifferentiableAt ℝ (logarithmicGraph u) (seg t) :=
        (cm4ThmII22_contDiffAt_logarithmicGraph (mg.smooth (seg t) (hsegIn t ht))).differentiableAt (by simp)
      have hcomp : HasFDerivAt (fun s => T.symm (logarithmicGraph u (seg s)) + Y y)
          ((T.symm.toContinuousLinearMap.comp (fderiv ℝ (logarithmicGraph u) (seg t))).comp
            ((ContinuousLinearMap.id ℝ ℝ).smulRight ((t⁻¹ : ℝ) : ℂ))) t :=
        ((T.symm.hasFDerivAt.comp (seg t) hlogDiff.hasFDerivAt).comp t (hsegFDeriv t ht)).add_const (Y y)
      rw [(hYsegEq t ht).fderiv_eq, hcomp.fderiv]
      simp
    have hdX : fderiv ℝ (X ∘ γ) t 1 = coordinateToEuclidean (fderiv ℝ (Y ∘ γ) t 1) := by
      have h1 := coordinateToEuclidean.hasFDerivAt.comp t
        ((hYsegSmooth t ht).differentiableAt (by simp)).hasFDerivAt
      exact congrArg (fun L => L (1 : ℝ)) h1.fderiv
    have hnormEq : ‖fderiv ℝ (X ∘ γ) t 1‖ =
        ‖coordinateToEuclidean (fderiv ℝ (logarithmicGraph u) (seg t) ((t⁻¹ : ℝ) : ℂ))‖ := by
      rw [hdX, hdY]
      set v := fderiv ℝ (logarithmicGraph u) (seg t) ((t⁻¹ : ℝ) : ℂ)
      have hsq : ‖coordinateToEuclidean (T.symm v)‖ ^ 2 = ‖coordinateToEuclidean v‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
          coordinateToEuclidean_apply, coordinateToEuclidean_apply,
          EuclideanSpace.inner_toLp_toLp, EuclideanSpace.inner_toLp_toLp, star_trivial, star_trivial]
        simpa only [ContinuousLinearEquiv.apply_symm_apply] using
          (mg.orthogonal (T.symm v) (T.symm v)).symm
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    rw [hnormEq]
    have hsm : ((t⁻¹ : ℝ) : ℂ) = t⁻¹ • (1 : ℂ) := by simp [Complex.real_smul]
    rw [hsm, map_smul, map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr htpos.le)]
    have hsq : ‖coordinateToEuclidean (fderiv ℝ (logarithmicGraph u) (seg t) 1)‖ ^ 2 =
        t ^ 2 + fderiv ℝ u (seg t) 1 ^ 2 := by
      have hlog1 : fderiv ℝ (logarithmicGraph u) (seg t) 1 =
          ![(Complex.exp (seg t)).re, (Complex.exp (seg t)).im, fderiv ℝ u (seg t) 1] := by
        have huDiff : DifferentiableAt ℝ u (seg t) :=
          (mg.smooth (seg t) (hsegIn t ht)).differentiableAt (by simp)
        have hexpR : HasFDerivAt Complex.exp
            ((ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp (seg t))).restrictScalars ℝ) (seg t) :=
          (Complex.hasDerivAt_exp (seg t)).hasFDerivAt.restrictScalars ℝ
        have hre : HasFDerivAt (fun w : ℂ => (Complex.exp w).re)
            (Complex.reCLM.comp ((ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp (seg t))).restrictScalars ℝ)) (seg t) :=
          HasFDerivAt.comp (seg t) Complex.reCLM.hasFDerivAt hexpR
        have him : HasFDerivAt (fun w : ℂ => (Complex.exp w).im)
            (Complex.imCLM.comp ((ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp (seg t))).restrictScalars ℝ)) (seg t) :=
          HasFDerivAt.comp (seg t) Complex.imCLM.hasFDerivAt hexpR
        have hpi : HasFDerivAt (logarithmicGraph u)
            (ContinuousLinearMap.pi ![
              Complex.reCLM.comp ((ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp (seg t))).restrictScalars ℝ),
              Complex.imCLM.comp ((ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp (seg t))).restrictScalars ℝ),
              fderiv ℝ u (seg t)]) (seg t) := by
          rw [hasFDerivAt_pi]
          intro i; fin_cases i
          · exact hre
          · exact him
          · exact huDiff.hasFDerivAt
        rw [hpi.fderiv]
        ext i; fin_cases i <;> simp
      have h1 : ⟪coordinateToEuclidean (fderiv ℝ (logarithmicGraph u) (seg t) 1),
          coordinateToEuclidean (fderiv ℝ (logarithmicGraph u) (seg t) 1)⟫ =
          ‖coordinateToEuclidean (fderiv ℝ (logarithmicGraph u) (seg t) 1)‖ ^ 2 :=
        real_inner_self_eq_norm_sq _
      rw [← h1, coordinateToEuclidean_apply, EuclideanSpace.inner_toLp_toLp, star_trivial, hlog1]
      simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      have hre_seg : (seg t).re = Real.log t := by
        simp [seg, Complex.add_re, Complex.mul_re]
      have hre : (Complex.exp (seg t)).re = t * Real.cos (seg t).im := by
        rw [Complex.exp_re, hre_seg, Real.exp_log htpos]
      have him : (Complex.exp (seg t)).im = t * Real.sin (seg t).im := by
        rw [Complex.exp_im, hre_seg, Real.exp_log htpos]
      rw [hre, him]
      have hcs := Real.cos_sq_add_sin_sq (seg t).im
      nlinarith only [hcs]
    have hgrad : fderiv ℝ u (seg t) 1 ^ 2 ≤ ε ^ 2 * t ^ 2 := by
      have hg := mg.gradient (seg t) (hsegIn t ht)
      have hre_seg : (seg t).re = Real.log t := by simp [seg, Complex.add_re, Complex.mul_re]
      have hexp2 : Real.exp (2 * (seg t).re) = t ^ 2 := by
        rw [hre_seg, show 2 * Real.log t = Real.log (t ^ 2) by rw [Real.log_pow]; ring,
          Real.exp_log (sq_pos_of_pos htpos)]
      rw [hexp2] at hg
      linarith only [hg, sq_nonneg (fderiv ℝ u (seg t) I)]
    have hsq_le : ‖coordinateToEuclidean (fderiv ℝ (logarithmicGraph u) (seg t) 1)‖ ^ 2 ≤
        ((1001 / 1000 : ℝ) * t) ^ 2 := by
      rw [hsq]
      have hεsq : ε ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 := pow_le_pow_left₀ hε0 hε 2
      have hmul := mul_le_mul_of_nonneg_right hεsq (sq_nonneg t)
      nlinarith only [hgrad, hmul, sq_nonneg t]
    have hnorm_le : ‖coordinateToEuclidean (fderiv ℝ (logarithmicGraph u) (seg t) 1)‖ ≤
        (1001 / 1000 : ℝ) * t :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq_le
    calc t⁻¹ * ‖coordinateToEuclidean (fderiv ℝ (logarithmicGraph u) (seg t) 1)‖
        ≤ t⁻¹ * ((1001 / 1000 : ℝ) * t) := mul_le_mul_of_nonneg_left hnorm_le (inv_nonneg.mpr htpos.le)
      _ = 1001 / 1000 := by field_simp [htpos.ne']
  have hlen : riemannianCurveELength gM γ r₁ r₂ ≤ ENNReal.ofReal ((1001 / 1000 : ℝ) * (r₂ - r₁)) := by
    unfold riemannianCurveELength
    calc ∫⁻ t in Icc r₁ r₂, ENNReal.ofReal (riemannianCurveSpeed gM γ t)
        ≤ ∫⁻ _t in Icc r₁ r₂, ENNReal.ofReal (1001 / 1000 : ℝ) :=
          MeasureTheory.setLIntegral_mono' measurableSet_Icc
            fun t ht => ENNReal.ofReal_le_ofReal (hspeed t ht)
      _ = ENNReal.ofReal (1001 / 1000 : ℝ) * volume (Icc r₁ r₂) :=
          MeasureTheory.setLIntegral_const (Icc r₁ r₂) _
      _ = ENNReal.ofReal ((1001 / 1000 : ℝ) * (r₂ - r₁)) := by
          rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1001 / 1000)]
  have hdist : riemannianEDistOf gM (γ r₁) (γ r₂) ≤ riemannianCurveELength gM γ r₁ r₂ := by
    rw [riemannianCurveELength_eq_pathELength gM]
    let _ : RiemannianBundle (TangentSpace 𝓘(ℝ,ℂ) : M → Type _) := ⟨gM.toRiemannianMetric⟩
    exact Manifold.riemannianEDist_le_pathELength hγC1 rfl rfl hr₁₂
  exact hdist.trans hlen

/-! ## 3. Log-polar Harnack propagation of inner linear separation -/

/-- Propagates linear sheet separation `β * Rbar ≤ |u(w_base + 2πi) - u w_base|` from `r_base`
to `s` along an injective `(N + 2)`-valued `AlmostFlatMultigraph` using `sector_harnack_log_segment`
on the middle `N` sheets (`α = α_wide + 2π`). -/
private theorem cm4ThmII22_harnack_sep {M : Type} [TopologicalSpace M]
    {X : M → Fin 3 → ℝ} (hXinj : Injective X) {κ : M → ℝ}
    {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} {Ψ : ℂ → M} {u : ℂ → ℝ}
    {r_lo r_hi α_wide ε : ℝ} {N : ℕ}
    (hr_lo : 0 < r_lo) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 1000)
    (mg : AlmostFlatMultigraph X κ T Ψ u r_lo r_hi α_wide (N + 2) ε)
    (hinj : InjOn Ψ (almostFlatLogRegion r_lo r_hi α_wide (N + 2)))
    {r_base s M_ratio β Rbar : ℝ}
    (hr_base_lo : 2 * r_lo ≤ r_base) (hr_base_s : r_base < s) (hs_hi : 2 * s < r_hi)
    (hratio : s / r_base ≤ M_ratio)
    (hsep_base : ∀ w ∈ almostFlatLogRegion r_lo r_hi α_wide (N + 2),
      w + logarithmicGraphStep ∈ almostFlatLogRegion r_lo r_hi α_wide (N + 2) →
      w.re = Real.log r_base → β * Rbar ≤ |u (w + logarithmicGraphStep) - u w|)
    {r_mid_lo r_mid_hi : ℝ} :
    let α := α_wide + 2 * Real.pi
    let n : ℕ := ⌈4 * Real.log M_ratio⌉₊ + 1
    ∀ w ∈ almostFlatLogRegion r_mid_lo r_mid_hi α N,
      w + logarithmicGraphStep ∈ almostFlatLogRegion r_mid_lo r_mid_hi α N →
      w.re = Real.log s →
      minimalGraphSeparationHarnackConstant ^ (-(n : ℤ)) * (β * Rbar) ≤
        |sublinearSepSeparation u w| := by
  intro α n w hw hw' hre_s
  have hr_base_pos : 0 < r_base := by linarith only [hr_lo, hr_base_lo]
  have hs_pos : 0 < s := lt_trans hr_base_pos hr_base_s
  have hpi : 0 < Real.pi := Real.pi_pos
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith only [this]
  let U : Set ℂ := almostFlatLogRegion r_lo r_hi α_wide (N + 1)
  have hU_open : IsOpen U := cm4ThmII22_isOpen_almostFlatLogRegion r_lo r_hi α_wide (N + 1)
  have hU_sub1 : U ⊆ almostFlatLogRegion r_lo r_hi α_wide (N + 2) := fun z hz => by
    refine ⟨hz.1, hz.2.1, hz.2.2.1, ?_⟩
    have h2 : α_wide + 2 * Real.pi * ((N + 1 : ℕ) : ℝ) < α_wide + 2 * Real.pi * ((N + 2 : ℕ) : ℝ) := by
      push_cast; linarith only [hpi]
    exact hz.2.2.2.trans h2
  have hU_sub2 : ∀ z ∈ U, z + logarithmicGraphStep ∈ almostFlatLogRegion r_lo r_hi α_wide (N + 2) :=
    fun z hz => by
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa [logarithmicGraphStep] using hz.1
      · simpa [logarithmicGraphStep] using hz.2.1
      · have : (z + logarithmicGraphStep).im = z.im + 2 * Real.pi := by simp [logarithmicGraphStep]
        rw [this]; linarith only [hz.2.2.1, hpi]
      · have : (z + logarithmicGraphStep).im = z.im + 2 * Real.pi := by simp [logarithmicGraphStep]
        rw [this]
        have hcast : α_wide + 2 * Real.pi * ((N + 1 : ℕ) : ℝ) + 2 * Real.pi =
            α_wide + 2 * Real.pi * ((N + 2 : ℕ) : ℝ) := by push_cast; ring
        linarith only [hz.2.2.2, hcast]
  have hne_zero : ∀ z ∈ U, sublinearSepSeparation u z ≠ 0 := by
    intro z hz h0
    have heq_u : u (z + logarithmicGraphStep) = u z := sub_eq_zero.mp h0
    have hlg : logarithmicGraph u (z + logarithmicGraphStep) = logarithmicGraph u z := by
      ext j; fin_cases j
      · simp [logarithmicGraph, logarithmicGraph_horizontal_period]
      · simp [logarithmicGraph, logarithmicGraph_horizontal_period]
      · simp [logarithmicGraph, heq_u]
    have hT : T (X (Ψ (z + logarithmicGraphStep))) = T (X (Ψ z)) := by
      rw [mg.graph _ (hU_sub2 z hz), mg.graph _ (hU_sub1 hz), hlg]
    have hΨ : Ψ (z + logarithmicGraphStep) = Ψ z := hXinj (T.injective hT)
    have hzz : z + logarithmicGraphStep = z := hinj (hU_sub2 z hz) (hU_sub1 hz) hΨ
    have hstep0 : logarithmicGraphStep = 0 := by
      have := congrArg (fun x => x - z) hzz
      simpa using this
    have him0 : (logarithmicGraphStep).im = 0 := by rw [hstep0]; simp
    rw [sublinear_sep_step_im] at him0
    linarith only [hpi, him0]
  have hU_conn : IsPreconnected U := by
    have hconv : Convex ℝ U := by
      intro x hx y hy a b ha hb hab
      have hre : (a • x + b • y).re = a * x.re + b * y.re := by simp [Complex.real_smul]
      have him : (a • x + b • y).im = a * x.im + b * y.im := by simp [Complex.real_smul]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hre]; exact cm4ThmII22_convex_lt_left hx.1 hy.1 ha hb hab
      · rw [hre]; exact cm4ThmII22_convex_lt_right hx.2.1 hy.2.1 ha hb hab
      · rw [him]; exact cm4ThmII22_convex_lt_left hx.2.2.1 hy.2.2.1 ha hb hab
      · rw [him]; exact cm4ThmII22_convex_lt_right hx.2.2.2 hy.2.2.2 ha hb hab
    exact hconv.isPreconnected
  have hsep_cont : ContinuousOn (sublinearSepSeparation u) U := by
    intro z hz
    have hc1 : ContinuousAt u z := (mg.smooth z (hU_sub1 hz)).continuousAt
    have hc2 : ContinuousAt (fun y => u (y + logarithmicGraphStep)) z :=
      (mg.smooth (z + logarithmicGraphStep) (hU_sub2 z hz)).continuousAt.comp
        (f := fun y => y + logarithmicGraphStep) (continuous_id.add continuous_const).continuousAt
    exact (hc2.sub hc1).continuousWithinAt
  have hsign : (∀ z ∈ U, 0 < sublinearSepSeparation u z) ∨
      (∀ z ∈ U, sublinearSepSeparation u z < 0) := by
    by_cases hU_ne : U.Nonempty
    · obtain ⟨z₀, hz₀⟩ := hU_ne
      rcases lt_or_gt_of_ne (hne_zero z₀ hz₀) with hneg | hpos
      · right
        intro z hz
        by_contra hge
        push Not at hge
        have hgt : 0 < sublinearSepSeparation u z := lt_of_le_of_ne hge (hne_zero z hz).symm
        have hzero := (hU_conn.image _ hsep_cont).Icc_subset
          ⟨z₀, hz₀, rfl⟩ ⟨z, hz, rfl⟩ ⟨hneg.le, hgt.le⟩
        obtain ⟨z', hz', hz'0⟩ := hzero
        exact hne_zero z' hz' hz'0
      · left
        intro z hz
        by_contra hle
        push Not at hle
        have hlt : sublinearSepSeparation u z < 0 := lt_of_le_of_ne hle (hne_zero z hz)
        have hzero := (hU_conn.image _ hsep_cont).Icc_subset
          ⟨z, hz, rfl⟩ ⟨z₀, hz₀, rfl⟩ ⟨hlt.le, hpos.le⟩
        obtain ⟨z', hz', hz'0⟩ := hzero
        exact hne_zero z' hz' hz'0
    · left; intro z hz; exact absurd ⟨z, hz⟩ hU_ne
  -- Segment `R_seg = {ζ | ζ.re ∈ [log r_base, log s], ζ.im = w.im}`.
  let w_base : ℂ := (Real.log r_base : ℂ) + (w.im : ℂ) * I
  let R_seg : Set ℂ := {ζ : ℂ | Real.log r_base ≤ ζ.re ∧ ζ.re ≤ Real.log s ∧ ζ.im = w.im}
  have hR_conv : Convex ℝ R_seg := by
    intro x hx y hy a b ha hb hab
    have hre : (a • x + b • y).re = a * x.re + b * y.re := by simp [Complex.real_smul]
    have him : (a • x + b • y).im = a * x.im + b * y.im := by simp [Complex.real_smul]
    refine ⟨?_, ?_, ?_⟩
    · rw [hre]
      calc Real.log r_base = (a + b) * Real.log r_base := by rw [hab, one_mul]
        _ = a * Real.log r_base + b * Real.log r_base := by ring
        _ ≤ a * x.re + b * y.re :=
          add_le_add (mul_le_mul_of_nonneg_left hx.1 ha) (mul_le_mul_of_nonneg_left hy.1 hb)
    · rw [hre]
      calc a * x.re + b * y.re ≤ a * Real.log s + b * Real.log s :=
            add_le_add (mul_le_mul_of_nonneg_left hx.2.1 ha) (mul_le_mul_of_nonneg_left hy.2.1 hb)
        _ = (a + b) * Real.log s := by ring
        _ = Real.log s := by rw [hab, one_mul]
    · rw [him, hx.2.2, hy.2.2, ← add_mul, hab, one_mul]
  have hw_im_lo : α_wide + 2 * Real.pi < w.im := hw.2.2.1
  have hw_im_hi : w.im + 2 * Real.pi < α_wide + 2 * Real.pi * ((N + 1 : ℕ) : ℝ) := by
    have h1 := hw'.2.2.2
    have h2 : (w + logarithmicGraphStep).im = w.im + 2 * Real.pi := by simp [logarithmicGraphStep]
    rw [h2] at h1
    have h3 : α + 2 * Real.pi * (N : ℝ) = α_wide + 2 * Real.pi * ((N + 1 : ℕ) : ℝ) := by
      dsimp only [α]; push_cast; ring
    linarith only [h1, h3]
  have hball_in_U : ∀ c ∈ R_seg, closedBall c (1 / 2) ⊆ U := by
    intro c hc z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    have hre_d : |z.re - c.re| ≤ 1 / 2 := by
      have := Complex.abs_re_le_norm (z - c)
      rw [Complex.sub_re] at this; linarith only [this, hz]
    have him_d : |z.im - c.im| ≤ 1 / 2 := by
      have := Complex.abs_im_le_norm (z - c)
      rw [Complex.sub_im] at this; linarith only [this, hz]
    rw [abs_le] at hre_d him_d
    have hlo_log : Real.log r_lo < Real.log r_base - 1 / 2 := by
      have h1 : Real.log r_lo + Real.log 2 ≤ Real.log r_base := by
        rw [← Real.log_mul hr_lo.ne' (by norm_num : (2 : ℝ) ≠ 0), mul_comm]
        exact Real.log_le_log (by positivity) hr_base_lo
      linarith only [h1, hlog2]
    have hhi_log : Real.log s + 1 / 2 < Real.log r_hi := by
      have h1 : Real.log s + Real.log 2 < Real.log r_hi := by
        rw [← Real.log_mul hs_pos.ne' (by norm_num : (2 : ℝ) ≠ 0), mul_comm]
        exact Real.log_lt_log (by positivity) hs_hi
      linarith only [h1, hlog2]
    have hpi3 : (1 / 2 : ℝ) < 2 * Real.pi := by linarith only [Real.pi_gt_three]
    refine ⟨by linarith only [hre_d.1, hc.1, hlo_log],
      by linarith only [hre_d.2, hc.2.1, hhi_log],
      by rw [hc.2.2] at him_d; linarith only [him_d.1, hw_im_lo, hpi3],
      by rw [hc.2.2] at him_d; linarith only [him_d.2, hw_im_hi, hpi3]⟩
  have hlog_le : Real.log r_base ≤ Real.log s := Real.log_le_log hr_base_pos hr_base_s.le
  have hw_base_mem : w_base ∈ R_seg := by
    refine ⟨?_, ?_, ?_⟩
    · simp [w_base]
    · simpa [w_base] using hlog_le
    · simp [w_base]
  have hw_mem : w ∈ R_seg := ⟨by rw [hre_s]; exact hlog_le, by rw [hre_s], rfl⟩
  have hnorm_lt : 2 * ‖w - w_base‖ < (n : ℝ) * (1 / 2) := by
    have hdiff : w - w_base = ((Real.log s - Real.log r_base : ℝ) : ℂ) := by
      apply Complex.ext
      · simp [w_base, hre_s]
      · simp [w_base]
    rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hlog_le),
      ← Real.log_div hs_pos.ne' hr_base_pos.ne']
    have hlogM : Real.log (s / r_base) ≤ Real.log M_ratio :=
      Real.log_le_log (div_pos hs_pos hr_base_pos) hratio
    have hceil : 4 * Real.log M_ratio ≤ (⌈4 * Real.log M_ratio⌉₊ : ℝ) := Nat.le_ceil _
    have hn_eq : (n : ℝ) = (⌈4 * Real.log M_ratio⌉₊ : ℝ) + 1 := by dsimp only [n]; push_cast; rfl
    rw [hn_eq]
    linarith only [hlogM, hceil]
  -- Smoothness, minimality, and gradient bounds for `u` and `u (· + 2πi)` on `U`.
  have hsm1 : ∀ z ∈ U, ContDiffAt ℝ 2 u z := fun z hz => (mg.smooth z (hU_sub1 hz)).of_le (by norm_num)
  have hsm2 : ∀ z ∈ U, ContDiffAt ℝ 2 (fun y => u (y + logarithmicGraphStep)) z := fun z hz =>
    ((mg.smooth _ (hU_sub2 z hz)).comp z (contDiffAt_id.add contDiffAt_const)).of_le (by norm_num)
  have hmin1 : ∀ z ∈ U, SublinearSepLogMinimal u z := fun z hz =>
    sublinear_sep_log_minimal_of_open (cm4ThmII22_isOpen_almostFlatLogRegion _ _ _ _) (hU_sub1 hz)
      mg.smooth mg.minimal
  have hmin2 : ∀ z ∈ U, SublinearSepLogMinimal (fun y => u (y + logarithmicGraphStep)) z := fun z hz =>
    sublinear_sep_log_minimal_translate sublinear_sep_step_re
      (sublinear_sep_log_minimal_of_open (cm4ThmII22_isOpen_almostFlatLogRegion _ _ _ _) (hU_sub2 z hz)
        mg.smooth mg.minimal)
  have hεsq : ε ^ 2 ≤ 1 / 4 := by nlinarith only [hε0, hε]
  have hgr1 : ∀ z ∈ U, fderiv ℝ u z 1 ^ 2 + fderiv ℝ u z I ^ 2 ≤ Real.exp (2 * z.re) / 4 := fun z hz =>
    (mg.gradient z (hU_sub1 hz)).trans (by
      have := mul_le_mul_of_nonneg_right hεsq (Real.exp_pos (2 * z.re)).le
      linarith only [this])
  have hgr2 : ∀ z ∈ U, fderiv ℝ (fun y => u (y + logarithmicGraphStep)) z 1 ^ 2 +
      fderiv ℝ (fun y => u (y + logarithmicGraphStep)) z I ^ 2 ≤ Real.exp (2 * z.re) / 4 := fun z hz => by
    have hfd : fderiv ℝ (fun y => u (y + logarithmicGraphStep)) z =
        fderiv ℝ u (z + logarithmicGraphStep) := fderiv_comp_add_right logarithmicGraphStep
    rw [hfd]
    have hre_eq : (z + logarithmicGraphStep).re = z.re := by simp [logarithmicGraphStep]
    have hg := mg.gradient (z + logarithmicGraphStep) (hU_sub2 z hz)
    rw [hre_eq] at hg
    exact hg.trans (by
      have := mul_le_mul_of_nonneg_right hεsq (Real.exp_pos (2 * z.re)).le
      linarith only [this])
  have hCH_ge1 : 1 ≤ minimalGraphSeparationHarnackConstant := sector_harnack_constant_one_le
  have hCH_pos : 0 < minimalGraphSeparationHarnackConstant := by linarith only [hCH_ge1]
  have hCH_pow_pos : 0 < minimalGraphSeparationHarnackConstant ^ n := pow_pos hCH_pos n
  have hbase_inU : w_base ∈ U := hball_in_U w_base hw_base_mem (mem_closedBall_self (by norm_num))
  have hbase_sep : β * Rbar ≤ |u (w_base + logarithmicGraphStep) - u w_base| :=
    hsep_base w_base (hU_sub1 hbase_inU) (hU_sub2 w_base hbase_inU) (by simp [w_base])
  have hcomp : |u (w_base + logarithmicGraphStep) - u w_base| ≤
      minimalGraphSeparationHarnackConstant ^ n * |sublinearSepSeparation u w| := by
    rcases hsign with hpos | hneg
    · have hh := sector_harnack_log_segment hU_open hsm1 hsm2 hmin1 hmin2 hgr1 hgr2 hR_conv
        (by norm_num : (0 : ℝ) < 1 / 2) hball_in_U
        (fun c hc z hz => sub_pos.mp (hpos z (hball_in_U c hc (ball_subset_closedBall hz))))
        hw_base_mem hw_mem hnorm_lt
      have hpos1 : 0 < u (w_base + logarithmicGraphStep) - u w_base := hpos w_base hbase_inU
      have hpos2 : 0 < sublinearSepSeparation u w :=
        hpos w (hball_in_U w hw_mem (mem_closedBall_self (by norm_num)))
      rw [abs_of_pos hpos1, abs_of_pos hpos2]
      exact hh
    · have hh := sector_harnack_log_segment hU_open hsm2 hsm1 hmin2 hmin1 hgr2 hgr1 hR_conv
        (by norm_num : (0 : ℝ) < 1 / 2) hball_in_U
        (fun c hc z hz => sub_neg.mp (hneg z (hball_in_U c hc (ball_subset_closedBall hz))))
        hw_base_mem hw_mem hnorm_lt
      have hneg1 : u (w_base + logarithmicGraphStep) - u w_base < 0 := hneg w_base hbase_inU
      have hneg2 : sublinearSepSeparation u w < 0 :=
        hneg w (hball_in_U w hw_mem (mem_closedBall_self (by norm_num)))
      rw [abs_of_neg hneg1, abs_of_neg hneg2]
      simpa only [sublinearSepSeparation, neg_sub] using hh
  rw [_root_.zpow_neg, zpow_natCast]
  calc (minimalGraphSeparationHarnackConstant ^ n)⁻¹ * (β * Rbar)
      ≤ (minimalGraphSeparationHarnackConstant ^ n)⁻¹ *
          (minimalGraphSeparationHarnackConstant ^ n * |sublinearSepSeparation u w|) :=
        mul_le_mul_of_nonneg_left (hbase_sep.trans hcomp) (inv_nonneg.mpr hCH_pow_pos.le)
    _ = |sublinearSepSeparation u w| := by field_simp [hCH_pow_pos.ne']

/-! ## 4. CM II Theorem 0.4 + Proposition 4.15 with explicit `c_lo * r₀ ≤ Rbar ≤ c_hi * r₀` -/

/-- Combines `cm2_theorem_0_4_normalized` and `cm2_proposition_4_15_normalized` directly so the
scale-invariant output retains explicit relative-scale bounds `Rbar ∈ Icc (c_lo * r₀) (c_hi * r₀)`
alongside linear separation `β * Rbar ≤ |u(w + 2πi) - u w|`. -/
private theorem cm4ThmII22_cm2_with_bounds {ω₁ ε : ℝ} {N : ℕ}
    (hω₁ : 1 < ω₁) (hε : 0 < ε) (hN : 0 < N) :
    ∃ (C c_lo c_hi β : ℝ), 1 ≤ C ∧ 0 < c_lo ∧ c_lo ≤ c_hi ∧ ω₁ * c_hi < 1 ∧ 0 < β ∧
      ∀ (M : Type) [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
        [IsManifold 𝓘(ℂ,ℂ) ω M] [T2Space M] [SigmaCompactSpace M]
        [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)] [PreconnectedSpace M]
        (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (Y : M → Fin 3 → ℝ)
        (N_vec : M → SurfaceEuclideanSpace) (p : M) {r₀ : ℝ}, 0 < r₀ →
        IsEmbedding Y →
        ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y →
        (∀ (x : M) (v w : TangentSpace 𝓘(ℝ,ℂ) x),
          ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) x v,
            mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) x w⟫ =
            g.inner x v w) →
        (∀ x, RegularImmersionChart Y (chartAt ℂ x)) →
        (∀ x, coordinateMeanCurvature (Y ∘ (chartAt ℂ x).symm) ((chartAt ℂ x) x) = 0) →
        (∀ x : M, ∀ y ∈ (chartAt ℂ x).target,
          ConformalCoordinateDerivatives (Y ∘ (chartAt ℂ x).symm) y) →
        (M ≃ₜ ℂ) →
        Continuous N_vec → (∀ x, ‖N_vec x‖ = 1) →
        (∀ x v, ⟪coordinateToEuclidean
          (fderiv ℝ (Y ∘ (chartAt ℂ x).symm) ((chartAt ℂ x) x) v), N_vec x⟫ = 0) →
        Y p = 0 →
        -2 * surfaceGaussianCurvature g p = C ^ 2 / r₀ ^ 2 →
        IsClosed (range Y ∩ closedBall (Y p) r₀) →
        (∀ x, dist (coordinateToEuclidean (Y x)) (coordinateToEuclidean (Y p)) ≤ r₀ →
          -2 * surfaceGaussianCurvature g x ≤ 4 * C ^ 2 / r₀ ^ 2) →
        IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal (3 * r₀)} →
        ∃ (Rbar : ℝ) (T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (Ψ : ℂ → M) (u : ℂ → ℝ) (α : ℝ),
          0 < Rbar ∧ Rbar ∈ Icc (c_lo * r₀) (c_hi * r₀) ∧
          AlmostFlatMultigraph Y (surfaceCurvatureScale Y) T Ψ u Rbar (ω₁ * Rbar) α N (min ε (1 / 10)) ∧
          InjOn Ψ (almostFlatLogRegion Rbar (ω₁ * Rbar) α N) ∧
          (∃ w₀ ∈ almostFlatLogRegion Rbar (ω₁ * Rbar) α N,
            riemannianEDistOf g p (Ψ w₀) ≤ ENNReal.ofReal (4 * Rbar)) ∧
          (∀ w, w ∈ almostFlatLogRegion Rbar (ω₁ * Rbar) α N →
            w + logarithmicGraphStep ∈ almostFlatLogRegion Rbar (ω₁ * Rbar) α N →
            β * Rbar ≤ |u (w + logarithmicGraphStep) - u w|) := by
  set ε₀ : ℝ := min ε (1 / 10) with hε₀def
  have hε₀pos : 0 < ε₀ := lt_min hε (by norm_num)
  have hε₀10 : ε₀ ≤ 1 / 10 := min_le_right _ _
  obtain ⟨C₀, R_lo, R_hi, hC₀ge1, hRlo_pos, hRlo_le, hωRhi_lt, hThm04⟩ :=
    cm2_theorem_0_4_normalized.{0} hω₁ hε₀pos hN
  have hRhi_pos : 0 < R_hi := lt_of_lt_of_le hRlo_pos hRlo_le
  obtain ⟨C_sep, β, hCsep_ge1, hβ_pos, hProp415⟩ :=
    cm2_proposition_4_15_normalized.{0} (N := N) hω₁ hRhi_pos
  set C : ℝ := max C₀ C_sep with hCdef
  have hCge1 : 1 ≤ C := hC₀ge1.trans (le_max_left _ _)
  have hCpos : 0 < C := by linarith only [hCge1]
  have hC₀le : C₀ ≤ C := le_max_left _ _
  have hCseple : C_sep ≤ C := le_max_right _ _
  refine ⟨C, R_lo / C, R_hi / C, β, hCge1, div_pos hRlo_pos hCpos,
    div_le_div_of_nonneg_right hRlo_le hCpos.le, ?_, hβ_pos, ?_⟩
  · rw [← mul_div_assoc, div_lt_one hCpos]
    exact lt_of_lt_of_le hωRhi_lt hC₀le
  intro M _ _ _ _ _ _ _ _ g Y N_vec p r₀ hr₀ embedded smoothY isometric regular minimal
    conformalAtlas hM continuousN unit perpendicular hYp hK0 properR₀ curvR₀ compactR₀
  set a : ℝ := C / r₀ with hadef
  have ha : 0 < a := div_pos hCpos hr₀
  let Y' : M → Fin 3 → ℝ := fun q => a • Y q
  let g' : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M := scaleMetric (a ^ 2) (sq_pos_of_pos ha) g
  have hY'eq : Y' = fun q => a • (Y q - 0) := by funext q; simp [Y']
  have hembedded' : IsEmbedding Y' := (Homeomorph.smulOfNeZero a ha.ne').isEmbedding.comp embedded
  have hsmoothY' : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y' :=
    (a • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).contDiff.contMDiff.comp smoothY
  have hisometric' : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ,ℂ) x),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y') x v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y') x w⟫ =
        g'.inner x v w := fun x v w => by
    rw [hY'eq]; exact positive_surface_dilation_metric g smoothY isometric ha 0 x v w
  have hregular' : ∀ x, RegularImmersionChart Y' (chartAt ℂ x) := fun x => by
    rw [hY'eq]; exact regular_chart_positive_dilation (regular x) ha 0
  have hminimal' : ∀ x, coordinateMeanCurvature (Y' ∘ (chartAt ℂ x).symm) ((chartAt ℂ x) x) = 0 :=
    fun x => by
      have hfun : Y' ∘ (chartAt ℂ x).symm = fun w => a • ((Y ∘ (chartAt ℂ x).symm) w - 0) := by
        funext w; simp [Y']
      rw [hfun]; exact coordinate_minimal_dilation_translation ha.ne' 0 (minimal x)
  have hconf' : ∀ x : M, ∀ y ∈ (chartAt ℂ x).target,
      ConformalCoordinateDerivatives (Y' ∘ (chartAt ℂ x).symm) y := fun x y hy => by
    rw [hY'eq]; exact cm2_conformalAtlas_positive_dilation regular conformalAtlas 0 x y hy
  have hperp' : ∀ x v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y' ∘ (chartAt ℂ x).symm) ((chartAt ℂ x) x) v), N_vec x⟫ = 0 := fun x v => by
    rw [hY'eq]; exact positive_surface_dilation_normal regular perpendicular a 0 x v
  have hY'p : Y' p = 0 := by simp [Y', hYp]
  have hK0' : -2 * surfaceGaussianCurvature g' p = 1 := by
    dsimp only [g']
    rw [surface_gaussian_curvature_scale g (sq_pos_of_pos ha) p]
    have hmul : -2 * ((a ^ 2)⁻¹ * surfaceGaussianCurvature g p) =
        (a ^ 2)⁻¹ * (-2 * surfaceGaussianCurvature g p) := by ring
    rw [hmul, hK0, hadef]
    field_simp [hCpos.ne', hr₀.ne']
  have hproperC' : IsClosed (range Y' ∩ closedBall (Y' p) C) := by
    rw [hY'p]
    have har₀ : a * r₀ = C := div_mul_cancel₀ C hr₀.ne'
    rw [← har₀]
    have hpr0 : IsClosed (range Y ∩ closedBall (0 : Fin 3 → ℝ) r₀) := by rwa [hYp] at properR₀
    exact cm2_proper_ball_scale ha hpr0
  have hproperSub : ∀ R ≤ C, IsClosed (range Y' ∩ closedBall (Y' p) R) := fun R hR => by
    have heq : range Y' ∩ closedBall (Y' p) R =
        (range Y' ∩ closedBall (Y' p) C) ∩ closedBall (Y' p) R := by
      ext y; constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, closedBall_subset_closedBall hR h2⟩, h2⟩
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    rw [heq]; exact hproperC'.inter isClosed_closedBall
  have hcurvC' : ∀ x, dist (coordinateToEuclidean (Y' x)) (coordinateToEuclidean (Y' p)) ≤ C →
      -2 * surfaceGaussianCurvature g' x ≤ 4 := by
    intro x hx
    have hx0 : dist (coordinateToEuclidean (Y x)) (coordinateToEuclidean (Y p)) ≤ r₀ := by
      rw [hY'p, map_zero, dist_zero_right] at hx
      rw [hYp, map_zero, dist_zero_right]
      have h1 : ‖coordinateToEuclidean (Y' x)‖ = a * ‖coordinateToEuclidean (Y x)‖ := by
        dsimp only [Y']; rw [map_smul, norm_smul, Real.norm_of_nonneg ha.le]
      rw [h1, hadef, div_mul_eq_mul_div, div_le_iff₀ hr₀] at hx
      nlinarith only [hx, hCpos]
    have hKx := curvR₀ x hx0
    dsimp only [g']
    rw [surface_gaussian_curvature_scale g (sq_pos_of_pos ha) x]
    have hmul : -2 * ((a ^ 2)⁻¹ * surfaceGaussianCurvature g x) =
        (a ^ 2)⁻¹ * (-2 * surfaceGaussianCurvature g x) := by ring
    rw [hmul]
    calc (a ^ 2)⁻¹ * (-2 * surfaceGaussianCurvature g x)
        ≤ (a ^ 2)⁻¹ * (4 * C ^ 2 / r₀ ^ 2) := mul_le_mul_of_nonneg_left hKx (by positivity)
      _ = 4 := by rw [hadef]; field_simp [hCpos.ne', hr₀.ne']
  have hcompactC' : IsCompact {x | riemannianEDistOf g' p x ≤ ENNReal.ofReal (3 * C)} := by
    have heq : a * (3 * r₀) = 3 * C := by rw [hadef]; field_simp [hr₀.ne']
    rw [← heq]
    exact cm2_compact_ball_scale g p ha compactR₀
  have hcompactSub : ∀ R, 0 ≤ R → R ≤ C → IsCompact {x | riemannianEDistOf g' p x ≤ ENNReal.ofReal (3 * R)} :=
    fun R hR0 hRC => hcompactC'.of_isClosed_subset
      (intrinsic_surface_closed_ball_isClosed g' p (by positivity))
      fun x hx => hx.trans (ENNReal.ofReal_le_ofReal (by linarith only [hRC]))
  obtain ⟨Rbar_norm, T, Ψ, u, α, hRbarmem, hGraphε₀, hinj, w₀, hw₀, hdist⟩ :=
    hThm04 M g' Y' N_vec p hembedded' hsmoothY' hisometric' hregular' hminimal' hconf' hM
      continuousN unit hperp' hY'p hK0' (hproperSub C₀ hC₀le)
      (fun x hx => hcurvC' x (hx.trans hC₀le)) (hcompactSub C₀ (by linarith only [hC₀ge1]) hC₀le)
  have hRbar_norm_pos : 0 < Rbar_norm := lt_of_lt_of_le hRlo_pos hRbarmem.1
  have hGraph10 : AlmostFlatMultigraph Y' (surfaceCurvatureScale Y') T Ψ u Rbar_norm
      (ω₁ * Rbar_norm) α N (1 / 10) :=
    ⟨hGraphε₀.orthogonal, hGraphε₀.continuous, hGraphε₀.graph, hGraphε₀.smooth, hGraphε₀.minimal,
      fun w hw => (hGraphε₀.gradient w hw).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hε₀pos.le hε₀10 2) (Real.exp_pos _).le),
      fun w hw => (hGraphε₀.curvature w hw).trans hε₀10⟩
  have hSepNorm := hProp415 M g' Y' N_vec p hembedded' hsmoothY' hisometric' hregular' hminimal'
    hconf' hM continuousN unit hperp' hK0' (hproperSub C_sep hCseple)
    (fun x hx => hcurvC' x (hx.trans hCseple)) (hcompactSub C_sep (by linarith only [hCsep_ge1]) hCseple)
    hRbar_norm_pos hRbarmem.2 hGraph10 hinj ⟨w₀, hw₀, hdist⟩
  obtain ⟨hGraphBack, hinjBack, hdistBack⟩ :=
    cm2_almostFlatMultigraph_rescale g regular minimal ha hRbar_norm_pos (by positivity) hGraphε₀
  set Rbar : ℝ := Rbar_norm / a with hRbardef
  have hRbarpos : 0 < Rbar := div_pos hRbar_norm_pos ha
  have hωRbar : ω₁ * Rbar_norm / a = ω₁ * Rbar := by rw [hRbardef]; ring
  rw [hωRbar] at hGraphBack hinjBack hdistBack
  obtain ⟨hw₀', hdist'⟩ := hdistBack p (4 * Rbar_norm) w₀ hw₀ hdist
  have h4Rbar : 4 * Rbar_norm / a = 4 * Rbar := by rw [hRbardef]; ring
  rw [h4Rbar] at hdist'
  refine ⟨Rbar, T, fun w => Ψ (w + (Real.log a : ℂ)), fun w => a⁻¹ * u (w + (Real.log a : ℂ)), α,
    hRbarpos, ?_, hGraphBack, hinjBack hinj, ⟨w₀ - (Real.log a : ℂ), hw₀', hdist'⟩, ?_⟩
  · rw [hRbardef, hadef, div_div_eq_mul_div]
    constructor
    · rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hRbarmem.1 hr₀.le) hCpos.le
    · rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hRbarmem.2 hr₀.le) hCpos.le
  · intro w hw hw'
    let shift : ℂ := (Real.log a : ℂ)
    have hshiftMap : ∀ z ∈ almostFlatLogRegion Rbar (ω₁ * Rbar) α N,
        z + shift ∈ almostFlatLogRegion Rbar_norm (ω₁ * Rbar_norm) α N := by
      intro z hz
      have hre : shift.re = Real.log a := Complex.ofReal_re _
      have him : shift.im = 0 := Complex.ofReal_im _
      have h1 := hz.1; have h2 := hz.2.1
      rw [hRbardef, Real.log_div hRbar_norm_pos.ne' ha.ne'] at h1
      rw [← hωRbar, Real.log_div (by positivity) ha.ne'] at h2
      exact ⟨by simp only [Complex.add_re, hre]; linarith only [h1],
        by simp only [Complex.add_re, hre]; linarith only [h2],
        by simp only [Complex.add_im, him, add_zero]; exact hz.2.2.1,
        by simp only [Complex.add_im, him, add_zero]; exact hz.2.2.2⟩
    have hwS := hshiftMap w hw
    have hw'S : w + shift + 2 * Real.pi * I ∈ almostFlatLogRegion Rbar_norm (ω₁ * Rbar_norm) α N := by
      have heq : w + shift + 2 * Real.pi * I = w + logarithmicGraphStep + shift := by
        unfold logarithmicGraphStep; ring
      rw [heq]; exact hshiftMap _ hw'
    have hsep := hSepNorm (w + shift) hwS hw'S
    have heq1 : w + logarithmicGraphStep + shift = w + shift + 2 * Real.pi * I := by
      unfold logarithmicGraphStep; ring
    change β * Rbar ≤ |a⁻¹ * u (w + logarithmicGraphStep + shift) - a⁻¹ * u (w + shift)|
    rw [heq1, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr ha)]
    have hmul := mul_le_mul_of_nonneg_left hsep (inv_nonneg.mpr ha.le)
    have hLHS : a⁻¹ * (β * Rbar_norm) = β * Rbar := by rw [hRbardef]; ring
    linarith only [hmul, hLHS]

/-! ## 5. Main reduction: `CM1Theorem03Statement → ThinSlabThmII22Data` -/

/-- **Main reduction (CM IV Theorem II.2.2 from CM I Theorem 0.3)**:
combines `ThinSlabConformalDisk`, `MinimalSurfaceGenericRadii`, `CM4LemmaII21`,
`CM2Thm04Assembly`, `CM2Prop415Main`, `SectorHarnackChain`, and `CM1Theorem03Statement` to prove
`ThinSlabThmII22Data` unconditionally. -/
theorem cm4_thm_II_2_2_of_cm1_thm03 (hThm03 : CM1Theorem03Statement) : ThinSlabThmII22Data := by
  intro N ε C₂_min hN hε hε1000 hC₂min
  -- Step 1: Fix all constants in exact acyclic dependency order.
  obtain ⟨N_in, d_in, ω₁, ε_in, Ω, hN_le, hd_in, hω₁_ge, hε_in, hΩ_gt, h03⟩ :=
    hThm03 (N + 2) ε (by omega) hε
  have hω₁_gt1 : 1 < ω₁ := by linarith only [hd_in, hω₁_ge]
  have hN_in_pos : 0 < N_in := by omega
  obtain ⟨C_cm2, c_lo, c_hi, β, hCcm2_ge1, hclo_pos, hclo_le, hωchi_lt, hβ_pos, hCM2⟩ :=
    cm4ThmII22_cm2_with_bounds (N := N_in) hω₁_gt1 hε_in hN_in_pos
  have hCcm2_pos : 0 < C_cm2 := by linarith only [hCcm2_ge1]
  have hchi_pos : 0 < c_hi := lt_of_lt_of_le hclo_pos hclo_le
  -- Scale-invariant CM IV Lemma II.2.1 chord-arc constant `A_ca` for `R₀ = 4 r₀`, `K₀ = √2 C_cm2 / r₀`.
  set C_hs : ℝ := cm4HalfStableFactor with hChs_def
  have hChs_ge : 288048 ≤ C_hs := cm4HalfStableFactor_gt_288048
  have hChs_pos : 0 < C_hs := by linarith only [hChs_ge]
  set B_ca : ℝ := 16 * C_cm2 ^ 2 * C_hs ^ 2 with hBca_def
  set ε_ca : ℝ := cm4Cor213HalfEpsilon B_ca with hεca_def
  have hεca_pos : 0 < ε_ca := cm4Cor213HalfEpsilon_pos B_ca
  set m_ca : ℕ := Nat.ceil (4 * Real.sqrt 3 / (ε_ca * C_hs)) + 1 with hmca_def
  set n_ca : ℕ := m_ca ^ 3 + 1 with hnca_def
  set A_ca : ℝ := 4 * (3 * (n_ca : ℝ) + 2) * C_hs with hAca_def
  have hAca_pos : 0 < A_ca := by rw [hAca_def]; positivity
  -- Choose `C₂`, `λ`, `C₁`, and `C₃`.
  set C₂ : ℝ := max C₂_min Ω with hC₂def
  have hC₂ge_min : C₂_min ≤ C₂ := le_max_left _ _
  have hC₂ge8 : 8 ≤ C₂ := hC₂min.trans hC₂ge_min
  have hΩleC₂ : Ω ≤ C₂ := le_max_right _ _
  have hC₂pos : 0 < C₂ := by linarith only [hC₂ge8]
  set D_near : ℝ := 4 + 2 * (ω₁ + 2 * Real.pi * (N_in : ℝ)) * ω₁ with hDnear_def
  have hDnear_pos : 0 < D_near := by rw [hDnear_def]; positivity
  set lam : ℝ :=
    min (1 / Real.sqrt 2)
      (min (4 / A_ca)
        (min (1 / 4)
          (min (1 / (8 * d_in * c_hi))
            (min (1 / (2 * D_near * c_hi))
              (1 / (2 * ω₁ * Ω * c_hi)))))) with hlam_def
  have hlam_pos : 0 < lam := by
    rw [hlam_def]
    refine lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (lt_min (by positivity) (by positivity)))))
  have hlam1 : lam ≤ 1 / Real.sqrt 2 := min_le_left _ _
  have hlam2 : lam ≤ 4 / A_ca := (min_le_right _ _).trans (min_le_left _ _)
  have hlam3 : lam ≤ 1 / 4 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hlam4 : lam ≤ 1 / (8 * d_in * c_hi) :=
    (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hlam5 : lam ≤ 1 / (2 * D_near * c_hi) :=
    ((((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans
      (min_le_right _ _)).trans (min_le_left _ _)
  have hlam6 : lam ≤ 1 / (2 * ω₁ * Ω * c_hi) :=
    ((((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans
      (min_le_right _ _)).trans (min_le_right _ _)
  set C₁ : ℝ := C_cm2 / (Real.sqrt 2 * lam) with hC₁def
  have hC₁ge1 : 1 ≤ C₁ := by
    rw [hC₁def, one_le_div (by positivity)]
    have h1 : Real.sqrt 2 * lam ≤ 1 := by
      have hm := mul_le_mul_of_nonneg_left hlam1 (Real.sqrt_nonneg 2)
      have hsq : Real.sqrt 2 * (1 / Real.sqrt 2) = 1 := by
        field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
      linarith only [hm, hsq]
    linarith only [h1, hCcm2_ge1]
  set M_ratio : ℝ := max 1 (1 / (2 * d_in * c_lo * lam)) with hMratio_def
  have hM_ge1 : 1 ≤ M_ratio := le_max_left _ _
  set n_H : ℕ := ⌈4 * Real.log M_ratio⌉₊ + 1 with hnH_def
  have hCH_ge1 : 1 ≤ minimalGraphSeparationHarnackConstant := sector_harnack_constant_one_le
  have hCH_pos : 0 < minimalGraphSeparationHarnackConstant := by linarith only [hCH_ge1]
  set C₃ : ℝ := minimalGraphSeparationHarnackConstant ^ (-(n_H : ℤ)) * (β * c_lo * lam) with hC₃def
  have hC₃pos : 0 < C₃ := by
    rw [hC₃def]
    exact mul_pos (zpow_pos hCH_pos _) (by positivity)
  refine ⟨C₁, C₂, C₃, hC₁ge1, hC₂ge_min, hC₃pos, ?_⟩
  -- Step 2: Fix a thin-slab disk `d` and a `(III.1.1)` pair `(y, s)` inside `B_{R_loc}(y)`.
  intro M _ _ _ _ Y V r β₀ d y s R_loc pair hRloc_pos hinside hscale
  let instSC : SecondCountableTopology M := d.closedEmbedding.isEmbedding.secondCountableTopology
  have hs_pos : 0 < s := pair.s_pos
  set r₀ : ℝ := lam * s with hr₀def
  have hr₀_pos : 0 < r₀ := mul_pos hlam_pos hs_pos
  set R₀ : ℝ := 4 * r₀ with hR₀def
  have hR₀_pos : 0 < R₀ := by positivity
  set K₀ : ℝ := 2 * C₁ / s with hK₀def
  have hK₀_pos : 0 < K₀ := by positivity
  have hK₀_eq : K₀ = Real.sqrt 2 * C_cm2 / r₀ := by
    rw [hK₀def, hC₁def, hr₀def]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne', hlam_pos.ne', hs_pos.ne']
    nlinarith only [hsq]
  -- Check scale-invariant evaluation of `cm4LemmaII21Radius K₀ R₀`.
  have hR₁_eq : cm4LemmaII21Radius K₀ R₀ = A_ca * lam * s := by
    have hStab : cm4LemmaII21StabRadius R₀ = 2 * C_hs * r₀ := by
      unfold cm4LemmaII21StabRadius; rw [hR₀def, hChs_def]; ring
    have hCurv : cm4LemmaII21CurvBudget K₀ R₀ = B_ca := by
      unfold cm4LemmaII21CurvBudget
      rw [hStab, hK₀_eq, hBca_def]
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      field_simp [hr₀_pos.ne']
      ring_nf
      rw [hsq]; ring
    have hPack : cm4LemmaII21PackEps K₀ R₀ = ε_ca * (2 * C_hs * r₀) := by
      unfold cm4LemmaII21PackEps; rw [hCurv, hStab, hεca_def]
    have hGrid : thinSlabPackingGridSize R₀ (cm4LemmaII21PackEps K₀ R₀) = m_ca := by
      unfold thinSlabPackingGridSize
      rw [hPack, hR₀def, hmca_def]
      congr 2
      field_simp [hr₀_pos.ne', hεca_pos.ne', hChs_pos.ne']
    have hCard : thinSlabPackingCard R₀ (cm4LemmaII21PackEps K₀ R₀) = n_ca := by
      unfold thinSlabPackingCard; rw [hGrid, hnca_def]
    unfold cm4LemmaII21Radius
    rw [hCard, hR₀def, hr₀def, hAca_def, hChs_def]; ring
  have hR₁_le : cm4LemmaII21Radius K₀ R₀ ≤ 4 * s := by
    rw [hR₁_eq]
    have h1 : A_ca * lam ≤ 4 := by
      have hm := mul_le_mul_of_nonneg_left hlam2 hAca_pos.le
      have h2 : A_ca * (4 / A_ca) = 4 := by field_simp [hAca_pos.ne']
      linarith only [hm, h2]
    nlinarith only [h1, hs_pos]
  have hR₁_lt8 : cm4LemmaII21Radius K₀ R₀ < 8 * s := by linarith only [hR₁_le, hs_pos]
  have h32s_lt : 32 * s < R_loc := by nlinarith only [hC₂ge8, hscale, hs_pos]
  -- Step 3: Conformal disk structure on `V` and CM IV Lemma II.2.1 chord-arc bound at radius `R₀ = 4 r₀`.
  let V₀ : TopologicalSpace.Opens M := ⟨V, d.openV⟩
  obtain ⟨TV, SV, NV, hManCV, hManRV, hSigmaV, hPreV, hT2V, gV, hEmbV, hSmV, hIsoV,
    hRegV, hMinV, hConfV, hNVc, hNVu, hNVp, hCurvEqV, hPropV, hCompV, hEdistV⟩ :=
    thin_slab_conformal_disk_structure d
  let _ : ChartedSpace ℂ V₀ := SV
  let _ : IsManifold 𝓘(ℂ,ℂ) ω V₀ := hManCV
  let _ : IsManifold 𝓘(ℝ,ℂ) ∞ V₀ := hManRV
  let _ : SigmaCompactSpace V₀ := hSigmaV
  let _ : PreconnectedSpace V₀ := hPreV
  let _ : T2Space (TangentBundle 𝓘(ℝ,ℂ) V₀) := hT2V
  let yV : V₀ := ⟨y, pair.memV⟩
  have hR₁_pos : 0 < cm4LemmaII21Radius K₀ R₀ := cm4LemmaII21Radius_pos K₀ hR₀_pos
  have hCompV_R₁ : IsCompact {q : V₀ | riemannianEDistOf gV yV q ≤ ENNReal.ofReal (cm4LemmaII21Radius K₀ R₀)} :=
    hCompV yV hR₁_pos.le (by linarith only [hR₁_le, h32s_lt, hinside, hs_pos])
  have hPropV_R₁ : ∀ q : V₀, riemannianEDistOf gV yV q ≤ ENNReal.ofReal (cm4LemmaII21Radius K₀ R₀) →
      IsClosed (range (fun v : V₀ => Y v.1) ∩ closedBall (Y q.1) (2 * cm4LemmaII21StabRadius R₀)) := by
    intro q hq
    have hq_lt : riemannianEDistOf gV yV q < ENNReal.ofReal (8 * s) :=
      lt_of_le_of_lt hq ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hR₁_lt8)
    have hq_amb : thinSlabIntrinsicEDist d y q.1 < ENNReal.ofReal (8 * s) :=
      (hEdistV yV (by positivity) (by linarith only [h32s_lt, hinside, hs_pos]) q).mp hq_lt
    have hdist_qy : dist (coordinateToEuclidean (Y q.1)) (coordinateToEuclidean (Y y)) ≤ 8 * s := by
      rw [dist_comm]
      exact dist_le_of_thinSlabIntrinsicEDist_le d (by positivity) hq_amb.le
    have h4stab_le : 2 * (2 * cm4LemmaII21StabRadius R₀) ≤ cm4LemmaII21Radius K₀ R₀ := by
      unfold cm4LemmaII21StabRadius cm4LemmaII21Radius
      have hn1 : (1 : ℝ) ≤ (thinSlabPackingCard R₀ (cm4LemmaII21PackEps K₀ R₀) : ℝ) := by
        unfold thinSlabPackingCard; exact_mod_cast Nat.succ_pos _
      have hpos := mul_pos hChs_pos hR₀_pos
      rw [← hChs_def]
      nlinarith only [hn1, hpos]
    have htri := dist_triangle (coordinateToEuclidean (Y q.1)) (coordinateToEuclidean (Y y)) 0
    exact hPropV q (mul_pos two_pos (cm4LemmaII21StabRadius_pos hR₀_pos)).le
      (by linarith only [htri, hdist_qy, h4stab_le, hR₁_le, h32s_lt, hinside, hs_pos])
  have hCurvV_R₁ : ∀ q : V₀, riemannianEDistOf gV yV q ≤ ENNReal.ofReal (cm4LemmaII21Radius K₀ R₀) →
      surfaceCurvatureScale (fun v : V₀ => Y v.1) q ≤ K₀ := by
    intro q hq
    rw [hCurvEqV q]
    have hq_lt : riemannianEDistOf gV yV q < ENNReal.ofReal (8 * s) :=
      lt_of_le_of_lt hq ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hR₁_lt8)
    have hq_amb : thinSlabIntrinsicEDist d y q.1 < ENNReal.ofReal (8 * s) :=
      (hEdistV yV (by positivity) (by linarith only [h32s_lt, hinside, hs_pos]) q).mp hq_lt
    have hc := pair.intrinsic_controlled q.1 hq_amb.le
    rw [pair.scale_eq] at hc
    calc surfaceCurvatureScale Y q.1 ≤ 2 * (C₁ / s) := hc
      _ = 2 * C₁ / s := (mul_div_assoc 2 C₁ s).symm
      _ = K₀ := hK₀def.symm
  have hChordArc := cm4_lemma_II_2_1_chord_arc gV hEmbV hSmV hIsoV hRegV hMinV hConfV TV
    hNVc hNVu hNVp yV hK₀_pos hR₀_pos hCompV_R₁ hPropV_R₁ hCurvV_R₁
  -- Step 4: Generic transverse small disk `U_sm` (`R_sm ∈ (3.5 r₀, 4 r₀)`) for CM II Thm 0.4 + Prop 4.15.
  obtain ⟨H_V, hH_V⟩ := d.closedDisk
  have haway_sm : ∀ q ∈ frontier V, R₀ < dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) := by
    intro q hq
    have hsph : dist (coordinateToEuclidean (Y q)) 0 = 2 * r := mem_sphere.mp (d.frontierOnSphere q hq)
    have htri := dist_triangle (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) 0
    have h4r₀ : R₀ ≤ s := by rw [hR₀def, hr₀def]; nlinarith only [hlam3, hs_pos]
    linarith only [hsph, htri, h4r₀, h32s_lt, hinside, hs_pos]
  obtain ⟨R_sm, hRsm_Ioo, hRsm_trans, hRsm_comp⟩ :=
    thin_slab_transverse_subball_closed_disk_generic d.closedEmbedding.continuous d.regular d.minimal
      d.openV H_V hH_V (coordinateToEuclidean (Y y)) (show (0 : ℝ) < 7 / 2 * r₀ by positivity)
      (show 7 / 2 * r₀ < R₀ by rw [hR₀def]; linarith only [hr₀_pos]) haway_sm
  have hRsm_pos : 0 < R_sm := lt_trans (by positivity) hRsm_Ioo.1
  obtain ⟨hUsm_open, hy_Usm, hUsm_clV, _, hUsm_maps, hUsm_fr, hUsm_disk⟩ :=
    hRsm_comp y pair.memV (mem_ball_self hRsm_pos)
  let U_sm : Set M := connectedComponentIn (V ∩ (coordinateToEuclidean ∘ Y) ⁻¹'
    ball (coordinateToEuclidean (Y y)) R_sm) y
  have hUsm_sub_curv : ∀ q ∈ U_sm, surfaceCurvatureScale Y q ≤ K₀ := by
    intro q hq
    have hqV : q ∈ V := (connectedComponentIn_subset _ _ hq).1
    have hpre : (⟨q, hqV⟩ : V₀) ∈ connectedComponentIn
        ((coordinateToEuclidean ∘ fun v : V₀ => Y v.1) ⁻¹'
          ball (coordinateToEuclidean (Y y)) R₀) yV := by
      have hconn_pre : IsPreconnected ((Subtype.val : V₀ → M) ⁻¹' U_sm) := by
        classical
        let ιinv : M → V₀ := fun m => if hm : m ∈ V then ⟨m, hm⟩ else yV
        have hUsm_subV : U_sm ⊆ V := (connectedComponentIn_subset _ _).trans inter_subset_left
        have hι_eq : (Subtype.val : V₀ → M) ⁻¹' U_sm = ιinv '' U_sm := by
          ext v; constructor
          · intro hv
            refine ⟨v.1, hv, ?_⟩
            apply Subtype.ext
            show (if hm : v.1 ∈ V then (⟨v.1, hm⟩ : V₀) else yV).1 = v.1
            simp
          · rintro ⟨m, hm, rfl⟩
            change (if hmV : m ∈ V then (⟨m, hmV⟩ : V₀) else yV).1 ∈ U_sm
            simp [hUsm_subV hm, hm]
        have hι_cont : ContinuousOn ιinv U_sm := by
          rw [continuousOn_iff_continuous_domRestrict]
          refine Continuous.subtype_mk ?_ _
          refine continuous_subtype_val.congr fun x => ?_
          change x.1 = (if hm : x.1 ∈ V then (⟨x.1, hm⟩ : V₀) else yV).1
          simp [hUsm_subV x.2]
        rw [hι_eq]
        exact isPreconnected_connectedComponentIn.image ιinv hι_cont
      have hsub_pre : (Subtype.val : V₀ → M) ⁻¹' U_sm ⊆
          (coordinateToEuclidean ∘ fun v : V₀ => Y v.1) ⁻¹'
            ball (coordinateToEuclidean (Y y)) R₀ := fun v hv =>
        ball_subset_ball hRsm_Ioo.2.le (hUsm_maps hv)
      exact hconn_pre.subset_connectedComponentIn hy_Usm hsub_pre hq
    have hlt := hChordArc ⟨q, hqV⟩ hpre
    have hle := hCurvV_R₁ ⟨q, hqV⟩ hlt.le
    rwa [hCurvEqV ⟨q, hqV⟩] at hle
  -- Conformal disk structure on `U_sm` via `cm4ThmII22_subdisk_vertical` + `thin_slab_conformal_disk_structure`.
  have d_sm : ThinSlabVerticalDisk M (fun q => Y q - Y y) U_sm (R_sm / 2) 2 :=
    cm4ThmII22_subdisk_vertical d y hRsm_pos hUsm_open hUsm_maps hUsm_fr hRsm_trans hUsm_disk
  let Usm₀ : TopologicalSpace.Opens M := ⟨U_sm, hUsm_open⟩
  obtain ⟨Tsm, Ssm, Nsm, hManCsm, hManRsm, hSigmasm, hPresm, hT2sm, g_sm, hEmbsm, hSmsm, hIsosm,
    hRegsm, hMinsm, hConfsm, hNsmc, hNsmu, hNsmp, hCurvEqsm, hPropsm, hCompsm, _⟩ :=
    thin_slab_conformal_disk_structure d_sm
  let _ : ChartedSpace ℂ Usm₀ := Ssm
  let _ : IsManifold 𝓘(ℂ,ℂ) ω Usm₀ := hManCsm
  let _ : IsManifold 𝓘(ℝ,ℂ) ∞ Usm₀ := hManRsm
  let _ : SigmaCompactSpace Usm₀ := hSigmasm
  let _ : PreconnectedSpace Usm₀ := hPresm
  let _ : T2Space (TangentBundle 𝓘(ℝ,ℂ) Usm₀) := hT2sm
  let y_sm : Usm₀ := ⟨y, hy_Usm⟩
  let Y_sm : Usm₀ → Fin 3 → ℝ := fun v => Y v.1 - Y y
  have hYsm_y : Y_sm y_sm = 0 := sub_self (Y y)
  have hK_y : -2 * surfaceGaussianCurvature g_sm y_sm = C_cm2 ^ 2 / r₀ ^ 2 := by
    have hsq := minimal_nonpos_curv_scale_sq g_sm hSmsm hIsosm hRegsm hMinsm y_sm
    have hcs : surfaceCurvatureScale Y_sm y_sm = C₁ / s := by
      rw [hCurvEqsm y_sm, cm4ThmII22_curvatureScale_sub d.regular d.minimal y y, pair.scale_eq]
    have h2K : -2 * surfaceGaussianCurvature g_sm y_sm = 2 * surfaceCurvatureScale Y_sm y_sm ^ 2 := by
      linarith only [hsq]
    rw [h2K, hcs, hC₁def, hr₀def]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne', hlam_pos.ne', hs_pos.ne']
    rw [hsq2]
  have hProp_sm : IsClosed (range Y_sm ∩ closedBall (Y_sm y_sm) r₀) := by
    refine hPropsm y_sm hr₀_pos.le ?_
    change dist (coordinateToEuclidean (Y y - Y y)) 0 + 2 * r₀ < 2 * (R_sm / 2)
    rw [sub_self, map_zero, dist_self, zero_add]
    linarith only [hRsm_Ioo.1, hr₀_pos]
  have hCurv_sm : ∀ x : Usm₀, dist (coordinateToEuclidean (Y_sm x)) (coordinateToEuclidean (Y_sm y_sm)) ≤ r₀ →
      -2 * surfaceGaussianCurvature g_sm x ≤ 4 * C_cm2 ^ 2 / r₀ ^ 2 := by
    intro x _
    have hsq := minimal_nonpos_curv_scale_sq g_sm hSmsm hIsosm hRegsm hMinsm x
    have hκ : surfaceCurvatureScale Y_sm x ≤ K₀ := by
      rw [hCurvEqsm x, cm4ThmII22_curvatureScale_sub d.regular d.minimal y x.1]
      exact hUsm_sub_curv x.1 x.2
    have hκsq : surfaceCurvatureScale Y_sm x ^ 2 ≤ K₀ ^ 2 :=
      pow_le_pow_left₀ (surfaceCurvatureScale_nonnegative Y_sm x) hκ 2
    have hRHS : 2 * K₀ ^ 2 = 4 * C_cm2 ^ 2 / r₀ ^ 2 := by
      rw [hK₀_eq]
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      field_simp [hr₀_pos.ne']; ring_nf; rw [hsq2]; ring
    linarith only [hsq, hκsq, hRHS]
  have hComp_sm : IsCompact {x : Usm₀ | riemannianEDistOf g_sm y_sm x ≤ ENNReal.ofReal (3 * r₀)} := by
    refine hCompsm y_sm (by positivity) ?_
    change dist (coordinateToEuclidean (Y y - Y y)) 0 + 3 * r₀ < 2 * (R_sm / 2)
    rw [sub_self, map_zero, dist_self, zero_add]
    linarith only [hRsm_Ioo.1, hr₀_pos]
  -- Step 5: Run CM II Theorem 0.4 + Proposition 4.15 on `U_sm`!
  obtain ⟨Rbar, T, Ψ_sm, u₀, α₀, hRbar_pos, hRbar_mem, hmg₀_sm, hinj₀_sm,
      ⟨w₀, hw₀_mem, hdist_w₀⟩, hsep₀⟩ :=
    hCM2 Usm₀ g_sm Y_sm Nsm y_sm hr₀_pos hEmbsm hSmsm hIsosm hRegsm hMinsm hConfsm Tsm
      hNsmc hNsmu hNsmp hYsm_y hK_y hProp_sm hCurv_sm hComp_sm
  -- Step 6: Generic transverse big disk `U_big` (`R_big ∈ (3/4 R_loc, R_loc)`) for CM I Theorem 0.3.
  have haway_big : ∀ q ∈ frontier V, R_loc < dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) := by
    intro q hq
    have hsph : dist (coordinateToEuclidean (Y q)) 0 = 2 * r := mem_sphere.mp (d.frontierOnSphere q hq)
    have htri := dist_triangle (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) 0
    linarith only [hsph, htri, hinside]
  obtain ⟨R_big, hRbig_Ioo, hRbig_trans, hRbig_comp⟩ :=
    thin_slab_transverse_subball_closed_disk_generic d.closedEmbedding.continuous d.regular d.minimal
      d.openV H_V hH_V (coordinateToEuclidean (Y y)) (show (0 : ℝ) < 3 / 4 * R_loc by positivity)
      (show 3 / 4 * R_loc < R_loc by linarith only [hRloc_pos]) haway_big
  have hRbig_pos : 0 < R_big := lt_trans (by positivity) hRbig_Ioo.1
  obtain ⟨hUbig_open, hy_Ubig, _, _, hUbig_maps, hUbig_fr, hUbig_disk⟩ :=
    hRbig_comp y pair.memV (mem_ball_self hRbig_pos)
  let U_big : Set M := connectedComponentIn (V ∩ (coordinateToEuclidean ∘ Y) ⁻¹'
    ball (coordinateToEuclidean (Y y)) R_big) y
  have hRsm_lt_Rbig : R_sm < R_big := by
    have h4r₀ : R₀ ≤ s := by rw [hR₀def, hr₀def]; nlinarith only [hlam3, hs_pos]
    linarith only [hRsm_Ioo.2, h4r₀, h32s_lt, hRbig_Ioo.1, hs_pos]
  have hUsm_sub_Ubig : U_sm ⊆ U_big :=
    isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn ⟨pair.memV, mem_ball_self hRsm_pos⟩)
      ((connectedComponentIn_subset _ _).trans (inter_subset_inter_right V
        (preimage_mono (ball_subset_ball hRsm_lt_Rbig.le))))
  have hUbig_sub_Rloc : U_big ⊆ thinSlabExtrinsicBallComponent Y V y R_loc :=
    isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn ⟨pair.memV, mem_ball_self hRbig_pos⟩)
      ((connectedComponentIn_subset _ _).trans (inter_subset_inter_right V
        (preimage_mono (ball_subset_ball hRbig_Ioo.2.le))))
  -- Lift `(Ψ_sm, u₀)` from `Usm₀` to `M`.
  let Ψ₀ : ℂ → M := fun w => (Ψ_sm w).1
  have hmg₀_M : AlmostFlatMultigraph (fun q => Y q - Y y) (surfaceCurvatureScale Y) T Ψ₀ u₀
      Rbar (ω₁ * Rbar) α₀ N_in ε_in := by
    have hεmin : min ε_in (1 / 10 : ℝ) ≤ ε_in := min_le_left _ _
    have hεmin_nn : 0 ≤ min ε_in (1 / 10 : ℝ) := (lt_min hε_in (by norm_num)).le
    refine ⟨hmg₀_sm.orthogonal, continuous_subtype_val.comp_continuousOn hmg₀_sm.continuous,
      hmg₀_sm.graph, hmg₀_sm.smooth, hmg₀_sm.minimal, ?_, ?_⟩
    · intro w hw
      exact (hmg₀_sm.gradient w hw).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hεmin_nn hεmin 2) (Real.exp_pos _).le)
    · intro w hw
      have hc := hmg₀_sm.curvature w hw
      rw [hCurvEqsm (Ψ_sm w), cm4ThmII22_curvatureScale_sub d.regular d.minimal y (Ψ_sm w).1] at hc
      exact hc.trans hεmin
  have hmaps₀_Ubig : ∀ w ∈ almostFlatLogRegion Rbar (ω₁ * Rbar) α₀ N_in, Ψ₀ w ∈ U_big :=
    fun w _ => hUsm_sub_Ubig (Ψ_sm w).2
  have hinj₀_M : InjOn Ψ₀ (almostFlatLogRegion Rbar (ω₁ * Rbar) α₀ N_in) :=
    fun w₁ hw₁ w₂ hw₂ heq => hinj₀_sm hw₁ hw₂ (Subtype.ext heq)
  have hu₀_center : |u₀ w₀| ≤ 4 * Rbar := by
    have hdist_ext : dist (coordinateToEuclidean (Y_sm (Ψ_sm w₀))) (coordinateToEuclidean (Y_sm y_sm)) ≤
        4 * Rbar := by
      have hed : edist (coordinateToEuclidean (Y_sm y_sm)) (coordinateToEuclidean (Y_sm (Ψ_sm w₀))) ≤
          ENNReal.ofReal (4 * Rbar) := by
        let instRB : RiemannianBundle (TangentSpace 𝓘(ℝ,ℂ) : Usm₀ → Type _) := ⟨g_sm.toRiemannianMetric⟩
        have hle := edist_le_riemannianEDist_of_differential_bound
          ((coordinateToEuclidean.contDiff.contMDiff.comp hSmsm).of_le (by simp))
          (fun z v => by
            change ‖mvfderiv 𝓘(ℝ,ℂ) (coordinateToEuclidean ∘ Y_sm) z v‖ ≤ ‖v‖
            rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]
            have heq : ⟪mvfderiv 𝓘(ℝ,ℂ) (coordinateToEuclidean ∘ Y_sm) z v,
                mvfderiv 𝓘(ℝ,ℂ) (coordinateToEuclidean ∘ Y_sm) z v⟫ = g_sm.inner z v v := by
              rw [← hIsosm z v v]; rfl
            rw [heq]; rfl) y_sm (Ψ_sm w₀)
        exact hle.trans hdist_w₀
      rw [edist_comm, edist_dist] at hed
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hed
    rw [hYsm_y, map_zero, dist_zero_right] at hdist_ext
    have hnormSq : ‖coordinateToEuclidean (Y_sm (Ψ_sm w₀))‖ ^ 2 =
        (Real.exp w₀.re) ^ 2 + u₀ w₀ ^ 2 := by
      have h1 : ⟪coordinateToEuclidean (Y_sm (Ψ_sm w₀)), coordinateToEuclidean (Y_sm (Ψ_sm w₀))⟫ =
          ‖coordinateToEuclidean (Y_sm (Ψ_sm w₀))‖ ^ 2 := real_inner_self_eq_norm_sq _
      rw [← h1, coordinateToEuclidean_apply, EuclideanSpace.inner_toLp_toLp, star_trivial,
        ← hmg₀_sm.orthogonal, hmg₀_sm.graph w₀ hw₀_mem]
      simp only [dotProduct, Fin.sum_univ_three, logarithmicGraph, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Complex.exp_re, Complex.exp_im]
      have hcs := Real.cos_sq_add_sin_sq w₀.im
      nlinarith only [hcs]
    have hsq_le : |u₀ w₀| ^ 2 ≤ (4 * Rbar) ^ 2 := by
      rw [sq_abs]
      have h2 := pow_le_pow_left₀ (norm_nonneg _) hdist_ext 2
      rw [hnormSq] at h2
      nlinarith only [h2, sq_nonneg (Real.exp w₀.re)]
    exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp hsq_le
  have hscale_03 : 2 * ω₁ * Ω * Rbar < R_big := by
    have h1 : 2 * ω₁ * Ω * (c_hi * lam) ≤ 1 := by
      have hm := mul_le_mul_of_nonneg_left hlam6 (by positivity : 0 ≤ 2 * ω₁ * Ω * c_hi)
      have h2 : 2 * ω₁ * Ω * c_hi * (1 / (2 * ω₁ * Ω * c_hi)) = 1 := by
        field_simp [hω₁_gt1.ne', (show (0 : ℝ) < Ω by linarith).ne', hchi_pos.ne']
      linarith only [hm, h2]
    have hRbar_hi : Rbar ≤ c_hi * lam * s := by rw [mul_assoc, ← hr₀def]; exact hRbar_mem.2
    have h2 : 2 * ω₁ * Ω * Rbar ≤ s := by
      have hm := mul_le_mul_of_nonneg_left hRbar_hi (by positivity : 0 ≤ 2 * ω₁ * Ω)
      nlinarith only [hm, h1, hs_pos]
    linarith only [h2, h32s_lt, hRbig_Ioo.1, hs_pos]
  -- Step 7: Invoke CM I Theorem 0.3 for `N + 2` sheets inside `U_big`!
  obtain ⟨Ψ, u, α_wide, hα₀le, hα_hi, hmg_wide, hmaps_wide, hinj_wide, hoverlap⟩ :=
    h03 M Y d.closedEmbedding d.regular d.minimal U_big y R_big Rbar hUbig_open hy_Ubig
      hRbig_pos hRbar_pos hUbig_disk hUbig_maps hUbig_fr hRbig_trans hscale_03
      T Ψ₀ u₀ α₀ hmg₀_M hmaps₀_Ubig hinj₀_M ⟨w₀, hw₀_mem, hu₀_center⟩
  -- Step 8: Restrict to the middle `N` sheets (`α = α_wide + 2π`) over `(s / 2, R_loc / (2 * C₂))`.
  let α : ℝ := α_wide + 2 * Real.pi
  have hr_base_le : 2 * d_in * Rbar ≤ s / 4 := by
    have h1 : 8 * d_in * c_hi * lam ≤ 1 := by
      have hm := mul_le_mul_of_nonneg_left hlam4 (by positivity : 0 ≤ 8 * d_in * c_hi)
      have h2 : 8 * d_in * c_hi * (1 / (8 * d_in * c_hi)) = 1 := by
        field_simp [(show (0 : ℝ) < d_in by linarith).ne', hchi_pos.ne']
      linarith only [hm, h2]
    have hRbar_hi : Rbar ≤ c_hi * lam * s := by rw [mul_assoc, ← hr₀def]; exact hRbar_mem.2
    have hm := mul_le_mul_of_nonneg_left hRbar_hi (by positivity : 0 ≤ 8 * d_in)
    nlinarith only [hm, h1, hs_pos]
  have hd_in_lt_s4 : d_in * Rbar ≤ s / 4 := by
    have hpos : 0 < d_in * Rbar := by positivity
    linarith only [hr_base_le, hpos, hs_pos]
  have houter_le : R_loc / (2 * C₂) ≤ R_big / Ω := by
    have hΩpos : 0 < Ω := by linarith only [hΩ_gt]
    rw [div_le_div_iff₀ (by positivity) hΩpos]
    have h1 : 3 / 4 * R_loc * (2 * C₂) = (3 / 2 : ℝ) * R_loc * C₂ := by ring
    have h2 : R_loc * Ω ≤ R_loc * C₂ := mul_le_mul_of_nonneg_left hΩleC₂ hRloc_pos.le
    have h3 : (3 / 4 : ℝ) * R_loc * (2 * C₂) < R_big * (2 * C₂) :=
      mul_lt_mul_of_pos_right hRbig_Ioo.1 (by positivity)
    nlinarith only [h1, h2, h3, hRloc_pos, hC₂pos]
  have hsub_reg : almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) α N ⊆
      almostFlatLogRegion (d_in * Rbar) (R_big / Ω) α_wide (N + 2) := by
    intro w hw
    have hlog_lo : Real.log (d_in * Rbar) ≤ Real.log (s / 4) :=
      Real.log_le_log (by positivity) hd_in_lt_s4
    have hlog_hi : Real.log (R_loc / (2 * C₂)) ≤ Real.log (R_big / Ω) :=
      Real.log_le_log (by positivity) houter_le
    have hpi : 0 < Real.pi := Real.pi_pos
    have hα_top : α + 2 * Real.pi * (N : ℝ) < α_wide + 2 * Real.pi * ((N + 2 : ℕ) : ℝ) := by
      dsimp only [α]; push_cast; linarith only [hpi]
    exact ⟨lt_of_le_of_lt hlog_lo hw.1, lt_of_lt_of_le hw.2.1 hlog_hi,
      lt_trans (by dsimp only [α]; linarith only [hpi]) hw.2.2.1,
      lt_trans hw.2.2.2 hα_top⟩
  have hmg_final : AlmostFlatMultigraph (fun q => Y q - Y y) (surfaceCurvatureScale Y) T Ψ u
      (s / 4) (R_loc / (2 * C₂)) α N ε :=
    ⟨hmg_wide.orthogonal, hmg_wide.continuous.mono hsub_reg,
      fun w hw => hmg_wide.graph w (hsub_reg hw),
      fun w hw => hmg_wide.smooth w (hsub_reg hw),
      fun w hw => hmg_wide.minimal w (hsub_reg hw),
      fun w hw => hmg_wide.gradient w (hsub_reg hw),
      fun w hw => hmg_wide.curvature w (hsub_reg hw)⟩
  -- Step 9: Verify `sep_inner` via `cm4ThmII22_harnack_sep`!
  have hsep_inner : ∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) α N,
      w + logarithmicGraphStep ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) α N →
      w.re = Real.log s → C₃ * s ≤ |sublinearSepSeparation u w| := by
    have h2s_lt : 2 * s < R_big / Ω := by
      have h2s_le : 2 * s < R_loc / (2 * C₂) := by
        rw [lt_div_iff₀ (by positivity)]; linarith only [hscale]
      exact lt_of_lt_of_le h2s_le houter_le
    have hratio : s / (2 * d_in * Rbar) ≤ M_ratio := by
      have hlo : 2 * d_in * c_lo * lam * s ≤ 2 * d_in * Rbar := by
        have hRbar_lo : c_lo * lam * s ≤ Rbar := by rw [mul_assoc, ← hr₀def]; exact hRbar_mem.1
        have hm := mul_le_mul_of_nonneg_left hRbar_lo (by positivity : 0 ≤ 2 * d_in)
        linarith only [hm]
      have h1 : s / (2 * d_in * Rbar) ≤ 1 / (2 * d_in * c_lo * lam) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        linarith only [hlo]
      exact h1.trans (le_max_right _ _)
    have hsep_base : ∀ z ∈ almostFlatLogRegion (d_in * Rbar) (R_big / Ω) α_wide (N + 2),
        z + logarithmicGraphStep ∈ almostFlatLogRegion (d_in * Rbar) (R_big / Ω) α_wide (N + 2) →
        z.re = Real.log (2 * d_in * Rbar) → β * Rbar ≤ |u (z + logarithmicGraphStep) - u z| := by
      intro z hz hz' hre_b
      have h2_lt_ω : 2 * d_in * Rbar < ω₁ * Rbar := by nlinarith only [hω₁_ge, hd_in, hRbar_pos]
      have hlog_hi : Real.log (2 * d_in * Rbar) < Real.log (ω₁ * Rbar) :=
        Real.log_lt_log (by positivity) h2_lt_ω
      have hz_ov : z ∈ almostFlatLogRegion (d_in * Rbar) (ω₁ * Rbar) α_wide (N + 2) :=
        ⟨hz.1, by rw [hre_b]; exact hlog_hi, hz.2.2.1, hz.2.2.2⟩
      have hz'_ov : z + logarithmicGraphStep ∈
          almostFlatLogRegion (d_in * Rbar) (ω₁ * Rbar) α_wide (N + 2) :=
        ⟨hz'.1, by simpa [logarithmicGraphStep, hre_b] using hlog_hi, hz'.2.2.1, hz'.2.2.2⟩
      have hz_init : z ∈ almostFlatLogRegion Rbar (ω₁ * Rbar) α₀ N_in :=
        ⟨lt_of_le_of_lt (Real.log_le_log hRbar_pos (by nlinarith only [hd_in, hRbar_pos])) hz_ov.1,
          hz_ov.2.1, lt_of_le_of_lt hα₀le hz_ov.2.2.1, lt_of_lt_of_le hz_ov.2.2.2 hα_hi⟩
      have hz'_init : z + logarithmicGraphStep ∈ almostFlatLogRegion Rbar (ω₁ * Rbar) α₀ N_in :=
        ⟨lt_of_le_of_lt (Real.log_le_log hRbar_pos (by nlinarith only [hd_in, hRbar_pos])) hz'_ov.1,
          hz'_ov.2.1, lt_of_le_of_lt hα₀le hz'_ov.2.2.1, lt_of_lt_of_le hz'_ov.2.2.2 hα_hi⟩
      rw [(hoverlap z hz_ov).2, (hoverlap (z + logarithmicGraphStep) hz'_ov).2]
      exact hsep₀ z hz_init hz'_init
    have hXinj : Injective (fun q => Y q - Y y) :=
      (Homeomorph.subRight (Y y)).injective.comp d.closedEmbedding.injective
    have hh := cm4ThmII22_harnack_sep hXinj (by positivity) hε.le hε1000 hmg_wide hinj_wide
      (r_base := 2 * d_in * Rbar) (s := s) (M_ratio := M_ratio) (β := β) (Rbar := Rbar)
      (by linarith) (by linarith only [hr_base_le, hs_pos]) h2s_lt hratio hsep_base
      (r_mid_lo := s / 4) (r_mid_hi := R_loc / (2 * C₂))
    intro w hw hw' hre_s
    have h1 := hh w hw hw' hre_s
    have hRbar_lo : c_lo * lam * s ≤ Rbar := by rw [mul_assoc, ← hr₀def]; exact hRbar_mem.1
    have h2 : C₃ * s ≤ minimalGraphSeparationHarnackConstant ^ (-(n_H : ℤ)) * (β * Rbar) := by
      rw [hC₃def]
      have hmul := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hRbar_lo hβ_pos.le)
        (zpow_nonneg hCH_pos.le (-(n_H : ℤ)))
      have heq : minimalGraphSeparationHarnackConstant ^ (-(n_H : ℤ)) * (β * c_lo * lam) * s =
          minimalGraphSeparationHarnackConstant ^ (-(n_H : ℤ)) * (β * (c_lo * lam * s)) := by ring
      rw [heq]
      exact hmul
    exact h2.trans h1
  -- Step 10: Verify `near_center` via `cm2_multigraph_intrinsic_dist_le` + `cm4ThmII22_radial_edist_le`!
  have hnear_center : ∃ θ₀ : ℝ, α < θ₀ ∧ θ₀ < α + 2 * Real.pi * (N : ℝ) ∧
      thinSlabIntrinsicEDist d y (Ψ ((Real.log s : ℂ) + (θ₀ : ℂ) * I)) ≤ ENNReal.ofReal (2 * s) := by
    let θ₀ : ℝ := α + Real.pi
    have hpi : 0 < Real.pi := Real.pi_pos
    have hθlo : α < θ₀ := by dsimp only [θ₀]; linarith only [hpi]
    have hθhi : θ₀ < α + 2 * Real.pi * (N : ℝ) := by
      have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      dsimp only [θ₀]; nlinarith only [hN3, hpi]
    refine ⟨θ₀, hθlo, hθhi, ?_⟩
    let w₁ : ℂ := (Real.log (2 * d_in * Rbar) : ℂ) + (θ₀ : ℂ) * I
    let w_s : ℂ := (Real.log s : ℂ) + (θ₀ : ℂ) * I
    have hw₁_ov : w₁ ∈ almostFlatLogRegion (d_in * Rbar) (ω₁ * Rbar) α_wide (N + 2) := by
      have hre : w₁.re = Real.log (2 * d_in * Rbar) := by simp [w₁]
      have him : w₁.im = θ₀ := by simp [w₁]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hre]; exact Real.log_lt_log (by positivity) (by nlinarith only [hd_in, hRbar_pos])
      · rw [hre]; exact Real.log_lt_log (by positivity) (by nlinarith only [hω₁_ge, hd_in, hRbar_pos])
      · rw [him]; dsimp only [θ₀, α]; linarith only [hpi]
      · rw [him]; dsimp only [θ₀, α]
        have hcast : α_wide + 2 * Real.pi + Real.pi < α_wide + 2 * Real.pi * ((N + 2 : ℕ) : ℝ) := by
          have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          push_cast; nlinarith only [hN3, hpi]
        exact hcast
    have hw₁_init : w₁ ∈ almostFlatLogRegion Rbar (ω₁ * Rbar) α₀ N_in :=
      ⟨lt_of_le_of_lt (Real.log_le_log hRbar_pos (by nlinarith only [hd_in, hRbar_pos])) hw₁_ov.1,
        hw₁_ov.2.1, lt_of_le_of_lt hα₀le hw₁_ov.2.2.1, lt_of_lt_of_le hw₁_ov.2.2.2 hα_hi⟩
    have hmg₀_10 : AlmostFlatMultigraph Y_sm (surfaceCurvatureScale Y_sm) T Ψ_sm u₀
        Rbar (ω₁ * Rbar) α₀ N_in (1 / 10) := by
      have hle : min ε_in (1 / 10 : ℝ) ≤ 1 / 10 := min_le_right _ _
      have hnn : 0 ≤ min ε_in (1 / 10 : ℝ) := (lt_min hε_in (by norm_num)).le
      exact ⟨hmg₀_sm.orthogonal, hmg₀_sm.continuous, hmg₀_sm.graph, hmg₀_sm.smooth, hmg₀_sm.minimal,
        fun z hz => (hmg₀_sm.gradient z hz).trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ hnn hle 2) (Real.exp_pos _).le),
        fun z hz => (hmg₀_sm.curvature z hz).trans hle⟩
    have hseg01 := cm2_multigraph_intrinsic_dist_le g_sm hEmbsm hSmsm hIsosm hRegsm hRbar_pos
      hω₁_gt1 hmg₀_10 hw₀_mem hw₁_init
    have hdist_sm1 : riemannianEDistOf g_sm y_sm (Ψ_sm w₁) ≤ ENNReal.ofReal (D_near * Rbar) := by
      have htri := riemannianEDistOf_triangle g_sm y_sm (Ψ_sm w₀) (Ψ_sm w₁)
      refine (htri.trans (add_le_add hdist_w₀ hseg01)).trans ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by rw [hDnear_def]; ring_nf; rfl)
    have hdist_M1 : thinSlabIntrinsicEDist d y (Ψ w₁) ≤ ENNReal.ofReal ((1 / 2 : ℝ) * s) := by
      have hpush := cm4ThmII22_edist_le_of_subdisk d y g_sm (Subtype.val : Usm₀ → M) hSmsm hIsosm
        y_sm (Ψ_sm w₁)
      have hΨeq : Ψ w₁ = (Ψ_sm w₁).1 := (hoverlap w₁ hw₁_ov).1
      rw [hΨeq]
      refine (hpush.trans hdist_sm1).trans (ENNReal.ofReal_le_ofReal ?_)
      have h1 : 2 * D_near * c_hi * lam ≤ 1 := by
        have hm := mul_le_mul_of_nonneg_left hlam5 (by positivity : 0 ≤ 2 * D_near * c_hi)
        have h2 : 2 * D_near * c_hi * (1 / (2 * D_near * c_hi)) = 1 := by
          field_simp [hDnear_pos.ne', hchi_pos.ne']
        linarith only [hm, h2]
      have hRbar_hi : Rbar ≤ c_hi * lam * s := by rw [mul_assoc, ← hr₀def]; exact hRbar_mem.2
      have hm := mul_le_mul_of_nonneg_left hRbar_hi hDnear_pos.le
      nlinarith only [hm, h1, hs_pos]
    have hrad := cm4ThmII22_radial_edist_le d y (by positivity) hε.le hε1000 hmg_wide
      (r₁ := 2 * d_in * Rbar) (r₂ := s) (θ₀ := θ₀)
      (by nlinarith only [hd_in, hRbar_pos]) (by linarith only [hr_base_le, hs_pos])
      (by
        have h2s_le : 2 * s < R_loc / (2 * C₂) := by
          rw [lt_div_iff₀ (by positivity)]; linarith only [hscale]
        linarith only [h2s_le, houter_le, hs_pos])
      (by dsimp only [θ₀, α]; linarith only [hpi])
      (by
        have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        dsimp only [θ₀, α]; push_cast; nlinarith only [hN3, hpi])
    have htriM := thinSlabIntrinsicEDist_triangle d y (Ψ w₁) (Ψ w_s)
    refine (htriM.trans (add_le_add hdist_M1 hrad)).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by nlinarith only [hr_base_le, hs_pos])]
    exact ENNReal.ofReal_le_ofReal (by
      have hpos : 0 < 2 * d_in * Rbar := by positivity
      linarith only [hpos, hs_pos])
  exact ⟨⟨T, Ψ, u, α, hmg_final,
    fun w hw => hUbig_sub_Rloc (hmaps_wide w (hsub_reg hw)),
    hinj_wide.mono hsub_reg, hsep_inner, hnear_center⟩⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm4_thm_II_2_2_of_cm1_thm03
