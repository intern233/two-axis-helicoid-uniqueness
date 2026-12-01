import TwoAxisHelicoid.ThinSlabPart3Interfaces
import TwoAxisHelicoid.CM4LemmaII21
import TwoAxisHelicoid.PStarDirectT5Curves
import TwoAxisHelicoid.ExponentialPolarArea

/-!
# PStar Surface Bridge, Module 1: Core Chord–Arc (`R₁`) and Sturm–Liouville Ball Area on `(V₀, g, YV)`

Connects `ThinSlabVerticalDisk` + `ThinSlabPairIII11` to `CM4LemmaII21`, `ExponentialPolarArea`,
and `PStarDirectT5Curves` / `PStarLocalizedL1` on the conformal minimal disk `(V₀, g, YV)`:

1. **Scale-invariant CM IV Lemma II.2.1 (`pstarSurfaceCoreRadius`, `cm4LemmaII21Radius_scale`,
   `pstar_surface_chord_arc_core`)**: fixes `R₁(C₁) := cm4LemmaII21Radius (2 * C₁) 8 + 2 ≥ 8`
   and proves `Σ_{y, 8 * s} ⊆ ℬ_{(R₁ - 1) * s}(y)` and `surfaceCurvatureScale Y q ≤ 2 * C₁ / s`
   on `Σ_{y, 8 * s}`.
2. **Intrinsic normal-ball Riemannian volume & Sturm–Liouville area bounds
   (`pstar_surface_ball_measure_eq`, `pstar_surface_ball_area_lower`,
   `pstar_surface_ball_area_upper`, `pstar_surface_ball_area_upper_scaled`,
   `pstar_surface_core_area_bound`)**: proves both the `K ≤ 0` lower bound `π r² ≤ Area(ℬ_r(p))`
   and the exact Sturm–Liouville upper bound `Area(ℬ_r(p)) ≤ (2π / K₀²) (cosh(K₀ r) - 1)` from
   `κ ≤ K₀` on `ℬ̄_r(p)` (used for Step 2, `σ₁` tubular cover, and all `$S$-only` Lemma D balls).
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
section PStarSurfaceSturm

open Set Function Bundle Manifold Complex Filter Metric MeasureTheory Topology InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis
open scoped Manifold ContDiff Topology ENNReal TwoAxisHelicoid.PlateauOperators RealInnerProductSpace

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-! ## 1. Scale-invariant CM IV Lemma II.2.1 core radius `R₁(C₁)` -/

/-- Explicit intrinsic radius factor `R₁(C₁) = cm4LemmaII21Radius (2 * C₁) 8 + 2` for `(III.1.1')`. -/
def pstarSurfaceCoreRadius (C₁ : ℝ) : ℝ :=
  cm4LemmaII21Radius (2 * C₁) 8 + 2

theorem pstarSurfaceCoreRadius_ge_8 (C₁ : ℝ) : 8 ≤ pstarSurfaceCoreRadius C₁ := by
  unfold pstarSurfaceCoreRadius cm4LemmaII21Radius
  have hChs := cm4HalfStableFactor_gt_288048
  have hn : (0 : ℝ) ≤ (thinSlabPackingCard 8 (cm4LemmaII21PackEps (2 * C₁) 8) : ℝ) :=
    Nat.cast_nonneg _
  nlinarith only [hChs, hn]

theorem pstarSurfaceCoreRadius_pos (C₁ : ℝ) : 0 < pstarSurfaceCoreRadius C₁ :=
  lt_of_lt_of_le (by norm_num) (pstarSurfaceCoreRadius_ge_8 C₁)

theorem cm4LemmaII21StabRadius_scale (R₀ s : ℝ) :
    cm4LemmaII21StabRadius (R₀ * s) = cm4LemmaII21StabRadius R₀ * s := by
  unfold cm4LemmaII21StabRadius
  ring

theorem cm4LemmaII21CurvBudget_scale (K₀ R₀ : ℝ) {s : ℝ} (hs : 0 < s) :
    cm4LemmaII21CurvBudget (K₀ / s) (R₀ * s) = cm4LemmaII21CurvBudget K₀ R₀ := by
  unfold cm4LemmaII21CurvBudget
  rw [cm4LemmaII21StabRadius_scale]
  field_simp [hs.ne']

theorem cm4LemmaII21PackEps_scale (K₀ R₀ : ℝ) {s : ℝ} (hs : 0 < s) :
    cm4LemmaII21PackEps (K₀ / s) (R₀ * s) = cm4LemmaII21PackEps K₀ R₀ * s := by
  unfold cm4LemmaII21PackEps
  rw [cm4LemmaII21CurvBudget_scale K₀ R₀ hs, cm4LemmaII21StabRadius_scale]
  ring

theorem thinSlabPackingCard_scale (R₀ ε : ℝ) {s : ℝ} (hs : 0 < s) :
    thinSlabPackingCard (R₀ * s) (ε * s) = thinSlabPackingCard R₀ ε := by
  unfold thinSlabPackingCard thinSlabPackingGridSize
  have hdiv : 2 * Real.sqrt 3 * (R₀ * s) / (ε * s) = 2 * Real.sqrt 3 * R₀ / ε := by
    rw [show 2 * Real.sqrt 3 * (R₀ * s) = (2 * Real.sqrt 3 * R₀) * s by ring,
      mul_div_mul_right _ _ hs.ne']
  rw [hdiv]

/-- Exact scale-invariance of `cm4LemmaII21Radius`: `R₁(K₀ / s, R₀ * s) = R₁(K₀, R₀) * s`. -/
theorem cm4LemmaII21Radius_scale (K₀ R₀ : ℝ) {s : ℝ} (hs : 0 < s) :
    cm4LemmaII21Radius (K₀ / s) (R₀ * s) = cm4LemmaII21Radius K₀ R₀ * s := by
  unfold cm4LemmaII21Radius
  rw [cm4LemmaII21PackEps_scale K₀ R₀ hs, thinSlabPackingCard_scale R₀ _ hs]
  ring

/-- **Step 0 (`pstar-hnb-resolution.md` §4): CM IV Lemma II.2.1 on `ThinSlabVerticalDisk`.**
Under `ThinSlabPairIII11 d C₁ (pstarSurfaceCoreRadius C₁) y s`, every point `q ∈ Σ_{y, 8 * s}`
satisfies `d_Σ(y, q) < (R₁ - 1) * s` and `surfaceCurvatureScale Y q ≤ 2 * C₁ / s`. -/
theorem pstar_surface_chord_arc_core {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ C₁ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀) {y : M} {s : ℝ}
    (hC₁ : 0 < C₁) (pair : ThinSlabPairIII11 d C₁ (pstarSurfaceCoreRadius C₁) y s)
    (hinside : dist (coordinateToEuclidean (Y y)) 0 +
      (pstarSurfaceCoreRadius C₁ + 16 * cm4HalfStableFactor + 1) * s < 2 * r) :
    (∀ q ∈ thinSlabExtrinsicBallComponent Y V y (8 * s),
      thinSlabIntrinsicEDist d y q < ENNReal.ofReal ((pstarSurfaceCoreRadius C₁ - 1) * s)) ∧
    (∀ q ∈ thinSlabExtrinsicBallComponent Y V y (8 * s),
      surfaceCurvatureScale Y q ≤ 2 * C₁ / s) := by
  have hs : 0 < s := pair.s_pos
  set R₁ : ℝ := pstarSurfaceCoreRadius C₁ with hR₁_def
  set R_ca : ℝ := cm4LemmaII21Radius (2 * C₁ / s) (8 * s) with hRca_def
  have hRca_eq : R_ca = (R₁ - 2) * s := by
    rw [hRca_def, cm4LemmaII21Radius_scale (2 * C₁) 8 hs, hR₁_def, pstarSurfaceCoreRadius]
    ring
  have hRca_pos : 0 < R_ca := cm4LemmaII21Radius_pos _ (by positivity)
  have hR₁_pos : 0 < R₁ := pstarSurfaceCoreRadius_pos C₁
  have hChs_ge : 288048 ≤ cm4HalfStableFactor := cm4HalfStableFactor_gt_288048
  -- Unpack the conformal disk structure on `V₀ = ⟨V, d.openV⟩`.
  let V₀ : TopologicalSpace.Opens M := ⟨V, d.openV⟩
  let YV : V₀ → Fin 3 → ℝ := fun v => Y v.1
  obtain ⟨hDisk, S, N_unit, hManC, hManR, hSigma, hPreconn, hT2TB, g,
    hEmbYV, hSmoothYV, hIso, hRegV, hMinV, hConfV, hNcont, hNunit, hNperp,
    hCurvEq, hProper, hCompact, hEdistAgree⟩ := thin_slab_conformal_disk_structure d
  let _ : ChartedSpace ℂ V₀ := S
  let _ : IsManifold 𝓘(ℂ,ℂ) ω V₀ := hManC
  let _ : IsManifold 𝓘(ℝ,ℂ) ∞ V₀ := hManR
  let _ : SigmaCompactSpace V₀ := hSigma
  let _ : PreconnectedSpace V₀ := hPreconn
  let _ : T2Space (TangentBundle 𝓘(ℝ,ℂ) V₀) := hT2TB
  let yV : V₀ := ⟨y, pair.memV⟩
  have hinside_Rca : dist (coordinateToEuclidean (Y yV.1)) 0 + R_ca < 2 * r := by
    rw [hRca_eq]
    nlinarith only [hinside, hChs_ge, hs]
  have hinside_R1s : dist (coordinateToEuclidean (Y yV.1)) 0 + R₁ * s < 2 * r := by
    nlinarith only [hinside, hChs_ge, hs]
  have hcomp_Rca : IsCompact {q : V₀ | riemannianEDistOf g yV q ≤ ENNReal.ofReal R_ca} :=
    hCompact yV hRca_pos.le hinside_Rca
  have hproper_Rca : ∀ q : V₀, riemannianEDistOf g yV q ≤ ENNReal.ofReal R_ca →
      IsClosed (range YV ∩ closedBall (YV q) (2 * cm4LemmaII21StabRadius (8 * s))) := by
    intro q hq
    have hq_lt : riemannianEDistOf g yV q < ENNReal.ofReal (R₁ * s) :=
      hq.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by rw [hRca_eq]; nlinarith only [hs]))
    have hq_M : thinSlabIntrinsicEDist d y q.1 < ENNReal.ofReal (R₁ * s) :=
      (hEdistAgree yV (by positivity) hinside_R1s q).mp hq_lt
    have hdist_qy : dist (coordinateToEuclidean (Y q.1)) (coordinateToEuclidean (Y y)) ≤ R₁ * s := by
      rw [dist_comm]
      exact dist_le_of_thinSlabIntrinsicEDist_le d (by positivity) hq_M.le
    have htri := dist_triangle (coordinateToEuclidean (Y q.1)) (coordinateToEuclidean (Y y)) 0
    have hstab_eq : 2 * (2 * cm4LemmaII21StabRadius (8 * s)) = 16 * cm4HalfStableFactor * s := by
      unfold cm4LemmaII21StabRadius; ring
    refine hProper q (by linarith [cm4LemmaII21StabRadius_pos (show (0 : ℝ) < 8 * s by positivity)]) ?_
    rw [hstab_eq]
    nlinarith only [htri, hdist_qy, hinside, hs]
  have hcurv_Rca : ∀ q : V₀, riemannianEDistOf g yV q ≤ ENNReal.ofReal R_ca →
      surfaceCurvatureScale YV q ≤ 2 * C₁ / s := by
    intro q hq
    have hq_lt : riemannianEDistOf g yV q < ENNReal.ofReal (R₁ * s) :=
      hq.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by rw [hRca_eq]; nlinarith only [hs]))
    have hq_M : thinSlabIntrinsicEDist d y q.1 < ENNReal.ofReal (R₁ * s) :=
      (hEdistAgree yV (by positivity) hinside_R1s q).mp hq_lt
    rw [hCurvEq q]
    have h1 := pair.intrinsic_controlled q.1 hq_M.le
    rw [pair.scale_eq] at h1
    exact h1.trans_eq (by ring)
  have hca := cm4_lemma_II_2_1_chord_arc g hEmbYV hSmoothYV hIso hRegV hMinV hConfV
    hDisk hNcont hNunit hNperp yV (by positivity : (0 : ℝ) < 2 * C₁ / s)
    (by positivity : (0 : ℝ) < 8 * s) hcomp_Rca hproper_Rca hcurv_Rca
  have hlt_all : ∀ q ∈ thinSlabExtrinsicBallComponent Y V y (8 * s),
      thinSlabIntrinsicEDist d y q < ENNReal.ofReal ((R₁ - 1) * s) := by
    intro q hq
    have hqV : q ∈ V := (connectedComponentIn_subset _ _ hq).1
    let qV : V₀ := ⟨q, hqV⟩
    have hq_in_compV : qV ∈ connectedComponentIn
        ((coordinateToEuclidean ∘ YV) ⁻¹' ball (coordinateToEuclidean (YV yV)) (8 * s)) yV := by
      -- Pull back the connected component `Σ_{y, 8 * s} ⊆ V` along `Subtype.val : V₀ → M`.
      let S_M : Set M := thinSlabExtrinsicBallComponent Y V y (8 * s)
      let S_V : Set V₀ := (Subtype.val : V₀ → M) ⁻¹' S_M
      have hS_preconn : IsPreconnected S_V := by
        intro u v hu hv hsub hnu hnv
        have hopen : IsOpenMap (Subtype.val : V₀ → M) := V₀.isOpen.isOpenMap_subtype_val
        have hM_sub : S_M ⊆ Subtype.val '' u ∪ Subtype.val '' v := by
          intro x hx
          have hxV : x ∈ V := (connectedComponentIn_subset _ _ hx).1
          rcases hsub (show (⟨x, hxV⟩ : V₀) ∈ S_V from hx) with hxu | hxv
          · exact Or.inl ⟨⟨x, hxV⟩, hxu, rfl⟩
          · exact Or.inr ⟨⟨x, hxV⟩, hxv, rfl⟩
        rcases hnu with ⟨a, haS, hau⟩
        rcases hnv with ⟨b, hbS, hbv⟩
        obtain ⟨x, hxS, ⟨a', ha'u, rfl⟩, ⟨b', hb'v, hEq⟩⟩ :=
          isPreconnected_connectedComponentIn (Subtype.val '' u) (Subtype.val '' v)
            (hopen u hu) (hopen v hv) hM_sub ⟨a.1, haS, a, hau, rfl⟩ ⟨b.1, hbS, b, hbv, rfl⟩
        have hab : b' = a' := Subtype.ext hEq
        exact ⟨a', hxS, ha'u, hab ▸ hb'v⟩
      have hyV_mem : yV ∈ S_V := mem_connectedComponentIn ⟨pair.memV, mem_ball_self (by positivity)⟩
      have hS_sub : S_V ⊆ (coordinateToEuclidean ∘ YV) ⁻¹' ball (coordinateToEuclidean (YV yV)) (8 * s) :=
        fun x hx => (connectedComponentIn_subset _ _ hx).2
      exact hS_preconn.subset_connectedComponentIn hyV_mem hS_sub hq
    have hlt_g : riemannianEDistOf g yV qV < ENNReal.ofReal R_ca := hca qV hq_in_compV
    have hlt_g' : riemannianEDistOf g yV qV < ENNReal.ofReal ((R₁ - 1) * s) :=
      hlt_g.trans_le (ENNReal.ofReal_le_ofReal (by rw [hRca_eq]; nlinarith only [hs]))
    have hinside' : dist (coordinateToEuclidean (Y yV.1)) 0 + (R₁ - 1) * s < 2 * r := by
      nlinarith only [hinside, hChs_ge, hs]
    exact (hEdistAgree yV (by nlinarith only [pstarSurfaceCoreRadius_ge_8 C₁, hR₁_def, hs]) hinside' qV).mp hlt_g'
  refine ⟨hlt_all, fun q hq => ?_⟩
  have h1 := pair.intrinsic_controlled q
    ((hlt_all q hq).le.trans (ENNReal.ofReal_le_ofReal (by nlinarith only [hs])))
  rw [pair.scale_eq] at h1
  exact h1.trans_eq (by ring)

/-! ## 2. Riemannian Volume & Sturm–Liouville Intrinsic Ball Area Bounds on `(M, g, Y)` -/

section IntrinsicBallArea

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)] [PreconnectedSpace M]

private local instance pstarSturmMeasurableSpace : MeasurableSpace M := borel M
private local instance pstarSturmBorelSpace : BorelSpace M := ⟨rfl⟩

/-- Exact identification of the Riemannian volume of an open intrinsic ball `ℬ_r(p)` with the
Cartesian exponential area integral on `ball (0 : ℂ) r`. -/
theorem pstar_surface_ball_measure_eq
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smoothY : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (q : M) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q w⟫ =
        g.inner q v w)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (hM : M ≃ₜ ℂ) (p : M) {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (compact : IsCompact {q : M | riemannianEDistOf g p q ≤ ENNReal.ofReal (3 * R)}) :
    riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g
        {q : M | riemannianEDistOf g p q < ENNReal.ofReal r} =
      ENNReal.ofReal
        (∫ z in ball (0 : ℂ) r, metricCartesianAreaDensity (hadamardMetricCoefficients g p) z) := by
  have hR : 0 < R := lt_trans hr hrR
  have nonpos := minimal_nonpos_curv_sectional g smoothY isometric regular minimal
  have domain : ∀ z ∈ ball (0 : ℂ) (3 * R), normalFrame g p z ∈ expDomain g p :=
    fun z hz => framed_exp_domain_of_compact_distance_ball g p compact hz
  have normal : IsNormalIntrinsicBall g p (3 * R) :=
    minimal_nonpos_curv_disk_normal_ball_of_plane g smoothY isometric regular minimal p le_rfl
      compact isOpen_univ ((Homeomorph.Set.univ M).trans hM) (subset_univ _)
  let Uexp : TopologicalSpace.Opens ℂ := ⟨ball (0 : ℂ) (3 * R), isOpen_ball⟩
  have localF : IsLocalDiffeomorphOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (framedExpMap g p) Uexp :=
    (finite_exponential_metric_data g p isOpen_ball domain nonpos).2.2.2.2
  let Φ := injectiveLocalPartialChart Uexp localF normal.injective
  have hΦdef : (Φ : ℂ → M) = framedExpMap g p := injectiveLocalPartialChart_coe Uexp localF normal.injective
  have hsrc : ball (0 : ℂ) (3 * R) ⊆ Φ.source := by
    rw [injectiveLocalPartialChart_source]
    exact Subset.rfl
  obtain ⟨h, hcoeff⟩ := exists_ball_chart_metric_extension g Φ hR hsrc
  let Uball : TopologicalSpace.Opens ℂ := ⟨ball (0 : ℂ) R, isOpen_ball⟩
  have hwithin : (Uball : Set ℂ) ⊆ Φ.source := (ball_subset_ball (by linarith only [hR])).trans hsrc
  have hsame : ∀ (q : Uball) (v w : ℂ), h.inner (q : ℂ) v w =
      g.inner (Φ q) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ (q : ℂ) v) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ (q : ℂ) w) :=
    fun q v w => congrArg (fun B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ => B v w)
      (hcoeff q (ball_subset_closedBall q.property))
  have hint := partialChart_planar_setIntegral g Φ hwithin h hsame (fun _ => (1 : ℝ))
    measurableSet_ball (ball_subset_ball hrR.le)
  have himg : Φ '' ball (0 : ℂ) r = {q : M | riemannianEDistOf g p q < ENNReal.ofReal r} := by
    rw [hΦdef]
    ext q; constructor
    · rintro ⟨z, hz, rfl⟩
      have hz3 : z ∈ ball (0 : ℂ) (3 * R) := ball_subset_ball (by linarith only [hrR, hR]) hz
      show riemannianEDistOf g p (framedExpMap g p z) < ENNReal.ofReal r
      rw [normal.distance z hz3]
      exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr (mem_ball_zero_iff.mp hz)
    · intro hq
      have hq3 : riemannianEDistOf g p q < ENNReal.ofReal (3 * R) :=
        lt_of_lt_of_le hq (ENNReal.ofReal_le_ofReal (by linarith only [hrR, hR]))
      obtain ⟨z, hz3, rfl⟩ := normal.surjective q hq3
      refine ⟨z, mem_ball_zero_iff.mpr ?_, rfl⟩
      have hd : riemannianEDistOf g p (framedExpMap g p z) < ENNReal.ofReal r := hq
      rw [normal.distance z hz3] at hd
      exact (ENNReal.ofReal_lt_ofReal_iff hr).mp hd
  have hcongr : (∫ z in ball (0 : ℂ) r, metricCartesianAreaDensity (planarMetricCoefficients h) z * 1) =
      ∫ z in ball (0 : ℂ) r, metricCartesianAreaDensity (hadamardMetricCoefficients g p) z := by
    apply setIntegral_congr_fun measurableSet_ball
    intro z hz
    dsimp only
    rw [mul_one]
    have hceq : planarMetricCoefficients h z = pullbackMetricCoefficients g Φ z :=
      hcoeff z (ball_subset_closedBall (ball_subset_ball hrR.le hz))
    unfold metricCartesianAreaDensity
    rw [hceq, hΦdef]
    rfl
  rw [himg, hcongr, setIntegral_const, smul_eq_mul, mul_one] at hint
  have hfin : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := 𝓘(ℝ,ℂ)) (M := M) g
  have hsub_comp : {q : M | riemannianEDistOf g p q < ENNReal.ofReal r} ⊆
      {q : M | riemannianEDistOf g p q ≤ ENNReal.ofReal (3 * R)} := fun q hq =>
    le_of_lt (lt_of_lt_of_le hq (ENNReal.ofReal_le_ofReal (by linarith only [hrR, hR])))
  have hne_top : riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g
      {q : M | riemannianEDistOf g p q < ENNReal.ofReal r} ≠ ⊤ :=
    ne_top_of_le_ne_top compact.measure_lt_top.ne (measure_mono hsub_comp)
  rw [← ENNReal.ofReal_toReal hne_top, ← Measure.real_def, hint]

/-- **Lower intrinsic ball area bound (`K ≤ 0`):** `π r² ≤ Area_g(ℬ_r(p))`. -/
theorem pstar_surface_ball_area_lower
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smoothY : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (q : M) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q w⟫ =
        g.inner q v w)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (hM : M ≃ₜ ℂ) (p : M) {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (compact : IsCompact {q : M | riemannianEDistOf g p q ≤ ENNReal.ofReal (3 * R)}) :
    ENNReal.ofReal (Real.pi * r ^ 2) ≤
      riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g
        {q : M | riemannianEDistOf g p q < ENNReal.ofReal r} := by
  have hR : 0 < R := lt_trans hr hrR
  have nonpos := minimal_nonpos_curv_sectional g smoothY isometric regular minimal
  have domain : ∀ z ∈ ball (0 : ℂ) (3 * R), normalFrame g p z ∈ expDomain g p :=
    fun z hz => framed_exp_domain_of_compact_distance_ball g p compact hz
  rw [pstar_surface_ball_measure_eq g smoothY isometric regular minimal hM p hr hrR compact]
  apply ENNReal.ofReal_le_ofReal
  rw [exponential_polar_area_formula g p hR hr.le hrR domain nonpos]
  have hpot_nn : ∀ ρ ∈ Icc (0 : ℝ) r, 0 ≤ exponentialDiskPotential g p ρ := by
    intro ρ hρ
    unfold exponentialDiskPotential polarDiskPotential
    refine setIntegral_nonneg measurableSet_ball fun w hw => ?_
    have hw3 : w ∈ ball (0 : ℂ) (3 * R) :=
      ball_subset_ball (by linarith only [hρ.2, hrR, hR]) hw
    have hK := finite_exponential_gaussian_nonpositive g p isOpen_ball domain nonpos hw3
    exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (by norm_num) hK) (Real.sqrt_nonneg _)
  have hdbl_nn : 0 ≤ ∫ τ in (0 : ℝ)..r, ∫ ρ in (0 : ℝ)..τ, exponentialDiskPotential g p ρ := by
    refine intervalIntegral.integral_nonneg hr.le fun τ hτ => ?_
    exact intervalIntegral.integral_nonneg hτ.1 fun ρ hρ => hpot_nn ρ ⟨hρ.1, hρ.2.trans hτ.2⟩
  linarith only [hdbl_nn]

/-- **Upper intrinsic ball area bound (Sturm–Liouville / Bishop–Gromov on `(M, g, Y)`):**
If `surfaceCurvatureScale Y q ≤ K₀` (`0 < K₀`) on `ℬ̄_r(p)`, then
`Area_g(ℬ_r(p)) ≤ (2π / K₀²) (cosh(K₀ r) - 1)`. -/
theorem pstar_surface_ball_area_upper
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smoothY : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (q : M) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q w⟫ =
        g.inner q v w)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (hM : M ≃ₜ ℂ) (p : M) {r R K₀ : ℝ} (hr : 0 < r) (hrR : r < R) (hK₀ : 0 < K₀)
    (compact : IsCompact {q : M | riemannianEDistOf g p q ≤ ENNReal.ofReal (3 * R)})
    (curv : ∀ q : M, riemannianEDistOf g p q ≤ ENNReal.ofReal r → surfaceCurvatureScale Y q ≤ K₀) :
    riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g
        {q : M | riemannianEDistOf g p q < ENNReal.ofReal r} ≤
      ENNReal.ofReal ((2 * Real.pi / K₀ ^ 2) * (Real.cosh (K₀ * r) - 1)) := by
  have hR : 0 < R := lt_trans hr hrR
  have nonpos := minimal_nonpos_curv_sectional g smoothY isometric regular minimal
  have domain : ∀ z ∈ ball (0 : ℂ) (3 * R), normalFrame g p z ∈ expDomain g p :=
    fun z hz => framed_exp_domain_of_compact_distance_ball g p compact hz
  have normal : IsNormalIntrinsicBall g p (3 * R) :=
    minimal_nonpos_curv_disk_normal_ball_of_plane g smoothY isometric regular minimal p le_rfl
      compact isOpen_univ ((Homeomorph.Set.univ M).trans hM) (subset_univ _)
  rw [pstar_surface_ball_measure_eq g smoothY isometric regular minimal hM p hr hrR compact]
  apply ENNReal.ofReal_le_ofReal
  -- Work with the global radial extension `c` agreeing with `hadamardMetricCoefficients g p` on `ball 0 R`.
  set c := radialMetricExtension (hadamardMetricCoefficients g p) R with hc_def
  obtain ⟨smoothC, symmetricC, positiveC, gaussC, originC⟩ :=
    exponential_radial_extension_data g p hR domain nonpos
  rw [← hc_def] at smoothC symmetricC positiveC gaussC originC
  have hsameArea : (∫ z in ball (0 : ℂ) r, metricCartesianAreaDensity (hadamardMetricCoefficients g p) z) =
      ∫ z in ball (0 : ℂ) r, metricCartesianAreaDensity c z := by
    apply setIntegral_congr_fun measurableSet_ball
    intro z hz
    unfold metricCartesianAreaDensity
    rw [hc_def, (exponential_radial_extension_germ g p hR (ball_subset_ball hrR.le hz)).eq_of_nhds]
  rw [hsameArea, metric_disk_area_eq_integral_polar_length smoothC.continuous symmetricC gaussC originC hr.le]
  -- Apply 1D Sturm–Liouville comparison `pstar_sturm_jacobi_le_sinh` to `L(t) = polarLength j t / (2π)`.
  let j := signedPolarDensity c
  have hsmJ : ContDiff ℝ ∞ j := signedPolarDensity_smooth smoothC positiveC
  obtain ⟨hd1, hd2, hcont2, h0, hinit⟩ := polarLength_second_derivative_data hsmJ
    (signedPolarDensity_axis c) (signedPolarDensity_radial_derivative_at_origin smoothC positiveC originC)
  let L : ℝ → ℝ := fun t => polarLength j t / (2 * Real.pi)
  let L₁ : ℝ → ℝ := fun t => polarLength (radialPartial j) t / (2 * Real.pi)
  let L₂ : ℝ → ℝ := fun t => polarLength (radialPartial (radialPartial j)) t / (2 * Real.pi)
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := (by positivity : (0 : ℝ) < 2 * Real.pi).ne'
  have hL_d1 : ∀ t : ℝ, HasDerivAt L (L₁ t) t := fun t => (hd1 t).div_const (2 * Real.pi)
  have hL_d2 : ∀ t : ℝ, HasDerivAt L₁ (L₂ t) t := fun t => (hd2 t).div_const (2 * Real.pi)
  have hderivL : deriv L = L₁ := funext fun t => (hL_d1 t).deriv
  have hderivL1' : deriv L₁ = L₂ := funext fun t => (hL_d2 t).deriv
  have hderivL1 : deriv (deriv L) = L₂ := by rw [hderivL, hderivL1']
  have hL_cont : ContinuousOn L (Icc 0 r) :=
    (continuous_iff_continuousAt.mpr fun t => (hL_d1 t).continuousAt).continuousOn
  have hL1_cont : ContinuousOn (deriv L) (Icc 0 r) := by
    rw [hderivL]
    exact (continuous_iff_continuousAt.mpr fun t => (hL_d2 t).continuousAt).continuousOn
  have hL_d0 : HasDerivAt L 1 0 := by
    have h := hL_d1 0
    have hval : L₁ 0 = 1 := by dsimp [L₁]; rw [hinit, div_self h2pi_ne]
    rwa [hval] at h
  have hL_0 : L 0 = 0 := by dsimp [L]; rw [h0, zero_div]
  -- Pointwise second-derivative ODE `L''(t) ≤ K₀² L(t)` for `t ∈ (0, r)`.
  have hlocalF : ∀ w ∈ ball (0 : ℂ) (3 * R), IsLocalDiffeomorphAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (framedExpMap g p) w :=
    fun w hw => (finite_exponential_metric_data g p isOpen_ball domain nonpos).2.2.2.2 ⟨w, hw⟩
  have hode : ∀ t ∈ Ioo 0 r, deriv (deriv L) t ≤ K₀ ^ 2 * L t := by
    intro t ht
    rw [hderivL1]
    dsimp [L₂, L]
    rw [show K₀ ^ 2 * (polarLength j t / (2 * Real.pi)) = (K₀ ^ 2 * polarLength j t) / (2 * Real.pi) by ring]
    apply div_le_div_of_nonneg_right _ (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    unfold polarLength
    rw [← intervalIntegral.integral_const_mul]
    have hcont_lhs : Continuous (fun θ : ℝ => radialPartial (radialPartial j) (polarParameterCLM (t, θ))) :=
      (radialPartial_smooth (radialPartial_smooth hsmJ)).continuous.comp
        (polarParameterCLM.continuous.comp (continuous_const.prodMk continuous_id))
    have hcont_rhs : Continuous (fun θ : ℝ => K₀ ^ 2 * j (polarParameterCLM (t, θ))) :=
      continuous_const.mul (hsmJ.continuous.comp
        (polarParameterCLM.continuous.comp (continuous_const.prodMk continuous_id)))
    refine intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      (hcont_lhs.intervalIntegrable _ _) (hcont_rhs.intervalIntegrable _ _) fun θ _ => ?_
    set z : ℂ := polarParameterCLM (t, θ) with hz_def
    have hz_re : z.re = t := by simp [hz_def]
    have hjac := gauss_metric_jacobi smoothC symmetricC positiveC gaussC originC z (by rw [hz_re]; exact ht.1)
    have hnorm_pc : ‖polarCartesian z‖ = t := by
      rw [hz_def]; exact polarCartesian_parameter_norm ht.1.le θ
    have hpc_in_R : polarCartesian z ∈ ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff, hnorm_pc]; exact ht.2.trans hrR
    have hpc_in_3R : polarCartesian z ∈ ball (0 : ℂ) (3 * R) :=
      ball_subset_ball (by linarith only [hR]) hpc_in_R
    have hgerm := exponential_radial_extension_germ g p hR hpc_in_R
    have hsec_eq : coefficientSectional c (polarCartesian z) 1 I =
        surfaceGaussianCurvature g (framedExpMap g p (polarCartesian z)) := by
      rw [hc_def, coefficientSectional_germ hgerm 1 I]
      exact local_diffeomorph_gaussian_curvature g (hlocalF (polarCartesian z) hpc_in_3R)
    have hdist_le : riemannianEDistOf g p (framedExpMap g p (polarCartesian z)) ≤ ENNReal.ofReal r := by
      rw [normal.distance (polarCartesian z) hpc_in_3R, hnorm_pc]
      exact ENNReal.ofReal_le_ofReal ht.2.le
    have hκ_le : surfaceCurvatureScale Y (framedExpMap g p (polarCartesian z)) ≤ K₀ :=
      curv _ hdist_le
    have hK_bound : -coefficientSectional c (polarCartesian z) 1 I ≤ K₀ ^ 2 := by
      rw [hsec_eq, ← minimal_nonpos_curv_scale_sq g smoothY isometric regular minimal]
      exact pow_le_pow_left₀ (surfaceCurvatureScale_nonnegative _ _) hκ_le 2
    have hj_nn : 0 ≤ j z := signedPolarDensity_parameter_nonneg c ht.1.le θ
    have hmul := mul_le_mul_of_nonneg_right hK_bound hj_nn
    dsimp only at hjac
    linarith only [hjac, hmul]
  have hsturm := pstar_sturm_jacobi_le_sinh hK₀ hr.le hL_cont hL1_cont hL_d0
    (fun t _ => by rw [hderivL]; exact hL_d1 t)
    (fun t _ => by rw [hderivL, hderivL1']; exact hL_d2 t)
    hL_0 hode
  have hlen_le : ∀ t ∈ Icc (0 : ℝ) r,
      polarLength j t ≤ 2 * Real.pi * (Real.sinh (K₀ * t) / K₀) := fun t ht => by
    have h := hsturm t ht
    dsimp [L] at h
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp h |>.trans_eq (mul_comm _ _)
  have hlen_int : IntervalIntegrable (polarLength j) volume 0 r :=
    (continuous_iff_continuousAt.mpr fun t => (hd1 t).continuousAt).intervalIntegrable 0 r
  have hsinh_int : IntervalIntegrable (fun t : ℝ => 2 * Real.pi * (Real.sinh (K₀ * t) / K₀)) volume 0 r :=
    (continuous_const.mul ((Real.continuous_sinh.comp (continuous_const.mul continuous_id)).div_const K₀)).intervalIntegrable 0 r
  exact (intervalIntegral.integral_mono_on hr.le hlen_int hsinh_int hlen_le).trans_eq
    (pstar_intrinsic_ball_area_bound hK₀)

/-- Scale-invariant Sturm–Liouville intrinsic ball area bound: if `κ ≤ K₀` on `ℬ̄_r(p)` and
`K₀ * r ≤ M` (`0 < M`), then `Area_g(ℬ_r(p)) ≤ ((2π / M²) (cosh M - 1)) * r²`. -/
theorem pstar_surface_ball_area_upper_scaled
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smoothY : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (q : M) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q w⟫ =
        g.inner q v w)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (hM : M ≃ₜ ℂ) (p : M) {r R K₀ M_cap : ℝ} (hr : 0 < r) (hrR : r < R) (hMcap : 0 < M_cap)
    (hKr : K₀ * r ≤ M_cap)
    (compact : IsCompact {q : M | riemannianEDistOf g p q ≤ ENNReal.ofReal (3 * R)})
    (curv : ∀ q : M, riemannianEDistOf g p q ≤ ENNReal.ofReal r → surfaceCurvatureScale Y q ≤ K₀) :
    riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g
        {q : M | riemannianEDistOf g p q < ENNReal.ofReal r} ≤
      ENNReal.ofReal (((2 * Real.pi / M_cap ^ 2) * (Real.cosh M_cap - 1)) * r ^ 2) := by
  have hK_le : K₀ ≤ M_cap / r := (le_div_iff₀ hr).mpr hKr
  have hup := pstar_surface_ball_area_upper g smoothY isometric regular minimal hM p hr hrR
    (div_pos hMcap hr) compact fun q hq => (curv q hq).trans hK_le
  refine hup.trans_eq (congrArg ENNReal.ofReal ?_)
  have hmr : (M_cap / r) * r = M_cap := div_mul_cancel₀ M_cap hr.ne'
  rw [hmr]
  field_simp [hMcap.ne', hr.ne']

/-- Uniform Sturm–Liouville constant `C_core(C₁) = (π / (2 C₁²)) (cosh(2 C₁ R₁(C₁)) - 1)` for
`Area(ℬ_{(R₁ - 1) s}(y)) ≤ C_core(C₁) s²`. -/
def pstarSurfaceCoreAreaConst (C₁ : ℝ) : ℝ :=
  (Real.pi / (2 * C₁ ^ 2)) * (Real.cosh (2 * C₁ * pstarSurfaceCoreRadius C₁) - 1)

theorem pstarSurfaceCoreAreaConst_pos {C₁ : ℝ} (hC₁ : 0 < C₁) :
    0 < pstarSurfaceCoreAreaConst C₁ := by
  unfold pstarSurfaceCoreAreaConst
  have hR₁ := pstarSurfaceCoreRadius_pos C₁
  have harg : 0 < 2 * C₁ * pstarSurfaceCoreRadius C₁ := by positivity
  have hcosh : 1 < Real.cosh (2 * C₁ * pstarSurfaceCoreRadius C₁) :=
    Real.one_lt_cosh.mpr harg.ne'
  exact mul_pos (div_pos Real.pi_pos (by positivity)) (sub_pos.mpr hcosh)

/-- **Step 2 (`pstar-hnb-resolution.md` §4): Concrete core ball area bound on `(V₀, g, YV)`.**
Under `ThinSlabPairIII11 d C₁ (pstarSurfaceCoreRadius C₁) y s`, the intrinsic ball
`ℬ_{(R₁ - 1) s}(yV)` containing `Σ_{y, 8 s}` has Riemannian area `≤ pstarSurfaceCoreAreaConst C₁ * s²`. -/
theorem pstar_surface_core_area_bound
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smoothY : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (q : M) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q w⟫ =
        g.inner q v w)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (hM : M ≃ₜ ℂ) (p : M) {C₁ s : ℝ} (hC₁ : 0 < C₁) (hs : 0 < s)
    (compact : IsCompact {q : M | riemannianEDistOf g p q ≤
      ENNReal.ofReal (3 * pstarSurfaceCoreRadius C₁ * s)})
    (curv : ∀ q : M, riemannianEDistOf g p q ≤
      ENNReal.ofReal ((pstarSurfaceCoreRadius C₁ - 1) * s) →
      surfaceCurvatureScale Y q ≤ 2 * C₁ / s) :
    riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g
        {q : M | riemannianEDistOf g p q < ENNReal.ofReal ((pstarSurfaceCoreRadius C₁ - 1) * s)} ≤
      ENNReal.ofReal (pstarSurfaceCoreAreaConst C₁ * s ^ 2) := by
  set R₁ := pstarSurfaceCoreRadius C₁
  have hR₁_8 : 8 ≤ R₁ := pstarSurfaceCoreRadius_ge_8 C₁
  have hr_pos : 0 < (R₁ - 1) * s := by nlinarith only [hR₁_8, hs]
  have hrR : (R₁ - 1) * s < R₁ * s := by nlinarith only [hs]
  have hcomp' : IsCompact {q : M | riemannianEDistOf g p q ≤ ENNReal.ofReal (3 * (R₁ * s))} := by
    simpa only [mul_assoc] using compact
  have hup := pstar_surface_ball_area_upper g smoothY isometric regular minimal hM p hr_pos hrR
    (by positivity : (0 : ℝ) < 2 * C₁ / s) hcomp' curv
  refine hup.trans (ENNReal.ofReal_le_ofReal ?_)
  have harg1 : (2 * C₁ / s) * ((R₁ - 1) * s) = 2 * C₁ * (R₁ - 1) := by field_simp [hs.ne']
  rw [harg1]
  have hcosh_le : Real.cosh (2 * C₁ * (R₁ - 1)) ≤ Real.cosh (2 * C₁ * R₁) := by
    have h1 : |2 * C₁ * (R₁ - 1)| ≤ |2 * C₁ * R₁| := by
      rw [abs_of_nonneg (by nlinarith only [hC₁, hR₁_8]), abs_of_nonneg (by nlinarith only [hC₁, hR₁_8])]
      nlinarith only [hC₁]
    exact Real.cosh_le_cosh.mpr h1
  unfold pstarSurfaceCoreAreaConst
  have hcoef : 2 * Real.pi / (2 * C₁ / s) ^ 2 = (Real.pi / (2 * C₁ ^ 2)) * s ^ 2 := by
    field_simp [hC₁.ne', hs.ne']
  rw [hcoef]
  have hfac_nn : 0 ≤ (Real.pi / (2 * C₁ ^ 2)) * s ^ 2 := by positivity
  have hmul := mul_le_mul_of_nonneg_left (sub_le_sub_right hcosh_le 1) hfac_nn
  linarith only [hmul]

end IntrinsicBallArea

end PStarSurfaceSturm
end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.pstarSurfaceCoreRadius_ge_8
#print axioms TwoAxisHelicoid.cm4LemmaII21Radius_scale
#print axioms TwoAxisHelicoid.pstar_surface_chord_arc_core
#print axioms TwoAxisHelicoid.pstar_surface_ball_measure_eq
#print axioms TwoAxisHelicoid.pstar_surface_ball_area_lower
#print axioms TwoAxisHelicoid.pstar_surface_ball_area_upper
#print axioms TwoAxisHelicoid.pstar_surface_ball_area_upper_scaled
#print axioms TwoAxisHelicoid.pstar_surface_core_area_bound
