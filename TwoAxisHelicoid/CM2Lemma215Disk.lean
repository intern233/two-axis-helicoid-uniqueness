import TwoAxisHelicoid.CM2Lemma215Assembly
import TwoAxisHelicoid.MinimalNonpositiveCurvatureDisk

/-!
# Unconditional topological-disk CM II Lemma 2.15, Lemma 3.1, and Corollary 3.5

Combines `TwoAxisHelicoid.CM2Lemma215Assembly` with `TwoAxisHelicoid.MinimalNonpositiveCurvatureDisk` to discharge both
`injectiveP : InjOn (framedExpMap g p) (ball 0 (3 * R_ext))` and the local normal-ball condition
`normalSmall : ∀ x ∈ B_r(p), IsNormalIntrinsicBall g x (4 * cm2BumpScale)` unconditionally
whenever `B_{3 * R_ext}(p)` lies in an open topological disk `V ≃ₜ ball (0:ℂ) 1` (in particular
for any global topological plane `T : M ≃ₜ ℂ`).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
section CM2Lemma215Disk

open Set Function Bundle Manifold Complex Filter Metric MeasureTheory Topology InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Analysis
open scoped Manifold ContDiff Topology ENNReal TwoAxisHelicoid.PlateauOperators RealInnerProductSpace

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

private lemma cm2_disk_normal_small_of_compact_ball
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)] [PreconnectedSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smoothY : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (q : M) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q w⟫ =
        g.inner q v w)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (p : M) {r R_ext : ℝ} (hr1 : 1 ≤ r) (hrExt : r ≤ R_ext)
    (compactP : IsCompact {q | riemannianEDistOf g p q ≤ ENNReal.ofReal (3 * R_ext)})
    {V : Set M} (openV : IsOpen V) (hV : V ≃ₜ ball (0:ℂ) 1)
    (insideV : {q | riemannianEDistOf g p q < ENNReal.ofReal (3 * R_ext)} ⊆ V) :
    InjOn (framedExpMap g p) (ball (0:ℂ) (3 * R_ext)) ∧
      ∀ x : M, riemannianEDistOf g p x < ENNReal.ofReal r →
        IsNormalIntrinsicBall g x (4 * cm2BumpScale) := by
  have nonpos := minimal_nonpos_curv_sectional g smoothY isometric regular minimal
  have hinj : InjOn (framedExpMap g p) (ball (0:ℂ) (3 * R_ext)) :=
    disk_cut_locus_free_local g p le_rfl compactP nonpos openV hV insideV
  refine ⟨hinj, fun x hx => ?_⟩
  have h4pos : 0 ≤ 4 * cm2BumpScale := by norm_num [cm2BumpScale]
  have h4le : r + 4 * cm2BumpScale ≤ 3 * R_ext := by
    have : 4 * cm2BumpScale ≤ 1 := by norm_num [cm2BumpScale]
    linarith
  have hcomp_sum : IsCompact {y | riemannianEDistOf g p y ≤ ENNReal.ofReal (r + 4 * cm2BumpScale)} :=
    compactP.of_isClosed_subset (intrinsic_surface_closed_ball_isClosed g p (by linarith))
      fun q hq => hq.trans (ENNReal.ofReal_le_ofReal h4le)
  have hcomp_x : IsCompact {y | riemannianEDistOf g x y ≤ ENNReal.ofReal (4 * cm2BumpScale)} :=
    normal_intrinsic_ball_compact_of_near g (by linarith) h4pos hcomp_sum hx
  have hsub_x : {y | riemannianEDistOf g x y < ENNReal.ofReal (4 * cm2BumpScale)} ⊆ V := by
    intro y hy
    apply insideV
    change riemannianEDistOf g p y < ENNReal.ofReal (3 * R_ext)
    have htri : riemannianEDistOf g p y <
        ENNReal.ofReal r + ENNReal.ofReal (4 * cm2BumpScale) :=
      (riemannianEDistOf_triangle g p x y).trans_lt (ENNReal.add_lt_add hx hy)
    rw [← ENNReal.ofReal_add (by linarith) h4pos] at htri
    exact htri.trans_le (ENNReal.ofReal_le_ofReal h4le)
  exact minimal_nonpos_curv_disk_normal_ball g smoothY isometric regular minimal x le_rfl
    hcomp_x openV hV hsub_x

/-- **Unconditional CM II Lemma 2.15 on an embedded minimal disk `M ≃ₜ ℂ`**: discharges both the
conformal cover (`minimal_surface_conformal_disk_cover`) and all cut-locus / normal-ball
assumptions (`minimal_nonpos_curv_disk_normal_ball`). -/
theorem cm2_lemma_2_15_disk_unconditional
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    [IsManifold 𝓘(ℂ,ℂ) ω M] [T2Space M] [SigmaCompactSpace M]
    [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)] [PreconnectedSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (embedded : IsEmbedding Y)
    (smoothY : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (q : M) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q w⟫ =
        g.inner q v w)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (conformalAtlas : ∀ x : M, ∀ y ∈ (chartAt ℂ x).target,
      ConformalCoordinateDerivatives (Y ∘ (chartAt ℂ x).symm) y)
    (T : M ≃ₜ ℂ)
    {N : M → SurfaceEuclideanSpace} (continuousN : Continuous N) (unit : ∀ q, ‖N q‖ = 1)
    (perpendicular : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    (p : M) {R₀ r R_ext : ℝ} (hr1 : 1 ≤ r) (hrExt : r ≤ R_ext) (hRextR₀ : R_ext + 1 / 2 ≤ R₀)
    (proper : IsClosed (range Y ∩ closedBall (Y p) R₀))
    (curvatureG : ∀ q, dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y p)) ≤ R₀ →
      -2 * surfaceGaussianCurvature g q ≤ 4)
    (compactP : IsCompact {q | riemannianEDistOf g p q ≤ ENNReal.ofReal (3 * R_ext)}) :
    ∃ (U : Set ℂ) (χ : ℂ → ℝ),
      HalfStableDecomposition (radialMetricExtension (hadamardMetricCoefficients g p) R_ext)
        r cm2UniversalDecompositionConst U χ := by
  obtain ⟨hinj, hnorm⟩ := cm2_disk_normal_small_of_compact_ball g smoothY isometric regular minimal
    p hr1 hrExt compactP isOpen_univ ((Homeomorph.Set.univ M).trans (T.trans Homeomorph.unitBall))
    (subset_univ _)
  exact cm2_lemma_2_15_of_disk_surface g embedded smoothY isometric regular minimal conformalAtlas
    T continuousN unit perpendicular p hr1 hrExt hRextR₀ proper curvatureG compactP hinj hnorm

/-- **Unconditional CM II Lemma 3.1 (3.2) on an embedded minimal disk `M ≃ₜ ℂ`** with conformal
chart atlas: polynomial area bound with zero cut-locus or conformal-cover side hypotheses. -/
theorem cm2_lemma_3_1_disk_unconditional
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    [IsManifold 𝓘(ℂ,ℂ) ω M] [T2Space M] [SigmaCompactSpace M]
    [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)] [PreconnectedSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (embedded : IsEmbedding Y)
    (smoothY : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (q : M) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q w⟫ =
        g.inner q v w)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (conformalAtlas : ∀ x : M, ∀ y ∈ (chartAt ℂ x).target,
      ConformalCoordinateDerivatives (Y ∘ (chartAt ℂ x).symm) y)
    (T : M ≃ₜ ℂ)
    {N : M → SurfaceEuclideanSpace} (continuousN : Continuous N) (unit : ∀ q, ‖N q‖ = 1)
    (perpendicular : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    (p : M) {R₀ R : ℝ} (hR1 : 1 ≤ R) (hRR₀ : R + 1 / 2 ≤ R₀)
    (proper : IsClosed (range Y ∩ closedBall (Y p) R₀))
    (curvatureG : ∀ q, dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y p)) ≤ R₀ →
      -2 * surfaceGaussianCurvature g q ≤ 4)
    (compactP : IsCompact {q | riemannianEDistOf g p q ≤ ENNReal.ofReal (3 * R)}) :
    2 * ((∫ z in ball (0:ℂ) R, metricCartesianAreaDensity (hadamardMetricCoefficients g p) z) -
        Real.pi * R ^ 2) ≤
      6 * Real.pi * R ^ 2 + 20 * cm2UniversalDecompositionConst * R ^ 5 := by
  obtain ⟨hinj, hnorm⟩ := cm2_disk_normal_small_of_compact_ball g smoothY isometric regular minimal
    p hR1 le_rfl compactP isOpen_univ ((Homeomorph.Set.univ M).trans (T.trans Homeomorph.unitBall))
    (subset_univ _)
  have hKcomp : IsCompact {q | riemannianEDistOf g p q ≤ ENNReal.ofReal R} :=
    compactP.of_isClosed_subset (intrinsic_surface_closed_ball_isClosed g p (by linarith))
      fun q hq => hq.trans (ENNReal.ofReal_le_ofReal (by linarith))
  obtain ⟨X, hXdata, hXinj, hXonY, hXcov⟩ :=
    minimal_surface_conformal_disk_cover embedded regular minimal conformalAtlas T hKcomp
  have domainP : ∀ z ∈ ball (0:ℂ) (3 * R), normalFrame g p z ∈ expDomain g p :=
    fun z hz => framed_exp_domain_of_compact_distance_ball g p compactP hz
  refine cm2_lemma_3_1_area_bound g embedded smoothY isometric regular minimal continuousN unit
    perpendicular p hR1 hRR₀ proper curvatureG compactP hinj hnorm ⟨ball (0:ℂ) 1, isOpen_ball⟩ hXonY
    (fun w hw => analyticAt_pi_iff.mpr fun j => _root_.HarmonicAt.analyticAt ((hXdata w hw).1 j))
    (fun w hw => (hXdata w hw).2.1) (fun w hw => (hXdata w hw).2.2) hXinj ?_
  rintro q ⟨z, hzr, rfl⟩
  apply hXcov
  have hd := finite_exponential_distance_le_norm g p domainP (ball_subset_ball (by linarith) hzr)
  exact hd.trans (ENNReal.ofReal_le_ofReal (mem_ball_zero_iff.mp hzr).le)

/-- **Unconditional CM II Corollary 3.5 (3.6) on embedded minimal disks `M ≃ₜ ℂ`**: zero cut-locus
or conformal-cover hypotheses remain. -/
theorem cm2_corollary_3_5_disk_unconditional {R₀ : ℝ} (hR₀ : 1 ≤ R₀) (q : ℕ) :
    ∃ R₂ : ℝ, R₀ ≤ R₂ ∧
      ∀ (M : Type*) [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
        [IsManifold 𝓘(ℂ,ℂ) ω M] [T2Space M] [SigmaCompactSpace M]
        [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)] [PreconnectedSpace M]
        (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (Y : M → Fin 3 → ℝ)
        (N : M → SurfaceEuclideanSpace) (p : M),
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
        Continuous N → (∀ x, ‖N x‖ = 1) →
        (∀ x v, ⟪coordinateToEuclidean
          (fderiv ℝ (Y ∘ (chartAt ℂ x).symm) ((chartAt ℂ x) x) v), N x⟫ = 0) →
        IsClosed (range Y ∩ closedBall (Y p) (R₂ + 1 / 2)) →
        (∀ x, dist (coordinateToEuclidean (Y x)) (coordinateToEuclidean (Y p)) ≤ R₂ + 1 / 2 →
          -2 * surfaceGaussianCurvature g x ≤ 4) →
        IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal (3 * R₂)} →
        ∃ R ∈ Icc R₀ (R₂ / (2 * 4 ^ q)),
          exponentialDiskPotential g p (3 * R) +
            ((4 : ℝ) ^ q)⁻¹ ^ 10 * exponentialDiskPotential g p (2 * 4 ^ q * R) ≤
          20 * 4 ^ 10 / R ^ 2 *
            ∫ z in ball (0:ℂ) R, metricCartesianAreaDensity (hadamardMetricCoefficients g p) z := by
  obtain ⟨R₂, hR₂, hmain⟩ := cm2_corollary_3_5_doubling hR₀ q
  refine ⟨R₂, hR₂, ?_⟩
  intro M _ _ _ _ _ _ _ _ g Y N p embedded smoothY isometric regular minimal conformalAtlas T
    continuousN unit perpendicular proper curvatureG compactP
  obtain ⟨hinj, hnorm⟩ := cm2_disk_normal_small_of_compact_ball g smoothY isometric regular minimal
    p (hR₀.trans hR₂) le_rfl compactP isOpen_univ
    ((Homeomorph.Set.univ M).trans (T.trans Homeomorph.unitBall)) (subset_univ _)
  have hKcomp : IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal R₂} :=
    compactP.of_isClosed_subset (intrinsic_surface_closed_ball_isClosed g p (by linarith))
      fun x hx => hx.trans (ENNReal.ofReal_le_ofReal (by linarith))
  obtain ⟨X, hXdata, hXinj, hXonY, hXcov⟩ :=
    minimal_surface_conformal_disk_cover embedded regular minimal conformalAtlas T hKcomp
  have domainP : ∀ z ∈ ball (0:ℂ) (3 * R₂), normalFrame g p z ∈ expDomain g p :=
    fun z hz => framed_exp_domain_of_compact_distance_ball g p compactP hz
  refine hmain M g Y N p embedded smoothY isometric regular minimal continuousN unit perpendicular
    proper curvatureG compactP hinj hnorm
    ⟨X, ⟨ball (0:ℂ) 1, isOpen_ball⟩, hXonY,
      fun w hw => analyticAt_pi_iff.mpr fun j => _root_.HarmonicAt.analyticAt ((hXdata w hw).1 j),
      fun w hw => (hXdata w hw).2.1, fun w hw => (hXdata w hw).2.2, hXinj, ?_⟩
  rintro x ⟨z, hzr, rfl⟩
  apply hXcov
  have hd := finite_exponential_distance_le_norm g p domainP (ball_subset_ball (by linarith) hzr)
  exact hd.trans (ENNReal.ofReal_le_ofReal (mem_ball_zero_iff.mp hzr).le)

end CM2Lemma215Disk
end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm2_lemma_2_15_disk_unconditional
#print axioms TwoAxisHelicoid.cm2_lemma_3_1_disk_unconditional
#print axioms TwoAxisHelicoid.cm2_corollary_3_5_disk_unconditional
