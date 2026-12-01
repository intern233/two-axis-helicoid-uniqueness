import TwoAxisHelicoid.AlmostFlatSubsectorChartFermi
import TwoAxisHelicoid.AlmostFlatSubsectorScaleHalfStable

/-!
# CM I §II.1, step T6 (A6): the parameter surface of a Fermi strip

Let `X` be a Fermi-parametrized minimal strip (`AlmostFlatFermiSurface X J W L R`) and let
`h` be the strip metric `dt² + J² ds²` as an actual smooth Riemannian metric on `ℂ`
(`almost_flat_parameter_metric_exists`). Every open parameter set `N ⊆ W`, with the
restricted metric `h.restrictOpen N`, is then a surface on which the curvature estimates
of the repo apply (`almost_flat_parameter_surface`):
* `X` restricted to `N` is a smooth isometric minimal immersion with regular atlas;
* the Gaussian curvature of `(N, h)` is `-V/2` for the strip potential `V`, so it is
  nonpositive and the curvature hypothesis of `[Sc]`/Choi–Schoen holds in `riemannOp` form;
* the surface curvature scale of `X|N` is `chartCurvatureScale X`.

`almost_flat_parameter_stability` lifts planar weighted stability on `N` to intrinsic
weighted stability of `(N, h)`. None of this uses that the sector map is an embedding: the
box surfaces are open subsets of the parameter plane.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Bundle Manifold Complex Filter Metric MeasureTheory Topology
open scoped Manifold ContDiff Topology TwoAxisHelicoid.PlateauOperators ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Analysis

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

private local instance almostFlatParameterLocallyCompact (N : TopologicalSpace.Opens ℂ) :
    LocallyCompactSpace N :=
  N.isOpen.locallyCompactSpace
private local instance almostFlatParameterSigmaCompact (N : TopologicalSpace.Opens ℂ) :
    SigmaCompactSpace N := by infer_instance

/-- The strip metric `dt² + J² ds²` as an actual smooth Riemannian metric on `ℂ`. -/
theorem almost_flat_parameter_metric_exists {J : ℂ → ℝ} (smoothJ : ContDiff ℝ ∞ J)
    (positiveJ : ∀ z, 0 < J z) :
    ∃ h : SmoothRiemannianMetric 𝓘(ℝ,ℂ) ℂ, ∀ z v w, h.inner z v w = polarDiagonalBilinear J z v w :=
  exists_planar_metric_of_coefficients (polarDiagonalBilinear J)
    (polarDiagonalBilinear_smooth smoothJ) (polarDiagonalBilinear_symmetric J)
    (fun z v hv => polarDiagonalBilinear_positive z (positiveJ z) v hv)

/-- The curvature scale of a chart depends only on its germ. -/
theorem almost_flat_parameter_scale_congr {Y₁ Y₂ : ℂ → Fin 3 → ℝ} {z : ℂ}
    (same : Y₁ =ᶠ[𝓝 z] Y₂) : chartCurvatureScale Y₁ z = chartCurvatureScale Y₂ z := by
  have hd := same.fderiv_eq (𝕜 := ℝ)
  have hdd := (same.iteratedFDeriv (𝕜 := ℝ) 2).self_of_nhds
  simp only [chartCurvatureScale, chartGaussianCurvature, chartScalarSecondFundamentalForm, hd, hdd]

/-- The preferred chart of an open subset of the plane sends each point to itself. -/
theorem almost_flat_parameter_chart_value (N : TopologicalSpace.Opens ℂ) (q : N) :
    (chartAt ℂ q) q = (q : ℂ) := by
  have value := open_surface_chart_inverse_value N q
    ((chartAt ℂ q).map_source (mem_chart_source ℂ q))
  rw [(chartAt ℂ q).left_inv (mem_chart_source ℂ q)] at value
  exact value.symm

/-- The planar coefficients of the strip metric. -/
theorem almost_flat_parameter_coefficients {J : ℂ → ℝ} (h : SmoothRiemannianMetric 𝓘(ℝ,ℂ) ℂ)
    (coefficients : ∀ z v w, h.inner z v w = polarDiagonalBilinear J z v w) :
    planarMetricCoefficients h = polarDiagonalBilinear J := by
  funext z
  ext v w
  exact coefficients z v w

/-- The Gaussian curvature of an open parameter set with the strip metric is `-V/2`. -/
theorem almost_flat_parameter_gaussian {J : ℂ → ℝ} (h : SmoothRiemannianMetric 𝓘(ℝ,ℂ) ℂ)
    (coefficients : ∀ z v w, h.inner z v w = polarDiagonalBilinear J z v w)
    (N : TopologicalSpace.Opens ℂ) (q : N) :
    surfaceGaussianCurvature (h.restrictOpen N) q = -(1 / 2) * almostFlatPotential J q := by
  rw [almost_flat_scale_restrict_gaussian, ← planar_gaussian_curvature_coefficients,
    almost_flat_parameter_coefficients h coefficients, almostFlatPotential]
  ring

/-- **The parameter surface (A6).** An open parameter set `N ⊆ W` of a Fermi-parametrized
minimal strip, with the strip metric, is a smooth isometric minimal immersed surface with
regular atlas and nonpositive curvature; its Gaussian curvature is `-V/2` and its curvature
scale is that of the strip. -/
theorem almost_flat_parameter_surface {X : ℂ → Fin 3 → ℝ} {J : ℂ → ℝ} {W : Set ℂ} {L R : ℝ}
    (fermi : AlmostFlatFermiSurface X J W L R) (h : SmoothRiemannianMetric 𝓘(ℝ,ℂ) ℂ)
    (coefficients : ∀ z v w, h.inner z v w = polarDiagonalBilinear J z v w)
    (N : TopologicalSpace.Opens ℂ) (inside : (N : Set ℂ) ⊆ W) :
    ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ (fun q : N => X q) ∧
    (∀ (q : N) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace)
          (coordinateToEuclidean ∘ fun q : N => X q) q v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace)
          (coordinateToEuclidean ∘ fun q : N => X q) q w) = (h.restrictOpen N).inner q v w) ∧
    (∀ q : N, RegularImmersionChart (fun q : N => X q) (chartAt ℂ q)) ∧
    (∀ q : N, coordinateMeanCurvature ((fun q : N => X q) ∘ (chartAt ℂ q).symm)
      ((chartAt ℂ q) q) = 0) ∧
    (∀ (q : N) (v Z : TangentSpace 𝓘(ℝ,ℂ) q),
      (h.restrictOpen N).inner q (riemannOp (LeviCivita (h.restrictOpen N)) q v Z Z) v ≤ 0) ∧
    (∀ q : N, surfaceGaussianCurvature (h.restrictOpen N) q =
      -(1 / 2) * almostFlatPotential J q) ∧
    (∀ q : N, surfaceCurvatureScale (fun q : N => X q) q = chartCurvatureScale X q) := by
  have smoothAt : ∀ z ∈ W, ContDiffAt ℝ ∞ X z := fun z hz =>
    fermi.smoothX.contDiffAt (fermi.openW.mem_nhds hz)
  have smoothXN : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ (fun q : N => X q) := by
    intro q
    have hX : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ X q :=
      (smoothAt q (inside q.property)).contMDiffAt
    exact hX.comp q (contMDiff_subtype_val (I := 𝓘(ℝ,ℂ)) (n := ∞)).contMDiffAt
  have isometricXN (q : N) (v w : TangentSpace 𝓘(ℝ,ℂ) q) :
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace)
          (coordinateToEuclidean ∘ fun q : N => X q) q v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace)
          (coordinateToEuclidean ∘ fun q : N => X q) q w) = (h.restrictOpen N).inner q v w := by
    have hz : (q : ℂ) ∈ W := inside q.property
    have smoothE : ContDiffAt ℝ ∞ (coordinateToEuclidean ∘ X) q :=
      coordinateToEuclidean.contDiff.contDiffAt.comp (q:ℂ) (smoothAt q hz)
    have derivative : mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace)
        (coordinateToEuclidean ∘ fun q : N => X q) q =
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ X) (q:ℂ) := by
      have chain := mfderiv_comp q (smoothE.contMDiffAt.mdifferentiableAt (by simp))
        ((contMDiff_subtype_val (I := 𝓘(ℝ,ℂ)) (n := ∞)).mdifferentiableAt (by simp))
      rw [mfderiv_subtype_val] at chain
      exact chain.trans (by ext v; rfl)
    have flat : (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ X) (q:ℂ) :
        ℂ →L[ℝ] SurfaceEuclideanSpace) =
        (coordinateToEuclidean : (Fin 3 → ℝ) →L[ℝ] SurfaceEuclideanSpace).comp
          (fderiv ℝ X (q:ℂ)) := by
      rw [mfderiv_eq_fderiv]
      exact (coordinateToEuclidean.hasFDerivAt.comp (q:ℂ)
        ((smoothAt q hz).differentiableAt (by simp)).hasFDerivAt).fderiv
    have key (u : TangentSpace 𝓘(ℝ,ℂ) q) :
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ fun q : N => X q) q u =
          coordinateToEuclidean (fderiv ℝ X q u) := by
      rw [derivative]
      exact congrArg (fun D : ℂ →L[ℝ] SurfaceEuclideanSpace => D u) flat
    rw [key v, key w, SmoothRiemannianMetric.restrictOpen_inner]
    exact (fermi.metric q hz v w).trans (coefficients (q:ℂ) v w).symm
  have injective : ∀ z ∈ W, Function.Injective (fderiv ℝ X z) := by
    intro z hz
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra nonzero
    have positive := polarDiagonalBilinear_positive z (fermi.positiveJ z) v nonzero
    rw [← fermi.metric z hz v v, hv, map_zero, inner_zero_left] at positive
    exact lt_irrefl 0 positive
  have regularXN : ∀ q : N, RegularImmersionChart (fun q : N => X q) (chartAt ℂ q) :=
    open_surface_regular_atlas N (fun z hz => smoothAt z (inside hz))
      (fun z hz => injective z (inside hz))
  have minimalXN : ∀ q : N, coordinateMeanCurvature ((fun q : N => X q) ∘ (chartAt ℂ q).symm)
      ((chartAt ℂ q) q) = 0 :=
    open_surface_minimal_atlas N (fun z hz => fermi.minimal z (inside hz))
  have gaussian := almost_flat_parameter_gaussian h coefficients N
  have nonpositiveN (q : N) (v Z : TangentSpace 𝓘(ℝ,ℂ) q) :
      (h.restrictOpen N).inner q (riemannOp (LeviCivita (h.restrictOpen N)) q v Z Z) v ≤ 0 := by
    apply almost_flat_scale_nonpositive_of_gaussian
    rw [gaussian q]
    have := (almost_flat_fermi_potential_scale fermi (inside q.property)).2
    linarith
  have scale (q : N) : surfaceCurvatureScale (fun q : N => X q) q = chartCurvatureScale X q := by
    unfold surfaceCurvatureScale
    rw [almost_flat_parameter_scale_congr (open_surface_chart_germ N q X
      ((chartAt ℂ q).map_source (mem_chart_source ℂ q))), almost_flat_parameter_chart_value]
  exact ⟨smoothXN, isometricXN, regularXN, minimalXN, nonpositiveN, gaussian, scale⟩

/-- Planar weight-`c` stability of the strip metric for tests supported in an open set `N`
is intrinsic weight-`c` stability of the parameter surface `(N, h)`. -/
theorem almost_flat_parameter_stability {J : ℂ → ℝ} (h : SmoothRiemannianMetric 𝓘(ℝ,ℂ) ℂ)
    (coefficients : ∀ z v w, h.inner z v w = polarDiagonalBilinear J z v w)
    (N : TopologicalSpace.Opens ℂ) {c : ℝ}
    (stable : ∀ f : ℂ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ N →
      0 ≤ planarMetricJacobiEnergy (polarDiagonalBilinear J)
        (fun z => c * almostFlatPotential J z) f)
    (φ : N → ℝ) (smoothφ : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ φ) (compactφ : HasCompactSupport φ) :
    0 ≤ intrinsicJacobiEnergy (h.restrictOpen N)
      (fun q => -2 * c * surfaceGaussianCurvature (h.restrictOpen N) q) φ := by
  let f : ℂ → ℝ := (Subtype.val : N → ℂ).extend φ 0
  have smoothF : ContDiff ℝ ∞ f :=
    contMDiff_iff_contDiff.mp (ContMDiff.extend_zero compactφ smoothφ)
  have compactF : HasCompactSupport f := compactφ.extend_zero continuous_subtype_val
  have supportF : tsupport f ⊆ N :=
    (compactφ.tsupport_extend_zero_subset continuous_subtype_val).trans
      (Subtype.coe_image_subset _ _)
  have restrictF : f ∘ Subtype.val = φ := Function.extend_comp Subtype.val_injective φ 0
  let V : ℂ → ℝ := fun z => c * almostFlatPotential J z
  have potential : (fun q : N => -2 * c * surfaceGaussianCurvature (h.restrictOpen N) q) =
      V ∘ Subtype.val := by
    funext q
    simp only [Function.comp_apply, V, almost_flat_parameter_gaussian h coefficients N q]
    ring
  rw [potential, ← restrictF, intrinsicJacobiEnergy_restrictOpen h N V smoothF.contMDiff supportF,
    ← planarMetricJacobiEnergy_eq_intrinsic, almost_flat_parameter_coefficients h coefficients]
  exact stable f smoothF compactF supportF

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.almost_flat_parameter_metric_exists
#print axioms TwoAxisHelicoid.almost_flat_parameter_scale_congr
#print axioms TwoAxisHelicoid.almost_flat_parameter_chart_value
#print axioms TwoAxisHelicoid.almost_flat_parameter_gaussian
#print axioms TwoAxisHelicoid.almost_flat_parameter_surface
#print axioms TwoAxisHelicoid.almost_flat_parameter_stability
