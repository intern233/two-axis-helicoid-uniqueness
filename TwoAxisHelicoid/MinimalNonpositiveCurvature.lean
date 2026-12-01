import TwoAxisHelicoid.EuclideanMinimalGauss
import TwoAxisHelicoid.ChartGaussianShapeIdentity
import TwoAxisHelicoid.GaussianCurvatureCoordinates
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Connection.LeviCivita.Christoffel.Euclidean
import TwoAxisHelicoid.GaussianCurvatureNaturality
import TwoAxisHelicoid.EuclideanSecondFormPotential
import TwoAxisHelicoid.MinimalSurfaceCurvatureScale

/-!
# Chart-minimal isometric immersions have nonpositive intrinsic curvature

The Lemma 1.10 chain (TwoAxisHelicoid/LemmaOneTenAssembly) and the stable-estimate chain
(`stable_immersed_universal_curvature_estimate`) take, besides the chart-level minimal hypothesis

  `minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0`

(with `RegularImmersionChart` charts and a smooth isometric `Y`), the intrinsic sign hypothesis

  `nonpositive : ∀ x v Z, g.inner x (riemannOp (LeviCivita g) x v Z Z) v ≤ 0`.

This file derives the second from the first (`minimal_nonpos_curv_sectional`), together with
`surfaceGaussianCurvature g x ≤ 0` (`minimal_nonpos_curv_gaussian`).

Proof (the Gauss equation in the preferred chart `e = chartAt ℂ x`, `X = Y ∘ e⁻¹`):

* `minimal_nonpos_curv_second_form_chart`: the vendored Euclidean second fundamental form `II`
  of `coordinateToEuclidean ∘ Y` is computed in the chart `e` (the Christoffel symbols of the
  Euclidean metric vanish, `chartChristoffelContraction_euclideanMetric`), is normal
  (`secondFundamentalFormAmbientAt_inner_mfderiv_eq_zero_of_inner_map`), and the normal line of
  the chart is spanned by its unit normal `N` (`chartEuclideanTangent_iff_unitNormal`); hence
  `II(a,b) = h(a,b) N` with `h = chartScalarSecondFundamentalForm X (e x)`.
* `minimal_nonpos_curv_chart_gauss_equation`: the vendored Gauss equation
  (`gauss_equation_of_inner_map`, flat ambient) gives `Rm(u,v,v,u) = h(u,u) h(v,v) - h(u,v)²`.
* `minimal_nonpos_curv_chart_rm04_nonpos`: `coordinateMeanCurvature X (e x) = 0` is
  `G L - 2 F M + E N = 0` for the first and second fundamental forms in the chart, and then
  `E² (L N - M²) = -(E M - F L)² - (E G - F²) L² ≤ 0`.
* `minimal_nonpos_curv_rm04`: two-dimensional curvature algebra
  (`planar_curvature_numerator_determinant`) extends the sign to every tangent pair.

Further identities from the same chart computation:

* `minimal_nonpos_curv_gaussian_eq_chart` (Theorema Egregium in the chart, no minimality):
  `surfaceGaussianCurvature g x = chartGaussianCurvature (Y ∘ (chartAt ℂ x)⁻¹) (chartAt ℂ x x)`;
  hence `surfaceCurvatureScale Y x = √(-K)` (`minimal_nonpos_curv_scale_eq`) and, for minimal
  `Y`, `κ² = -K` (`minimal_nonpos_curv_scale_sq`).
* `minimal_nonpos_curv_frame_zero_mean`: the trace of `II` in the orthonormal frame
  `normalFrame g x` vanishes (the frame-level minimal hypothesis of
  `euclidean_minimal_secondForm_potential`), so `|A|² = -2K = 2κ²`
  (`minimal_nonpos_curv_second_form_potential`, `minimal_nonpos_curv_second_form_scale`).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Bundle Manifold Matrix
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Geodesic
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- A vector orthogonal to a submodule `T` which is exactly the orthogonal complement of a unit
vector `n` is the multiple `⟪y, n⟫ n` of `n`. -/
theorem minimal_nonpos_curv_normal_line {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (T : Submodule ℝ V) (n : V) (unit : ‖n‖ = 1)
    (tangent : ∀ t : V, t ∈ T ↔ inner ℝ t n = 0) (y : V)
    (perp : ∀ t ∈ T, inner ℝ y t = 0) :
    y = inner ℝ y n • n := by
  have unitInner : inner ℝ n n = (1:ℝ) := by
    rw [real_inner_self_eq_norm_sq, unit, one_pow]
  have member : y - inner ℝ y n • n ∈ T := by
    rw [tangent, inner_sub_left, real_inner_smul_left, unitInner, mul_one, sub_self]
  have hy : inner ℝ y (y - inner ℝ y n • n) = 0 := perp _ member
  have hn : inner ℝ n (y - inner ℝ y n • n) = 0 := by
    rw [real_inner_comm]
    exact (tangent _).mp member
  have self : inner ℝ (y - inner ℝ y n • n) (y - inner ℝ y n • n) = (0:ℝ) := by
    rw [inner_sub_left, real_inner_smul_left, hy, hn, mul_zero, sub_zero]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp self)

/-- Euclidean inner products of Cartesian vectors are dot products. -/
theorem minimal_nonpos_curv_euclidean_dot (a b : Fin 3 → ℝ) :
    inner ℝ (coordinateToEuclidean a) (coordinateToEuclidean b) = a ⬝ᵥ b := by
  rw [coordinateToEuclidean_apply, coordinateToEuclidean_apply, EuclideanSpace.inner_toLp_toLp,
    star_trivial, dotProduct_comm]

/-- The two-dimensional trace identity: for a pair `a, b` orthonormal for the Gram form
`(E F; F G)`, `h(a,a) + h(b,b)` vanishes when the trace `G L - 2 F M + E N` of `h = (L M; M N)`
does. -/
theorem minimal_nonpos_curv_trace_identity (E F G L P N : ℝ) (a b : ℂ)
    (haa : a.re*a.re*E+(a.re*a.im+a.im*a.re)*F+a.im*a.im*G=1)
    (hbb : b.re*b.re*E+(b.re*b.im+b.im*b.re)*F+b.im*b.im*G=1)
    (hab : a.re*b.re*E+(a.re*b.im+a.im*b.re)*F+a.im*b.im*G=0)
    (trace : G*L-2*F*P+E*N=0) :
    (L*a.re^2+2*P*a.re*a.im+N*a.im^2)+(L*b.re^2+2*P*b.re*b.im+N*b.im^2)=0 := by
  linear_combination (a.re*b.im-a.im*b.re)^2*trace
    - L*(b.re^2*haa-2*a.re*b.re*hab+a.re^2*hbb)
    + 2*P*(-b.re*b.im*haa+(a.re*b.im+a.im*b.re)*hab-a.re*a.im*hbb)
    - N*(b.im^2*haa-2*a.im*b.im*hab+a.im^2*hbb)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]

/-- The Euclidean immersion read in the preferred chart at `x`. -/
theorem minimal_nonpos_curv_written (Y : M → Fin 3 → ℝ) (x : M) :
    writtenInExtChartAt 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) x (coordinateToEuclidean ∘ Y) =
      coordinateToEuclidean ∘ (Y ∘ (chartAt ℂ x).symm) := by
  funext w
  rfl

/-- The differential of the Euclidean immersion, read in the model spaces, is the derivative of
the chart parametrization `Y ∘ (chartAt ℂ x)⁻¹`. -/
theorem minimal_nonpos_curv_tangent_model {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y) (x : M)
    (regular : RegularImmersionChart Y (chartAt ℂ x)) (w : ℂ) :
    tangentLinearMapToModel
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) x) w =
      coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) w) := by
  have inside : chartAt ℂ x x ∈ (chartAt ℂ x).target :=
    (chartAt ℂ x).map_source (mem_chart_source ℂ x)
  have differentiable : DifferentiableAt ℝ (Y ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) :=
    (regular _ inside).1.differentiableAt (by simp)
  have smoothf : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) ∞ (coordinateToEuclidean ∘ Y) :=
    coordinateToEuclidean.contDiff.contMDiff.comp smooth
  have h : tangentLinearMapToModel
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) x) w =
      fderiv ℝ (writtenInExtChartAt 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) x (coordinateToEuclidean ∘ Y))
        (extChartAt 𝓘(ℝ,ℂ) x x) w :=
    tangentLinearMapToModel_mfderiv_eq_fderiv_writtenInExtChartAt
      (smoothf.mdifferentiableAt (by simp)) w
  have point : extChartAt 𝓘(ℝ,ℂ) x x = chartAt ℂ x x := rfl
  rw [minimal_nonpos_curv_written Y x, point,
    (coordinateToEuclidean.hasFDerivAt.comp (chartAt ℂ x x)
      differentiable.hasFDerivAt).fderiv] at h
  exact h

variable [IsManifold 𝓘(ℝ,ℂ) ∞ M]

/-- **The Euclidean second fundamental form in the chart.** For a smooth isometric immersion
`coordinateToEuclidean ∘ Y`, the vendored ambient second fundamental form at `x` is the scalar
chart second fundamental form of `Y ∘ (chartAt ℂ x)⁻¹` times the chart unit normal. -/
theorem minimal_nonpos_curv_second_form_chart
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w)=g.inner p v w)
    (x : M) (regular : RegularImmersionChart Y (chartAt ℂ x)) (a b : TangentSpace 𝓘(ℝ,ℂ) x) :
    (secondFundamentalFormAmbientAt g (euclideanMetric (E := SurfaceEuclideanSpace))
        (coordinateToEuclidean ∘ Y) x a b : SurfaceEuclideanSpace) =
      chartScalarSecondFundamentalForm (Y ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) a b •
        euclideanUnitChartNormal (Y ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) := by
  have inside : chartAt ℂ x x ∈ (chartAt ℂ x).target :=
    (chartAt ℂ x).map_source (mem_chart_source ℂ x)
  have injective := (regular _ inside).2
  have smoothf : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) ∞ (coordinateToEuclidean ∘ Y) :=
    coordinateToEuclidean.contDiff.contMDiff.comp smooth
  have metric : ∀ (p : M) (u v : TangentSpace 𝓘(ℝ,ℂ) p),
      (euclideanMetric (E := SurfaceEuclideanSpace)).inner ((coordinateToEuclidean ∘ Y) p)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p u)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v) =
          g.inner p u v := isometric
  have tangentModel := minimal_nonpos_curv_tangent_model smooth x regular
  have tangent : ∀ w : ℂ,
      mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) x w =
        coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) w) :=
    tangentModel
  have tangentNormal (w : ℂ) :
      inner ℝ (coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) w))
        (euclideanUnitChartNormal (Y ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)) = 0 :=
    (chartEuclideanTangent_iff_unitNormal (F := Y) (e := chartAt ℂ x) injective _).mp
      (LinearMap.mem_range.mpr ⟨w, rfl⟩)
  have perp : ∀ t ∈ chartEuclideanTangent Y (chartAt ℂ x) (chartAt ℂ x x),
      inner ℝ (secondFundamentalFormAmbientAt g (euclideanMetric (E := SurfaceEuclideanSpace))
        (coordinateToEuclidean ∘ Y) x a b : SurfaceEuclideanSpace) t = 0 := by
    intro t ht
    obtain ⟨w, rfl⟩ := LinearMap.mem_range.mp ht
    have h := secondFundamentalFormAmbientAt_inner_mfderiv_eq_zero_of_inner_map smoothf metric
      x a b w
    rw [tangent] at h
    exact h
  refine (minimal_nonpos_curv_normal_line (chartEuclideanTangent Y (chartAt ℂ x) (chartAt ℂ x x))
    (euclideanUnitChartNormal (Y ∘ (chartAt ℂ x).symm) (chartAt ℂ x x))
    (euclideanUnitChartNormal_unit injective)
    (chartEuclideanTangent_iff_unitNormal (F := Y) (e := chartAt ℂ x) injective) _ perp).trans ?_
  congr 1
  have model : (secondFundamentalFormAmbientAt g (euclideanMetric (E := SurfaceEuclideanSpace))
      (coordinateToEuclidean ∘ Y) x a b : SurfaceEuclideanSpace) =
      fderiv ℝ (fderiv ℝ (coordinateToEuclidean ∘ (Y ∘ (chartAt ℂ x).symm))) (chartAt ℂ x x) a b +
        chartChristoffelContraction (I := 𝓘(ℝ,SurfaceEuclideanSpace))
          (euclideanMetric (E := SurfaceEuclideanSpace)) ((coordinateToEuclidean ∘ Y) x)
          (tangentLinearMapToModel
            (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) x) a)
          (tangentLinearMapToModel
            (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) x) b)
          ((coordinateToEuclidean ∘ Y) x) -
        tangentLinearMapToModel
          (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) x)
          (chartChristoffelContraction (I := 𝓘(ℝ,ℂ)) g x a b (chartAt ℂ x x)) := by
    rw [secondFundamentalFormAmbientAt_apply, ← minimal_nonpos_curv_written Y x]
    all_goals rfl
  have second : fderiv ℝ (fderiv ℝ (coordinateToEuclidean ∘ (Y ∘ (chartAt ℂ x).symm)))
      (chartAt ℂ x x) a b =
      coordinateToEuclidean (iteratedFDeriv ℝ 2 (Y ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ![a,b]) := by
    have h := congrArg (fun A => A ![a, b])
      (coordinateToEuclidean.iteratedFDeriv_comp_left
        ((regular _ inside).1.of_le (by norm_num : (2 : ℕ∞ω) ≤ ∞)) (i := 2) le_rfl)
    exact (iteratedFDeriv_two_apply (𝕜 := ℝ) (coordinateToEuclidean ∘ (Y ∘ (chartAt ℂ x).symm))
      (chartAt ℂ x x) ![a, b]).symm.trans h
  rw [model, chartChristoffelContraction_euclideanMetric, add_zero, inner_sub_left, tangentModel,
    tangentNormal, sub_zero, second, euclidean_chart_normal_eq_unitCross,
    minimal_nonpos_curv_euclidean_dot]
  all_goals rfl

/-- The induced metric in the preferred chart is the Gram form of the chart derivative. -/
theorem minimal_nonpos_curv_chart_gram
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w)=g.inner p v w)
    (x : M) (regular : RegularImmersionChart Y (chartAt ℂ x)) (u v : ℂ) :
    g.inner x u v = fderiv ℝ (Y ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) u ⬝ᵥ
      fderiv ℝ (Y ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) v := by
  have tangent : ∀ w : ℂ,
      mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) x w =
        coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) w) :=
    minimal_nonpos_curv_tangent_model smooth x regular
  rw [← isometric x u v, tangent, tangent]
  exact minimal_nonpos_curv_euclidean_dot _ _

/-- **Frame-level minimality.** A chart-minimal isometric immersion has zero trace of its
Euclidean second fundamental form in the orthonormal frame `normalFrame g x`: the hypothesis
`zeroMean` of `euclidean_minimal_secondForm_potential` and the `minimal` hypothesis of
`complete_minimal_stable_exponential_secondForm_zero`. -/
theorem minimal_nonpos_curv_frame_zero_mean
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w)=g.inner p v w)
    (x : M) (regular : RegularImmersionChart Y (chartAt ℂ x))
    (minimal : coordinateMeanCurvature (Y ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) = 0) :
    secondFundamentalFormAmbientAt g (euclideanMetric (E := SurfaceEuclideanSpace))
        (coordinateToEuclidean ∘ Y) x (normalFrame g x 1) (normalFrame g x 1) +
      secondFundamentalFormAmbientAt g (euclideanMetric (E := SurfaceEuclideanSpace))
        (coordinateToEuclidean ∘ Y) x (normalFrame g x I) (normalFrame g x I) = 0 := by
  have inside : chartAt ℂ x x ∈ (chartAt ℂ x).target :=
    (chartAt ℂ x).map_source (mem_chart_source ℂ x)
  let Z := Y ∘ (chartAt ℂ x).symm
  let z := chartAt ℂ x x
  let D := fderiv ℝ Z z
  let Q := fderiv ℝ (fderiv ℝ Z) z
  let A := D 1
  let B := D I
  let E := A ⬝ᵥ A
  let F := A ⬝ᵥ B
  let G := B ⬝ᵥ B
  let H := chartScalarSecondFundamentalForm Z z
  let L := H 1 1
  let P := H 1 I
  let N := H I I
  have ba : B ⬝ᵥ A=F := dotProduct_comm B A
  have det : 0<E*G-F^2 := by
    have h := spatial_dot_self_pos (surfaceTangentCross_ne_zero_of_injective (regular z inside).2)
    change 0<(A ⨯₃ B) ⬝ᵥ (A ⨯₃ B) at h
    rwa [cross_dot_cross,ba,← pow_two] at h
  have trace : G*L-2*F*P+E*N=0 := by
    change (G*L-2*F*P+E*N)/(2*(E*G-F^2))=0 at minimal
    exact (div_eq_zero_iff.mp minimal).resolve_right (mul_ne_zero two_ne_zero det.ne')
  have hq (w t : ℂ) : H w t=Q w t ⬝ᵥ unitCrossNormal A B := by
    unfold H chartScalarSecondFundamentalForm
    rw [iteratedFDeriv_two_apply]
    rfl
  have symm : H I 1=H 1 I := by
    rw [hq,hq]
    exact congrArg (fun c => c ⬝ᵥ unitCrossNormal A B)
      (((regular z inside).1.isSymmSndFDerivAt (by simp)) I 1)
  have left (w t : ℂ) : H w t=w.re*H 1 t+w.im*H I t := by
    simp only [hq]
    rw [real_linear_complex_expansion Q w]
    change (w.re • Q 1 t+w.im • Q I t) ⬝ᵥ unitCrossNormal A B=_
    rw [add_dotProduct,smul_dotProduct,smul_dotProduct]
    rfl
  have right (w t : ℂ) : H w t=t.re*H w 1+t.im*H w I := by
    simp only [hq]
    rw [real_linear_complex_expansion (Q w) t,add_dotProduct,smul_dotProduct,smul_dotProduct]
    rfl
  have quadratic (w : ℂ) : H w w=H 1 1*w.re^2+2*H 1 I*w.re*w.im+H I I*w.im^2 := by
    rw [left w w,right 1 w,right I w,symm]
    ring
  have gram (u v : ℂ) : g.inner x u v=u.re*v.re*E+(u.re*v.im+u.im*v.re)*F+u.im*v.im*G := by
    have dp (w : ℂ) : D w=w.re • A+w.im • B := real_linear_complex_expansion D w
    rw [minimal_nonpos_curv_chart_gram g smooth isometric x regular u v]
    change D u ⬝ᵥ D v=_
    rw [dp u,dp v]
    simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,ba]
    dsimp only [E,F,G]
    ring
  have coordinates (u v : ℂ) : inner ℝ u v=u.re*v.re+u.im*v.im := by
    change (v*star u).re=_
    simp only [Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.conj_im]
    ring
  have one : inner ℝ (1:ℂ) (1:ℂ)=(1:ℝ) := by rw [coordinates]; simp
  have orth : inner ℝ (1:ℂ) I=(0:ℝ) := by rw [coordinates]; simp
  have unitI : inner ℝ I I=(1:ℝ) := by rw [coordinates]; simp
  let a : ℂ := normalFrame g x 1
  let b : ℂ := normalFrame g x I
  have haa := (gram a a).symm.trans ((normalFrame_inner g x 1 1).trans one)
  have hbb := (gram b b).symm.trans ((normalFrame_inner g x I I).trans unitI)
  have hab := (gram a b).symm.trans ((normalFrame_inner g x 1 I).trans orth)
  have zero : H a a+H b b=0 := by
    rw [quadratic a,quadratic b]
    exact minimal_nonpos_curv_trace_identity E F G L P N a b haa hbb hab trace
  have key : H a a • euclideanUnitChartNormal Z z+H b b • euclideanUnitChartNormal Z z =
      (0 : SurfaceEuclideanSpace) := by
    rw [← add_smul,zero,zero_smul]
  rw [minimal_nonpos_curv_second_form_chart g smooth isometric x regular,
    minimal_nonpos_curv_second_form_chart g smooth isometric x regular]
  exact key

variable [T2Space M]

/-- **The Gauss equation in the preferred chart.** For a smooth isometric immersion,
`Rm(u,v,v,u) = h(u,u) h(v,v) - h(u,v)²` with `h` the scalar second fundamental form of
`Y ∘ (chartAt ℂ x)⁻¹` at `chartAt ℂ x x`. -/
theorem minimal_nonpos_curv_chart_gauss_equation
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w)=g.inner p v w)
    (x : M) (regular : RegularImmersionChart Y (chartAt ℂ x)) (u v : TangentSpace 𝓘(ℝ,ℂ) x) :
    metricRm04StandardAt g x u v v u =
      chartScalarSecondFundamentalForm (Y ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) u u *
        chartScalarSecondFundamentalForm (Y ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) v v -
      chartScalarSecondFundamentalForm (Y ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) u v ^ 2 := by
  have inside : chartAt ℂ x x ∈ (chartAt ℂ x).target :=
    (chartAt ℂ x).map_source (mem_chart_source ℂ x)
  have smoothf : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) ∞ (coordinateToEuclidean ∘ Y) :=
    coordinateToEuclidean.contDiff.contMDiff.comp smooth
  have metric : ∀ (p : M) (a b : TangentSpace 𝓘(ℝ,ℂ) p),
      (euclideanMetric (E := SurfaceEuclideanSpace)).inner ((coordinateToEuclidean ∘ Y) p)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p a)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p b) =
          g.inner p a b := isometric
  have equation := gauss_equation_of_inner_map smoothf metric x u v v u
  have flat : metricRm04StandardAt (euclideanMetric (E := SurfaceEuclideanSpace))
      ((coordinateToEuclidean ∘ Y) x)
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) x u)
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) x v)
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) x v)
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) x u) = 0 := by
    rw [metricRm04StandardAt_apply, euclideanMetric_metricRm04At_eq_zero]
    rfl
  have symmetric := secondFundamentalFormAmbientAt_symmetric g
    (euclideanMetric (E := SurfaceEuclideanSpace))
    (smoothf.contMDiffAt.of_le (by norm_num : (2 : ℕ∞ω)≤∞)) v u
  rw [flat, zero_add, symmetric] at equation
  have unitInner : inner ℝ (euclideanUnitChartNormal (Y ∘ (chartAt ℂ x).symm) (chartAt ℂ x x))
      (euclideanUnitChartNormal (Y ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)) = (1:ℝ) := by
    rw [real_inner_self_eq_norm_sq, euclideanUnitChartNormal_unit (regular _ inside).2, one_pow]
  have expand : metricRm04StandardAt g x u v v u =
      inner ℝ (chartScalarSecondFundamentalForm (Y ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) u u •
          euclideanUnitChartNormal (Y ∘ (chartAt ℂ x).symm) (chartAt ℂ x x))
        (chartScalarSecondFundamentalForm (Y ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) v v •
          euclideanUnitChartNormal (Y ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)) -
      inner ℝ (chartScalarSecondFundamentalForm (Y ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) u v •
          euclideanUnitChartNormal (Y ∘ (chartAt ℂ x).symm) (chartAt ℂ x x))
        (chartScalarSecondFundamentalForm (Y ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) u v •
          euclideanUnitChartNormal (Y ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)) := by
    rw [equation, minimal_nonpos_curv_second_form_chart g smooth isometric x regular u u,
      minimal_nonpos_curv_second_form_chart g smooth isometric x regular v v,
      minimal_nonpos_curv_second_form_chart g smooth isometric x regular u v]
    all_goals rfl
  rw [expand]
  simp only [real_inner_smul_left, real_inner_smul_right, unitInner]
  ring

/-- **Minimality in the chart forces `Rm(1,I,I,1) ≤ 0`.** With `E, F, G` and `L, M, N` the first
and second fundamental forms of `Y ∘ (chartAt ℂ x)⁻¹` at `chartAt ℂ x x`, zero mean curvature is
`G L - 2 F M + E N = 0`, and then `E² (L N - M²) = -(E M - F L)² - (E G - F²) L² ≤ 0`. -/
theorem minimal_nonpos_curv_chart_rm04_nonpos
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w)=g.inner p v w)
    (x : M) (regular : RegularImmersionChart Y (chartAt ℂ x))
    (minimal : coordinateMeanCurvature (Y ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) = 0) :
    metricRm04StandardAt g x ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ,ℂ)) x).symm 1)
      ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ,ℂ)) x).symm I)
      ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ,ℂ)) x).symm I)
      ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ,ℂ)) x).symm 1) ≤ 0 := by
  rw [minimal_nonpos_curv_chart_gauss_equation g smooth isometric x regular]
  have inside : chartAt ℂ x x ∈ (chartAt ℂ x).target :=
    (chartAt ℂ x).map_source (mem_chart_source ℂ x)
  let Z := Y ∘ (chartAt ℂ x).symm
  let z := chartAt ℂ x x
  let D := fderiv ℝ Z z
  let A := D 1
  let B := D I
  let E := A ⬝ᵥ A
  let F := A ⬝ᵥ B
  let G := B ⬝ᵥ B
  let H := chartScalarSecondFundamentalForm Z z
  let L := H 1 1
  let P := H 1 I
  let N := H I I
  have ba : B ⬝ᵥ A=F := dotProduct_comm B A
  have det : 0<E*G-F^2 := by
    have h := spatial_dot_self_pos (surfaceTangentCross_ne_zero_of_injective (regular z inside).2)
    change 0<(A ⨯₃ B) ⬝ᵥ (A ⨯₃ B) at h
    rwa [cross_dot_cross,ba,← pow_two] at h
  have trace : G*L-2*F*P+E*N=0 := by
    change (G*L-2*F*P+E*N)/(2*(E*G-F^2))=0 at minimal
    exact (div_eq_zero_iff.mp minimal).resolve_right (mul_ne_zero two_ne_zero det.ne')
  have positiveE : 0<E :=
    spatial_dot_self_pos (show D 1≠0 from
      fun h => one_ne_zero ((regular z inside).2 (h.trans D.map_zero.symm)))
  have key : E^2*(L*N-P^2) = -(E*P-F*L)^2-(E*G-F^2)*L^2 := by
    linear_combination E*L*trace
  change L*N-P^2 ≤ 0
  have negative : E^2*(L*N-P^2) ≤ 0 := by
    rw [key]
    nlinarith [sq_nonneg (E*P-F*L), mul_nonneg det.le (sq_nonneg L)]
  by_contra contra
  have positive := mul_pos (pow_pos positiveE 2) (not_le.mp contra)
  linarith

/-- **A chart-minimal isometric immersion has `Rm(v,w,w,v) ≤ 0` for every tangent pair.** -/
theorem minimal_nonpos_curv_rm04
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w)=g.inner p v w)
    (regular : ∀ q,RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    (x : M) (v w : TangentSpace 𝓘(ℝ,ℂ) x) : metricRm04StandardAt g x v w w v ≤ 0 := by
  let frame : ℂ ≃L[ℝ] TangentSpace 𝓘(ℝ,ℂ) x :=
    (tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ,ℂ)) x).symm
  let B := fun a b c d : ℂ => metricRm04StandardAt g x (frame a) (frame b) (frame c) (frame d)
  have actualForm : IsAlgCurvForm (metricRm04StandardAt g x) :=
    mem_algebraicCurvatureTensorSubmodule.mp
      (metricRm04At_mem_algebraicCurvatureTensorSubmodule g x)
  have algebraic : IsAlgCurvForm B := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro a₁ a₂ c d e
      dsimp only [B]
      rw [map_add,actualForm.add_left]
    · intro r a c d e
      dsimp only [B]
      rw [map_smul,actualForm.smul_left]
    · intro a c d e
      exact actualForm.anti_first _ _ _ _
    · intro a c d e
      exact actualForm.anti_last _ _ _ _
    · intro a c d e
      exact actualForm.bianchi _ _ _ _
  have base : B 1 I I 1≤0 :=
    minimal_nonpos_curv_chart_rm04_nonpos g smooth isometric x (regular x) (minimal x)
  obtain ⟨a,rfl⟩ := frame.surjective v
  obtain ⟨b,rfl⟩ := frame.surjective w
  change B a b b a≤0
  rw [planar_curvature_numerator_determinant algebraic]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) base

/-- **The bridge to `nonpositive`.** A smooth isometric immersion which is minimal in its
`RegularImmersionChart` charts has nonpositive curvature, in exactly the form of the hypothesis
`nonpositive` of TwoAxisHelicoid/LemmaOneTenAssembly and `stable_immersed_universal_curvature_estimate`. -/
theorem minimal_nonpos_curv_sectional
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w)=g.inner p v w)
    (regular : ∀ q,RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0) :
    ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v≤0 := by
  intro x v Z
  have curvature := minimal_nonpos_curv_rm04 g smooth isometric regular minimal x v Z
  rwa [rm04_eq_inner_riem,g.symm] at curvature

/-- **A chart-minimal isometric immersion has nonpositive Gaussian curvature.** -/
theorem minimal_nonpos_curv_gaussian
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w)=g.inner p v w)
    (regular : ∀ q,RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    (x : M) : surfaceGaussianCurvature g x≤0 := by
  unfold surfaceGaussianCurvature
  exact minimal_nonpos_curv_rm04 g smooth isometric regular minimal x _ _

/-- **Theorema Egregium in the preferred chart.** For a smooth isometric immersion, the intrinsic
Gaussian curvature is the chart Gaussian curvature `(L N - M²)/(E G - F²)` of
`Y ∘ (chartAt ℂ x)⁻¹`. Minimality is not used. -/
theorem minimal_nonpos_curv_gaussian_eq_chart
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w)=g.inner p v w)
    (x : M) (regular : RegularImmersionChart Y (chartAt ℂ x)) :
    surfaceGaussianCurvature g x =
      chartGaussianCurvature (Y ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) := by
  have inside : chartAt ℂ x x ∈ (chartAt ℂ x).target :=
    (chartAt ℂ x).map_source (mem_chart_source ℂ x)
  let frame : ℂ ≃L[ℝ] TangentSpace 𝓘(ℝ,ℂ) x :=
    (tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ,ℂ)) x).symm
  let Z := Y ∘ (chartAt ℂ x).symm
  let z := chartAt ℂ x x
  let D := fderiv ℝ Z z
  let A := D 1
  let B := D I
  let E := A ⬝ᵥ A
  let F := A ⬝ᵥ B
  let G := B ⬝ᵥ B
  let H := chartScalarSecondFundamentalForm Z z
  have ba : B ⬝ᵥ A=F := dotProduct_comm B A
  have det : 0<E*G-F^2 := by
    have h := spatial_dot_self_pos (surfaceTangentCross_ne_zero_of_injective (regular z inside).2)
    change 0<(A ⨯₃ B) ⬝ᵥ (A ⨯₃ B) at h
    rwa [cross_dot_cross,ba,← pow_two] at h
  have g11 : g.inner x (frame 1) (frame 1)=E :=
    minimal_nonpos_curv_chart_gram g smooth isometric x regular 1 1
  have gII : g.inner x (frame I) (frame I)=G :=
    minimal_nonpos_curv_chart_gram g smooth isometric x regular I I
  have g1I : g.inner x (frame 1) (frame I)=F :=
    minimal_nonpos_curv_chart_gram g smooth isometric x regular 1 I
  have pair := surface_curvature_pair g x (frame 1) (frame I)
  rw [minimal_nonpos_curv_chart_gauss_equation g smooth isometric x regular,g11,gII,g1I] at pair
  change H 1 1*H I I-(H 1 I)^2=(E*G-F^2)*surfaceGaussianCurvature g x at pair
  change surfaceGaussianCurvature g x=(H 1 1*H I I-(H 1 I)^2)/(E*G-F^2)
  rw [eq_div_iff det.ne',pair]
  ring

/-- The curvature scale is `√(-K)` for a smooth isometric immersion with a regular preferred
chart at `x`. -/
theorem minimal_nonpos_curv_scale_eq
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w)=g.inner p v w)
    (x : M) (regular : RegularImmersionChart Y (chartAt ℂ x)) :
    surfaceCurvatureScale Y x = Real.sqrt (-surfaceGaussianCurvature g x) := by
  rw [minimal_nonpos_curv_gaussian_eq_chart g smooth isometric x regular]
  all_goals rfl

/-- **`κ² = -K` on a chart-minimal isometric immersion** (`κ = surfaceCurvatureScale Y`). -/
theorem minimal_nonpos_curv_scale_sq
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w)=g.inner p v w)
    (regular : ∀ q,RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    (x : M) : surfaceCurvatureScale Y x ^ 2 = -surfaceGaussianCurvature g x := by
  rw [minimal_nonpos_curv_scale_eq g smooth isometric x (regular x)]
  exact Real.sq_sqrt
    (neg_nonneg.mpr (minimal_nonpos_curv_gaussian g smooth isometric regular minimal x))

/-- **`|A|² = -2K` for a chart-minimal isometric immersion**: the squared norm of the Euclidean
second fundamental form in the orthonormal frame is the Jacobi potential `-2K` of the Lemma 1.10
and stable-estimate chains (`euclidean_minimal_secondForm_potential`). -/
theorem minimal_nonpos_curv_second_form_potential
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w)=g.inner p v w)
    (regular : ∀ q,RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    (x : M) :
    euclideanSecondFormNormSq g (coordinateToEuclidean ∘ Y) x=-2*surfaceGaussianCurvature g x :=
  euclidean_minimal_secondForm_potential g (coordinateToEuclidean.contDiff.contMDiff.comp smooth)
    isometric x (minimal_nonpos_curv_frame_zero_mean g smooth isometric x (regular x) (minimal x))

/-- **`|A|² = 2κ²` for a chart-minimal isometric immersion.** -/
theorem minimal_nonpos_curv_second_form_scale
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w)=g.inner p v w)
    (regular : ∀ q,RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    (x : M) :
    euclideanSecondFormNormSq g (coordinateToEuclidean ∘ Y) x=2*surfaceCurvatureScale Y x ^ 2 := by
  rw [minimal_nonpos_curv_second_form_potential g smooth isometric regular minimal x,
    minimal_nonpos_curv_scale_sq g smooth isometric regular minimal x]
  ring

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.minimal_nonpos_curv_normal_line
#print axioms TwoAxisHelicoid.minimal_nonpos_curv_trace_identity
#print axioms TwoAxisHelicoid.minimal_nonpos_curv_euclidean_dot
#print axioms TwoAxisHelicoid.minimal_nonpos_curv_written
#print axioms TwoAxisHelicoid.minimal_nonpos_curv_tangent_model
#print axioms TwoAxisHelicoid.minimal_nonpos_curv_second_form_chart
#print axioms TwoAxisHelicoid.minimal_nonpos_curv_chart_gram
#print axioms TwoAxisHelicoid.minimal_nonpos_curv_chart_gauss_equation
#print axioms TwoAxisHelicoid.minimal_nonpos_curv_chart_rm04_nonpos
#print axioms TwoAxisHelicoid.minimal_nonpos_curv_rm04
#print axioms TwoAxisHelicoid.minimal_nonpos_curv_sectional
#print axioms TwoAxisHelicoid.minimal_nonpos_curv_gaussian
#print axioms TwoAxisHelicoid.minimal_nonpos_curv_gaussian_eq_chart
#print axioms TwoAxisHelicoid.minimal_nonpos_curv_scale_eq
#print axioms TwoAxisHelicoid.minimal_nonpos_curv_scale_sq
#print axioms TwoAxisHelicoid.minimal_nonpos_curv_frame_zero_mean
#print axioms TwoAxisHelicoid.minimal_nonpos_curv_second_form_potential
#print axioms TwoAxisHelicoid.minimal_nonpos_curv_second_form_scale
