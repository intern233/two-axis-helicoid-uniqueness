import TwoAxisHelicoid.CurvatureScaleDilation
import TwoAxisHelicoid.SurfaceGaussianScaling
import TwoAxisHelicoid.MinimalSurfaceCurvatureScale

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Bundle Manifold Complex Topology
open scoped Manifold ContDiff Topology TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M]

/-- Actual positive spatial dilation induces the corresponding squared
metric dilation, at the level of manifold differentials. -/
theorem positive_surface_dilation_metric
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w)=g.inner p v w)
    {a : ℝ} (positive : 0<a) (c : Fin 3 → ℝ)
    (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p) :
    let Z := fun q => a • (Y q-c)
    inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Z) p v)
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Z) p w)=
        (scaleMetric (a^2) (sq_pos_of_pos positive) g).inner p v w := by
  intro Z
  let f := coordinateToEuclidean ∘ Y
  have differentiable := ((coordinateToEuclidean.contMDiff.comp smooth).mdifferentiable (by simp)) p
  have equality : coordinateToEuclidean ∘ Z=a • (f-fun _ => coordinateToEuclidean c) := by
    funext q
    simp only [Function.comp_apply,Z,Pi.smul_apply,Pi.sub_apply,map_smul,map_sub,f]
  have differential : mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Z) p=
      a • mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) f p := by
    rw [equality,const_smul_mfderiv (differentiable.sub mdifferentiableAt_const),
      mfderiv_sub differentiable mdifferentiableAt_const,mfderiv_const]
    change a • ((mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) f p :
      TangentSpace 𝓘(ℝ,ℂ) p →L[ℝ] SurfaceEuclideanSpace)-0)=_
    rw [sub_zero]
  rw [differential,scaleMetric_inner]
  change inner ℝ (a • mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) f p v)
    (a • mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) f p w)=_
  rw [real_inner_smul_left,real_inner_smul_right,isometric]
  ring

omit [IsManifold 𝓘(ℝ,ℂ) ∞ M] in
theorem positive_surface_dilation_normal
    {Y : M → Fin 3 → ℝ} (regular : ∀ p,RegularImmersionChart Y (chartAt ℂ p))
    {N : M → SurfaceEuclideanSpace}
    (perpendicular : ∀ p v,inner ℝ (coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p) v)) (N p)=0)
    (a : ℝ) (c : Fin 3 → ℝ) (p : M) (v : ℂ) :
    inner ℝ (coordinateToEuclidean
      (fderiv ℝ ((fun q => a • (Y q-c)) ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p) v)) (N p)=0 := by
  have smooth := (regular p _ ((chartAt ℂ p).map_source (mem_chart_source ℂ p))).1
  have derivative : fderiv ℝ (fun z => a • ((Y ∘ (chartAt ℂ p).symm) z-c)) ((chartAt ℂ p) p)=
      a • fderiv ℝ (Y ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p) :=
    (((smooth.differentiableAt (by simp)).hasFDerivAt.sub_const c).const_smul a).fderiv
  change inner ℝ (coordinateToEuclidean (fderiv ℝ
    (fun z => a • ((Y ∘ (chartAt ℂ p).symm) z-c)) ((chartAt ℂ p) p) v)) (N p)=0
  rw [derivative]
  change inner ℝ (coordinateToEuclidean (a • fderiv ℝ
    (Y ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p) v)) (N p)=0
  rw [map_smul,real_inner_smul_left,perpendicular,mul_zero]

omit [IsManifold 𝓘(ℝ,ℂ) ∞ M] in
theorem positive_surface_dilation_curvature
    {Y : M → Fin 3 → ℝ} (regular : ∀ p,RegularImmersionChart Y (chartAt ℂ p))
    (minimal : ∀ p,coordinateMeanCurvature (Y ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p)=0)
    {a : ℝ} (positive : 0<a) (c : Fin 3 → ℝ) (p : M) :
    surfaceCurvatureScale (fun q => a • (Y q-c)) p=surfaceCurvatureScale Y p/a :=
  minimal_chart_curvature_scale_positive_dilation (regular p)
    ((chartAt ℂ p).map_source (mem_chart_source ℂ p)) (minimal p) positive c

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.positive_surface_dilation_metric
#print axioms TwoAxisHelicoid.positive_surface_dilation_curvature
