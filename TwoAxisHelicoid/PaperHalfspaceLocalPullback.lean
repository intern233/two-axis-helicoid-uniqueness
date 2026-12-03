import TwoAxisHelicoid.PaperHalfspaceDiskCurvature
import TwoAxisHelicoid.PaperHalfspacePlaneCover
import TwoAxisHelicoid.GaussianCurvatureNaturality

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Manifold Complex Filter Metric Topology Laplacian InnerProductSpace
open scoped Manifold ContDiff Topology RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M]

theorem height_rescaled_curvature_at_physical_disk
    (X:M→E3) (sm:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) ∞ X) (T:E3→L[ℝ]ℝ) (positive:∀ p,0<T (X p))
    (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    (physical:∀ p v w,g.inner p v w=((T (X p))^2)⁻¹*
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) X p v) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) X p w))
    (Φ:PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ M ∞) {r:ℝ} (inside:(cm1OpenDisk r:Set ℂ)⊆Φ.source)
    (harm:∀ z∈cm1OpenDisk r,HarmonicAt (X ∘ Φ) z)
    (iso:∀ z∈cm1OpenDisk r,⟪fderiv ℝ (X ∘ Φ) z 1,fderiv ℝ (X ∘ Φ) z I⟫=0 ∧
      ‖fderiv ℝ (X ∘ Φ) z 1‖=‖fderiv ℝ (X ∘ Φ) z I‖)
    (reg:∀ z∈cm1OpenDisk r,Function.Injective (fderiv ℝ (X ∘ Φ) z))
    (q:cm1OpenDisk r) : surfaceGaussianCurvature g (Φ q)≤0 := by
  let D:=cm1OpenDisk r
  let k:=partialChartMetric g Φ inside
  have chart (p:D) : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ Φ (p:ℂ) :=
    Φ.contMDiffOn_toFun.contMDiffAt (Φ.open_source.mem_nhds (inside p.property))
  have sx : ContDiffOn ℝ ∞ (X ∘ Φ) D := fun z hz=>
    (((sm (Φ z)).comp z (chart ⟨z,hz⟩)).contDiffAt).contDiffWithinAt
  have form (p:D) (v w:ℂ) : k.inner p v w=((T ((X ∘ Φ) p))^2)⁻¹*
      inner ℝ (fderiv ℝ (X ∘ Φ) p v) (fderiv ℝ (X ∘ Φ) p w) := by
    have cp := mfderiv_comp (p:ℂ) ((sm (Φ p)).mdifferentiableAt (by simp))
      ((chart p).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at cp
    have ev (t:ℂ) : mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) X (Φ p) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ (p:ℂ) t)=fderiv ℝ (X ∘ Φ) p t :=
      (congrArg (fun D : ℂ→L[ℝ]E3=>D t) cp).symm
    rw [partialChartMetric_inner,physical]
    exact congrArg (fun b:ℝ=>((T (X (Φ p)))^2)⁻¹*b) (congrArg₂ (inner ℝ) (ev v) (ev w))
  have curv := (harmonic_disk_height_rescaled_gaussian sx harm iso reg T (fun z _=>positive (Φ z)) k form q).2
  rwa [partialChartMetric_gaussian_curvature] at curv

/-- A Gaussian upper sign controls the Riemann curvature numerator even
for a dependent pair of tangent vectors. -/
theorem intrinsic_leaf_sectional_nonpos_of_gaussian (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    (p:M) (negative:surfaceGaussianCurvature g p≤0) (v w:TangentSpace 𝓘(ℝ,ℂ) p) :
    g.inner p (riemannOp (LeviCivita g) p v w w) v ≤0 := by
  have gram (a b:TangentSpace 𝓘(ℝ,ℂ) p) : g.inner p a b =
      inner ℝ ((normalFrame g p).symm a) ((normalFrame g p).symm b) := by
    rw [←normalFrame_inner g p];simp
  have n : metricRm04StandardAt g p v w w v≤0 := by
    rw [surface_curvature_pair,gram,gram,gram,complex_inner_gram_determinant]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) negative
  rwa [rm04_eq_inner_riem,g.symm] at n

end TwoAxisHelicoid.Paper
