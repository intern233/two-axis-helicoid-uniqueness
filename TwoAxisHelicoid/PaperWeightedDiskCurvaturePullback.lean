import TwoAxisHelicoid.PaperWeightedPhysicalDiskGaussian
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

theorem weighted_curvature_at_actual_immersed_disk
    (X:M→E3) (sm:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) ∞ X) (F:M→ℝ) (sf:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ F)
    (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    (physical:∀ p v w,g.inner p v w=Real.exp (2*F p)*
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) X p v) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) X p w))
    (Φ:PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ M ∞) {r:ℝ} (inside:(cm1OpenDisk r:Set ℂ)⊆Φ.source)
    (harm:∀ z∈cm1OpenDisk r,HarmonicAt (X ∘ Φ) z)
    (iso:∀ z∈cm1OpenDisk r,⟪fderiv ℝ (X ∘ Φ) z 1,fderiv ℝ (X ∘ Φ) z I⟫=0 ∧
      ‖fderiv ℝ (X ∘ Φ) z 1‖=‖fderiv ℝ (X ∘ Φ) z I‖)
    (reg:∀ z∈cm1OpenDisk r,Function.Injective (fderiv ℝ (X ∘ Φ) z))
    (q:cm1OpenDisk r) :
    surfaceGaussianCurvature g (Φ q)*(Real.exp (2*F (Φ q))*‖fderiv ℝ (X ∘ Φ) q 1‖^2)=
      -jacobiPotentialDensity (surfaceCartesianEquiv ∘ (X ∘ Φ)) q/2 - (Δ (F ∘ Φ)) q := by
  let D:=cm1OpenDisk r
  let k:=partialChartMetric g Φ inside
  have chart (p:D) : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ Φ (p:ℂ) :=
    Φ.contMDiffOn_toFun.contMDiffAt (Φ.open_source.mem_nhds (inside p.property))
  have sx : ContDiffOn ℝ ∞ (X ∘ Φ) D := fun z hz=>
    (((sm (Φ z)).comp z (chart ⟨z,hz⟩)).contDiffAt).contDiffWithinAt
  have form (p:D) (v w:ℂ) : k.inner p v w=Real.exp (2*F (Φ p))*
      inner ℝ (fderiv ℝ (X ∘ Φ) p v) (fderiv ℝ (X ∘ Φ) p w) := by
    have cp := mfderiv_comp (p:ℂ) ((sm (Φ p)).mdifferentiableAt (by simp))
      ((chart p).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at cp
    have ev (t:ℂ) : mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) X (Φ p) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ (p:ℂ) t)=fderiv ℝ (X ∘ Φ) p t :=
      (congrArg (fun D : ℂ→L[ℝ]E3=>D t) cp).symm
    rw [partialChartMetric_inner,physical]
    exact congrArg (fun b:ℝ=>Real.exp (2*F (Φ p))*b) (congrArg₂ (inner ℝ) (ev v) (ev w))
  have sw:ContDiffOn ℝ ∞ (F ∘ Φ) D:=fun z hz=>
    (((sf (Φ z)).comp z (chart ⟨z,hz⟩)).contDiffAt).contDiffWithinAt
  have curv:=harmonic_disk_weighted_gaussian_identity sx harm iso reg (F ∘ Φ) sw k form q
  rwa [partialChartMetric_gaussian_curvature] at curv

end TwoAxisHelicoid.Paper
