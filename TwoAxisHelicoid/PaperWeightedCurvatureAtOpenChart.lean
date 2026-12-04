import TwoAxisHelicoid.PaperWeightedOpenPhysicalCurvature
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

theorem weighted_curvature_at_physical_open_chart
    (X:M→E3) (sm:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) ∞ X) (W:M→ℝ) (sw:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ) ∞ W)
    (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    (physical:∀ p v w,g.inner p v w=Real.exp (2*W p)*
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) X p v) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) X p w))
    (Φ:PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ M ∞) (D:TopologicalSpace.Opens ℂ) (inside:(D:Set ℂ)⊆Φ.source)
    (harm:∀ z∈D,HarmonicAt (X ∘ Φ) z)
    (iso:∀ z∈D,⟪fderiv ℝ (X ∘ Φ) z 1,fderiv ℝ (X ∘ Φ) z I⟫=0 ∧
      ‖fderiv ℝ (X ∘ Φ) z 1‖=‖fderiv ℝ (X ∘ Φ) z I‖)
    (reg:∀ z∈D,Function.Injective (fderiv ℝ (X ∘ Φ) z))
    (lap:∀ z∈D,0≤(Δ (W ∘ Φ)) z)
    (q:D) : surfaceGaussianCurvature g (Φ q)≤0 := by
  let k:=partialChartMetric g Φ inside
  have chart (p:D) : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ Φ (p:ℂ) :=
    Φ.contMDiffOn_toFun.contMDiffAt (Φ.open_source.mem_nhds (inside p.property))
  have sx : ContDiffOn ℝ ∞ (X ∘ Φ) D := fun z hz=>
    (((sm (Φ z)).comp z (chart ⟨z,hz⟩)).contDiffAt).contDiffWithinAt
  have form (p:D) (v w:ℂ) : k.inner p v w=Real.exp (2*W (Φ p))*
      inner ℝ (fderiv ℝ (X ∘ Φ) p v) (fderiv ℝ (X ∘ Φ) p w) := by
    have cp := mfderiv_comp (p:ℂ) ((sm (Φ p)).mdifferentiableAt (by simp))
      ((chart p).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at cp
    have ev (t:ℂ) : mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) X (Φ p) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ (p:ℂ) t)=fderiv ℝ (X ∘ Φ) p t :=
      (congrArg (fun D : ℂ→L[ℝ]E3=>D t) cp).symm
    rw [partialChartMetric_inner,physical]
    exact congrArg (fun b:ℝ=>Real.exp (2*W (Φ p))*b) (congrArg₂ (inner ℝ) (ev v) (ev w))
  have sW:ContDiffOn ℝ ∞ (W ∘ Φ) D:=fun z hz=>((sw (Φ z)).comp z (chart ⟨z,hz⟩)).contDiffAt.contDiffWithinAt
  have curv:=subharmonically_weighted_physical_open_curvature D sx harm iso reg (W ∘ Φ) sW lap k form q
  rwa [partialChartMetric_gaussian_curvature] at curv

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.weighted_curvature_at_physical_open_chart
