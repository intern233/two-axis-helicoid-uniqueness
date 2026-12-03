import TwoAxisHelicoid.PaperRawEuclideanInducedMetric
import TwoAxisHelicoid.PaperRawEndPhysicalCompanionCommonNormal
import TwoAxisHelicoid.PaperInducedChartMetric

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Matrix Manifold Complex Laplacian InnerProductSpace
open scoped ContDiff Manifold Topology RealInnerProductSpace
open DifferentialGeometry
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- A harmonic chart in any compatible complex atlas is a genuine
smooth partial diffeomorphism into the *original* real manifold. -/
theorem PaperSurface.actual_harmonic_parameter_as_original_diffeo (s:PaperSurface)
    (e:OpenPartialHomeomorph s.carrier ℂ) (geom:HarmonicImmersionChart s.position e):
    ∃ q:PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ s.carrier ∞,
      (q:ℂ→s.carrier)=e.symm ∧ q.source=e.target := by
  apply embedded_surface_parameter_partial_chart s.closedEmbedding.isEmbedding s.regular_charts ⟨e.target,e.open_target⟩
  · intro z hz
    exact (analyticAt_pi_iff.mpr (fun k=>_root_.HarmonicAt.analyticAt ((geom z hz).1 k))).contDiffAt
  · exact fun z hz=>(geom z hz).2.2
  · exact e.symm.injOn

/-- The entire bilinear first fundamental form in an actual harmonic
conformal chart, with its strictly positive geometric coefficient. -/
theorem PaperSurface.harmonic_parameter_bilinear_metric (s:PaperSurface)
    (q:PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ s.carrier ∞) {z:ℂ} (src:z∈q.source)
    (harm:∀ k,HarmonicAt (fun w=>s.position (q w) k) z)
    (conf:ConformalCoordinateDerivatives (s.position ∘ q) z)
    (inj:Injective (fderiv ℝ (s.position ∘ q) z)):
    let Y:=s.position ∘ q
    let a:=planePartial 1 Y z ⬝ᵥ planePartial 1 Y z
    0<a ∧ ∀ v w:ℂ, s.physicalInducedMetric.inner (q z)
      ((mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) q z) v) ((mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) q z) w)=a*inner ℝ v w := by
  intro Y a
  have ya:AnalyticAt ℝ Y z:=analyticAt_pi_iff.mpr fun k=>_root_.HarmonicAt.analyticAt (harm k)
  obtain ⟨_,ap,ab,zero,_,_,_,_⟩:=harmonicChartNormal_data ya conf inj
  refine ⟨ap,?_⟩
  have dq:MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) q z := (q.contMDiffOn_toFun.contMDiffAt (q.open_source.mem_nhds src)).mdifferentiableAt (by simp)
  let T:=coordinateToEuclidean.comp (fderiv ℝ Y z)
  have dt:HasFDerivAt ((coordinateToEuclidean ∘ s.position) ∘ q) T z:=
    coordinateToEuclidean.hasFDerivAt.comp z ya.differentiableAt.hasFDerivAt
  have data (v w:ℂ):inner ℝ (T v) (T w) = planePartial v Y z ⬝ᵥ planePartial w Y z:=disk_cartesian_inner _ _
  have ort:inner ℝ (T 1) (T I)=0:=(data 1 I).trans zero
  have se:inner ℝ (T 1) (T 1)=a:=data 1 1
  have ss:inner ℝ (T I) (T I)=a:=(data I I).trans ab.symm
  have rev:inner ℝ (T I) (T 1)=0:=(real_inner_comm _ _).trans ort
  intro v w
  rw [s.physical_induced_metric_on_any_parameter q z dq v w,dt.fderiv]
  rw [paper_real_linear_complex_expansion T v,paper_real_linear_complex_expansion T w]
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,ort,rev,se,ss,
    Complex.inner,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

end TwoAxisHelicoid.Paper
