import TwoAxisHelicoid.EuclideanChartNormalEnergy
import TwoAxisHelicoid.EmbeddedSurfaceParameterDiffeomorph
import TwoAxisHelicoid.UniformTangentGraphMinimal
import TwoAxisHelicoid.PaperRawSingleSheetActualTangentCoverage
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology Manifold Bundle
open scoped Topology Manifold ContDiff RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace
noncomputable section

theorem PaperSurface.physical_position_smooth_immersion (s:PaperSurface):
    ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) ∞ (coordinateToEuclidean ∘ s.position) ∧
    ∀ p,Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) (coordinateToEuclidean ∘ s.position) p):=by
  have cs:ContMDiff 𝓘(ℝ,Fin 3→ℝ) 𝓘(ℝ,E3) ∞ coordinateToEuclidean:=coordinateToEuclidean.contDiff.contMDiff
  refine ⟨cs.comp s.smooth,?_⟩
  intro p
  have h:=coordinateToEuclidean.hasFDerivAt.hasMFDerivAt.comp p ((s.smooth.mdifferentiable (by simp) p).hasMFDerivAt)
  rw [h.mfderiv]
  exact surfaceCartesianEquiv.symm.injective.comp (s.immersion p)

/-- The original embedded surface with its actual Euclidean first
fundamental form in its supplied smooth manifold atlas. -/
def PaperSurface.physicalInducedMetric (s:PaperSurface):SmoothRiemannianMetric 𝓘(ℝ,ℂ) s.carrier:=
  euclideanMetric.pullback (coordinateToEuclidean ∘ s.position)
    s.physical_position_smooth_immersion.1 s.physical_position_smooth_immersion.2

theorem PaperSurface.physical_induced_metric_on_any_parameter (s:PaperSurface) (q:ℂ→s.carrier) (z:ℂ)
    (smooth:MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) q z) (v w:ℂ):
    let D:=mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) q z
    s.physicalInducedMetric.inner (q z) (D v) (D w)=
      inner ℝ (fderiv ℝ ((coordinateToEuclidean ∘ s.position) ∘ q) z v)
        (fderiv ℝ ((coordinateToEuclidean ∘ s.position) ∘ q) z w):=by
  let X:=coordinateToEuclidean ∘ s.position
  have chain:=mfderiv_comp z ((s.physical_position_smooth_immersion.1.mdifferentiable (by simp)) (q z)) smooth
  rw [mfderiv_eq_fderiv] at chain
  change inner ℝ ((mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) X (q z)) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) q z v)) ((mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) X (q z)) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) q z w)) = _
  have point (e:ℂ) : (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) X (q z)) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) q z e) =
      (fderiv ℝ ((coordinateToEuclidean ∘ s.position) ∘ q) z) e := by
    exact (congrArg (fun D : TangentSpace 𝓘(ℝ,ℂ) z →L[ℝ] TangentSpace 𝓘(ℝ,E3) (X (q z)) => D e) chain).symm
  exact congrArg₂ (inner ℝ) (point v) (point w)

/-- Every tangent graph used for a single sheet is one genuine
partial diffeomorphism into the original surface on its full open
parameter disk, in its original smooth atlas. -/
theorem actual_single_tangent_graph_is_partial_diffeomorphism {s:PaperSurface} {a:ℝ} (pos:0<a)
    {N:s.carrier→E3} {p:s.carrier} {B D:ℝ}
    (G:UniformTangentGraph (fun q=>a • s.position q) N p B D) (unit:‖N p‖=1):
    ∃ Φ:PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ s.carrier ∞,(Φ:ℂ→s.carrier)=G.complexParameter unit ∧ Φ.source=ball (0:ℂ) D:=by
  let Y:=fun q=>a • s.position q
  have emb:IsEmbedding Y:=(Homeomorph.smulOfNeZero a pos.ne').isEmbedding.comp s.closedEmbedding.isEmbedding
  have reg:∀ q,RegularImmersionChart Y (chartAt ℂ q):=fun q=>by
    simpa only [sub_zero] using regular_chart_positive_dilation (s.regular_charts q) pos 0
  let U:TopologicalSpace.Opens ℂ:=⟨ball 0 D,isOpen_ball⟩
  apply embedded_surface_parameter_partial_chart emb reg U
  · exact fun z hz=>G.complexCartesian_smooth unit hz
  · exact fun z hz=>G.complexCartesian_immersion unit hz
  · intro z hz w hw eq
    apply (normalReferencePlaneCoordinates unit).injective
    exact G.injective ((normalReferencePlaneCoordinates_ball unit).mpr hz) ((normalReferencePlaneCoordinates_ball unit).mpr hw) eq
end
end TwoAxisHelicoid.Paper
