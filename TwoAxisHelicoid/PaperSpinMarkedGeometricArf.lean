import TwoAxisHelicoid.PaperSpinMarkedCurveNaturality
import TwoAxisHelicoid.PaperActualCompactGeometricArf
import TwoAxisHelicoid.PaperAllGenusSpinInvariance

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Filter Manifold
open scoped Topology ContDiff Manifold Bundle SpinMarked
open scoped SmoothPlanarSpin
variable {Y Z:Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] [ConnectedSpace Y]
    [TopologicalSpace Z] [T2Space Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z] [ConnectedSpace Z]
variable (F:Y ≃ₘ^∞⟮𝓘(ℝ,ℂ),𝓘(ℝ,ℂ)⟯ Z)
variable (E:Z→Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (oriented:∀ y,0<LinearMap.det (spinMarkDerivative F y).toLinearMap)
    (μ:Bundle.TotalSpace ℂ E→SurfaceCotangentTotal (Y:=Z)) (sq:IsSurfaceSpinSquare E μ)

theorem spinMarked_quadratic_natural (x:geometricSingularH1 Y) :
    surfaceSpinHomologyQuadratic _ _ (spinMarkedPullback_is_square F.toContMDiffMap E oriented μ sq) x=
      surfaceSpinHomologyQuadratic E μ sq (homeomorphSingularH1Equiv F.toHomeomorph x) := by
  let tq:=spinMarkedPullback_is_square F.toContMDiffMap E oriented μ sq
  obtain ⟨J,inst,u,apart,eq⟩:=every_class_is_disjoint_embedded_sum _ _ tq x
  let v (j:J):C(OrientationCircle,Z):=(⟨F,F.continuous⟩:C(Y,Z)).comp (u j).curve.map
  choose cs reg val using fun j=>spinMarked_curve_value_natural F.toContMDiffMap E oriented μ sq (u j).curve.map (u j).curve.smooth (u j).curve.regular
  let w (j:J):SpinEmbeddedCircle Z:=⟨⟨v j,cs j,reg j⟩,F.contMDiff.comp (u j).smooth,F.injective.comp (u j).injective⟩
  have wa:spinEmbeddedFamilyApart w:=by
    intro i j ne
    apply Set.disjoint_left.mpr
    rintro _ ⟨s,rfl⟩ ⟨t,e⟩
    exact Set.disjoint_left.mp (apart ne) (mem_range_self s) ⟨t,F.injective e⟩
  have hom:homeomorphSingularH1Equiv F.toHomeomorph (spinEmbeddedTotalH1 u)=spinEmbeddedTotalH1 w:=by
    unfold spinEmbeddedTotalH1
    rw [map_sum]
    exact Finset.sum_congr rfl (fun j _=>geometricCircleHomologyClass_map _ (u j).curve.map)
  rw [←eq,surfaceSpinHomologyQuadratic_represents _ _ tq J u apart,hom,surfaceSpinHomologyQuadratic_represents E μ sq J w wa]
  exact Finset.sum_congr rfl (fun j _=>val j)

theorem spinMarked_Arf_natural [CompactSpace Y] [CompactSpace Z] :
    compactSurfaceSpinArf _ _ (spinMarkedPullback_is_square F.toContMDiffMap E oriented μ sq)=compactSurfaceSpinArf E μ sq := by
  have h:=funext (spinMarked_quadratic_natural F E oriented μ sq)
  rw [compactSurfaceSpinArf,h,compactSurfaceSpinArf]
  exact homeomorph_normalized_gauss_sum_eq F.toHomeomorph _

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinMarked_quadratic_natural
#print axioms TwoAxisHelicoid.Paper.spinMarked_Arf_natural
