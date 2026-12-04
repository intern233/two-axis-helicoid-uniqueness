import TwoAxisHelicoid.PaperEveryClassSingleEmbeddedSpinCircle
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Topology TopologicalSpace Bundle CategoryTheory
open scoped Topology Manifold ContDiff BigOperators
variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] [ConnectedSpace Y]
variable (E : Y → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E→SurfaceCotangentTotal (Y:=Y)) (sq : IsSurfaceSpinSquare E μ)

/-- Every singular class admits one embedded representative, and all such
representatives have the same corrected winding for every lifting field. -/
theorem paper_definition_8_1_part_4_every_singular_class (x:geometricSingularH1 Y) :
    (∃ u:SpinEmbeddedCircle Y,u.homology=x) ∧
      ∀ u:SpinEmbeddedCircle Y,u.homology=x →
    (∃ V : C(OrientationCircle,TangentBundle 𝓘(ℂ) Y),
       (∀ z,(V z).1=u.curve.map z ∧ (show ℂ from (V z).2)≠0) ∧
       ContMDiff 𝓘(ℝ) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞ (fun t:ℝ => V (t:OrientationCircle)) ∧
       HasSurfaceSmoothClosedSpinLift μ u.curve.map V) ∧
    ∀ (V : C(OrientationCircle,TangentBundle 𝓘(ℂ) Y))
       (vb : ∀ z,(V z).1=u.curve.map z) (vn : ∀ z,(show ℂ from (V z).2)≠0),
       ContMDiff 𝓘(ℝ) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞ (fun t:ℝ => V (t:OrientationCircle)) →
       HasSurfaceSmoothClosedSpinLift μ u.curve.map V →
       let v := surfaceSpinCircleInterval V
       let hb : ∀ s:unitInterval,(v s).1=u.curve.map (s.1:OrientationCircle) := fun _ => vb _
       let hn : ∀ s:unitInterval,(show ℂ from (v s).2)≠0 := fun _ => vn _
       let hc : v 1=v 0 := by change V ((1:ℝ):OrientationCircle)=V ((0:ℝ):OrientationCircle); rw [AddCircle.coe_period,AddCircle.coe_zero]
       surfaceSpinHomologyQuadratic E μ sq x =
         (circleLoopWinding (surfaceCurveTangentRatio _ u.curve.smooth u.curve.regular v hb hn)
           (surfaceCurveTangentRatio_closed _ u.curve.smooth u.curve.regular v hb hc hn) : ZMod 2)+1 := by
  refine ⟨every_class_has_one_smooth_embedded_circle x,?_⟩
  intro u eq
  subst x
  exact paper_definition_8_1_part_4_all_surfaces E μ sq u
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_definition_8_1_part_4_every_singular_class
