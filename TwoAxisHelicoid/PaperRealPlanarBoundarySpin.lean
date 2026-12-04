import TwoAxisHelicoid.PaperRealPlanarTangentTurning

noncomputable section
namespace TwoAxisHelicoid.Paper.SmoothPlanarSpin
open Set Topology TopologicalSpace Bundle CategoryTheory Manifold
open scoped Topology ContDiff Manifold Bundle BigOperators
local notation "Rplane" => 𝓘(ℝ,ℂ)

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] [ConnectedSpace Y]
variable (E : Y → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y)) (sq : IsSurfaceSpinSquare E μ)

/-- On any Riemann surface diffeomorphic as a real smooth surface to a
planar domain, its actual spin on every embedded circle is one linear
character on singular homology, for every smooth spin structure. -/
theorem spin_circle_character_of_real_planar (D : Opens ℂ) (F : Y ≃ₘ^∞⟮Rplane,Rplane⟯ D) :
    ∃ l : geometricSingularH1 Y ⟶ spinCoefficient, ∀ u : SpinEmbeddedCircle Y,
      u.curve.spinValue E μ sq=l u.homology := by
  let : LocallyPathConnectedSpace Y := ChartedSpace.locallyPathConnectedSpace ℂ Y
  let : PathConnectedSpace Y := PathConnectedSpace.of_locallyPathConnectedSpace
  obtain ⟨l,χ⟩ := framed_tangent_spin_character E μ sq (smoothPlaneTangentFrame D F) (fun w=>(smoothPlaneTangentFrame_apply D F w).1)
  refine ⟨l,fun u=>?_⟩
  change surfaceCurveSpinValue E μ sq u.curve.map u.curve.smooth u.curve.regular=_
  rw [surfaceCurveSpinValue_eq_tangent_character,χ,regularCurveTangentH1_projection,real_planar_embedded_fiber_parity D F u]
  change l u.homology+1+1=l u.homology
  rw [add_assoc,show (1:ZMod 2)+1=0 by decide,add_zero]

/-- In particular, the boundary total spin vanishes for all homologically
null embedded multicurves on a real-smooth planar domain. -/
theorem nullEmbeddedSpinVanishes_of_real_planar (D : Opens ℂ) (F : Y ≃ₘ^∞⟮Rplane,Rplane⟯ D) :
    nullEmbeddedSpinVanishes E μ sq := by
  obtain ⟨l,eval⟩ := spin_circle_character_of_real_planar E μ sq D F
  intro J inst u _ zero
  change (∑ j,(u j).curve.spinValue E μ sq)=0
  simp only [eval,←map_sum]
  change l (spinEmbeddedTotalH1 u)=0
  rw [zero,map_zero]

end TwoAxisHelicoid.Paper.SmoothPlanarSpin
#print axioms TwoAxisHelicoid.Paper.SmoothPlanarSpin.nullEmbeddedSpinVanishes_of_real_planar
