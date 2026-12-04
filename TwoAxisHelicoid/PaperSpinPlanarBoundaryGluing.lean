import TwoAxisHelicoid.PaperRealPlanarBoundarySpin

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology TopologicalSpace Bundle CategoryTheory Manifold
open scoped Topology ContDiff Manifold Bundle BigOperators
local notation "Rplane" => 𝓘(ℝ,ℂ)

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

def geometricMulticurveChain {J : Type} [Fintype J] (u : J→SpinEmbeddedCircle Y) :
    SpinEmbeddedCircle Y →₀ ZMod 2 := ∑ j,Finsupp.single (u j) 1

/-- Boundary cycles from connected smoothly planar open subsets viewed as
formal mod-two sums of ambient embedded circles. Components and
representatives in this definition are actual geometric data. -/
def realPlanarBoundaryRelations (Y : Type) [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] :
    Submodule (ZMod 2) (SpinEmbeddedCircle Y →₀ ZMod 2) :=
  Submodule.span (ZMod 2) {r | ∃ (U : Opens Y) (_ : ConnectedSpace U) (D : Opens ℂ)
    (_ : U ≃ₘ^∞⟮Rplane,Rplane⟯ D) (J : Type) (_ : Fintype J) (u : J→SpinEmbeddedCircle U),
    spinEmbeddedFamilyApart u ∧ spinEmbeddedTotalH1 u=0 ∧ r=geometricMulticurveChain (fun j=>(u j).includeOpen U)}

variable (E : Y → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y)) (sq : IsSurfaceSpinSquare E μ)

def geometricMulticurveSpinEvaluation : (SpinEmbeddedCircle Y →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
  Finsupp.linearCombination (ZMod 2) (fun u=>u.curve.spinValue E μ sq)

theorem geometricMulticurveSpinEvaluation_chain {J : Type} [Fintype J] (u : J→SpinEmbeddedCircle Y) :
    geometricMulticurveSpinEvaluation E μ sq (geometricMulticurveChain u)=spinEmbeddedTotalValue E μ sq u := by
  simp [geometricMulticurveSpinEvaluation,geometricMulticurveChain,spinEmbeddedTotalValue]

/-- The actual spin evaluation annihilates any finite sum of smoothly
planar local boundary families. A repeated internal seam cancels in
the formal mod-two sum, with no assumption about its spin value. -/
theorem realPlanarBoundaryRelations_le_spinKer :
    realPlanarBoundaryRelations Y ≤ LinearMap.ker (geometricMulticurveSpinEvaluation E μ sq) := by
  apply Submodule.span_le.mpr
  rintro r ⟨U,conn,D,F,J,inst,u,apart,null,rfl⟩
  change geometricMulticurveSpinEvaluation E μ sq _=0
  rw [geometricMulticurveSpinEvaluation_chain,spinEmbeddedTotalValue_includeOpen]
  exact SmoothPlanarSpin.nullEmbeddedSpinVanishes_of_real_planar _ _ (openSubsetSpinSquare_isSurfaceSpinSquare U E μ sq) D F J u apart null

/-- To establish geometric descent on a surface it suffices to express each
actual null multicurve as a sum of smoothly planar local boundary cycles. -/
theorem nullEmbeddedSpinVanishes_of_real_planar_relations
    (cut : ∀ (J : Type) [Fintype J] (u : J→SpinEmbeddedCircle Y),spinEmbeddedFamilyApart u →
      spinEmbeddedTotalH1 u=0 → geometricMulticurveChain u∈realPlanarBoundaryRelations Y) :
    nullEmbeddedSpinVanishes E μ sq := by
  intro J inst u apart null
  rw [←geometricMulticurveSpinEvaluation_chain]
  exact realPlanarBoundaryRelations_le_spinKer E μ sq (cut J u apart null)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.realPlanarBoundaryRelations_le_spinKer
