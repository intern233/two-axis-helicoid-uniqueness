import TwoAxisHelicoid.PaperSpinMarkedTimeSquares
import TwoAxisHelicoid.PaperSpinBiholomorphicModelCalibration
import TwoAxisHelicoid.PaperSpinMarkedBiholomorphicEndpoints
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Bundle Module
open scoped Manifold ContDiff Bundle Topology SmoothPlanarSpin SpinMarked
local notation "Rp" => 𝓘(ℝ,ℂ)
local notation "Cp" => 𝓘(ℂ,ℂ)
set_option maxHeartbeats 950000

variable {X:Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold Cp ω X]
variable {Z:Type} [TopologicalSpace Z] (F:X≃ₜZ) (S:SpinMarkedHolomorphicCover (F:X→Z))
    (src:∀ x,SpinReferenceAnalytic (S.patch x).src)
variable (E:X→Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E Rp]
    (μ:Bundle.TotalSpace ℂ E→SurfaceCotangentTotal (Y:=X)) (sq:IsSurfaceSpinSquare E μ)

theorem spin_initial_time_dimension :
    finrank ℂ (surfaceOriginalSpinH0 _ _ (spinTime_is_square S src spinInitialTime E μ sq))=
    finrank ℂ (surfaceOriginalSpinH0 E μ sq) := by
  let G:=S.initial_biholomorph F src
  have eq: spinTimeSquare S src spinInitialTime E μ=surfaceSpinPullbackTotal G E μ := by
    funext v
    apply congrArg (fun ξ=>(⟨v.1,ξ⟩:SurfaceCotangentTotal (Y:=S.Fiber spinInitialTime)))
    let L:ℂ→L[ℂ]ℂ:=mfderiv Cp Cp G v.1
    have realDer:=spinMark_has_real_derivative (G.contMDiff.mdifferentiable (by simp) v.1)
    have h:spinMarkDerivative G v.1=L.restrictScalars ℝ:=realDer.mfderiv
    change (show ℂ→L[ℂ]ℂ from (μ ⟨G v.1,v.2⟩).2).comp (spinMarkPart (spinMarkDerivative G v.1))=
      (show ℂ→L[ℂ]ℂ from (μ ⟨G v.1,v.2⟩).2).comp L
    rw [h,spinMarkPart_restrict]
  have congrDim (m n:TotalSpace ℂ (spinTimeLine S src spinInitialTime E)→SurfaceCotangentTotal (Y:=S.Fiber spinInitialTime))
      (hm:IsSurfaceSpinSquare _ m) (hn:IsSurfaceSpinSquare _ n) (same:m=n) :
      finrank ℂ (surfaceOriginalSpinH0 _ m hm)=finrank ℂ (surfaceOriginalSpinH0 _ n hn) := by subst n; rfl
  exact (congrDim _ _ _ (paper_definition_8_1_part_2 G E μ sq) eq).trans (biholomorphic_pullback_H0_finrank_eq G E μ sq)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_initial_time_dimension
