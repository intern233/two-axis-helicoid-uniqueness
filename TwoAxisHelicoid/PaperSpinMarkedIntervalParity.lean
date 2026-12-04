import TwoAxisHelicoid.PaperSpinMarkedIntervalEndpoints
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Bundle Module
open scoped Topology Manifold ContDiff Bundle SmoothPlanarSpin SpinMarked
local notation "Rp" => 𝓘(ℝ,ℂ)
local notation "Cp" => 𝓘(ℂ,ℂ)
set_option maxHeartbeats 800000

variable {X:Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
    [ChartedSpace ℂ X] [IsManifold Cp ω X]
variable (B:SpinOddBranchModel) (rs:∀ e∈B.S,e.im=0)
variable (F:X ≃ₜ B.Curve) (S:SpinMarkedHolomorphicCover (F:X→B.Curve))
    (src:∀ x,SpinReferenceAnalytic (S.patch x).src) (tgt:∀ x,SpinReferenceAnalytic (S.patch x).tgt)
variable (E:X→Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E Rp]
    (μ:Bundle.TotalSpace ℂ E→SurfaceCotangentTotal (Y:=X)) (sq:IsSurfaceSpinSquare E μ)

include rs tgt in
theorem spin_at_marked_model_of_locally_constant_dimension
    (family:IsLocallyConstant (fun t=>finrank ℂ (surfaceOriginalSpinH0 _ _ (spinTime_is_square S src t E μ sq))%2)) :
    (-1:ℝ)^finrank ℂ (surfaceOriginalSpinH0 E μ sq)=compactSurfaceSpinArf E μ sq := by
  let d (t:Icc (0:ℝ) 1):=finrank ℂ (surfaceOriginalSpinH0 _ _ (spinTime_is_square S src t E μ sq))
  have start:d spinInitialTime=finrank ℂ (surfaceOriginalSpinH0 E μ sq):=spin_initial_time_dimension F S src E μ sq
  have eq:d spinInitialTime%2=d spinFinalTime%2:=IsLocallyConstant.iff_is_const.mp family _ _
  have sign:(-1:ℝ)^d spinInitialTime=(-1:ℝ)^d spinFinalTime:=by
    rw [neg_one_pow_eq_pow_mod_two,neg_one_pow_eq_pow_mod_two (d spinFinalTime),eq]
  have final:=B.actual_parity_of_biholomorphic _ _ (spinTime_is_square S src spinFinalTime E μ sq) rs (S.final_biholomorph F tgt)
  exact (congrArg ((-1:ℝ)^·) start).symm.trans (sign.trans (final.trans (spinTime_Arf S src spinFinalTime E μ sq)))

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_at_marked_model_of_locally_constant_dimension
