import TwoAxisHelicoid.PaperSpinGenuineParityWindow
import TwoAxisHelicoid.PaperSpinOrientedMarkCover
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Complex Bundle Topology Module
open scoped Topology Manifold ContDiff Bundle SmoothPlanarSpin SpinMarked
local notation "Cp" => 𝓘(ℂ,ℂ)
local notation "Rp" => 𝓘(ℝ,ℂ)
set_option maxHeartbeats 1100000
variable {X Z:Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
    [ChartedSpace ℂ X] [IsManifold Cp ω X] [TopologicalSpace Z] {F:X→Z}
    (S:SpinMarkedHolomorphicCover F) (src:∀ x,SpinReferenceAnalytic (S.patch x).src)
variable (E:X→Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [∀ b,Module ℝ (E b)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E Rp]
    (μ:Bundle.TotalSpace ℂ E→SurfaceCotangentTotal (Y:=X)) (sq:IsSurfaceSpinSquare E μ)

/-- The mod-two dimension of the original holomorphic spin sections along the
whole marked Beltrami deformation is locally constant, for any compact
genus and any original spin square. -/
theorem spinTime_original_dimension_locally_constant (A:SpinHolomorphicAtlas E μ) (mark:X)
    (inRef:letI:=A.fb; ∀ x,(S.patch x).src.source⊆(trivializationAt ℂ E x).baseSet)
    (avoid:∀ x,x≠mark→mark∉(S.patch x).src.source) :
    IsLocallyConstant (fun t=>finrank ℂ (surfaceOriginalSpinH0 _ _ (spinTime_is_square S src t E μ sq))%2) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro p
  obtain ⟨B⟩:=spinFinitePhysicalWindow_exists S.patch S.center mark p.2
  obtain ⟨T⟩:=spinClosedTimeWindow_exists (p:=p) B.time_open B.center_time
  obtain ⟨G⟩:=SpinPhysicalWindowGauges.exists_of_square S B T E μ A sq.1 sq.2.2.1 sq.2.1 src inRef
  filter_upwards [T.neighborhood] with q hq
  exact G.parity_equal src sq inRef avoid ⟨q.1,hq⟩ ⟨p.1,T.contains⟩

/-- The analytic and geometric Atiyah signs agree on any compact spin surface
which is orientation-preservingly real-diffeomorphic to the calibrated real
branch curve. No family charts, section dimensions, homology counts or spin
identifications are supplied as hypotheses. -/
theorem SpinOddBranchModel.actual_Atiyah_parity_of_oriented_marking
    [∀ b,IsScalarTower ℝ ℂ (E b)] (B:SpinOddBranchModel) (realS:∀ e∈B.S,e.im=0)
    (M:X ≃ₘ^∞⟮Rp,Rp⟯ B.Curve) (orient:∀ x,0<LinearMap.det (mfderiv Rp Rp M x).toLinearMap) :
    (-1:ℝ)^finrank ℂ (surfaceOriginalSpinH0 E μ sq)=compactSurfaceSpinArf E μ sq := by
  classical
  let A:SpinHolomorphicAtlas E μ:=(spinHolomorphicAtlas_exists E μ sq).some
  let U (x:X):Set X:=by let := A.fb; exact (trivializationAt ℂ E x).baseSet
  have op (x:X):IsOpen (U x):=by let := A.fb; exact (trivializationAt ℂ E x).open_baseSet
  have ix (x:X):x∈U x:=by let := A.fb; exact mem_baseSet_trivializationAt _ _ _
  let mark:X:=Classical.choice inferInstance
  obtain ⟨S,sub,avoid,ref⟩:=spinOrientedMarkCover mark U op ix M.contMDiff orient
  let sc:=fun x=>(ref x).1
  have family:=spinTime_original_dimension_locally_constant S sc E μ sq A mark sub avoid
  exact spin_at_marked_model_of_locally_constant_dimension B realS M.toHomeomorph S sc (fun x=>(ref x).2) E μ sq family

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinTime_original_dimension_locally_constant
#print axioms TwoAxisHelicoid.Paper.SpinOddBranchModel.actual_Atiyah_parity_of_oriented_marking
