import TwoAxisHelicoid.PaperSpinWindowFactorContinuity
import TwoAxisHelicoid.PaperSpinPhysicalCoreCover
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Complex Bundle Topology Module
open scoped Topology Manifold ContDiff Bundle SmoothPlanarSpin SpinMarked
local notation "Cp" => 𝓘(ℂ,ℂ)
local notation "Rp" => 𝓘(ℝ,ℂ)
set_option maxHeartbeats 1050000
variable {X Z:Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
    [ChartedSpace ℂ X] [IsManifold Cp ω X] [TopologicalSpace Z] {F:X→Z}
    {S:SpinMarkedHolomorphicCover F} (src:∀ x,SpinReferenceAnalytic (S.patch x).src) {mark:X} {p:Icc (0:ℝ) 1}
    {B:SpinFinitePhysicalWindow S.patch mark p.1} {T:SpinClosedTimeWindow p B.time}
variable {E:X→Type*} [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] {μ:Bundle.TotalSpace ℂ E→SurfaceCotangentTotal (Y:=X)}
    {A:SpinHolomorphicAtlas E μ} (G:SpinPhysicalWindowGauges S B T E μ A)
variable [∀ b,Module ℝ (E b)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E Rp]
    (sq:IsSurfaceSpinSquare E μ)
    (inRef:letI:=A.fb; ∀ j,(S.patch j).src.source⊆(trivializationAt ℂ E j).baseSet)
    (avoid:∀ x,x≠mark→mark∉(S.patch x).src.source)

/-- The actual Beltrami path and the original spin square supply every entry of
the compact family chart criterion, including persistence and uniform control
of the pole-cleared transition multipliers. -/
def SpinPhysicalWindowGauges.family : OriginalCompactSpinFamilyCharts (G.fiber src sq inRef avoid) := by
  classical
  choose c pos cover using G.core_cover src sq inRef avoid
  exact {
    mark:=spinWindowMarkedIndex B
    mark_eq:=fun _=>rfl
    domain:=fun i=>ball 0 (2*(B.window i).radius)
    open_domain:=fun _=>isOpen_ball
    domain_eq:=fun _ _ _=>rfl
    origin:=mem_ball_self (by linarith [(B.window (spinWindowMarkedIndex B)).radius_pos])
    persistent:=fun _ t i j z h=>T.read_continuous.continuousAt.eventually (B.persistent (T.read t) i j z h)
    change_continuous:=fun _ t i j z h=>(B.change_continuous (T.read t) i j z h).comp T.read_continuous.continuousAt
    factor_continuous:=fun n t i j z h=>G.multiplier_continuous src sq inRef avoid t n i j z h
    core:=fun i=>closedBall 0 (B.window i).radius
    compact:=fun _=>isCompact_closedBall _ _
    inside:=fun i=>closedBall_subset_ball (by linarith [(B.window i).radius_pos])
    bound:=c
    positive:=pos
    cover:=cover }

include G inRef avoid in
theorem SpinPhysicalWindowGauges.parity_equal (t s:Icc T.l T.u) :
    finrank ℂ (surfaceOriginalSpinH0 _ _ (spinTime_is_square S src (T.point t) E μ sq))%2=
      finrank ℂ (surfaceOriginalSpinH0 _ _ (spinTime_is_square S src (T.point s) E μ sq))%2 := by
  let : PreconnectedSpace (Icc T.l T.u) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  exact IsLocallyConstant.iff_is_const.mp (originalSpinFamily_analyticParity_locallyConstant (G.family src sq inRef avoid)) t s

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinPhysicalWindowGauges.family
#print axioms TwoAxisHelicoid.Paper.SpinPhysicalWindowGauges.parity_equal
