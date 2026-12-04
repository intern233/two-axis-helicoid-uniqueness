import TwoAxisHelicoid.PaperSpinCoreSphereHoles
import TwoAxisHelicoid.PaperSpinStandardCoreSheets
import TwoAxisHelicoid.PaperSpinFiniteBranchPairCoordinates
import TwoAxisHelicoid.PaperSpinJoukowskiClosedPieces
import TwoAxisHelicoid.PaperSpinTerminalClosedPieces
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Complex Metric
open scoped Topology ContDiff Manifold
local notation "Cp" => 𝓘(ℂ,ℂ)
local notation "Rp" => 𝓘(ℝ,ℂ)

def spinRealUnderlyingPartial {Y Z:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [TopologicalSpace Z] [ChartedSpace ℂ Z]
    (c:PartialDiffeomorph Cp Cp Y Z ω):PartialDiffeomorph Rp Rp Y Z ∞ where
  toPartialEquiv:=c.toPartialEquiv
  open_source:=c.open_source
  open_target:=c.open_target
  contMDiffOn_toFun:=fun x hx=>(spinComplexChart_smoothReal ((c.contMDiffOn_toFun x hx).contMDiffAt (c.open_source.mem_nhds hx))).contMDiffWithinAt
  contMDiffOn_invFun:=fun x hx=>(spinComplexChart_smoothReal ((c.symm.contMDiffOn_toFun x hx).contMDiffAt (c.open_target.mem_nhds hx))).contMDiffWithinAt

def SpinOddBranchModel.AffinePiece.sphereChart {B:SpinOddBranchModel} (P:B.AffinePiece):
    PartialDiffeomorph Cp Cp B.Curve SpinRiemannSphere ω:=
  P.chart.trans (spinMaximalAnalyticChart SpinRiemannSphere.plane SpinRiemannSphere.plane_maximal).symm

theorem SpinOddBranchModel.AffinePiece.sphere_target {B:SpinOddBranchModel} (P:B.AffinePiece) {z:ℂ} (inside:z∈P.base):
    SpinRiemannSphere.finite z∈P.sphereChart.target:=⟨⟨z,mem_univ _,rfl⟩,inside⟩

theorem SpinOddBranchModel.AffinePiece.sphere_inverse {B:SpinOddBranchModel} (P:B.AffinePiece) (z:ℂ):
    P.sphereChart.symm (SpinRiemannSphere.finite z)=P.point z:=rfl

def spinModelCorePiece (g:ℕ) (s:Bool):Set (SpinOddBranchModel.standardReal g).Curve:=
  (spinCoreSheet g s).sphereChart.symm '' (spinCoreSphereHoles g)ᶜ

def spinModelFinitePiece (g:ℕ) (j:Fin g):Set (SpinOddBranchModel.standardReal g).Curve:=
  (spinFinitePairChart g j j.isLt).sphereChart.symm '' spinPairSphereHolesᶜ

def spinModelTerminalPiece (g:ℕ):Set (SpinOddBranchModel.standardReal g).Curve:=
  (spinTerminalSphereChart g).symm '' (spinTerminalSphereHoles g)ᶜ

theorem spin_core_piece_target (g:ℕ) (s:Bool):(spinCoreSphereHoles g)ᶜ⊆(spinCoreSheet g s).sphereChart.target:=by
  intro p hp
  obtain ⟨x,rfl,hx⟩:=(spinCoreSphere_complement g p).mp hp
  exact (spinCoreSheet g s).sphere_target (spinStandardCore_within_single_sheets hx)

theorem spin_finite_piece_target (g:ℕ) (j:Fin g):spinPairSphereHolesᶜ⊆(spinFinitePairChart g j j.isLt).sphereChart.target:=by
  intro p hp
  obtain ⟨v,nz,rfl,inside⟩:=(spinPairSphere_complement j p).mp hp
  exact (spinFinitePairChart g j j.isLt).sphere_target ⟨nz,spinStandardPairDisk_local_chart j.isLt inside⟩

theorem spin_terminal_piece_target (g:ℕ):(spinTerminalSphereHoles g)ᶜ⊆(spinTerminalSphereChart g).target:=by
  intro p hp
  cases p using OnePoint.rec with
  | infty=>exact spinTerminalTarget_infinity g
  | coe v=>
    apply (spinTerminalTarget_finite g v).mpr
    have out:spinTerminalBase g v∉ball (spinStandardOuterCenter g) (spinStandardOuterRadius g):=by
      intro hit;exact hp ((spinTerminalSphereHoles_iff g _).mpr ⟨v,rfl,hit⟩)
    intro j hj
    have dis:spinTerminalBase g v∉spinStandardPairDisk j:=fun h=>out (spinStandardPairInside (Finset.mem_range.mp hj) h)
    have big:3/4<‖spinTerminalBase g v-spinBranchPairCenter j‖:=by rw [←dist_eq_norm];exact lt_of_not_ge dis
    linarith

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinRealUnderlyingPartial
#print axioms TwoAxisHelicoid.Paper.spin_core_piece_target
#print axioms TwoAxisHelicoid.Paper.spin_finite_piece_target
#print axioms TwoAxisHelicoid.Paper.spin_terminal_piece_target
