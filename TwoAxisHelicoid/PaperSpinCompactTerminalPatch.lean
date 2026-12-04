import TwoAxisHelicoid.PaperSpinTerminalInfinityCoordinateRead
import Mathlib.Analysis.Normed.Group.Bounded
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Complex Metric
open scoped Topology ContDiff Manifold
local notation "Cp" => 𝓘(ℂ,ℂ)

theorem spinPairedExterior_compl_compact (J:Finset ℕ):IsCompact (spinPairedExterior J)ᶜ:=by
  have eq:(spinPairedExterior J)ᶜ=⋃ j∈J,closedBall (spinBranchPairCenter j) (1/2):=by
    ext x
    change (¬∀j∈J,1/2<‖x-spinBranchPairCenter j‖) ↔ _
    simp [dist_eq_norm]
  rw [eq]
  exact J.finite_toSet.isCompact_biUnion (fun j _=>isCompact_closedBall _ _)

theorem spinTerminal_complement_compact (g:ℕ):
    IsCompact (spinTerminalChartFinite g).locusᶜ ∧ IsCompact (spinTerminalChartFinite g).baseᶜ:=by
  let J:=Finset.range g
  let B:=SpinOddBranchModel.standardReal g
  let U:=spinPairedExterior J
  have uc:IsCompact Uᶜ:=spinPairedExterior_compl_compact J
  refine ⟨(spinAffine_projection_proper B.S).isCompact_preimage uc,?_⟩
  let f:=spinTerminalBase g
  have cf:Continuous f:=by change Continuous (fun v:ℂ=>v^2+2*(g:ℂ));fun_prop
  change IsCompact (f ⁻¹' Uᶜ)
  have closed:IsClosed (f ⁻¹' Uᶜ):=uc.isClosed.preimage cf
  obtain ⟨M,lim⟩:=uc.isBounded.exists_norm_le
  have lim' (v) (uv:f v∈Uᶜ):‖v‖^2≤M+2*(g:ℝ):=by
    have eq:v^2=f v-2*(g:ℂ):=by dsimp [f,spinTerminalBase];ring
    rw [←norm_pow,eq]
    exact (norm_sub_le _ _).trans (add_le_add (lim _ uv) (by simp))
  apply (isCompact_closedBall (0:ℂ) (|M+2*(g:ℝ)|+1)).of_isClosed_subset closed
  intro v hv
  rw [mem_closedBall,dist_zero_right]
  have e:=lim' v hv
  nlinarith [le_abs_self (M+2*(g:ℝ)),sq_nonneg (‖v‖-1),abs_nonneg (M+2*(g:ℝ))]

def spinTerminalSource (g:ℕ):Set (SpinOddBranchModel.standardReal g).Curve:=
  ((SpinOddBranchModel.standardReal g).incl '' (spinTerminalChartFinite g).locusᶜ)ᶜ
def spinTerminalTarget (g:ℕ):Set SpinRiemannSphere:=
  (SpinRiemannSphere.finite '' (spinTerminalChartFinite g).baseᶜ)ᶜ

theorem spinTerminal_open (g:ℕ):IsOpen (spinTerminalSource g) ∧ IsOpen (spinTerminalTarget g):=by
  obtain ⟨m,n⟩:=spinTerminal_complement_compact g
  exact ⟨OnePoint.isOpen_compl_image_coe.mpr ⟨m.isClosed,m⟩,OnePoint.isOpen_compl_image_coe.mpr ⟨n.isClosed,n⟩⟩

theorem spinTerminalSource_finite (g:ℕ) (p:SpinAffineSheet (SpinOddBranchModel.standardReal g).S):
    (SpinOddBranchModel.standardReal g).incl p∈spinTerminalSource g ↔ p∈(spinTerminalChartFinite g).locus:=by
  change (OnePoint.some p)∉OnePoint.some '' _ ↔ _
  simp only [OnePoint.coe_injective.mem_set_image,mem_compl_iff,not_not]

theorem spinTerminalTarget_finite (g:ℕ) (z:ℂ):SpinRiemannSphere.finite z∈spinTerminalTarget g ↔
    z∈(spinTerminalChartFinite g).base:=by
  change (↑z:OnePoint ℂ)∉OnePoint.some '' _ ↔ _
  simp only [OnePoint.coe_injective.mem_set_image,mem_compl_iff,not_not]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinTerminal_open
