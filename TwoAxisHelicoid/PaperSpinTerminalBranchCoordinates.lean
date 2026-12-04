import TwoAxisHelicoid.PaperSpinStandardBranchBaseDomain
import TwoAxisHelicoid.PaperSpinAffinePieceParameters
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Complex Metric
open scoped Topology ContDiff Manifold
local notation "Cp" => 𝓘(ℂ,ℂ)
def spinTerminalBase (g:ℕ) (v:ℂ):ℂ:=v^2+2*(g:ℂ)

theorem spinPairedTerminal_equation {g:ℕ} {x:ℂ} (hx:x∈spinPairedExterior (Finset.range g)):
    (spinPairedUnit (Finset.range g) x)^2*(x-2*(g:ℂ))=spinBranchPolynomial (SpinOddBranchModel.standardReal g).S x:=by
  rw [(spinPairedUnit_good _ hx).2.2,spin_standard_polynomial_paired,mul_comm]

def spinTerminalChartFinite (g:ℕ):(SpinOddBranchModel.standardReal g).AffinePiece:=by
  let B:=SpinOddBranchModel.standardReal g
  let J:=Finset.range g
  let u:=spinPairedUnit J
  let X:=spinTerminalBase g
  let U:=spinPairedExterior J
  let A:=X ⁻¹' U
  let L:Set (SpinAffineSheet B.S):={p|p.val.1∈U}
  let param:=fun v=>(X v,u (X v)*v)
  let read:=fun (p:ℂ × ℂ)=>p.2/u p.1
  have hol (v:ℂ):AnalyticAt ℂ X v:=(analyticAt_id.pow 2).add analyticAt_const
  have eqn (v) (hv:v∈A):param v∈spinBranchAffineCurve B.S:=by
    change (u (X v)*v)^2=spinBranchPolynomial B.S (X v)
    rw [mul_pow,←spinPairedTerminal_equation hv]
    change u (X v)^2*v^2=u (X v)^2*(v^2+2*(g:ℂ)-2*(g:ℂ))
    ring
  have recover (p:SpinAffineSheet B.S) (h:p∈L):X (read p.val)=p.val.1:=by
    have nz:u p.val.1≠0:=(spinPairedUnit_good J h).2.1
    change (p.val.2/u p.val.1)^2+2*(g:ℂ)=p.val.1
    rw [div_pow,p.property,←spinPairedTerminal_equation h,mul_div_cancel_left₀ _ (pow_ne_zero 2 nz)]
    ring
  have opU:=spinPairedExterior_open J
  refine ⟨A,opU.preimage (continuous_iff_continuousAt.mpr fun v=>(hol v).continuousAt),L,
    opU.preimage (continuous_fst.comp continuous_subtype_val),param,read,eqn,(fun _ h=>h),?_,?_,?_,?_,?_⟩
  · intro p h
    change X (read p.val)∈U
    rw [recover p h];exact h
  · intro p h
    refine Prod.ext (recover p h) ?_
    change u (X (read p.val))*(p.val.2/u p.val.1)=p.val.2
    rw [recover p h]
    have nz:u p.val.1≠0:=(spinPairedUnit_good J h).2.1
    field_simp
  · intro v hv
    exact mul_div_cancel_left₀ _ (spinPairedUnit_good J hv).2.1
  · intro v hv
    exact (hol v).prod (((spinPairedUnit_good J hv).1.comp (hol v)).mul analyticAt_id)
  · intro p hp
    exact analyticAt_snd.div ((spinPairedUnit_good J hp).1.comp analyticAt_fst) (spinPairedUnit_good J hp).2.1

theorem spin_terminal_covers_exterior {g:ℕ} (q:SpinAffineSheet (SpinOddBranchModel.standardReal g).S)
    (out:q.val.1∉ball (spinStandardOuterCenter g) (spinStandardOuterRadius g)):q∈(spinTerminalChartFinite g).locus:=by
  intro j hj
  have no:q.val.1∉spinStandardPairDisk j:=fun h=>out (spinStandardPairInside (Finset.mem_range.mp hj) h)
  have big:3/4<‖q.val.1-spinBranchPairCenter j‖:=by rw [←dist_eq_norm];exact lt_of_not_ge no
  linarith

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinTerminalChartFinite
#print axioms TwoAxisHelicoid.Paper.spin_terminal_covers_exterior
