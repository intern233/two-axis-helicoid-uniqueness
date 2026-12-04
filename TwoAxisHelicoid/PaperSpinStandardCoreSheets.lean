import TwoAxisHelicoid.PaperSpinStandardBranchBaseDomain
import TwoAxisHelicoid.PaperSpinAffinePieceParameters
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Complex Metric
open scoped Topology ContDiff Manifold
local notation "Cp" => 𝓘(ℂ,ℂ)

def spinChosenCoreRoot (g:ℕ) (sign:Bool) (x:ℂ):ℂ:=
  if sign then spinCoreUnit g (Finset.range g) x else -spinCoreUnit g (Finset.range g) x

theorem spinChosenCoreRoot_good (g:ℕ) (sign:Bool) {z:ℂ} (hz:z∈spinCoreExterior g (Finset.range g)):
    AnalyticAt ℂ (spinChosenCoreRoot g sign) z ∧ spinChosenCoreRoot g sign z≠0 ∧
      spinChosenCoreRoot g sign z^2=spinBranchPolynomial (SpinOddBranchModel.standardReal g).S z:=by
  obtain ⟨h,n,_⟩:=spinCoreUnit_good g _ hz
  have sq:=spinCoreUnit_entire_polynomial g hz
  cases sign
  · exact ⟨h.neg,neg_ne_zero.mpr n,(neg_sq _).trans sq⟩
  · exact ⟨h,n,sq⟩

def spinCoreSheet (g:ℕ) (sign:Bool):(SpinOddBranchModel.standardReal g).AffinePiece:=by
  let B:=SpinOddBranchModel.standardReal g
  let U:=spinCoreExterior g (Finset.range g)
  let f:=spinChosenCoreRoot g sign
  let L:Set (SpinAffineSheet B.S):={p|p.val.1∈U ∧ p.val.2≠ -(f p.val.1)}
  have opened:IsOpen L:=by
    apply isOpen_iff_mem_nhds.mpr
    rintro p ⟨inU,ne⟩
    have cx:Continuous (fun s:SpinAffineSheet B.S=>s.val.1):=continuous_fst.comp continuous_subtype_val
    have cy:Continuous (fun s:SpinAffineSheet B.S=>s.val.2):=continuous_snd.comp continuous_subtype_val
    have cf:ContinuousAt (fun s:SpinAffineSheet B.S=>f s.val.1) p:=
      (spinChosenCoreRoot_good g sign inU).1.continuousAt.comp (f:=fun s:SpinAffineSheet B.S=>s.val.1) (cx.continuousAt (x:=p))
    filter_upwards [cx.continuousAt ((spinCoreExterior_open g _).mem_nhds inU),
      (cy.continuousAt.prodMk cf.neg).preimage_mem_nhds (isOpen_ne_fun continuous_fst continuous_snd |>.mem_nhds ne)] with z h m
    exact ⟨h,m⟩
  let param:=fun z=>(z,f z)
  have eqn (z) (h:z∈U):param z∈spinBranchAffineCurve B.S:=(spinChosenCoreRoot_good g sign h).2.2
  refine ⟨U,spinCoreExterior_open _ _,L,opened,param,Prod.fst,eqn,?_,fun _ h=>h.1,?_,fun _ _=>rfl,
    fun z h=>analyticAt_id.prod (spinChosenCoreRoot_good g sign h).1,fun _ _=>analyticAt_fst⟩
  · intro z h
    refine ⟨h,?_⟩
    change f z≠ -f z
    intro eq
    have nonzero:= (spinChosenCoreRoot_good g sign h).2.1
    apply nonzero
    change f z=0
    linear_combination eq/2
  · intro p hp
    refine Prod.ext rfl ?_
    have sq:p.val.2^2=f p.val.1^2:=p.property.trans (eqn p.val.1 hp.1).symm
    exact ((sq_eq_sq_iff_eq_or_eq_neg.mp sq).resolve_right hp.2).symm

theorem spin_standard_core_two_sheets (g:ℕ) (q:SpinAffineSheet (SpinOddBranchModel.standardReal g).S)
    (sub:q.val.1∈spinStandardCore g):
    ∃! sign:Bool,q∈(spinCoreSheet g sign).locus:=by
  have hz:=spinStandardCore_within_single_sheets sub
  let u:=spinCoreUnit g (Finset.range g) q.val.1
  have nu:u≠0:=(spinCoreUnit_good g _ hz).2.1
  have sign:q.val.2=u ∨ q.val.2= -u:=sq_eq_sq_iff_eq_or_eq_neg.mp (q.property.trans (spinCoreUnit_entire_polynomial g hz).symm)
  have oppos:u≠ -u:=by intro e;apply nu;linear_combination e/2
  rcases sign with pos|neg
  · refine ⟨true,⟨hz,pos ▸ oppos⟩,?_⟩
    intro s hs
    cases s
    · exact False.elim (hs.2 (by change q.val.2= -(-u);rw [neg_neg,pos]))
    · rfl
  · refine ⟨false,⟨hz,?_⟩,?_⟩
    · change q.val.2≠ -(-u)
      rw [neg,neg_neg];exact Ne.symm oppos
    · intro s hs
      cases s
      · rfl
      · exact False.elim (hs.2 neg)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinCoreSheet
#print axioms TwoAxisHelicoid.Paper.spin_standard_core_two_sheets
