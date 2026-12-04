import TwoAxisHelicoid.PaperSpinTerminalBranchCoordinates
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Complex
open scoped Topology ContDiff Manifold

def spinPairInfinityFactor (j:ℕ) (w:ℂ):ℂ:=
  (1-spinBranchPairCenter j*w^2)*Complex.sqrt (1-((w^2/2)/(1-spinBranchPairCenter j*w^2))^2)
def spinTerminalInfinityFactor (g:ℕ) (w:ℂ):ℂ:=∏j∈Finset.range g,spinPairInfinityFactor j w

theorem spinPairInfinityFactor_at_zero (j:ℕ):spinPairInfinityFactor j 0=1:=by simp [spinPairInfinityFactor]

theorem spinPairInfinityFactor_analytic (j:ℕ):AnalyticAt ℂ (spinPairInfinityFactor j) 0:=by
  let h:=fun w:ℂ=>1-spinBranchPairCenter j*w^2
  let v:=fun w:ℂ=>1-((w^2/2)/(h w))^2
  have h0:h 0=1:=by simp [h]
  have v0:v 0=1:=by simp [v]
  have hh:AnalyticAt ℂ h 0:=analyticAt_const.sub (analyticAt_const.mul (analyticAt_id.pow 2))
  have vv:AnalyticAt ℂ v 0:=analyticAt_const.sub ((((analyticAt_id.pow 2).div_const).div hh (h0 ▸ one_ne_zero)).pow _)
  have slit:v 0∈Complex.slitPlane:=v0 ▸ Complex.one_mem_slitPlane
  exact hh.mul ((Complex.differentiableOn_sqrt.analyticAt (Complex.isOpen_slitPlane.mem_nhds slit)).comp (f:=v) vv)

theorem spinPairInfinityFactor_identity (j:ℕ) {w:ℂ} (nz:w≠0):
    spinBranchPairRoot j (w^2)⁻¹=spinPairInfinityFactor j w/(w^2):=by
  let c:=spinBranchPairCenter j
  have x:(w^2)⁻¹-c=(1-c*w^2)/w^2:=by field_simp
  have val:(1/2:ℂ)/((w^2)⁻¹-c)=(w^2/2)/(1-c*w^2):=by
    rw [x,div_div_eq_mul_div];ring
  rw [spinBranchPairRoot,spinPairInfinityFactor]
  change ((w^2)⁻¹-c)*Complex.sqrt (1-((1/2:ℂ)/((w^2)⁻¹-c))^2)=_
  rw [val,x]
  ring

theorem spinTerminalInfinityFactor_standard (g:ℕ):
    AnalyticAt ℂ (spinTerminalInfinityFactor g) 0 ∧ spinTerminalInfinityFactor g 0=1:=by
  exact ⟨(Finset.range g).analyticAt_fun_prod (fun j _=>spinPairInfinityFactor_analytic j),
    by simp [spinTerminalInfinityFactor,spinPairInfinityFactor_at_zero]⟩

theorem spinTerminalInfinityFactor_identity (g:ℕ) {w:ℂ} (nz:w≠0):
    spinPairedUnit (Finset.range g) (w^2)⁻¹=spinTerminalInfinityFactor g w/w^(2*g):=by
  simp only [spinPairedUnit,spinPairInfinityFactor_identity _ nz,Finset.prod_div_distrib,Finset.prod_const,Finset.card_range,
    spinTerminalInfinityFactor,pow_mul]

def spinTerminalInfinityRead (g:ℕ) (w:ℂ):ℂ:=w*spinTerminalInfinityFactor g w/
  spinBranchInfinityUnit (SpinOddBranchModel.standardReal g).S w

theorem spinTerminalInfinityRead_normalized (g:ℕ):
    AnalyticAt ℂ (spinTerminalInfinityRead g) 0 ∧ spinTerminalInfinityRead g 0=0 ∧
      deriv (spinTerminalInfinityRead g) 0=1:=by
  let B:=SpinOddBranchModel.standardReal g
  let q:=fun w=>spinTerminalInfinityFactor g w/spinBranchInfinityUnit B.S w
  have norm:=spinTerminalInfinityFactor_standard g
  have z:q 0=1:=by simp [q,B,norm.2,spinBranchInfinityUnit_at_zero]
  have cq:AnalyticAt ℂ q 0:=norm.1.div (spinBranchInfinityUnit_regular _) (by rw [spinBranchInfinityUnit_at_zero];exact one_ne_zero)
  have alg:spinTerminalInfinityRead g=(fun w=>w*q w):=by funext w;dsimp [spinTerminalInfinityRead,q,B];ring
  rw [alg]
  refine ⟨analyticAt_id.mul cq,by simp,?_⟩
  have hd:=((hasDerivAt_id' (0:ℂ)).mul cq.differentiableAt.hasDerivAt).deriv
  change deriv ((fun x:ℂ=>x)*q) 0=1
  simpa [z] using hd

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinTerminalInfinityFactor_identity
#print axioms TwoAxisHelicoid.Paper.spinTerminalInfinityRead_normalized
