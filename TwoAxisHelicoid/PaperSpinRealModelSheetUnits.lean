import TwoAxisHelicoid.PaperSpinRealBranchPairRoots
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Complex
open scoped Topology ContDiff Manifold BigOperators

def spinTerminalRoot (g:ℕ) (z:ℂ):ℂ:=I*Complex.sqrt (2*(g:ℂ)-z)
def spinPairedUnit (J:Finset ℕ) (z:ℂ):ℂ:=∏ j∈J,spinBranchPairRoot j z
def spinCoreUnit (g:ℕ) (J:Finset ℕ) (z:ℂ):ℂ:=spinTerminalRoot g z*spinPairedUnit J z
def spinPairedExterior (J:Finset ℕ):Set ℂ:={z | ∀j∈J,1/2<‖z-spinBranchPairCenter j‖}
def spinCoreExterior (g:ℕ) (J:Finset ℕ):Set ℂ:={z | z.re<2*(g:ℝ)}∩spinPairedExterior J

theorem spin_terminal_root_good {g:ℕ} {z:ℂ} (h:z.re<2*(g:ℝ)):
    AnalyticAt ℂ (spinTerminalRoot g) z ∧ spinTerminalRoot g z≠0 ∧
    (spinTerminalRoot g z)^2=z-2*(g:ℂ):=by
  have re:0<(2*(g:ℂ)-z).re:=by simp [Complex.mul_re];linarith
  have slit:2*(g:ℂ)-z∈Complex.slitPlane:=Or.inl re
  have inside:AnalyticAt ℂ (fun t:ℂ=>2*(g:ℂ)-t) z:=analyticAt_const.sub analyticAt_id
  have root:AnalyticAt ℂ (fun t:ℂ=>Complex.sqrt (2*(g:ℂ)-t)) z:=
    (Complex.differentiableOn_sqrt.analyticAt (Complex.isOpen_slitPlane.mem_nhds slit)).comp (f:=fun t:ℂ=>2*(g:ℂ)-t) inside
  have sq:(spinTerminalRoot g z)^2=z-2*(g:ℂ):=by rw [spinTerminalRoot,mul_pow,Complex.I_sq,complex_sqrt_square];ring
  refine ⟨analyticAt_const.mul root,?_,sq⟩
  intro eq
  rw [eq,zero_pow (by decide)] at sq
  have zero:z=2*(g:ℂ):=sub_eq_zero.mp sq.symm
  rw [zero] at re
  simp at re

theorem spinPairedExterior_open (J:Finset ℕ):IsOpen (spinPairedExterior J):=by
  have eq:spinPairedExterior J=⋂ j∈J, {z:ℂ | 1/2<‖z-spinBranchPairCenter j‖}:=by ext;simp [spinPairedExterior]
  rw [eq]
  exact isOpen_biInter_finset (fun j _=>isOpen_lt continuous_const ((continuous_id.sub continuous_const).norm))

theorem spinCoreExterior_open (g:ℕ) (J:Finset ℕ):IsOpen (spinCoreExterior g J):=
  (isOpen_lt Complex.continuous_re continuous_const).inter (spinPairedExterior_open J)

theorem spinPairedUnit_good (J:Finset ℕ) {z:ℂ} (h:z∈spinPairedExterior J):
    AnalyticAt ℂ (spinPairedUnit J) z ∧ spinPairedUnit J z≠0 ∧
      (spinPairedUnit J z)^2=∏j∈J,spinBranchPairPolynomial j z:=by
  have each j (jJ:j∈J):=spinBranchPairRoot_good (h j jJ)
  refine ⟨J.analyticAt_fun_prod (fun j hj=>(each j hj).1),Finset.prod_ne_zero_iff.mpr (fun j hj=>(each j hj).2.1),?_⟩
  rw [spinPairedUnit,←Finset.prod_pow]
  exact Finset.prod_congr rfl (fun j hj=>(each j hj).2.2)

theorem spinCoreUnit_good (g:ℕ) (J:Finset ℕ) {z:ℂ} (h:z∈spinCoreExterior g J):
    AnalyticAt ℂ (spinCoreUnit g J) z ∧ spinCoreUnit g J z≠0 ∧
      (spinCoreUnit g J z)^2=(z-2*(g:ℂ))*(∏j∈J,spinBranchPairPolynomial j z):=by
  obtain ⟨a,na,sa⟩:=spin_terminal_root_good h.1
  obtain ⟨b,nb,sb⟩:=spinPairedUnit_good J h.2
  exact ⟨a.mul b,mul_ne_zero na nb,(mul_pow _ _ _).trans (congrArg₂ (·*·) sa sb)⟩

theorem spinCoreUnit_entire_polynomial (g:ℕ) {z:ℂ} (hz:z∈spinCoreExterior g (Finset.range g)):
    (spinCoreUnit g (Finset.range g) z)^2=spinBranchPolynomial (SpinOddBranchModel.standardReal g).S z:=
  (spinCoreUnit_good g _ hz).2.2.trans (spin_standard_polynomial_paired g z).symm

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinCoreUnit_entire_polynomial
#print axioms TwoAxisHelicoid.Paper.spinPairedUnit_good
