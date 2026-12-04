import TwoAxisHelicoid.PaperSpinBranchDoubleCover

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter
open scoped Topology

/-- Deck-even scalar and deck-odd scalar with its finite simple poles
cleared, evaluated using either square root of the base polynomial. -/
def spinBranchTraceEven (S : Finset ℂ) (s : ℂ→ℂ→ℂ) (z : ℂ) : ℂ :=
  let y := Complex.sqrt (spinBranchPolynomial S z)
  (s z y+s z (-y))/2

def spinBranchTraceOdd (S D : Finset ℂ) (s : ℂ→ℂ→ℂ) (z : ℂ) : ℂ :=
  let y := Complex.sqrt (spinBranchPolynomial S z)
  (s z y-s z (-y))*spinBranchPolynomial D z/(2*y)

theorem spinBranchTraces_on_sheet {S : Finset ℂ} (D : Finset ℂ) (s : ℂ→ℂ→ℂ) (x y : ℂ)
    (curve : (x,y)∈spinBranchAffineCurve S) :
    spinBranchTraceEven S s x=(s x y+s x (-y))/2 ∧
    spinBranchTraceOdd S D s x=(s x y-s x (-y))*spinBranchPolynomial D x/(2*y) := by
  have sq : y^2=(Complex.sqrt (spinBranchPolynomial S x))^2 := curve.trans (complex_sqrt_square _).symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with eq|eq <;> subst y
  · exact ⟨rfl,rfl⟩
  · simp only [spinBranchTraceEven,spinBranchTraceOdd,neg_neg,mul_neg,div_neg]
    constructor
    · rw [add_comm]
    · rw [←neg_div,←neg_mul,neg_sub]

theorem spinBranchTraces_regular {S D : Finset ℂ} {s : ℂ→ℂ→ℂ} (sec : SpinBranchFiniteSection S D s)
    (x : ℂ) (hx : x∉S) : AnalyticAt ℂ (spinBranchTraceEven S s) x ∧ AnalyticAt ℂ (spinBranchTraceOdd S D s) x := by
  let y := Complex.sqrt (spinBranchPolynomial S x)
  let u := spinBranchLocalSquareRoot S x y
  have sy : y^2=spinBranchPolynomial S x := complex_sqrt_square _
  have sn : (-y)^2=spinBranchPolynomial S x := by simpa using sy
  have h₁ := sec.1 x hx y sy
  have h₂ := sec.1 x hx (-y) sn
  have negative z : spinBranchLocalSquareRoot S x (-y) z= -u z := neg_mul _ _
  have two : AnalyticAt ℂ (fun z=>s z (-u z)) x := h₂.congr (Eventually.of_forall fun z=>congrArg (s z) (negative z))
  have one : AnalyticAt ℂ (fun z=>s z (u z)) x := h₁
  have hu : AnalyticAt ℂ u x := spinBranchLocalSquareRoot_analytic hx
  have ny : y≠0 := by
    intro eq
    apply (spinBranchPolynomial_ne_zero S x).mpr hx
    rw [←sy,eq]
    norm_num
  have nu : u x≠0 := (spinBranchLocalSquareRoot_point hx).trans_ne ny
  have outputs z := spinBranchTraces_on_sheet D s z (u z) (spinBranchLocalSquareRoot_square hx sy z)
  refine ⟨((one.add two).div_const).congr (Eventually.of_forall fun z=>(outputs z).1.symm),?_⟩
  exact (((one.sub two).mul (spinBranchPolynomial_analytic D x)).div (analyticAt_const.mul hu) (mul_ne_zero (by norm_num) nu)).congr
    (Eventually.of_forall fun z=>(outputs z).2.symm)

/-- At a branch point, the quotient of the odd part of any analytic
numerator by the actual local parameter has a finite limit. -/
theorem spinBranch_odd_difference_quotient {h : ℂ→ℂ} (hh : AnalyticAt ℂ h 0) :
    ∃ c : ℂ,Tendsto (fun w=>(h w-h (-w))/w) (𝓝[≠] (0:ℂ)) (𝓝 c) := by
  let k := fun w : ℂ=>h w-h (-w)
  have zero : k 0=0 := by simp [k]
  have neg : AnalyticAt ℂ (fun w : ℂ=>h (-w)) 0 := by
    have atneg : AnalyticAt ℂ h (-(0:ℂ)) := by simpa using hh
    exact atneg.comp (f:=fun w : ℂ=> -w) analyticAt_id.neg
  have deriv : DifferentiableAt ℂ k 0 := (hh.sub neg).differentiableAt
  refine ⟨_,deriv.hasDerivAt.tendsto_slope.congr' (Eventually.of_forall fun w=>?_)⟩
  rw [slope_def_field,zero,sub_zero,sub_zero]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinBranchTraces_on_sheet
#print axioms TwoAxisHelicoid.Paper.spinBranchTraces_regular
#print axioms TwoAxisHelicoid.Paper.spinBranch_odd_difference_quotient

