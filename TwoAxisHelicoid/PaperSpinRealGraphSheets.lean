import TwoAxisHelicoid.PaperSpinRealAxisHomology

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function
open scoped Topology BigOperators

/-- A space covered by two sections over the real axis, meeting exactly over the displayed finite set. -/
structure SpinTwoRealLines (X : Type) [TopologicalSpace X] where
  projection : C(X,ℝ)
  sheet : Bool → C(ℝ,X)
  projects : ∀ i t,projection (sheet i t)=t
  covers : ∀ x,∃ i,sheet i (projection x)=x
  vertices : Finset ℝ
  meets : ∀ t,sheet false t=sheet true t ↔ t∈vertices

def spinRootRealPolynomial (y:ℝ) : ℂ := (Real.sqrt y:ℂ)+Complex.I*(Real.sqrt (-y):ℂ)

theorem spinRootRealPolynomial_sq (y:ℝ) : (spinRootRealPolynomial y)^2=(y:ℂ) := by
  by_cases h : 0≤y
  · simp [spinRootRealPolynomial,Real.sqrt_eq_zero_of_nonpos (neg_nonpos.mpr h),←Complex.ofReal_pow,Real.sq_sqrt h]
  · have hn : 0≤-y:=by linarith
    simp [spinRootRealPolynomial,Real.sqrt_eq_zero_of_nonpos (le_of_not_ge h),mul_pow,Complex.I_sq,←Complex.ofReal_pow,Real.sq_sqrt hn]

theorem spinRootRealPolynomial_cont : Continuous spinRootRealPolynomial := by unfold spinRootRealPolynomial;fun_prop

variable {S:Finset ℂ} (rs:∀ e∈S,e.im=0)
def spinRealBranchProduct (S:Finset ℂ) (t:ℝ) : ℝ := ∏ e∈S,(t-e.re)

include rs in
theorem spinBranchPolynomial_at_real (t:ℝ) :
    spinBranchPolynomial S t=(spinRealBranchProduct S t:ℂ) := by
  classical
  simp only [spinBranchPolynomial,spinRealBranchProduct,Complex.ofReal_prod]
  apply Finset.prod_congr rfl
  intro e he
  rw [Complex.ofReal_sub,show (e.re:ℂ)=e from Complex.ext rfl (by simpa using (rs e he).symm)]

def spinRealBranchHeight (S:Finset ℂ) (i:Bool) (t:ℝ) : ℂ :=
  if i then -(spinRootRealPolynomial (spinRealBranchProduct S t)) else spinRootRealPolynomial (spinRealBranchProduct S t)

include rs in
theorem spinRealBranchHeight_sq (i:Bool) (t:ℝ) : (spinRealBranchHeight S i t)^2=spinBranchPolynomial S t := by
  cases i <;> simp [spinRealBranchHeight,spinRootRealPolynomial_sq,spinBranchPolynomial_at_real rs]

def spinRealBranchSection (i:Bool) : C(ℝ,SpinRealBranchGraph S) where
  toFun t:=⟨⟨((t:ℂ),spinRealBranchHeight S i t),spinRealBranchHeight_sq rs i t⟩,Complex.ofReal_im _⟩
  continuous_toFun:=by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply Continuous.prodMk Complex.continuous_ofReal
    have cp : Continuous (spinRealBranchProduct S) := by unfold spinRealBranchProduct;fun_prop
    cases i
    · exact spinRootRealPolynomial_cont.comp cp
    · exact (spinRootRealPolynomial_cont.comp cp).neg

def spinRealBranchLines : SpinTwoRealLines (SpinRealBranchGraph S) where
  projection:=⟨fun q=>q.val.val.1.re,Complex.continuous_re.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val))⟩
  sheet:=spinRealBranchSection rs
  projects:=fun _ _=>rfl
  covers:=by
    intro q
    have x : (q.val.val.1.re:ℂ)=q.val.val.1:=Complex.ext rfl (by simpa using q.property.symm)
    have sq : (spinRootRealPolynomial (spinRealBranchProduct S q.val.val.1.re))^2=q.val.val.2^2 := by
      rw [spinRootRealPolynomial_sq,←spinBranchPolynomial_at_real rs,x,q.val.property]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with eq|eq
    · exact ⟨false,Subtype.ext (Subtype.ext (Prod.ext x eq))⟩
    · exact ⟨true,Subtype.ext (Subtype.ext (Prod.ext x (neg_eq_iff_eq_neg.mpr eq)))⟩
  vertices:=S.image Complex.re
  meets:=by
    classical
    intro t
    have equal : spinRealBranchSection rs false t=spinRealBranchSection rs true t ↔ spinBranchPolynomial S t=0 := by
      constructor
      · intro h
        have z:=congrArg (fun q:SpinRealBranchGraph S=>q.val.val.2) h
        change spinRootRealPolynomial _ = -spinRootRealPolynomial _ at z
        have zz : spinRootRealPolynomial (spinRealBranchProduct S t)=0 := by linear_combination (norm:=ring_nf) z/2
        rw [spinBranchPolynomial_at_real rs,←spinRootRealPolynomial_sq,zz,zero_pow (by norm_num)]
      · intro h
        have z : spinRootRealPolynomial (spinRealBranchProduct S t)=0 :=
          not_ne_iff.mp (fun nz=>pow_ne_zero 2 nz (show (spinRootRealPolynomial (spinRealBranchProduct S t))^2=0 by rw [spinRootRealPolynomial_sq,←spinBranchPolynomial_at_real rs,h]))
        exact Subtype.ext (Subtype.ext (Prod.ext rfl (by change spinRootRealPolynomial _ = -spinRootRealPolynomial _; rw [z,neg_zero])))
    rw [equal,←not_ne_iff,spinBranchPolynomial_ne_zero,not_not]
    constructor
    · intro ht
      exact Finset.mem_image.mpr ⟨(t:ℂ),ht,rfl⟩
    · intro ht
      obtain ⟨e,he,re⟩:=Finset.mem_image.mp ht
      rwa [←re,show (e.re:ℂ)=e from Complex.ext rfl (by simpa using (rs e he).symm)]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinRealBranchLines
