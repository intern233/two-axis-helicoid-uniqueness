import TwoAxisHelicoid.PaperRealBranchVerticalContraction

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Function
open scoped Topology BigOperators

def spinContractSheetHeight (S : Finset ℂ) (t : unitInterval) (q : SpinAffineSheet S) : ℂ :=
  q.val.2 * ∏ e∈S, spinContractRoot t (q.val.1-e)

theorem spinContractSheetHeight_sq (S : Finset ℂ) (realS : ∀ e∈S,e.im=0)
    (t : unitInterval) (q : SpinAffineSheet S) :
    (spinContractSheetHeight S t q)^2=spinBranchPolynomial S (spinContractBase t q.val.1) := by
  classical
  have root : q.val.2^2=spinBranchPolynomial S q.val.1 := q.property
  simp only [spinContractSheetHeight,mul_pow,← Finset.prod_pow,root,spinBranchPolynomial,←Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun e he=>(spinContractRoot_times_original t (q.val.1-e)).trans
    (spinContractBase_sub_real t q.val.1 e (realS _ he)))

theorem spinContractSheetHeight_le (S : Finset ℂ) (t : unitInterval) (q : SpinAffineSheet S) :
    ‖spinContractSheetHeight S t q‖≤‖q.val.2‖ := by
  rw [spinContractSheetHeight,norm_mul,Complex.norm_prod]
  exact mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun i _=>norm_nonneg _)
    (fun i _=>spinContractRoot_norm t _))

theorem spinContractSheetHeight_cont (S : Finset ℂ) :
    Continuous (fun (p : unitInterval × SpinAffineSheet S)=>spinContractSheetHeight S p.1 p.2) := by
  let x := fun (p : unitInterval × SpinAffineSheet S)=>p.2.val.1
  let y := fun (p : unitInterval × SpinAffineSheet S)=>p.2.val.2
  have cx : Continuous x := continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
  have cy : Continuous y := continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
  apply continuous_iff_continuousAt.mpr
  intro a
  by_cases branch : x a∈S
  · have z : y a=0 := by
      have h : y a^2=spinBranchPolynomial S (x a) := a.2.property
      by_contra nz
      exact (spinBranchPolynomial_ne_zero S _).mp (h ▸ pow_ne_zero 2 nz) branch
    have h : spinContractSheetHeight S a.1 a.2=0 := by
      change y a * _ = 0
      rw [z,zero_mul]
    change Tendsto (fun p:unitInterval × SpinAffineSheet S => spinContractSheetHeight S p.1 p.2) (𝓝 a) (𝓝 (spinContractSheetHeight S a.1 a.2))
    rw [h]
    have l := (cy.continuousAt (x:=a)).tendsto
    rw [z] at l
    apply Metric.tendsto_nhds.mpr
    intro ε εp
    filter_upwards [Metric.tendsto_nhds.mp l ε εp] with b hb
    rw [dist_zero_right] at hb ⊢
    exact (spinContractSheetHeight_le S b.1 b.2).trans_lt hb
  · classical
    have each (e : ℂ) (he:e∈S) : ContinuousAt (fun (p : unitInterval × SpinAffineSheet S)=>spinContractRoot p.1 (x p-e)) a := by
      have nz : x a-e≠0 := sub_ne_zero.mpr fun eq=>branch (eq.symm ▸ he)
      have cs : Continuous (fun p : unitInterval × SpinAffineSheet S => (p.1,x p-e)) :=
        continuous_fst.prodMk (cx.sub continuous_const)
      exact (spinContractRoot_cont_at a.1 nz).comp (f:=fun p=>(p.1,x p-e)) cs.continuousAt
    have prodC (T : Finset ℂ) (sub:T⊆S) : ContinuousAt (fun (p : unitInterval × SpinAffineSheet S)=>∏ e∈T,spinContractRoot p.1 (x p-e)) a := by
      induction T using Finset.induction_on with
      | empty => simpa only [Finset.prod_empty] using (continuousAt_const (x:=a) (y:=(1:ℂ)))
      | insert b T hb ih =>
        simp only [Finset.prod_insert hb]
        exact (each b (sub (Finset.mem_insert_self ..))).mul (ih (Finset.Subset.trans (Finset.subset_insert ..) sub))
    exact cy.continuousAt.mul (prodC S (Subset.rfl))

def spinContractAffine (S : Finset ℂ) (realS : ∀ e∈S,e.im=0) :
    C(unitInterval × SpinAffineSheet S,SpinAffineSheet S) := by
  let x := fun (p : unitInterval × SpinAffineSheet S)=>p.2.val.1
  have cx : Continuous x := continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
  exact ⟨fun p=>⟨(spinContractBase p.1 (x p),spinContractSheetHeight S p.1 p.2),
    spinContractSheetHeight_sq S realS p.1 p.2⟩,
    ((spinContractBase_cont.comp (continuous_fst.prodMk cx)).prodMk (spinContractSheetHeight_cont S)).subtype_mk _⟩

theorem spinContractAffine_eq_of_base_fixed (S : Finset ℂ) (rs : ∀ e∈S,e.im=0)
    (t : unitInterval) (q : SpinAffineSheet S) (fixed : spinContractBase t q.val.1=q.val.1) :
    spinContractAffine S rs (t,q)=q := by
  apply Subtype.ext
  apply Prod.ext fixed
  change q.val.2*(∏ e∈S,spinContractRoot t (q.val.1-e))=q.val.2
  by_cases hit : q.val.1∈S
  · have z : q.val.2=0 := by
      by_contra nz
      exact (spinBranchPolynomial_ne_zero S _).mp (q.property ▸ pow_ne_zero 2 nz) hit
    rw [z,zero_mul]
  · have whole : (∏ e∈S,spinContractRoot t (q.val.1-e))=1 := Finset.prod_eq_one (fun e he=>by
      have nz : q.val.1-e≠0 := sub_ne_zero.mpr (fun eq=>hit (eq.symm ▸ he))
      simp [spinContractRoot,spinContractBase_sub_real t _ e (rs e he),fixed,div_self nz,Complex.sqrt])
    rw [whole,mul_one]

/-- The identity is deformed into the true real-axis preimage while fixing
that subspace pointwise throughout the deformation. -/
theorem spinAffine_real_axis_retraction (S : Finset ℂ) (rs : ∀ e∈S,e.im=0) :
    ∃ H : C(unitInterval × SpinAffineSheet S,SpinAffineSheet S),
      (∀ q,H (1,q)=q) ∧ (∀ q,(H (0,q)).val.1.im=0) ∧
      ∀ t q,q.val.1.im=0 → H (t,q)=q := by
  refine ⟨spinContractAffine S rs,?_,?_,?_⟩
  · intro q
    apply spinContractAffine_eq_of_base_fixed
    apply Complex.ext <;> simp [spinContractBase]
  · intro q
    change (0:ℝ)*_ = 0
    exact zero_mul _
  · intro t q eq
    apply spinContractAffine_eq_of_base_fixed
    apply Complex.ext <;> simp [spinContractBase,eq]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinContractSheetHeight_cont
#print axioms TwoAxisHelicoid.Paper.spinAffine_real_axis_retraction
