import TwoAxisHelicoid.PaperSpinBranchInfinityGrowth

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Function Module
open scoped Topology

/-- Meromorphic branch-divisor sections, with orders in the genuine curve
coordinates at every finite branch and infinity, are exactly low-degree
polynomials pulled back from the base. -/
theorem spinBranchSection_polynomial {S D : Finset ℂ} (sub : D⊆S) (g : ℕ)
    (size : S.card=2*g+1) (small : D.card≤g) (s : ℂ→ℂ→ℂ)
    (finite : SpinBranchFiniteSection S D s) (infty : SpinBranchInfinitySection S D g s) :
    ∃ v : Fin ((g+1-D.card)/2)→ℂ,∀ x∉S,∀ y,(x,y)∈spinBranchAffineCurve S → s x y=spinPolePolynomial _ v x := by
  let N := (g+1-D.card)/2
  obtain ⟨a,b,ha,hb,read,write⟩ := spinBranchSection_entire_traces sub finite
  obtain ⟨al,bl⟩ := spinBranchTraces_at_infinity size small infty
  have off : ∀ᶠ x in cocompact ℂ,x∉S := S.finite_toSet.isCompact.compl_mem_cocompact
  have growth : Tendsto (fun z=>a z/z^N) (cocompact ℂ) (𝓝 0) := al.congr' (off.mono fun x hx=>congrArg (·/x^N) (read x hx).1.symm)
  have vanish : Tendsto b (cocompact ℂ) (𝓝 0) := bl.congr' (off.mono fun x hx=>(read x hx).2.symm)
  have b0 := (show Differentiable ℂ b from fun x=>(hb x).differentiableAt).eq_const_of_tendsto_cocompact vanish
  have aPoly := spinEntire_strict_polynomial_growth N a ha growth
  refine ⟨fun i=>spinTaylorCoefficient a i.val,?_⟩
  intro x hx y hy
  rw [write x hx y hy,b0]
  simp only [Function.const_apply,mul_zero,zero_div,add_zero]
  exact congrFun aPoly x

theorem spinBranchPolynomial_section {S D : Finset ℂ} (g : ℕ) (v : Fin ((g+1-D.card)/2)→ℂ) :
    SpinBranchFiniteSection S D (fun z _=>spinPolePolynomial _ v z) ∧
      SpinBranchInfinitySection S D g (fun z _=>spinPolePolynomial _ v z) := by
  classical
  let N := (g+1-D.card)/2
  let f := spinPolePolynomial N v
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro z _ y _
    exact spinPolePolynomial_analytic N v z
  · intro e he
    let k := fun w : ℂ=>f (e+w^2)
    have hol : AnalyticAt ℂ k 0 := (spinPolePolynomial_analytic N v _).comp (f:=fun w : ℂ=>e+w^2) (by fun_prop)
    by_cases pole : e∈D
    · refine ⟨fun w=>k w*w,hol.mul analyticAt_id,?_⟩
      filter_upwards [self_mem_nhdsWithin] with w nw
      change k w=(if e∈D then k w*w/w else k w*w)
      rw [ite_eq_left pole,mul_div_cancel_right₀ _ nw]
    · exact ⟨k,hol,Eventually.of_forall fun w=>(ite_eq_right pole).symm⟩
  · let k := fun w : ℂ=>∑ j : Fin N,v j*w^(g-(D.card+1+2*j.val))
    refine ⟨k,?_,?_⟩
    · dsimp [k]
      fun_prop
    · filter_upwards [self_mem_nhdsWithin] with w nz
      have nw : w≠0 := nz
      change (∑ j : Fin N,v j*((w^2)⁻¹)^j.val)*w^g = w^(D.card+1)*∑ j : Fin N,v j*w^(g-(D.card+1+2*j.val))
      rw [Finset.sum_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      have exp : D.card+1+2*j.val + (g-(D.card+1+2*j.val))=g := by
        have hj := j.isLt
        change j.val<(g+1-D.card)/2 at hj
        omega
      have factors : w^g=w^(D.card+1)*w^(2*j.val)*w^(g-(D.card+1+2*j.val)) := by
        rw [←pow_add,←pow_add,exp]
      rw [inv_pow,←pow_mul,factors]
      field_simp

/-- Unramified affine locus, dense in the compact odd-degree double cover.
Storing only these values avoids arbitrary unconstrained values assigned
at the poles by a scalar representative. -/
def spinRegularBranchLocus (S : Finset ℂ) := {q : ℂ × ℂ // q.1∉S ∧ q∈spinBranchAffineCurve S}

def spinBranchPolynomialEvaluation (S : Finset ℂ) (N : ℕ) : (Fin N→ℂ) →ₗ[ℂ] (spinRegularBranchLocus S→ℂ) where
  toFun v q := spinPolePolynomial N v q.val.1
  map_add' := by intro a b; funext q; simp [spinPolePolynomial,add_mul,Finset.sum_add_distrib]
  map_smul' := by intro c a; funext q; simp [spinPolePolynomial,Finset.mul_sum,mul_assoc]

theorem spinBranchPolynomialEvaluation_injective (S : Finset ℂ) (N : ℕ) : Injective (spinBranchPolynomialEvaluation S N) := by
  intro a b eq
  have off (z : ℂ) (hz : z∉S) : spinPolePolynomial N a z=spinPolePolynomial N b z :=
    congrFun eq ⟨(z,Complex.sqrt (spinBranchPolynomial S z)),hz,complex_sqrt_square _⟩
  have all : spinPolePolynomial N a = spinPolePolynomial N b := by
    funext z
    apply tendsto_nhds_unique_of_eventuallyEq ((spinPolePolynomial_analytic N a z).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:={z}ᶜ)))
      ((spinPolePolynomial_analytic N b z).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    have openSet := (S.erase z).finite_toSet.isClosed.isOpen_compl.mem_nhds (show z∉S.erase z from Finset.notMem_erase _ _)
    filter_upwards [mem_nhdsWithin_of_mem_nhds openSet,self_mem_nhdsWithin] with w outside nz
    exact off w (fun h=>outside (Finset.mem_erase.mpr ⟨nz,h⟩))
  funext i
  have c := congrArg (fun f=>spinTaylorCoefficient f i.val) all
  simpa only [spinPolePolynomial_coeff,dite_eq_left i.isLt] using c

/-- The subspace of all restrictions admitting precisely the geometric
finite-branch and infinity orders. Finite dimension is a conclusion. -/
def spinBranchDivisorSections (S D : Finset ℂ) (g : ℕ) (sub : D⊆S) (size : S.card=2*g+1) (small : D.card≤g) :
    Submodule ℂ (spinRegularBranchLocus S→ℂ) := by
  let J := spinBranchPolynomialEvaluation S ((g+1-D.card)/2)
  let geometric := {f : spinRegularBranchLocus S→ℂ | ∃ s : ℂ→ℂ→ℂ,SpinBranchFiniteSection S D s ∧ SpinBranchInfinitySection S D g s ∧
    ∀ x : spinRegularBranchLocus S,f x=s x.val.1 x.val.2}
  apply (LinearMap.range J).copy geometric
  ext f
  constructor
  · rintro ⟨s,h,k,e⟩
    obtain ⟨a,eq⟩ := spinBranchSection_polynomial sub g size small s h k
    exact ⟨a,funext fun x=>(eq x.val.1 x.property.1 x.val.2 x.property.2).symm.trans (e x).symm⟩
  · rintro ⟨a,rfl⟩
    exact ⟨fun z _=>spinPolePolynomial _ a z,(spinBranchPolynomial_section g a).1,(spinBranchPolynomial_section g a).2,fun _=>rfl⟩

theorem spinBranchDivisorSections_exact_dimension (S D : Finset ℂ) (g : ℕ) (sub : D⊆S)
    (size : S.card=2*g+1) (small : D.card≤g) :
    finrank ℂ (spinBranchDivisorSections S D g sub size small)=(g+1-D.card)/2 := by
  let N := (g+1-D.card)/2
  let J := spinBranchPolynomialEvaluation S N
  have eq : spinBranchDivisorSections S D g sub size small=LinearMap.range J := by unfold spinBranchDivisorSections; apply Submodule.copy_eq
  rw [eq,←(LinearEquiv.ofInjective J (spinBranchPolynomialEvaluation_injective S N)).finrank_eq]
  simp [N]

/-- Exact agreement between the normalized even-subset Gauss sum and the
parity of all meromorphic sections of the indicated branch divisor. -/
theorem spinBranchDivisorSections_normalized_gauss (S D : Finset ℂ) (g : ℕ) (sub : D⊆S)
    (size : S.card=2*g+1) (small : D.card≤g) :
    ∑ A∈S.powerset.filter (fun A=>Even A.card),spinBranchCharacter D A=
      (2:ℝ)^g*(-1:ℝ)^finrank ℂ (spinBranchDivisorSections S D g sub size small) := by
  rw [spinBranchDivisorSections_exact_dimension]
  exact spinBranchModel_normalized_gauss_sum S D g size sub small

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinBranchSection_polynomial
#print axioms TwoAxisHelicoid.Paper.spinBranchDivisorSections_exact_dimension
#print axioms TwoAxisHelicoid.Paper.spinBranchDivisorSections_normalized_gauss

