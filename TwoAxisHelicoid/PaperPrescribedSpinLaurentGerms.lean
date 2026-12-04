import TwoAxisHelicoid.PaperRegularSpinPoleCoordinates

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Module
open scoped Topology ContDiff

/-- The degree < n polynomial whose Taylor coefficients are the given list. -/
def spinPolePolynomial (n : ℕ) (a : Fin n → ℂ) (z : ℂ) : ℂ := ∑ i : Fin n,a i*z^i.val

theorem spinPolePolynomial_analytic (n : ℕ) (a : Fin n → ℂ) (w : ℂ) :
    AnalyticAt ℂ (spinPolePolynomial n a) w := by
  unfold spinPolePolynomial
  fun_prop

theorem spinPolePolynomial_coeff (n : ℕ) (a : Fin n → ℂ) (i : ℕ) :
    spinTaylorCoefficient (spinPolePolynomial n a) i = if hi : i<n then a ⟨i,hi⟩ else 0 := by
  classical
  have h (j : Fin n) : ContDiffAt ℂ i (fun z : ℂ=>a j * z^j.val) 0 := by fun_prop
  unfold spinTaylorCoefficient spinPolePolynomial
  rw [iteratedDeriv_fun_sum (fun j _=>h j)]
  simp only [iteratedDeriv_const_mul_field,iteratedDeriv_fun_pow_zero]
  by_cases hi : i<n
  · let j : Fin n := ⟨i,hi⟩
    rw [Finset.sum_eq_single j]
    · have nz : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
      simp [j,hi,nz]
    · intro k _ kn
      have ne : i ≠ k.val := fun eq=>kn (Fin.ext eq.symm)
      simp [ne]
    · simp
  · have out : ∀ k : Fin n,i ≠ k.val := fun k eq=>hi (eq ▸ k.isLt)
    simp [out,hi]

/-- Pole-cleared polynomial realizing any requested principal part. The dual
coordinate is by residue evaluation on the regular monomial basis. -/
def spinPrincipalNumerator (n : ℕ) (ell : Module.Dual ℂ (SpinJetSide n)) : ℂ → ℂ :=
  spinPolePolynomial n (fun i => ell ((Pi.basisFun ℂ (Fin n)) i.rev))

theorem spinPrincipalNumerator_split (n : ℕ) (ell : Module.Dual ℂ (SpinJetSide n)) :
    splitLaurentJet n (spinTaylorCoefficient (spinPrincipalNumerator n ell)) = (0,ell) := by
  classical
  apply Prod.ext
  · funext i
    change spinTaylorCoefficient (spinPolePolynomial n _) (n+i.val) = 0
    rw [spinPolePolynomial_coeff,dite_eq_right (by omega)]
  · apply (Pi.basisFun ℂ (Fin n)).ext
    intro i
    change (∑ k : Fin n,spinTaylorCoefficient (spinPolePolynomial n _) (n-1-k.val) * ((Pi.basisFun ℂ (Fin n)) i) k) = _
    simp only [Pi.basisFun_apply,Pi.single_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',
      Finset.mem_univ,ite_true]
    rw [spinPolePolynomial_coeff,dite_eq_left (by have := i.isLt; omega)]
    congr 2
    apply Fin.ext
    rw [Fin.val_rev]
    change n - (n-1-i.val+1) = i.val
    have := i.isLt
    omega

/-- A prescribed Laurent polynomial against a regular spinor has residue exactly
the indicated linear functional on its actual normalized Taylor coefficients. -/
theorem spinPrincipalNumerator_times_regular_residue (n : ℕ) (pos : 0<n)
    (ell : Module.Dual ℂ (SpinJetSide n)) (g : ℂ → ℂ) (hg : AnalyticAt ℂ g 0) :
    HasPunctureResidue (fun z=>(spinPrincipalNumerator n ell z/z^n)*g z)
      (ell (fun i : Fin n=>spinTaylorCoefficient g i.val)) := by
  let a := spinPrincipalNumerator n ell
  let b (z : ℂ) := z^n*g z
  have ha : AnalyticAt ℂ a 0 := spinPolePolynomial_analytic n _ 0
  have hb : AnalyticAt ℂ b 0 := (analyticAt_id.pow n).mul hg
  have res := product_germ_splitLaurentJet_residue n pos a b ha hb
  change HasPunctureResidue _ ((splitLaurentJet n (spinTaylorCoefficient (spinPrincipalNumerator n ell))).2 _ +
    (splitLaurentJet n (spinTaylorCoefficient b)).2 (splitLaurentJet n (spinTaylorCoefficient (spinPrincipalNumerator n ell))).1) at res
  have reg : (splitLaurentJet n (spinTaylorCoefficient b)).1 = fun i : Fin n=> spinTaylorCoefficient g i.val :=
    funext fun i=>spinTaylorCoefficient_mul_power g hg n i.val
  rw [spinPrincipalNumerator_split,reg] at res
  simp only [map_zero,add_zero] at res
  apply res.congr
  filter_upwards [self_mem_nhdsWithin] with z zn
  change (a z/z^n)*(z^n*g z/z^n) = (a z/z^n)*g z
  rw [mul_div_cancel_left₀ _ (pow_ne_zero n zn)]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinPolePolynomial_coeff
#print axioms TwoAxisHelicoid.Paper.spinPrincipalNumerator_split
#print axioms TwoAxisHelicoid.Paper.spinPrincipalNumerator_times_regular_residue
