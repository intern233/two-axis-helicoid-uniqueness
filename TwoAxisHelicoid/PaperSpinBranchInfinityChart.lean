import TwoAxisHelicoid.PaperBranchPolynomialGrowth

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter
open scoped Topology

def spinBranchReciprocal (S : Finset ℂ) (z : ℂ) : ℂ := ∏ e∈S,(1-e*z)

theorem spinBranchReciprocal_zero (S : Finset ℂ) : spinBranchReciprocal S 0=1 := by simp [spinBranchReciprocal]

theorem spinBranchReciprocal_analytic (S : Finset ℂ) (z : ℂ) : AnalyticAt ℂ (spinBranchReciprocal S) z := by
  unfold spinBranchReciprocal
  fun_prop

theorem spinBranchPolynomial_inverted (S : Finset ℂ) (w : ℂ) (nw : w≠0) :
    spinBranchPolynomial S (w^2)⁻¹=spinBranchReciprocal S (w^2)/w^(2*S.card) := by
  have each (a : ℂ) : (w^2)⁻¹-a=(1-a*w^2)/w^2 := by field_simp
  simp only [spinBranchPolynomial,each,Finset.prod_div_distrib,Finset.prod_const,spinBranchReciprocal,pow_mul]

def spinBranchInfinityUnit (S : Finset ℂ) (w : ℂ) := Complex.sqrt (spinBranchReciprocal S (w^2))

theorem spinBranchInfinityUnit_at_zero (S : Finset ℂ) : spinBranchInfinityUnit S 0=1 := by
  simp [spinBranchInfinityUnit,spinBranchReciprocal_zero]

theorem spinBranchInfinityUnit_regular (S : Finset ℂ) : AnalyticAt ℂ (spinBranchInfinityUnit S) 0 := by
  have slit : spinBranchReciprocal S ((0:ℂ)^2)∈Complex.slitPlane := by simp [spinBranchReciprocal_zero]
  have sq : AnalyticAt ℂ (fun w : ℂ=>w^2) 0 := by fun_prop
  have h := (spinBranchReciprocal_analytic S _).comp sq
  exact (Complex.differentiableOn_sqrt.analyticAt (Complex.isOpen_slitPlane.mem_nhds slit)).comp
    (f:=fun w : ℂ=>spinBranchReciprocal S (w^2)) h

def spinBranchInfinityParam (S : Finset ℂ) (g : ℕ) (w : ℂ) : ℂ × ℂ :=
  ((w^2)⁻¹,spinBranchInfinityUnit S w/w^(2*g+1))

theorem spinBranchInfinityParam_curve (S : Finset ℂ) (g : ℕ) (size : S.card=2*g+1) (w : ℂ) (nw : w≠0) :
    spinBranchInfinityParam S g w∈spinBranchAffineCurve S := by
  change (spinBranchInfinityUnit S w/w^(2*g+1))^2=spinBranchPolynomial S (w^2)⁻¹
  rw [spinBranchPolynomial_inverted S w nw,div_pow,spinBranchInfinityUnit,complex_sqrt_square,←pow_mul,size,Nat.mul_comm (2*g+1) 2]

theorem spinBranchInfinityParam_neg (S : Finset ℂ) (g : ℕ) (w : ℂ) :
    spinBranchInfinityParam S g (-w)=((spinBranchInfinityParam S g w).1,-(spinBranchInfinityParam S g w).2) := by
  apply Prod.ext
  · simp [spinBranchInfinityParam]
  · simp [spinBranchInfinityParam,spinBranchInfinityUnit,Odd.neg_pow ⟨g,rfl⟩,div_neg]

/-- Scalar coefficient of a section of the branch divisor at infinity. The
clearing equation also expresses a required zero when the coefficient of
the point at infinity in the divisor is negative. -/
def SpinBranchInfinitySection (S D : Finset ℂ) (g : ℕ) (s : ℂ→ℂ→ℂ) : Prop :=
  ∃ h : ℂ→ℂ,AnalyticAt ℂ h 0 ∧ ∀ᶠ w in 𝓝[≠] (0:ℂ),
    s (spinBranchInfinityParam S g w).1 (spinBranchInfinityParam S g w).2*w^g =
      w^(D.card+1)*h w

theorem spinBranchInfinityParam_surrounds :
    Tendsto (fun z : ℂ=>Complex.sqrt z⁻¹) (cocompact ℂ) (𝓝[≠] (0:ℂ)) := by
  have near : Tendsto Complex.sqrt (𝓝[≠] (0:ℂ)) (𝓝[≠] (0:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have h : Tendsto Complex.sqrt (𝓝[≠] (0:ℂ)) (𝓝 (Complex.sqrt 0)) :=
        (Complex.continuousAt_sqrt (Or.inl (by simp))).tendsto.mono_left nhdsWithin_le_nhds
      simpa only [Complex.sqrt_zero] using h
    · filter_upwards [self_mem_nhdsWithin] with z nz
      change Complex.sqrt z≠0
      intro bad
      exact nz (by simpa [bad] using (complex_sqrt_square z).symm)
  exact near.comp spinBranch_inv_at_infinity

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinBranchInfinityParam_curve
#print axioms TwoAxisHelicoid.Paper.spinBranchInfinityParam_surrounds

