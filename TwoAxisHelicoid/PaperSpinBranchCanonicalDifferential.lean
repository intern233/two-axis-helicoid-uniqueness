import TwoAxisHelicoid.PaperSpinBranchCurveConnected

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Metric Set Filter Function
open scoped Topology

/-- Pullback coefficient of P_D(x) dx/y along a genuine local parametrization
of the finite or exterior affine sheet. -/
def spinCanonicalPullback (D : Finset ℂ) (f : ℂ → ℂ × ℂ) (w : ℂ) : ℂ :=
  spinBranchPolynomial D (f w).1 * deriv (fun z=>(f z).1) w / (f w).2

theorem spinCanonicalPullback_regular {S D : Finset ℂ} (sub : D⊆S)
    {x y : ℂ} (away : x∉S) (pt : (x,y)∈spinBranchAffineCurve S) :
    let f := fun z=>(z,spinBranchLocalSquareRoot S x y z)
    AnalyticAt ℂ (spinCanonicalPullback D f) x ∧ spinCanonicalPullback D f x≠0 := by
  have ys : y≠0 := by
    intro hy
    exact (spinBranchPolynomial_ne_zero S x).mpr away (by simpa [hy] using pt.symm)
  change AnalyticAt ℂ (fun w=>spinBranchPolynomial D w*deriv (fun z : ℂ=>z) w /
    spinBranchLocalSquareRoot S x y w) x ∧ _ ≠ 0
  simp only [deriv_id'',mul_one]
  refine ⟨(spinBranchPolynomial_analytic D x).div (spinBranchLocalSquareRoot_analytic away)
    (by rwa [spinBranchLocalSquareRoot_point away]),?_⟩
  simp [spinCanonicalPullback,spinBranchLocalSquareRoot_point away,ys,
    (spinBranchPolynomial_ne_zero D x).mpr (fun a=>away (sub a))]

def spinCanonicalRamifiedUnit (S D : Finset ℂ) (e w : ℂ) : ℂ :=
  2*spinBranchPolynomial (D.erase e) (e+w^2) / spinBranchRamificationUnit S e (e+w^2)

theorem spinCanonicalRamifiedUnit_at_branch (S D : Finset ℂ) (e : ℂ) :
    AnalyticAt ℂ (spinCanonicalRamifiedUnit S D e) 0 ∧ spinCanonicalRamifiedUnit S D e 0≠0 := by
  have coord : AnalyticAt ℂ (fun w : ℂ=>e+w^2) 0 := by fun_prop
  have unit := spinBranchRamificationUnit_properties S e
  have nz : spinBranchPolynomial (D.erase e) e≠0 := (spinBranchPolynomial_ne_zero _ _).mpr
    (Finset.notMem_erase _ _)
  refine ⟨(analyticAt_const.mul ((spinBranchPolynomial_analytic _ _).comp coord)).div
    (unit.1.comp_of_eq coord (by simp)) (by simpa using unit.2.1),?_⟩
  simp [spinCanonicalRamifiedUnit,nz,unit.2.1]

/-- The exact finite order is two at a selected branch point and zero
at each other branch point. -/
theorem spinCanonicalPullback_at_branch (S D : Finset ℂ) (e : ℂ) :
    ∀ᶠ w in 𝓝[≠] (0:ℂ), spinCanonicalPullback D (spinBranchRamificationParam S e) w =
      (if e∈D then w^2 else 1)*spinCanonicalRamifiedUnit S D e w := by
  have der (w : ℂ) : deriv (fun z : ℂ=>e+z^2) w=2*w := by
    convert (hasDerivAt_const w e |>.add (hasDerivAt_pow 2 w)).deriv using 1; simp
  have near : ContinuousAt (fun w : ℂ=>spinBranchRamificationUnit S e (e+w^2)) 0 := by
    apply ContinuousAt.comp (g:=spinBranchRamificationUnit S e) (f:=fun w : ℂ=>e+w^2)
    · simpa using (spinBranchRamificationUnit_properties S e).1.continuousAt
    · fun_prop
  have unit := spinBranchRamificationUnit_properties S e
  have nz : ∀ᶠ w in 𝓝 (0:ℂ),spinBranchRamificationUnit S e (e+w^2)≠0 := by
    exact near.eventually_ne (by simpa using unit.2.1)
  filter_upwards [self_mem_nhdsWithin,nz.filter_mono nhdsWithin_le_nhds] with w nw uw
  change w≠0 at nw
  change spinBranchPolynomial D (e+w^2)*deriv (fun z : ℂ=>e+z^2) w /
    (w*spinBranchRamificationUnit S e (e+w^2))=_
  rw [der,spinCanonicalRamifiedUnit]
  by_cases he : e∈D
  · rw [ite_eq_left he,spinBranchPolynomial_factor D he,add_sub_cancel_left]
    field_simp
  · rw [ite_eq_right he,Finset.erase_eq_of_notMem he]
    field_simp

def spinCanonicalInfinityUnit (S D : Finset ℂ) (w : ℂ) : ℂ :=
  -2*spinBranchReciprocal D (w^2)/spinBranchInfinityUnit S w

theorem spinCanonicalInfinityUnit_at_zero (S D : Finset ℂ) :
    AnalyticAt ℂ (spinCanonicalInfinityUnit S D) 0 ∧ spinCanonicalInfinityUnit S D 0=-2 := by
  refine ⟨(analyticAt_const.mul ((spinBranchReciprocal_analytic _ _).comp
    (f:=fun w : ℂ=>w^2) (by fun_prop))).div (spinBranchInfinityUnit_regular S)
    (by simp [spinBranchInfinityUnit_at_zero]),?_⟩
  simp [spinCanonicalInfinityUnit,spinBranchInfinityUnit_at_zero,spinBranchReciprocal_zero]

/-- At the compactifying point the exact order is 2(g-1-card(D)),
including a pole of order two when card(D)=g. -/
theorem spinCanonicalPullback_at_infinity (S D : Finset ℂ) (g : ℕ) :
    ∀ᶠ w in 𝓝[≠] (0:ℂ),spinCanonicalPullback D (spinBranchInfinityParam S g) w*w^(2*(D.card+1)) =
      w^(2*g)*spinCanonicalInfinityUnit S D w := by
  have nz := (spinBranchInfinityUnit_regular S).continuousAt.eventually_ne (show spinBranchInfinityUnit S 0≠0 by simp [spinBranchInfinityUnit_at_zero])
  filter_upwards [self_mem_nhdsWithin,nz.filter_mono nhdsWithin_le_nhds] with w nw uw
  change w≠0 at nw
  have der : deriv (fun z : ℂ=>(z^2)⁻¹) w= -(2*w)/(w^2)^2 := by
    convert ((hasDerivAt_pow 2 w).inv (pow_ne_zero _ nw)).deriv using 1; simp
  change spinBranchPolynomial D (w^2)⁻¹ * deriv (fun z : ℂ=>(z^2)⁻¹) w /
    (spinBranchInfinityUnit S w/w^(2*g+1))*w^(2*(D.card+1))=_
  rw [der,spinBranchPolynomial_inverted D w nw,spinCanonicalInfinityUnit,Nat.mul_add]
  simp only [Nat.mul_one,pow_add,pow_one]
  field_simp

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinCanonicalPullback_regular
#print axioms TwoAxisHelicoid.Paper.spinCanonicalRamifiedUnit_at_branch
#print axioms TwoAxisHelicoid.Paper.spinCanonicalPullback_at_branch
#print axioms TwoAxisHelicoid.Paper.spinCanonicalInfinityUnit_at_zero
#print axioms TwoAxisHelicoid.Paper.spinCanonicalPullback_at_infinity
