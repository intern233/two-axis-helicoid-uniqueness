import TwoAxisHelicoid.PaperTorusHomologyQuadratic

/-! The literal normalized Gauss sum on genuine torus singular homology
has the genus-one basis criterion used in Lemma 8.2(7). -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology CategoryTheory
open scoped Topology
set_option maxHeartbeats 1400000
variable (L : PeriodPair)

private theorem modTwo_product_eq_one (a b : ZMod 2) : a*b=1 ↔ a=1 ∧ b=1 := by
  rcases zmod_two_cases a with rfl | rfl <;> rcases zmod_two_cases b with rfl | rfl <;> decide

private theorem modTwo_shift_product_eq_one (a b : ZMod 2) :
    (a+1)*(b+1)=1 ↔ a=0 ∧ b=0 := by
  rcases zmod_two_cases a with rfl | rfl <;> rcases zmod_two_cases b with rfl | rfl <;> decide

private theorem modTwo_distinct_pair_intersection (v w : ZMod 2 × ZMod 2)
    (hv : v≠0) (hw : w≠0) (hne : v≠w) : torusIntersectionModTwo v w=1 := by
  rcases v with ⟨x,y⟩
  rcases w with ⟨z,t⟩
  rcases zmod_two_cases x with rfl | rfl <;> rcases zmod_two_cases y with rfl | rfl <;>
    rcases zmod_two_cases z with rfl | rfl <;> rcases zmod_two_cases t with rfl | rfl <;>
    (first | contradiction | decide)

theorem torusHomologySpinArf_basis_pair (χ : L.lattice →+ ZMod 2)
    (a b : torusSingularH1 L) (ha : a≠0) (hb : b≠0) (hne : a≠b) :
    torusHomologySpinArf L χ= -1 ↔
      torusHomologySpinQuadratic L χ a=1 ∧ torusHomologySpinQuadratic L χ b=1 := by
  have hva : torusSingularH1Equiv L a≠0 := fun h => ha ((torusSingularH1Equiv L).map_eq_zero_iff.mp h)
  have hvb : torusSingularH1Equiv L b≠0 := fun h => hb ((torusSingularH1Equiv L).map_eq_zero_iff.mp h)
  have hvne : torusSingularH1Equiv L a≠torusSingularH1Equiv L b := fun h => hne ((torusSingularH1Equiv L).injective h)
  have hi := modTwo_distinct_pair_intersection _ _ hva hvb hvne
  have he := torusQuadratic_arf_basis
    (χ (periodGeneratorPeriod L 0)+1) (χ (periodGeneratorPeriod L 1)+1) _ _ hi
  rw [torusHomologySpinArf_eq,torusHomologySpinQuadratic_coordinates,
    torusHomologySpinQuadratic_coordinates,← modTwo_product_eq_one,he,
    modTwo_shift_product_eq_one]
  split_ifs <;> norm_num [*]

/-- Every actual basis of singular H₁ satisfies the manuscript's criterion. -/
theorem torusHomologySpinArf_basis (χ : L.lattice →+ ZMod 2)
    (B : Module.Basis (Fin 2) (ZMod 2) (torusSingularH1 L)) :
    torusHomologySpinArf L χ= -1 ↔
      torusHomologySpinQuadratic L χ (B 0)=1 ∧ torusHomologySpinQuadratic L χ (B 1)=1 := by
  apply torusHomologySpinArf_basis_pair L χ
  · exact B.ne_zero 0
  · exact B.ne_zero 1
  · intro h
    have hi := B.injective h
    norm_num at hi

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.torusHomologySpinArf_basis
