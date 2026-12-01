import TwoAxisHelicoid.PaperTorusSingularGeneration

/-! An explicit quadratic refinement on genuine singular H₁(T;F₂).
The alternating form here is written in the proved period coordinates;
its identification with geometric intersection is a separate statement.
The value on actual embedded curves is connected to turning separately. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Topology CategoryTheory
open scoped Topology BigOperators
set_option maxHeartbeats 1400000
variable (L : PeriodPair)
attribute [local instance] Classical.propDecidable

noncomputable instance torusSingularH1Fintype : Fintype (torusSingularH1 L) :=
  Fintype.ofEquiv (ZMod 2 × ZMod 2) (torusSingularH1Equiv L).symm.toEquiv

theorem torusSingularH1_card : Fintype.card (torusSingularH1 L)=4 := by
  rw [Fintype.card_congr (torusSingularH1Equiv L).toEquiv]
  decide

def torusHomologyIntersectionCoordinates (a b : torusSingularH1 L) : ZMod 2 :=
  torusIntersectionModTwo (torusSingularH1Equiv L a) (torusSingularH1Equiv L b)

/-- The character plus the unique anisotropic quadratic refinement in
rank two, defined directly on the genuine singular homology group. -/
def torusHomologySpinQuadratic (χ : L.lattice →+ ZMod 2) (a : torusSingularH1 L) : ZMod 2 :=
  singularHomologyCharacter L χ a + if a=0 then 0 else 1

theorem torusHomologySpinQuadratic_zero (χ : L.lattice →+ ZMod 2) :
    torusHomologySpinQuadratic L χ 0=0 := by simp [torusHomologySpinQuadratic]

theorem torusHomologySpinQuadratic_nonzero (χ : L.lattice →+ ZMod 2)
    {a : torusSingularH1 L} (ha : a≠0) :
    torusHomologySpinQuadratic L χ a=singularHomologyCharacter L χ a+1 := by
  simp [torusHomologySpinQuadratic,ha]

theorem torusHomologyCharacter_coordinates (χ : L.lattice →+ ZMod 2) (a : torusSingularH1 L) :
    singularHomologyCharacter L χ a=
      (torusSingularH1Equiv L a).1*χ (periodGeneratorPeriod L 0)+
      (torusSingularH1Equiv L a).2*χ (periodGeneratorPeriod L 1) := by
  have h := congrArg (singularHomologyCharacter L χ) (torusH1Coordinates_leftInverse L a)
  change singularHomologyCharacter L χ
    ((torusSingularH1Equiv L a).1 • torusH1Generator L 0+
      (torusSingularH1Equiv L a).2 • torusH1Generator L 1)=_ at h
  rw [map_add,map_smul,map_smul,torusH1Generator_character,torusH1Generator_character] at h
  exact h.symm

theorem torusHomologySpinQuadratic_coordinates (χ : L.lattice →+ ZMod 2) (a : torusSingularH1 L) :
    torusHomologySpinQuadratic L χ a=
      torusQuadratic (χ (periodGeneratorPeriod L 0)+1) (χ (periodGeneratorPeriod L 1)+1)
        (torusSingularH1Equiv L a) := by
  unfold torusHomologySpinQuadratic
  rw [torusHomologyCharacter_coordinates]
  have hz : a=0 ↔ torusSingularH1Equiv L a=0 := (torusSingularH1Equiv L).map_eq_zero_iff.symm
  rw [hz]
  generalize torusSingularH1Equiv L a=v
  rcases v with ⟨x,y⟩
  rcases zmod_two_cases x with rfl | rfl <;> rcases zmod_two_cases y with rfl | rfl <;>
    simp [torusQuadratic]
  ring_nf
  simp [show (2 : ZMod 2)=0 from by decide]

theorem torusHomologySpinQuadratic_polar (χ : L.lattice →+ ZMod 2)
    (a b : torusSingularH1 L) :
    torusHomologySpinQuadratic L χ (a+b)=torusHomologySpinQuadratic L χ a+
      torusHomologySpinQuadratic L χ b+torusHomologyIntersectionCoordinates L a b := by
  simp only [torusHomologySpinQuadratic_coordinates,map_add,torusQuadratic_polar,
    torusHomologyIntersectionCoordinates]

/-- The manuscript's normalized Gauss sum, over actual singular H₁. -/
def torusHomologySpinArf (χ : L.lattice →+ ZMod 2) : ℝ :=
  (Real.sqrt (Fintype.card (torusSingularH1 L)))⁻¹ *
    ∑ a : torusSingularH1 L,(-1 : ℝ)^(torusHomologySpinQuadratic L χ a).val

private theorem sum_zmod_two (f : ZMod 2 → ℝ) : ∑ x,f x=f 0+f 1 := by
  have h : (Finset.univ : Finset (ZMod 2))={0,1} := by
    ext x
    simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff]
    exact zmod_two_cases x
  rw [h]
  simp

theorem torusHomologySpinArf_eq (χ : L.lattice →+ ZMod 2) :
    torusHomologySpinArf L χ=
      if χ (periodGeneratorPeriod L 0)=0 ∧ χ (periodGeneratorPeriod L 1)=0 then -1 else 1 := by
  unfold torusHomologySpinArf
  rw [torusSingularH1_card]
  have hs := Equiv.sum_comp (torusSingularH1Equiv L).symm.toEquiv
    (fun a : torusSingularH1 L => (-1 : ℝ)^(torusHomologySpinQuadratic L χ a).val)
  rw [← hs]
  simp only [torusHomologySpinQuadratic_coordinates]
  rcases zmod_two_cases (χ (periodGeneratorPeriod L 0)) with h0 | h0 <;>
    rcases zmod_two_cases (χ (periodGeneratorPeriod L 1)) with h1 | h1 <;>
    simp [h0,h1,torusQuadratic,Fintype.sum_prod_type,sum_zmod_two] <;>
    norm_num [ZMod.val_ofNat,ZMod.val_one_eq_one_mod]


end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.torusHomologySpinQuadratic_polar
#print axioms TwoAxisHelicoid.Paper.torusHomologySpinArf_eq
