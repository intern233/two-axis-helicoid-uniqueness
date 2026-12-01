import TwoAxisHelicoid.SpinorRegularity
import TwoAxisHelicoid.SpinorLatticeCharacter

/-! The simple-zero clause of final-paper Definition-Proposition 8.5(1)
for every point of a+Λ, not just the distinguished representative a. -/

namespace TwoAxisHelicoid
open Complex Set Filter Topology
open scoped Topology

theorem thetaSpinor_hasDerivAt_lattice_translate {t a : ℝ} (ht : 0<t)
    (ha : (a:ℂ)∉(rhombicPeriodPair t ht).lattice) (m : ℤ)
    (ω : (rhombicPeriodPair t ht).lattice) :
    HasDerivAt (thetaSpinor t a m)
      (paritySign (latticeSpinParity (rhombicPeriodPair t ht) m ω)*spinorPrefactor t a m a)
      ((a:ℂ)+ω.1) := by
  have trans : ((a:ℂ)+ω.1)-ω.1=(a:ℂ) := add_sub_cancel_right _ _
  have base : HasDerivAt
      (fun w => paritySign (latticeSpinParity (rhombicPeriodPair t ht) m ω)*thetaSpinor t a m w)
      (paritySign (latticeSpinParity (rhombicPeriodPair t ht) m ω)*spinorPrefactor t a m a)
      (((a:ℂ)+ω.1)-ω.1) := by
    simpa only [trans] using (thetaSpinor_hasDerivAt_a ht ha m).const_mul
      (paritySign (latticeSpinParity (rhombicPeriodPair t ht) m ω))
  have hd := base.comp ((a:ℂ)+ω.1) ((hasDerivAt_id ((a:ℂ)+ω.1)).sub_const ω.1)
  simp only [mul_one] at hd
  apply hd.congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro z
  change thetaSpinor t a m z =
    paritySign (latticeSpinParity (rhombicPeriodPair t ht) m ω)*thetaSpinor t a m (z-ω.1)
  simpa only [sub_add_cancel] using thetaSpinor_multiplier_lattice ht m ω (z-ω.1)

/-- Every zero of ψ on the punctured lattice plane is simple. -/
theorem thetaSpinor_all_zeros_simple {t a : ℝ} (ht : 0<t)
    (ha : (a:ℂ)∉(rhombicPeriodPair t ht).lattice) (m : ℤ) {z : ℂ}
    (hz : z∉(rhombicPeriodPair t ht).lattice) (zero : thetaSpinor t a m z=0) :
    deriv (thetaSpinor t a m) z ≠ 0 := by
  let ω : (rhombicPeriodPair t ht).lattice := ⟨z-a,(thetaSpinor_zero_iff ht m hz).mp zero⟩
  have atz : (a:ℂ)+ω.1=z := by dsimp [ω]; ring
  have hd := thetaSpinor_hasDerivAt_lattice_translate ht ha m ω
  rw [atz] at hd
  rw [hd.deriv]
  apply mul_ne_zero _ (spinorPrefactor_ne_zero ht m ha)
  intro h
  have square := paritySign_sq (latticeSpinParity (rhombicPeriodPair t ht) m ω)
  rw [h,zero_pow (by decide : 2 ≠ 0)] at square
  exact zero_ne_one square

/-- The full divisor-support and multiplicity statement of 8.5(1). -/
theorem paper_spinor_zero_divisor {t a : ℝ} (ht : 0<t)
    (ha : a∈Ioo (0:ℝ) 1) (m : ℤ) {z : ℂ}
    (hz : z∉(rhombicPeriodPair t ht).lattice) :
    (thetaSpinor t a m z=0 ↔ z-a∈(rhombicPeriodPair t ht).lattice) ∧
      (thetaSpinor t a m z=0 → deriv (thetaSpinor t a m) z≠0) :=
  ⟨thetaSpinor_zero_iff ht m hz,
    thetaSpinor_all_zeros_simple ht
      (real_not_mem_rhombic_lattice_of_pos ht ha.1 (by linarith [ha.2])) m hz⟩

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.thetaSpinor_all_zeros_simple
#print axioms TwoAxisHelicoid.paper_spinor_zero_divisor
