import TwoAxisHelicoid.PaperTorusArfSections
import TwoAxisHelicoid.PaperMultiplierSpinStructure
import TwoAxisHelicoid.SigmaAllIdentities

/-! The paper's literal meromorphic sections for even and odd integer
spin characters, and parity via the actual singular-H1 Gauss sum. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1800000

variable {t : ℝ} (ht : 0<t) (m : ℤ)

/-- The meromorphic square root displayed in the proof of 8.5(3). -/
def paperWpSpinRoot (t : ℝ) (z : ℂ) : ℂ :=
  exp (thetaEtaExpression t*z)*thetaSigma t (z-1)/(thetaSigma t z*thetaSigma t 1)

theorem paperWpSpinRoot_eq_thetaSpinor (z : ℂ) :
    paperWpSpinRoot t z=thetaSpinor t 1 1 z/thetaSigma t 1 := by
  simp only [paperWpSpinRoot,thetaSpinor,spinorExponent,Complex.ofReal_one,Int.cast_one,
    sub_self,zero_mul,one_mul,zero_add,div_div]

include ht in
theorem paperWpSpinRoot_meromorphic : MeromorphicOn (paperWpSpinRoot t) univ := by
  intro z _
  unfold paperWpSpinRoot
  apply MeromorphicAt.div
  · apply AnalyticAt.meromorphicAt
    exact ((analyticAt_const.mul analyticAt_id).cexp).mul
      ((thetaSigma_analyticAt ht (z-1)).comp (f:=fun w : ℂ => w-1) (by fun_prop))
  · exact ((thetaSigma_analyticAt ht z).mul analyticAt_const).meromorphicAt

theorem paperWpSpinRoot_square {z : ℂ} (hz : z∉(rhombicPeriodPair t ht).lattice) :
    paperWpSpinRoot t z^2=(rhombicPeriodPair t ht).weierstrassP z-
      (rhombicPeriodPair t ht).weierstrassP 1 := by
  have h1 : (1:ℂ)∉(rhombicPeriodPair t ht).lattice := by
    simpa only [rhombicPeriodPair,div_self (show (2 : ℂ)≠0 by norm_num)] using (rhombicPeriodPair t ht).ω₁_div_two_notMem_lattice
  have hzσ := mt (thetaSigma_zero_iff_lattice_of_pos ht ht z).mp hz
  have h1σ := mt (thetaSigma_zero_iff_lattice_of_pos ht ht 1).mp h1
  have hadd := thetaSigma_addition_of_pos ht ht h1 hz
  have hshift : thetaSigma t (z+1)= -exp (2*thetaEtaExpression t*z)*thetaSigma t (z-1) := by
    have h := thetaSigma_add_two t (z-1)
    convert h using 1 <;> congr 1 <;> ring
  rw [hshift] at hadd
  unfold paperWpSpinRoot
  have hex : exp (thetaEtaExpression t*z)^2=exp (2*thetaEtaExpression t*z) := by
    rw [pow_two,← exp_add]
    congr 1
    ring
  rw [div_pow,mul_pow,hex]
  field_simp [hzσ,h1σ] at hadd ⊢
  linear_combination -hadd

theorem latticeSpinParity_even (h : Even m) : latticeSpinParity (rhombicPeriodPair t ht) m=0 := by
  rcases h with ⟨k,rfl⟩
  ext ν
  change (((k+k)*((rhombicPeriodPair t ht).latticeEquivProd ν).2 : ℤ) : ZMod 2)=0
  push_cast
  ring_nf
  simp [show (2 : ZMod 2)=0 from by decide]

theorem latticeSpinParity_odd (h : Odd m) :
    latticeSpinParity (rhombicPeriodPair t ht) m=latticeSpinParity (rhombicPeriodPair t ht) 1 := by
  rcases h with ⟨k,rfl⟩
  ext ν
  change (((2*k+1)*((rhombicPeriodPair t ht).latticeEquivProd ν).2 : ℤ) : ZMod 2)=
    ((1*((rhombicPeriodPair t ht).latticeEquivProd ν).2 : ℤ) : ZMod 2)
  push_cast
  simp [show (2 : ZMod 2)=0 from by decide]

theorem paperWpSpinRoot_automorphy (h : Odd m) (z : ℂ)
    (ν : (rhombicPeriodPair t ht).lattice) :
    paperWpSpinRoot t (z+ν)=paritySign (latticeSpinParity (rhombicPeriodPair t ht) m ν)*paperWpSpinRoot t z := by
  rw [paperWpSpinRoot_eq_thetaSpinor,paperWpSpinRoot_eq_thetaSpinor,
    thetaSpinor_multiplier_lattice ht,latticeSpinParity_odd ht m h]
  ring

theorem integer_spin_intrinsic_arf :
    torusHomologySpinArf (rhombicPeriodPair t ht) (latticeSpinParity (rhombicPeriodPair t ht) m)=
      if Even m then -1 else 1 := by
  rw [torusHomologySpinArf_eq_analytic_sections,analytic_integer_spin_section_finrank ht m]
  by_cases h : Even m <;> simp [h]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paperWpSpinRoot_meromorphic
#print axioms TwoAxisHelicoid.Paper.paperWpSpinRoot_square
#print axioms TwoAxisHelicoid.Paper.paperWpSpinRoot_automorphy
#print axioms TwoAxisHelicoid.Paper.integer_spin_intrinsic_arf
