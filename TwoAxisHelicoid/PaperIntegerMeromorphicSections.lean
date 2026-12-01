import TwoAxisHelicoid.PaperIntegerSpinMeromorphic
import TwoAxisHelicoid.PaperMultiplierMeromorphicSections

/-! Actual nonzero global meromorphic sections of S_m, with the exact
cotangent-valued squares of Definition-Proposition 8.5(3). The coefficients
are meromorphic in genuine local holomorphic line-bundle frames. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1800000
variable {t : ℝ} (ht : 0<t) (m : ℤ)

def evenIntegerMeromorphicSection (h : Even m) :
    MultiplierLineSection (rhombicPeriodPair t ht) (latticeSpinParity (rhombicPeriodPair t ht) m) :=
  multiplierSectionFromScalar _ _ (fun _ => 1) (by
    intro z ν
    rw [latticeSpinParity_even ht m h]
    simp [paritySign_zero])

def oddIntegerMeromorphicSection (h : Odd m) :
    MultiplierLineSection (rhombicPeriodPair t ht) (latticeSpinParity (rhombicPeriodPair t ht) m) :=
  multiplierSectionFromScalar _ _ (paperWpSpinRoot t) (paperWpSpinRoot_automorphy ht m h)

theorem evenIntegerMeromorphicSection_meromorphic (h : Even m) :
    MultiplierMeromorphicSection (rhombicPeriodPair t ht) (latticeSpinParity (rhombicPeriodPair t ht) m)
      (evenIntegerMeromorphicSection ht m h) := by
  rw [multiplierMeromorphicSection_iff,evenIntegerMeromorphicSection,multiplierSectionFromScalar_plane]
  exact fun _ _ => analyticAt_const.meromorphicAt

theorem oddIntegerMeromorphicSection_meromorphic (h : Odd m) :
    MultiplierMeromorphicSection (rhombicPeriodPair t ht) (latticeSpinParity (rhombicPeriodPair t ht) m)
      (oddIntegerMeromorphicSection ht m h) := by
  rw [multiplierMeromorphicSection_iff,oddIntegerMeromorphicSection,multiplierSectionFromScalar_plane]
  exact paperWpSpinRoot_meromorphic ht

theorem evenIntegerMeromorphicSection_nonzero (h : Even m) :
    evenIntegerMeromorphicSection ht m h≠0 := by
  intro he
  have hc := congrArg (fun S => multiplierSectionPlane (rhombicPeriodPair t ht)
    (latticeSpinParity (rhombicPeriodPair t ht) m) S 0) he
  rw [evenIntegerMeromorphicSection,multiplierSectionFromScalar_plane] at hc
  exact one_ne_zero hc

include ht in
theorem paperWpSpinRoot_three_half_nonzero : paperWpSpinRoot t (3/2)≠0 := by
  have h1 : (1:ℂ)∉(rhombicPeriodPair t ht).lattice := by
    simpa using real_not_mem_rhombic_lattice_of_pos ht (by norm_num : (0:ℝ)<1) (by norm_num : (1:ℝ)<2)
  have h3 : (3/2:ℂ)∉(rhombicPeriodPair t ht).lattice := by
    simpa using real_not_mem_rhombic_lattice_of_pos ht (by norm_num : (0:ℝ)<3/2) (by norm_num : (3/2:ℝ)<2)
  have hh : (3/2:ℂ)-1∉(rhombicPeriodPair t ht).lattice := by
    convert real_not_mem_rhombic_lattice_of_pos ht (by norm_num : (0:ℝ)<1/2) (by norm_num : (1/2:ℝ)<2) using 1
    norm_num
  exact div_ne_zero (mul_ne_zero (exp_ne_zero _)
    (mt (thetaSigma_zero_iff_lattice_of_pos ht ht _).mp hh))
    (mul_ne_zero (mt (thetaSigma_zero_iff_lattice_of_pos ht ht _).mp h3)
      (mt (thetaSigma_zero_iff_lattice_of_pos ht ht _).mp h1))

theorem oddIntegerMeromorphicSection_nonzero (h : Odd m) :
    oddIntegerMeromorphicSection ht m h≠0 := by
  intro he
  have hc := congrArg (fun S => multiplierSectionPlane (rhombicPeriodPair t ht)
    (latticeSpinParity (rhombicPeriodPair t ht) m) S (3/2)) he
  rw [oddIntegerMeromorphicSection,multiplierSectionFromScalar_plane] at hc
  exact paperWpSpinRoot_three_half_nonzero ht hc

theorem evenIntegerMeromorphicSection_square (h : Even m) (z : ℂ) :
    multiplierSpinCotangentMap (rhombicPeriodPair t ht) (latticeSpinParity (rhombicPeriodPair t ht) m)
      (multiplierBundleSectionMap _ _ (evenIntegerMeromorphicSection ht m h)
        (periodTorusProjection (rhombicPeriodPair t ht) z)) =
    ⟨periodTorusProjection (rhombicPeriodPair t ht) z,ContinuousLinearMap.id ℂ ℂ⟩ := by
  change (⟨_,(show ℂ from multiplierBundleFiberEquiv _ _ _
    (evenIntegerMeromorphicSection ht m h _))^2 • ContinuousLinearMap.id ℂ ℂ⟩ : TorusCotangentTotal _) = _
  rw [multiplierBundle_section_square,evenIntegerMeromorphicSection,multiplierSectionFromScalar_plane]
  simp only [one_pow,one_smul]
  rfl

theorem oddIntegerMeromorphicSection_square (h : Odd m) {z : ℂ}
    (hz : z∉(rhombicPeriodPair t ht).lattice) :
    multiplierSpinCotangentMap (rhombicPeriodPair t ht) (latticeSpinParity (rhombicPeriodPair t ht) m)
      (multiplierBundleSectionMap _ _ (oddIntegerMeromorphicSection ht m h)
        (periodTorusProjection (rhombicPeriodPair t ht) z)) =
    ⟨periodTorusProjection (rhombicPeriodPair t ht) z,
      ((rhombicPeriodPair t ht).weierstrassP z-(rhombicPeriodPair t ht).weierstrassP 1) •
        ContinuousLinearMap.id ℂ ℂ⟩ := by
  change (⟨_,(show ℂ from multiplierBundleFiberEquiv _ _ _
    (oddIntegerMeromorphicSection ht m h _))^2 • ContinuousLinearMap.id ℂ ℂ⟩ : TorusCotangentTotal _) = _
  rw [multiplierBundle_section_square,oddIntegerMeromorphicSection,multiplierSectionFromScalar_plane,
    paperWpSpinRoot_square ht hz]
  rfl

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.evenIntegerMeromorphicSection_meromorphic
#print axioms TwoAxisHelicoid.Paper.oddIntegerMeromorphicSection_meromorphic
#print axioms TwoAxisHelicoid.Paper.evenIntegerMeromorphicSection_nonzero
#print axioms TwoAxisHelicoid.Paper.oddIntegerMeromorphicSection_nonzero
#print axioms TwoAxisHelicoid.Paper.evenIntegerMeromorphicSection_square
#print axioms TwoAxisHelicoid.Paper.oddIntegerMeromorphicSection_square
