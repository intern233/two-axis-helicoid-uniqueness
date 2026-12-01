import TwoAxisHelicoid.PaperSpinSectionSquare
import TwoAxisHelicoid.SpinorActualDifferential

/-! Two actual global holomorphic sections of the SAME S_m and the
literal factor-1/2 partial differential of the immersion. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology ContDiff Manifold TensorProduct
set_option maxHeartbeats 2200000

variable {t : ℝ} (ht : 0<t) (a : ℝ) (m : ℤ) (C : ℂ)

def paperSpinorScale : ℂ := (Real.sqrt 2 : ℂ)⁻¹

theorem paperSpinorScale_sq : paperSpinorScale^2=(1/2:ℂ) := by
  rw [paperSpinorScale,inv_pow,← Complex.ofReal_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  norm_num

theorem latticeSpinParity_neg (L : PeriodPair) (m : ℤ) : latticeSpinParity L (-m)=latticeSpinParity L m := by
  ext ν
  change (((-m)*(L.latticeEquivProd ν).2 : ℤ) : ZMod 2)=((m*(L.latticeEquivProd ν).2 : ℤ) : ZMod 2)
  rw [neg_mul,Int.cast_neg]
  exact (show ∀ x : ZMod 2,-x=x from by decide) _

/-- The order is the paper's order, opposite to the older scalar names. -/
def paperSpinorOneScalar (z : ℂ) : ℂ := paperSpinorScale*weierstrassSpinorTwo t a m C z

def paperSpinorTwoScalar (z : ℂ) : ℂ := paperSpinorScale*weierstrassSpinorOne t a m C z

theorem paperSpinorOneScalar_multiplier (z : ℂ) (ν : (rhombicPeriodPair t ht).lattice) :
    paperSpinorOneScalar (t:=t) a m C (z+ν.1)=paritySign (latticeSpinParity (rhombicPeriodPair t ht) m ν)*
      paperSpinorOneScalar (t:=t) a m C z := by
  unfold paperSpinorOneScalar weierstrassSpinorTwo
  rw [thetaSpinor_multiplier_lattice ht,latticeSpinParity_neg]
  ring

theorem paperSpinorTwoScalar_multiplier (z : ℂ) (ν : (rhombicPeriodPair t ht).lattice) :
    paperSpinorTwoScalar (t:=t) a m C (z+ν.1)=paritySign (latticeSpinParity (rhombicPeriodPair t ht) m ν)*
      paperSpinorTwoScalar (t:=t) a m C z := by
  unfold paperSpinorTwoScalar weierstrassSpinorOne
  rw [thetaSpinor_multiplier_lattice ht]
  ring

def paperSpinorOneSection : MultiplierLineSection (rhombicPeriodPair t ht)
    (latticeSpinParity (rhombicPeriodPair t ht) m) :=
  multiplierSectionFromScalar _ _ (paperSpinorOneScalar (t:=t) a m C) (paperSpinorOneScalar_multiplier ht a m C)

def paperSpinorTwoSection : MultiplierLineSection (rhombicPeriodPair t ht)
    (latticeSpinParity (rhombicPeriodPair t ht) m) :=
  multiplierSectionFromScalar _ _ (paperSpinorTwoScalar (t:=t) a m C) (paperSpinorTwoScalar_multiplier ht a m C)

theorem paperSpinorSections_analytic (q : PeriodTorus (rhombicPeriodPair t ht)) (hq : q≠0) :
    ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω
      (multiplierBundleSectionMap _ _ (paperSpinorOneSection ht a m C)) q ∧
    ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω
      (multiplierBundleSectionMap _ _ (paperSpinorTwoSection ht a m C)) q := by
  constructor
  · apply multiplierSectionFromScalar_analyticAt _ _ _ _ _ q hq
    intro z hz
    exact analyticAt_const.mul (weierstrassSpinors_analyticAt ht m C hz).2
  · apply multiplierSectionFromScalar_analyticAt _ _ _ _ _ q hq
    intro z hz
    exact analyticAt_const.mul (weierstrassSpinors_analyticAt ht m C hz).1

theorem paperSpinorSections_form_pullback (z v : ℂ) :
    (fun j => spinPairCotangentForm (rhombicPeriodPair t ht)
      (latticeSpinParity (rhombicPeriodPair t ht) m)
      (paperSpinorOneSection ht a m C) (paperSpinorTwoSection ht a m C)
      (periodTorusProjection (rhombicPeriodPair t ht) z) j
      (mfderiv 𝓘(ℂ) 𝓘(ℂ) (periodTorusProjection (rhombicPeriodPair t ht)) z v))=
    fun j => spinorCoordinateData t a m C z j*v/2 := by
  rw [spinPairCotangentForm_pullback]
  have h1 : multiplierSectionPlane (rhombicPeriodPair t ht) (latticeSpinParity (rhombicPeriodPair t ht) m)
      (paperSpinorOneSection ht a m C)=paperSpinorOneScalar (t:=t) a m C := multiplierSectionFromScalar_plane _ _ _ _
  have h2 : multiplierSectionPlane (rhombicPeriodPair t ht) (latticeSpinParity (rhombicPeriodPair t ht) m)
      (paperSpinorTwoSection ht a m C)=paperSpinorTwoScalar (t:=t) a m C := multiplierSectionFromScalar_plane _ _ _ _
  rw [h1,h2]
  ext j
  fin_cases j <;> dsimp [spinorCoordinateData,paperSpinorOneScalar,paperSpinorTwoScalar]
  · linear_combination ((weierstrassSpinorTwo t a m C z)^2-(weierstrassSpinorOne t a m C z)^2)*v*paperSpinorScale_sq
  · linear_combination I*((weierstrassSpinorTwo t a m C z)^2+(weierstrassSpinorOne t a m C z)^2)*v*paperSpinorScale_sq
  · linear_combination 2*(weierstrassSpinorOne t a m C z)*(weierstrassSpinorTwo t a m C z)*v*paperSpinorScale_sq

/-- Actual (1,0)-part of dX, evaluated on a real tangent vector in the
covering coordinate; this definition contains the manuscript's factor 1/2. -/
def paperPartialX (X : ℂ → Fin 3 → ℝ) (z v : ℂ) (j : Fin 3) : ℂ :=
  ((fderiv ℝ X z v j : ℂ)-I*(fderiv ℝ X z (I*v) j : ℂ))/2

theorem paperPartialX_of_nullDerivative {X : ℂ → Fin 3 → ℝ} {z : ℂ} {p : Fin 3 → ℂ}
    (hD : HasFDerivAt X (nullRealDerivative p) z) (v : ℂ) (j : Fin 3) :
    paperPartialX X z v j=p j*v/2 := by
  rw [paperPartialX,hD.fderiv]
  simp only [nullRealDerivative_apply]
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paperSpinorSections_analytic
#print axioms TwoAxisHelicoid.Paper.paperSpinorSections_form_pullback
#print axioms TwoAxisHelicoid.Paper.paperPartialX_of_nullDerivative
