import TwoAxisHelicoid.PaperIntegralLoopPeriods
import TwoAxisHelicoid.OriginalPeriodRegularity

/-! The actual sloping loop of Proposition 9.7, its integral singular
homology displacement 1-it, and its literal complex kernel period. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set MeasureTheory
open unitInterval
open scoped Interval
attribute [local irreducible] thetaA

def paperOriginalLoopLift (t : ℝ) : C(I,ℂ) :=
  ⟨fun s => originalPeriodPath t (2*(s:ℝ)-1),by unfold originalPeriodPath; fun_prop⟩

def paperOriginalLatticePeriod (t : ℝ) (ht : 0<t) : (rhombicPeriodPair t ht).lattice :=
  ⟨1-Complex.I*t,(rhombic_mem_lattice_iff ht _).mpr ⟨1,-1,by norm_num,by simp⟩⟩

theorem paperOriginalLoopLift_zero (t : ℝ) :
    paperOriginalLoopLift t 0=originalPeriodPath t (-1) := by simp [paperOriginalLoopLift]

theorem paperOriginalLoopLift_one (t : ℝ) :
    paperOriginalLoopLift t 1=originalPeriodPath t 1 := by norm_num [paperOriginalLoopLift]

theorem paperOriginalLoopLift_displacement (t : ℝ) (ht : 0<t) :
    paperOriginalLoopLift t 1=originalPeriodPath t (-1)+paperOriginalLatticePeriod t ht := by
  rw [paperOriginalLoopLift_one]
  dsimp only [originalPeriodPath,paperOriginalLatticePeriod]
  norm_num
  ring

def paperOriginalTorusLoop (t : ℝ) (ht : 0<t) :
    Path (periodTorusProjection (rhombicPeriodPair t ht) (originalPeriodPath t (-1)))
      (periodTorusProjection (rhombicPeriodPair t ht) (originalPeriodPath t (-1))) where
  toFun s := periodTorusProjection (rhombicPeriodPair t ht) (paperOriginalLoopLift t s)
  continuous_toFun := QuotientAddGroup.continuous_mk.comp (paperOriginalLoopLift t).continuous
  source' := by rw [paperOriginalLoopLift_zero]
  target' := by
    rw [paperOriginalLoopLift_displacement t ht]
    exact periodTorusProjection_add_lattice _ _ _ (paperOriginalLatticePeriod t ht).property

theorem paperOriginalTorusLoop_avoids {t : ℝ} (ht : 0<t) (s : I) :
    paperOriginalTorusLoop t ht s≠0 := by
  apply (periodTorusProjection_eq_zero _ _).not.mpr
  apply rhombic_open_rectangle_not_mem ht
  apply originalPeriodPath_mem_rectangle ht
  exact ⟨by linarith [s.property.1],by linarith [s.property.2]⟩

theorem paper_original_loop_integral_homology {t : ℝ} (ht : 0<t) :
    integralHomologyDisplacement (rhombicPeriodPair t ht)
      (integralLoopHomologyClass (rhombicPeriodPair t ht) (paperOriginalTorusLoop t ht))=
        paperOriginalLatticePeriod t ht :=
  integralLoopHomologyClass_displacement_lift _ _ _ (paperOriginalLoopLift t) rfl
    (paperOriginalLoopLift_zero t) _ (paperOriginalLoopLift_displacement t ht)

theorem originalSlopingPeriod_eq_global_primitive {t : ℝ} (ht : 0<t) (a : ℝ) :
    originalSlopingPeriod t a=
      paperKernelPrimitive t a ht (originalPeriodPath t 1)-
        paperKernelPrimitive t a ht (originalPeriodPath t (-1)) := by
  have off (s : ℝ) (hs : s∈uIcc (-1:ℝ) 1) :
      originalPeriodPath t s∉(rhombicPeriodPair t ht).lattice :=
    rhombic_open_rectangle_not_mem ht (originalPeriodPath_mem_rectangle ht
      (by simpa only [uIcc_of_le (by norm_num : (-1:ℝ)≤1)] using hs))
  have hc : ContinuousOn (fun s => thetaA t a (originalPeriodPath t s)) (uIcc (-1:ℝ) 1) :=
    fun s hs => ((thetaA_analyticAt_off_lattice ht a (off s hs)).continuousAt.comp
      (originalPeriodPath_hasDerivAt t s).continuousAt).continuousWithinAt
  have hd (s : ℝ) (hs : s∈uIcc (-1:ℝ) 1) :
      HasDerivAt (fun s => paperKernelPrimitive t a ht (originalPeriodPath t s))
        (((1-Complex.I*t)/2)*thetaA t a (originalPeriodPath t s)) s := by
    convert (paperKernelPrimitive_hasDerivAt ht a (off s hs)).comp s
      (originalPeriodPath_hasDerivAt t s) using 1
    · rfl
    · ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (hc.intervalIntegrable.const_mul ((1-Complex.I*t)/2))
  rw [intervalIntegral.integral_const_mul] at he
  exact he

theorem paper_proposition_9_7_integral_homology {t : ℝ} (ht : 0<t) (a : ℝ) :
    (∀ s, paperOriginalTorusLoop t ht s≠0) ∧
    integralHomologyDisplacement (rhombicPeriodPair t ht)
      (integralLoopHomologyClass (rhombicPeriodPair t ht) (paperOriginalTorusLoop t ht))=
        paperOriginalLatticePeriod t ht ∧
    originalSlopingPeriod t a=paperKernelPeriod t a ht (paperOriginalLatticePeriod t ht) ∧
    originalSlopingPeriod t a=integralKernelPeriod t a ht
      (integralLoopHomologyClass (rhombicPeriodPair t ht) (paperOriginalTorusLoop t ht)) := by
  have hi := paper_kernel_integral_singular_homology ht a (originalPeriodPath t (-1))
    (paperOriginalTorusLoop t ht) (paperOriginalTorusLoop_avoids ht) (paperOriginalLoopLift t) rfl
  rw [paperOriginalLoopLift_one,paperOriginalLoopLift_zero,← originalSlopingPeriod_eq_global_primitive ht a] at hi
  refine ⟨paperOriginalTorusLoop_avoids ht,paper_original_loop_integral_homology ht,?_,hi⟩
  rw [hi]
  change paperKernelPeriod t a ht (integralHomologyDisplacement (rhombicPeriodPair t ht)
    (integralLoopHomologyClass (rhombicPeriodPair t ht) (paperOriginalTorusLoop t ht)))=_
  rw [paper_original_loop_integral_homology]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_original_loop_integral_homology
#print axioms TwoAxisHelicoid.Paper.paper_proposition_9_7_integral_homology
