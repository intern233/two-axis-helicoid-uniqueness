import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Algebra.Field.Periodic

namespace TwoAxisHelicoid
open Complex Set Metric Topology
open scoped Topology

/-- A single positively oriented traversal of the actual complex unit
circle, using a real parameter of period one. -/
noncomputable def complexCircleTraversal (t : ℝ) : sphere (0:ℂ) 1 :=
  ⟨circleMap 0 1 (2*Real.pi*t),circleMap_mem_sphere 0 (by norm_num) _⟩

theorem complexCircleTraversal_continuous : Continuous complexCircleTraversal := by
  apply Continuous.subtype_mk
  change Continuous (fun t : ℝ => (0:ℂ)+(1:ℝ)*Complex.exp ((2*Real.pi*t:ℝ)*I))
  exact continuous_const.add (continuous_const.mul (Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const)))

theorem complexCircleTraversal_closes : complexCircleTraversal 0=complexCircleTraversal 1 := by
  apply Subtype.ext
  change circleMap 0 1 (2*Real.pi*0)=circleMap 0 1 (2*Real.pi*1)
  simpa only [mul_zero,mul_one,zero_add] using ((periodic_circleMap (0:ℂ) 1) 0).symm

theorem complexCircleTraversal_injOn : InjOn complexCircleTraversal (Ico 0 1) := by
  intro s hs t ht equal
  have injective := injOn_circleMap_of_abs_sub_le' (c:=(0:ℂ)) (R:=1) one_ne_zero
    (a:=0) (b:=2*Real.pi) (by simp)
  have hs' : 2*Real.pi*s∈Ico 0 (2*Real.pi) :=
    ⟨mul_nonneg Real.two_pi_pos.le hs.1,by simpa only [mul_one] using mul_lt_mul_of_pos_left hs.2 Real.two_pi_pos⟩
  have ht' : 2*Real.pi*t∈Ico 0 (2*Real.pi) :=
    ⟨mul_nonneg Real.two_pi_pos.le ht.1,by simpa only [mul_one] using mul_lt_mul_of_pos_left ht.2 Real.two_pi_pos⟩
  exact (mul_left_cancel₀ Real.two_pi_pos.ne') (injective hs' ht' (congrArg Subtype.val equal))

theorem complexCircleTraversal_covers (z : sphere (0:ℂ) 1) :
    ∃ t∈Icc (0:ℝ) 1, complexCircleTraversal t=z := by
  have image : (z:ℂ)∈circleMap 0 1 '' Icc 0 (2*Real.pi) := by
    rw [show (Icc (0:ℝ) (2*Real.pi))=Icc 0 (0+2*Real.pi) by simp,
      (periodic_circleMap 0 1).image_Icc Real.two_pi_pos 0,range_circleMap]
    simp
  obtain ⟨θ,hθ,equal⟩ := image
  refine ⟨θ/(2*Real.pi),⟨div_nonneg hθ.1 Real.two_pi_pos.le,?_⟩,?_⟩
  · exact (div_le_one Real.two_pi_pos).mpr hθ.2
  · apply Subtype.ext
    change circleMap 0 1 (2*Real.pi*(θ/(2*Real.pi)))=(z:ℂ)
    rw [mul_div_cancel₀ θ Real.two_pi_pos.ne']
    exact equal

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.complexCircleTraversal_covers
