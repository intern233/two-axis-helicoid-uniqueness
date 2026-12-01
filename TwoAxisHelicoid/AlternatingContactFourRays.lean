import TwoAxisHelicoid.AnalyticContactSectorSigns
import TwoAxisHelicoid.ComplexRadialArms

namespace TwoAxisHelicoid
open Complex Set

/-- Four cyclically ordered strict sign rays are extracted from the
actual leading contact profile. The scalar itself is not multiplied
by an unknown sign; its negative rays are selected according to the
orientation of the nonzero transverse factor. -/
theorem alternating_contact_four_rays {f : ℂ → ℝ} {x C : ℂ}
    {n : ℕ} {orientation R : ℝ} (order : 2≤n) (nonzero : orientation≠0)
    (rays : ∀ k : Fin (2*n), ∀ t∈Ioo 0 R,
      0<orientation*(-1:ℝ)^k.1*
        f (complexRadialPoint x t (contactSectorAngle n C k.1))) :
    ∃ α β θ φ : ℝ, α<β ∧ β<α+2*Real.pi ∧
      θ∈Ioo α β ∧ φ∈Ioo β (α+2*Real.pi) ∧
      (∀ t∈Ioo 0 R, f (complexRadialPoint x t α)<0) ∧
      (∀ t∈Ioo 0 R, 0<f (complexRadialPoint x t θ)) ∧
      (∀ t∈Ioo 0 R, f (complexRadialPoint x t β)<0) ∧
      (∀ t∈Ioo 0 R, 0<f (complexRadialPoint x t φ)) := by
  let a := contactSectorAngle n C
  have mono : StrictMono a := contact_sector_angles_strict (by omega) C
  have h01 : a 0<a 1 := mono (by omega)
  have h12 : a 1<a 2 := mono (by omega)
  have h23 : a 2<a 3 := mono (by omega)
  have endBound : a 3<a 0+2*Real.pi := by
    have h := (contact_sector_angle_in_period (by omega : 0<n) C
      (⟨3,by omega⟩ : Fin (2*n))).2
    simpa only [a,contactSectorAngle,Nat.cast_zero,zero_mul,add_zero] using h
  have ray0 (t : ℝ) (ht : t∈Ioo 0 R) :
      0<orientation*f (complexRadialPoint x t (a 0)) := by
    simpa only [pow_zero,mul_one] using rays ⟨0,by omega⟩ t ht
  have ray1 (t : ℝ) (ht : t∈Ioo 0 R) :
      0<(-orientation)*f (complexRadialPoint x t (a 1)) := by
    simpa only [pow_one,mul_neg_one] using rays ⟨1,by omega⟩ t ht
  have ray2 (t : ℝ) (ht : t∈Ioo 0 R) :
      0<orientation*f (complexRadialPoint x t (a 2)) := by
    simpa only [neg_one_sq,mul_one] using rays ⟨2,by omega⟩ t ht
  have ray3 (t : ℝ) (ht : t∈Ioo 0 R) :
      0<(-orientation)*f (complexRadialPoint x t (a 3)) := by
    simpa only [show (-1:ℝ)^3 = -1 by norm_num,mul_neg_one] using
      rays ⟨3,by omega⟩ t ht
  have positiveFactor {v w : ℝ} (vpos : 0<v) (product : 0<v*w) : 0<w := by
    rcases mul_pos_iff.mp product with same | both
    · exact same.2
    · exact (vpos.not_gt both.1).elim
  have negativeFactor {v w : ℝ} (vneg : v<0) (product : 0<v*w) : w<0 := by
    rcases mul_pos_iff.mp product with both | same
    · exact (vneg.not_gt both.1).elim
    · exact same.2
  rcases lt_or_gt_of_ne nonzero with negative | positive
  · refine ⟨a 0,a 2,a 1,a 3,h01.trans h12,h23.trans endBound,
      ⟨h01,h12⟩,⟨h23,endBound⟩,?_,?_,?_,?_⟩
    · intro t ht; exact negativeFactor negative (ray0 t ht)
    · intro t ht; exact positiveFactor (neg_pos.mpr negative) (ray1 t ht)
    · intro t ht; exact negativeFactor negative (ray2 t ht)
    · intro t ht; exact positiveFactor (neg_pos.mpr negative) (ray3 t ht)
  · refine ⟨a 1,a 3,a 2,a 0+2*Real.pi,h12.trans h23,by linarith,
      ⟨h12,h23⟩,⟨endBound,by linarith⟩,?_,?_,?_,?_⟩
    · intro t ht; exact negativeFactor (neg_lt_zero.mpr positive) (ray1 t ht)
    · intro t ht; exact positiveFactor positive (ray2 t ht)
    · intro t ht; exact negativeFactor (neg_lt_zero.mpr positive) (ray3 t ht)
    · intro t ht
      rw [complexRadialPoint_periodic]
      exact positiveFactor positive (ray0 t ht)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.alternating_contact_four_rays
