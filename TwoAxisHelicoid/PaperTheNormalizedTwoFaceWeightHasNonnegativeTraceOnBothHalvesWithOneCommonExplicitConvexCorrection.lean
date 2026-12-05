import TwoAxisHelicoid.PaperQuantitativeScalarAbsorptionOfBothMixedLogarithmicTermsOfTheCubicTwoPoleWeightOnEveryNormalizedHalfSlab
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set

/-- The upper and lower bands share one correction, including the middle slice. -/
theorem cubic_two_face_weight_absorbs_mixed_terms_throughout_the_whole_slab
    {W D r s u g P Q L₁ L₂ m:ℝ}(wp:0<W)(dp:0≤D)(rp:0<r)(sp:0<s)
    (uh:u∈Icc 0 1)(sg:0≤g)(pp:0≤P)(qp:0≤Q)
    (nearP:W*u ≤ r)(nearQ:W*(1-u) ≤ s)(pq:r ≤ s+D)(qs:s ≤ r+D)
    (T₁:W*u ≤ r^2*P+W*r*g)(T₂:W*(1-u) ≤ s^2*Q+W*s*g)
    (mix:abs m ≤ g*(D/(r*s)))(radP:2*P^2 ≤ L₁)(radQ:2*Q^2 ≤ L₂):
    0≤(1-twoFaceBlend u)*L₁+twoFaceBlend u*L₂+2*(6*u*(1-u))*m+
      (6-12*u)*(Real.log s-Real.log r)*g^2+2*twoFaceConvexCorrection W D*g^2:=by
  by_cases half:u≤1/2
  · have far:W/2 ≤ s:=by
      have z:=mul_le_mul_of_nonneg_left (show 1/2≤1-u by linarith) wp.le
      linarith
    exact cubic_two_face_weight_absorbs_mixed_terms_on_the_lower_half wp dp rp sp uh.1 half sg pp far pq T₁ mix radP (by linarith only [radQ,sq_nonneg Q])
  · have far:W/2 ≤ r:=by
      have z:=mul_le_mul_of_nonneg_left (not_le.mp half).le wp.le
      linarith
    have m':abs m ≤ g*(D/(s*r)):=by rw [mul_comm s r];exact mix
    have h:=cubic_two_face_weight_absorbs_mixed_terms_on_the_lower_half wp dp sp rp
      (sub_nonneg.mpr uh.2) (show 1-u≤1/2 by linarith) sg qp far qs T₂ m' radQ
      (show 0≤L₁ by linarith only [radP,sq_nonneg P])
    rw [(twoFaceBlend_bounds uh).2.2.2.2] at h
    linarith only [h]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.cubic_two_face_weight_absorbs_mixed_terms_throughout_the_whole_slab
