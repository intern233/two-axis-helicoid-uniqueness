import TwoAxisHelicoid.PaperAnAnalyticInterpolationOfTheDistancesToTwoOppositeSlabFacePolesIsGloballyDominatedByEachDistanceIncludingAtInfinityAndAtBothPunctures
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set

def twoFaceMixedBound (W D:ℝ):ℝ:=6*D/W*(3+2*D/W)
def twoFaceConvexCorrection (W D:ℝ):ℝ:=
  let B:=twoFaceMixedBound W D
  B^2+2*B+6*(1+2*D/W)+1

/-- All constants depend only on the pole separation and the slab width.
The mixed term is controlled by the normal component of the nearer face pole
and the normalized tangential derivative of height. -/
theorem cubic_two_face_weight_absorbs_mixed_terms_on_the_lower_half
    {W D r s u g A L₁ L₂ m:ℝ}(wp:0 < W)(dp:0 ≤ D)(rp:0 < r)(sp:0 < s)
    (upos:0 ≤ u)(half:u ≤ 1/2)(sg:0 ≤ g)(sa:0 ≤ A)(far:W/2 ≤ s)(tri:r ≤ s+D)
    (decompose:W*u ≤ r^2*A+W*r*g)(cross:abs m  ≤  g*(D/(r*s)))
    (dominant:2*A^2 ≤ L₁)(other:0 ≤ L₂):
    0 ≤ (1-twoFaceBlend u)*L₁+twoFaceBlend u*L₂+
      2*(6*u*(1-u))*m+(6-12*u)*(Real.log s-Real.log r)*g^2+
      2*twoFaceConvexCorrection W D*g^2:=by
  let K:=1+2*D/W
  let B:=twoFaceMixedBound W D
  have K0:0 ≤ K:=by dsimp [K];positivity
  have B0:0 ≤ B:=by dsimp [B,twoFaceMixedBound];positivity
  have sr:1/s ≤ 2/W:=by rw [div_le_div_iff₀ sp wp,one_mul];linarith
  have Ds:D/s ≤ 2*D/W:=by
    calc _=D*(1/s):=by ring
         _ ≤ D*(2/W):=mul_le_mul_of_nonneg_left sr dp
         _=2*D/W:=by ring
  have ratio:r/s ≤ K:=by
    apply (div_le_div_of_nonneg_right tri sp.le).trans
    dsimp [K]
    rw [add_div,div_self sp.ne']
    linarith
  have logle:Real.log r-Real.log s ≤ K:=by
    rw [←Real.log_div rp.ne' sp.ne']
    linarith only [Real.log_le_sub_one_of_pos (div_pos rp sp),ratio]
  have rel:u/(r*s) ≤ (r/s)*A/W+g/s:=by
    rw [div_le_iff₀ (mul_pos rp sp)]
    have dec:u ≤ (r^2*A+W*r*g)/W:=(le_div_iff₀ wp).mpr (by linarith only [decompose])
    apply dec.trans_eq
    field_simp
  have rel':u/(r*s) ≤ K*A/W+(2/W)*g:=by
    apply rel.trans
    have t₁:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ratio sa) wp.le
    have t₂:=mul_le_mul_of_nonneg_right sr sg
    simpa only [one_div,div_eq_mul_inv,one_mul,mul_comm g] using add_le_add t₁ t₂
  have coeff:6*u*(1-u) ≤ 6*u:=by nlinarith only [sq_nonneg u]
  have co0:0 ≤ 6*u*(1-u):=mul_nonneg (by positivity) (by linarith)
  have fac:6*u*(1-u)*(D/(r*s)) ≤ B*(A+g):=by
    calc _  ≤  6*u*(D/(r*s)):=mul_le_mul_of_nonneg_right coeff (by positivity)
         _ = (6*D)*(u/(r*s)):=by ring
         _  ≤  (6*D)*(K*A/W+(2/W)*g):=mul_le_mul_of_nonneg_left rel' (by positivity)
         _  ≤  B*(A+g):=by
           have hp:0 ≤ (6*D/W)*(2*A+K*g):=by positivity
           dsimp only [B,twoFaceMixedBound,K] at hp ⊢
           simp only [div_eq_mul_inv] at hp ⊢
           linarith only [hp]
  have mixed:-(B*(A+g)*g) ≤ 6*u*(1-u)*m:=by
    have first:=mul_le_mul_of_nonneg_left ((neg_le_abs m).trans cross) co0
    have second:=mul_le_mul_of_nonneg_right fac sg
    linarith only [first,second]
  have logcoef:0 ≤ 6-12*u:=by linarith
  have loglo:-(6*K) ≤ (6-12*u)*(Real.log s-Real.log r):=by
    have t:=mul_le_mul_of_nonneg_left logle logcoef
    have t':=(mul_le_mul_of_nonneg_right (show 6-12*u ≤ 6 by linarith) K0)
    linarith only [t,t']
  have hb:=twoFaceBlend_bounds (show u∈Icc 0 1 from ⟨upos,by linarith⟩)
  have weight:1/2 ≤ 1-twoFaceBlend u:=by
    have eq:1/2-twoFaceBlend u=(1/2-u)*(1+2*u*(1-u)):=by unfold twoFaceBlend;ring
    have h₁:0 ≤ 1/2-u:=by linarith
    have h₂:0 ≤ 1-u:=by linarith
    have pp:0 ≤ (1/2-u)*(1+2*u*(1-u)):=by positivity
    linarith
  have weighted:A^2 ≤ (1-twoFaceBlend u)*L₁:=by
    have t:=mul_le_mul_of_nonneg_left dominant (show 0≤1-twoFaceBlend u by linarith only [weight])
    have t':=mul_le_mul_of_nonneg_right weight (show 0 ≤ 2*A^2 by positivity)
    linarith
  have correction:twoFaceConvexCorrection W D=B^2+2*B+6*K+1:=rfl
  rw [correction]
  have unused:=mul_nonneg hb.1 other
  have lterm:=mul_le_mul_of_nonneg_right loglo (sq_nonneg g)
  have square:=sq_nonneg (A-B*g)
  have spare:0 ≤ (B^2+2*B+6*K+2)*g^2:=by positivity
  linarith only [weighted,unused,lterm,mixed,square,spare]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.cubic_two_face_weight_absorbs_mixed_terms_on_the_lower_half
