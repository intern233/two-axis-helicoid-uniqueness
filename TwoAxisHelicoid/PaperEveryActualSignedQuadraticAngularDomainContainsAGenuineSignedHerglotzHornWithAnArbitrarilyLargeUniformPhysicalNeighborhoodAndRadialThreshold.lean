import TwoAxisHelicoid.PaperTheHerglotzReturnOrbitEscapeOnTheTrueExteriorHornWorksForBothSignedFullTurnsAndKeepsTheOriginalPhysicalPhaseAndIndex
import TwoAxisHelicoid.PaperTheUnionOfATwoSidedQuadraticAngularHornWithTheWholeDescendingExteriorQuadrantIsOpenStableUnderOneFullTurnAndContainsEveryRadialAngularContraction
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric Complex
open scoped Topology
/-- At any chosen radial threshold the true signed physical domain contains an entire translated analytic horn, with an arbitrary prescribed uniform material buffer. The translating and opening constants are independent of all return indices. -/
theorem every_true_signed_quadratic_angular_domain_contains_an_entire_signed_herglotz_horn_with_any_prescribed_uniform_buffer_beyond_any_radial_threshold
    {L k:ℝ}(lp:0<L)(kn:k≠0)(T D:ℝ)(tp:0≤T):
    ∃ B A:ℝ,1≤A ∧ 1≤B ∧ ∀w∈signedMaterialHorn B A k,∀z∈closedBall w T,D<z.re ∧ z∈primarySignedAngularDomain L k:=by
  let A:=20*(L+1)
  let B:=T+4*L+20*(L+1)*(T+1)+max D 0+1
  have ap:0<A:=by dsimp only [A];positivity
  have bT:T<B:=by dsimp only [B];linarith [mul_pos (show 0<20*(L+1) by positivity) (show 0<T+1 by positivity),le_max_right D 0]
  refine ⟨B,A,by dsimp only [A];linarith,by dsimp only [B];linarith [mul_pos (show 0<20*(L+1) by positivity) (show 0<T+1 by positivity),le_max_right D 0],?_⟩
  intro w hw z hz
  have dx:=abs_le.mp ((Complex.abs_re_le_norm (z-w)).trans (show ‖z-w‖≤T by simpa [mem_closedBall,dist_eq_norm] using hz))
  have dy:=abs_le.mp ((Complex.abs_im_le_norm (z-w)).trans (show ‖z-w‖≤T by simpa [mem_closedBall,dist_eq_norm] using hz))
  rw [Complex.sub_re] at dx
  rw [Complex.sub_im] at dy
  let s:=(w.re-B)^2/A^2
  have signs:(B<w.re) ∧ ((0<k ∧ -s<w.im) ∨ (k<0 ∧ w.im<s)):=by
    by_cases up:0<k
    · simp only [signedMaterialHorn,up,ite_true] at hw
      exact ⟨hw.1,Or.inl ⟨up,by simpa only [s,neg_div] using hw.2⟩⟩
    · simp only [signedMaterialHorn,up,ite_false,Set.mem_preimage] at hw
      change B<(starRingEnd ℂ w).re ∧ -((starRingEnd ℂ w).re-B)^2/A^2<(starRingEnd ℂ w).im at hw
      rw [Complex.conj_re,Complex.conj_im] at hw
      refine ⟨hw.1,Or.inr ⟨lt_of_le_of_ne (le_of_not_gt up) kn,?_⟩⟩
      dsimp only [s]
      exact (neg_lt_neg_iff.mp (by simpa only [neg_div] using hw.2))
  have wb:=signs.1
  have mm:0<20*(L+1)*(T+1):=by positivity
  have rad:4*L<z.re:=by dsimp only [B] at wb;linarith [le_max_right D 0]
  have base:20*(L+1)*(T+1)<z.re:=by dsimp only [B] at wb;linarith [le_max_right D 0]
  refine ⟨by dsimp only [B] at wb;linarith [le_max_left D 0],?_⟩
  by_cases pos:0<z.im/k
  · exact Or.inr ⟨rad,pos⟩
  apply Or.inl
  refine ⟨rad,?_⟩
  have zz:0<z.re:=by linarith
  have absim:|z.im|<s+T:=by
    rcases signs.2 with ⟨up,wy⟩|⟨dn,wy⟩
    · have zi:z.im≤0:=le_of_not_gt (fun zp=>pos (div_pos zp up))
      rw [abs_of_nonpos zi]
      linarith [dy.1]
    · have zi:0≤z.im:=le_of_not_gt (fun zn=>pos (div_pos_of_neg_of_neg zn dn))
      rw [abs_of_nonneg zi]
      linarith [dy.2]
  have denom:160*L^2≤A^2:=by dsimp only [A];nlinarith [sq_nonneg L]
  have cmp:w.re-B≤z.re:=by linarith [dx.1]
  have sc:s≤z.re^2/(160*L^2):=by
    calc s≤z.re^2/A^2:=div_le_div_of_nonneg_right (sq_le_sq' (by linarith) cmp) (sq_nonneg _)
         _≤_:=div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) denom
  have tt:T<z.re^2/(160*L^2):=by
    apply (lt_div_iff₀ (by positivity)).2
    have side:20*L*(T+1)<z.re:=by nlinarith
    have non:0≤20*L*(T+1):=by positivity
    have sq: (20*L*(T+1))^2<z.re^2:=sq_lt_sq' (by linarith) side
    nlinarith [mul_nonneg (sq_nonneg L) (sq_nonneg (T+1)),mul_nonneg (sq_nonneg L) (sq_nonneg T),mul_nonneg (sq_nonneg L) tp,sq_nonneg L]
  have id:z.re^2/(80*L^2)=z.re^2/(160*L^2)+z.re^2/(160*L^2):=by ring
  rw [id]
  linarith
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_true_signed_quadratic_angular_domain_contains_an_entire_signed_herglotz_horn_with_any_prescribed_uniform_buffer_beyond_any_radial_threshold
