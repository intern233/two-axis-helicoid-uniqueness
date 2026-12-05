import TwoAxisHelicoid.PaperAtLargeLogarithmicRadiusEveryRadialRayInANarrowerSignedParabolicDomainHasArbitrarilyThickUniformLogarithmicTubesInsideTheFullPhysicalContinuation
import Mathlib.Analysis.Complex.Convex
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
def primarySignedFlatten (L τ:ℝ)(z:ℂ):ℂ:=(z.re:ℂ)+((τ*z.im+z.re^2/(80*L^2):ℝ):ℂ)*I
def primarySignedUnflatten (L τ:ℝ)(w:ℂ):ℂ:=(w.re:ℂ)+((τ*(w.im-w.re^2/(80*L^2)):ℝ):ℂ)*I
theorem primarySignedAngularDomain_preconnected {L k τ:ℝ}(lp:0<L)(sg:τ=1 ∨ τ= -1)(tk:0<τ/k):IsPreconnected (primarySignedAngularDomain L k):=by
  let Q:Set ℂ:={z:ℂ|4*L<z.re}∩{z:ℂ|0<z.im}
  have cv:Convex ℝ Q:=(convex_halfSpace_re_gt _).inter (convex_halfSpace_im_gt _)
  have cu:Continuous (primarySignedUnflatten L τ):=by unfold primarySignedUnflatten;fun_prop
  have inv(z:ℂ):primarySignedUnflatten L τ (primarySignedFlatten L τ z)=z:=by rcases sg with rfl|rfl <;> apply Complex.ext <;> simp only [primarySignedUnflatten,primarySignedFlatten,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_I_re,Complex.mul_I_im,neg_zero,add_zero,zero_add,one_mul,neg_one_mul] <;> ring
  have image:primarySignedUnflatten L τ '' Q=primarySignedAngularDomain L k:=by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      apply (primarySignedAngularDomain_iff_signed_bound lp sg tk _).mpr
      have wr:=hw.1
      have wi:=hw.2
      change 0<w.im at wi
      rcases sg with rfl|rfl <;> simp only [primarySignedUnflatten,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_I_re,Complex.mul_I_im,neg_zero,add_zero,zero_add,one_mul,neg_one_mul,neg_neg] <;> exact ⟨wr,by linarith⟩
    · intro hz
      obtain ⟨zr,zi⟩:=(primarySignedAngularDomain_iff_signed_bound lp sg tk _).mp hz
      refine ⟨primarySignedFlatten L τ z,?_,inv z⟩
      change 4*L<(primarySignedFlatten L τ z).re ∧ 0<(primarySignedFlatten L τ z).im
      simp only [primarySignedFlatten,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_I_re,Complex.mul_I_im,neg_zero,add_zero,zero_add]
      exact ⟨zr,by linarith only [zi]⟩
  exact image ▸ cv.isPreconnected.image _ cu.continuousOn

theorem inside_each_signed_parabolic_domain_an_arbitrarily_far_narrower_signed_domain_admits_a_global_continuous_same_leaf_extension_of_every_original_continuous_section {L k τ:ℝ}(lp:0<L)(sg:τ=1 ∨ τ= -1)(tk:0<τ/k)(X:ℝ):
    ∃S≥(1:ℝ),X<4*S ∧ ∃c:C(ℂ,ℂ),(∀z,c z∈primarySignedAngularDomain L k) ∧ ∀z∈primarySignedAngularDomain S k,c z=z:=by
  let S:=max (max (4*L+1) (X+1)) 1
  have s1:1≤S:=le_max_right _ _
  have sl:4*L+1≤S:=(le_max_left _ _).trans (le_max_left _ _)
  have sx:X+1≤S:=(le_max_right _ _).trans (le_max_left _ _)
  have sp:0<S:=zero_lt_one.trans_le s1
  let x(z:ℂ):ℝ:=max (4*L+1) z.re
  let v(z:ℂ):ℝ:=max (1:ℝ) (τ*z.im+x z^2/(80*L^2))
  let c(z:ℂ):ℂ:=(x z:ℂ)+((τ*(v z-x z^2/(80*L^2)):ℝ):ℂ)*I
  have cont:Continuous c:=by unfold c v x;fun_prop
  have re(z:ℂ):(c z).re=x z:=by simp only [c,Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_I_re,neg_zero,add_zero]
  have im(z:ℂ):τ*(c z).im=v z-(x z)^2/(80*L^2):=by rcases sg with rfl|rfl <;> simp only [c,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_I_im,zero_add,one_mul,neg_one_mul,neg_neg]
  refine ⟨S,s1,by linarith,⟨c,cont⟩,?_,?_⟩
  · intro z
    apply (primarySignedAngularDomain_iff_signed_bound lp sg tk _).mpr
    change 4*L<(c z).re ∧ -((c z).re^2/(80*L^2))<τ*(c z).im
    rw [re,im]
    exact ⟨by have a:=le_max_left (4*L+1) z.re;dsimp only [x];linarith,by have a:=le_max_left (1:ℝ) (τ*z.im+x z^2/(80*L^2));change _<max _ _ - _;linarith⟩
  · intro z hz
    obtain ⟨zr,zi⟩:=(primarySignedAngularDomain_iff_signed_bound sp sg tk _).mp hz
    have eqx:x z=z.re:=max_eq_right (by linarith)
    have wide:1+z.re^2/(80*S^2)≤z.re^2/(80*L^2):=by
      have ss:4*L≤S:=by linarith
      have r:16*L<z.re:=by linarith
      have rs:(16*L)^2≤z.re^2:=(sq_le_sq₀ (by positivity) (by linarith)).mpr r.le
      have L2:4*L^2≤S^2:=by nlinarith only [(sq_le_sq₀ (by positivity : 0≤4*L) sp.le).mpr ss,sq_nonneg L]
      have term:z.re^2/(80*S^2)≤z.re^2/(320*L^2):=div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
      apply (add_le_add le_rfl term).trans
      field_simp
      nlinarith only [rs,sq_nonneg L]
    have eqv:v z=τ*z.im+z.re^2/(80*L^2):=by dsimp only [v];rw [eqx,max_eq_right (by linarith)]
    change c z=z
    apply Complex.ext
    · exact (re _).trans eqx
    · have a:=im z
      rw [eqv,eqx,add_sub_cancel_right] at a
      rcases sg with rfl|rfl <;> simpa using a
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.primarySignedAngularDomain_preconnected
#print axioms TwoAxisHelicoid.Paper.inside_each_signed_parabolic_domain_an_arbitrarily_far_narrower_signed_domain_admits_a_global_continuous_same_leaf_extension_of_every_original_continuous_section
