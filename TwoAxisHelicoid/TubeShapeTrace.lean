import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.Basic

/-!
Linear algebra of parallel surfaces.

Let `A = DP(z)` be the injective differential of a surface chart and
`B = DN(z)` the differential of a unit normal, so that `B` takes values
in the tangent plane, the Weingarten form `⟪B u, A v⟫` is symmetric, and
(for a minimal surface) its trace vanishes on every conformal pair of
the tangent plane. On the parallel surface at signed distance `t`, the
tangent map is `A + t B`. If `t ≥ 0` and `t ‖B‖ < 1` (relative to `A`),
then the Hessian of the distance function, `⟪B v, (A + tB) v⟫`, has
nonpositive trace on every conformal pair of the parallel tangent plane:
it equals `-2 a² t κ² / (1 - t² κ²)`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open scoped RealInnerProductSpace

/-- Cramer's rule for real coordinates on the complex plane. -/
theorem complex_real_cramer {u₁ u₂ : ℂ} (hdet : u₁.re*u₂.im-u₁.im*u₂.re≠0) (v : ℂ) :
    v=((v.re*u₂.im-v.im*u₂.re)/(u₁.re*u₂.im-u₁.im*u₂.re))•u₁+
      ((u₁.re*v.im-u₁.im*v.re)/(u₁.re*u₂.im-u₁.im*u₂.re))•u₂ := by
  apply Complex.ext
  · simp only [Complex.add_re,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero]
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,eq_div_iff hdet]
    ring
  · simp only [Complex.add_im,Complex.real_smul,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,add_zero]
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,eq_div_iff hdet]
    ring

/-- The real coefficient inequality behind the parallel-surface trace. -/
theorem tube_trace_coefficients {t c₁ c₂ x₁ y₁ x₂ y₂ : ℝ} (t0 : 0≤t)
    (D : 0<1-t^2*(c₁^2+c₂^2))
    (e1 : x₁*(1+t*c₁)+y₁*(t*c₂)=1) (e2 : x₁*(t*c₂)+y₁*(1-t*c₁)=0)
    (e3 : x₂*(1+t*c₁)+y₂*(t*c₂)=0) (e4 : x₂*(t*c₂)+y₂*(1-t*c₁)=1) :
    x₁*c₁+y₁*c₂+x₂*c₂-y₂*c₁≤0 := by
  have key : (1-t^2*(c₁^2+c₂^2))*(x₁*c₁+y₁*c₂+x₂*c₂-y₂*c₁)=-2*t*(c₁^2+c₂^2) := by
    linear_combination (c₁*(1-t*c₁)-t*c₂^2)*e1+(-c₁*t*c₂+c₂*(1+t*c₁))*e2+
      (c₂*(1-t*c₁)+c₁*t*c₂)*e3+(-t*c₂^2-c₁*(1+t*c₁))*e4
  by_contra pos
  push Not at pos
  have h1 : 0<(1-t^2*(c₁^2+c₂^2))*(x₁*c₁+y₁*c₂+x₂*c₂-y₂*c₁) := mul_pos D pos
  have h2 : 0≤2*t*(c₁^2+c₂^2) := by positivity
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem frame_inner {w₁ w₂ : E} {s : ℝ} (h11 : ⟪w₁,w₁⟫=s) (h22 : ⟪w₂,w₂⟫=s)
    (h12 : ⟪w₁,w₂⟫=0) (p q : ℝ) :
    ⟪p•w₁+q•w₂,w₁⟫=p*s ∧ ⟪p•w₁+q•w₂,w₂⟫=q*s := by
  have h21 : ⟪w₂,w₁⟫=0 := by rw [real_inner_comm]; exact h12
  constructor
  · rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,h11,h21]; ring
  · rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,h12,h22]; ring

/-- Two preimages of an orthogonal pair of nonzero vectors are real
linearly independent in the complex plane. -/
theorem frame_preimage_independent (A : ℂ →L[ℝ] E) {u₁ u₂ : ℂ} {a : ℝ} (apos : a≠0)
    (h11 : ⟪A u₁,A u₁⟫=a^2) (h22 : ⟪A u₂,A u₂⟫=a^2) (h12 : ⟪A u₁,A u₂⟫=0) :
    u₁.re*u₂.im-u₁.im*u₂.re≠0 := by
  intro zero
  have e1 : u₂.im•u₁-u₁.im•u₂=0 := by
    apply Complex.ext
    · simp only [Complex.sub_re,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,
        Complex.ofReal_im,zero_mul,sub_zero,Complex.zero_re]
      linear_combination zero
    · simp only [Complex.sub_im,Complex.real_smul,Complex.mul_im,Complex.ofReal_re,
        Complex.ofReal_im,zero_mul,add_zero,Complex.zero_im]
      ring
  have e2 : u₂.re•u₁-u₁.re•u₂=0 := by
    apply Complex.ext
    · simp only [Complex.sub_re,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,
        Complex.ofReal_im,zero_mul,sub_zero,Complex.zero_re]
      ring
    · simp only [Complex.sub_im,Complex.real_smul,Complex.mul_im,Complex.ofReal_re,
        Complex.ofReal_im,zero_mul,add_zero,Complex.zero_im]
      linear_combination -zero
  have g1 := congrArg (fun x => ⟪A x,A u₂⟫) e1
  have g2 := congrArg (fun x => ⟪A x,A u₂⟫) e2
  simp only [map_sub,map_smul,inner_sub_left,real_inner_smul_left,h12,h22,map_zero,
    inner_zero_left] at g1 g2
  have a2 : a^2≠0 := pow_ne_zero 2 apos
  have im0 : u₁.im=0 := by
    have : u₁.im*a^2=0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right a2
  have re0 : u₁.re=0 := by
    have : u₁.re*a^2=0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right a2
  have u0 : u₁=0 := Complex.ext re0 im0
  rw [u0,map_zero,inner_zero_left] at h11
  exact a2 h11.symm

set_option maxHeartbeats 1000000 in
/-- Nonpositive trace of the parallel-surface Hessian on conformal pairs. -/
theorem tube_shape_trace_nonpos (A B : ℂ →L[ℝ] E)
    (range : ∀ u,∃ u',A u'=B u)
    (symmetric : ∀ u v,⟪B u,A v⟫=⟪B v,A u⟫)
    (minimal : ∀ u₁ u₂,⟪A u₁,A u₂⟫=0 → ‖A u₁‖=‖A u₂‖ → ⟪B u₁,A u₁⟫+⟪B u₂,A u₂⟫=0)
    {K t : ℝ} (bound : ∀ u,‖B u‖≤K*‖A u‖) (t0 : 0≤t) (small : t*K<1)
    {v₁ v₂ : ℂ} (orthogonal : ⟪A v₁+t•B v₁,A v₂+t•B v₂⟫=0)
    (equal : ‖A v₁+t•B v₁‖=‖A v₂+t•B v₂‖) :
    ⟪B v₁,A v₁+t•B v₁⟫+⟪B v₂,A v₂+t•B v₂⟫≤0 := by
  obtain ⟨w₁,hw₁⟩ : ∃ w,w=A v₁+t•B v₁ := ⟨_,rfl⟩
  obtain ⟨w₂,hw₂⟩ : ∃ w,w=A v₂+t•B v₂ := ⟨_,rfl⟩
  rw [← hw₁,← hw₂] at orthogonal equal ⊢
  obtain ⟨a,ha⟩ : ∃ a : ℝ,a=‖w₁‖ := ⟨_,rfl⟩
  have na₂ : ‖w₂‖=a := by rw [ha,equal]
  have i11 : ⟪w₁,w₁⟫=a^2 := by rw [ha]; exact real_inner_self_eq_norm_sq w₁
  have i22 : ⟪w₂,w₂⟫=a^2 := by rw [real_inner_self_eq_norm_sq,na₂]
  by_cases azero : a=0
  · have h1 : w₁=0 := by rw [← norm_eq_zero,← ha,azero]
    have h2 : w₂=0 := by rw [← norm_eq_zero,na₂,azero]
    rw [h1,h2,inner_zero_right,inner_zero_right,add_zero]
  have a2pos : 0<a^2 := by positivity
  have a2ne : a^2≠0 := a2pos.ne'
  have frame := frame_inner i11 i22 orthogonal
  obtain ⟨b₁,hb₁⟩ := range v₁
  obtain ⟨b₂,hb₂⟩ := range v₂
  have Au₁ : A (v₁+t•b₁)=w₁ := by rw [map_add,map_smul,hb₁,hw₁]
  have Au₂ : A (v₂+t•b₂)=w₂ := by rw [map_add,map_smul,hb₂,hw₂]
  obtain ⟨u₁,hu₁⟩ : ∃ u,u=v₁+t•b₁ := ⟨_,rfl⟩
  obtain ⟨u₂,hu₂⟩ : ∃ u,u=v₂+t•b₂ := ⟨_,rfl⟩
  rw [← hu₁] at Au₁
  rw [← hu₂] at Au₂
  have trace := minimal u₁ u₂ (by rw [Au₁,Au₂]; exact orthogonal) (by rw [Au₁,Au₂]; exact equal)
  rw [Au₁,Au₂] at trace
  have sym12 : ⟪B u₁,w₂⟫=⟪B u₂,w₁⟫ := by rw [← Au₁,← Au₂]; exact symmetric u₁ u₂
  have Δne := frame_preimage_independent A azero (by rw [Au₁]; exact i11) (by rw [Au₂]; exact i22)
    (by rw [Au₁,Au₂]; exact orthogonal)
  have cramer := complex_real_cramer Δne
  have expandA (v : ℂ) : ∃ p q : ℝ,A v=p•w₁+q•w₂ ∧ v=p•u₁+q•u₂ := by
    refine ⟨_,_,?_,cramer v⟩
    conv_lhs => rw [cramer v]
    rw [map_add,map_smul,map_smul,Au₁,Au₂]
  have expandB (j : ℂ) : ∃ c d : ℝ,B j=c•w₁+d•w₂ := by
    obtain ⟨b,hb⟩ := range j
    obtain ⟨p,q,hA,_⟩ := expandA b
    exact ⟨p,q,hb ▸ hA⟩
  obtain ⟨c₁,d₁,hB₁⟩ := expandB u₁
  obtain ⟨c₂,d₂,hB₂⟩ := expandB u₂
  have k1 := frame c₁ d₁
  have k2 := frame c₂ d₂
  rw [← hB₁] at k1
  rw [← hB₂] at k2
  have hsym : d₁=c₂ := by
    have : d₁*a^2=c₂*a^2 := by rw [← k1.2,← k2.1]; exact sym12
    exact mul_right_cancel₀ a2ne this
  have htrace : d₂=-c₁ := by
    have : (c₁+d₂)*a^2=0 := by rw [add_mul,← k1.1,← k2.2]; exact trace
    linarith [(mul_eq_zero.mp this).resolve_right a2ne]
  rw [hsym] at hB₁
  rw [htrace] at hB₂
  -- Coordinates of the pair.
  obtain ⟨x₁,y₁,hA₁,hv₁⟩ := expandA v₁
  obtain ⟨x₂,y₂,hA₂,hv₂⟩ := expandA v₂
  have hBv₁ : B v₁=(x₁*c₁+y₁*c₂)•w₁+(x₁*c₂-y₁*c₁)•w₂ := by
    rw [hv₁,map_add,map_smul,map_smul,hB₁,hB₂]
    module
  have hBv₂ : B v₂=(x₂*c₁+y₂*c₂)•w₁+(x₂*c₂-y₂*c₁)•w₂ := by
    rw [hv₂,map_add,map_smul,map_smul,hB₁,hB₂]
    module
  have W₁ : w₁=(x₁*(1+t*c₁)+y₁*(t*c₂))•w₁+(x₁*(t*c₂)+y₁*(1-t*c₁))•w₂ := by
    conv_lhs => rw [hw₁]
    rw [hA₁,hBv₁]
    module
  have W₂ : w₂=(x₂*(1+t*c₁)+y₂*(t*c₂))•w₁+(x₂*(t*c₂)+y₂*(1-t*c₁))•w₂ := by
    conv_lhs => rw [hw₂]
    rw [hA₂,hBv₂]
    module
  have f1 := frame (x₁*(1+t*c₁)+y₁*(t*c₂)) (x₁*(t*c₂)+y₁*(1-t*c₁))
  have f2 := frame (x₂*(1+t*c₁)+y₂*(t*c₂)) (x₂*(t*c₂)+y₂*(1-t*c₁))
  rw [← W₁,i11] at f1
  rw [← W₂,i22,real_inner_comm,orthogonal] at f2
  have orth' : ⟪w₁,w₂⟫=0 := orthogonal
  rw [orth'] at f1
  have e1 : x₁*(1+t*c₁)+y₁*(t*c₂)=1 :=
    (mul_right_cancel₀ a2ne (by linarith [f1.1] : (x₁*(1+t*c₁)+y₁*(t*c₂))*a^2=1*a^2))
  have e2 : x₁*(t*c₂)+y₁*(1-t*c₁)=0 := (mul_eq_zero.mp f1.2.symm).resolve_right a2ne
  have e3 : x₂*(1+t*c₁)+y₂*(t*c₂)=0 := (mul_eq_zero.mp f2.1.symm).resolve_right a2ne
  have e4 : x₂*(t*c₂)+y₂*(1-t*c₁)=1 :=
    (mul_right_cancel₀ a2ne (by linarith [f2.2] : (x₂*(t*c₂)+y₂*(1-t*c₁))*a^2=1*a^2))
  -- Curvature bound gives the positive determinant.
  have apos : 0<a := lt_of_le_of_ne (by rw [ha]; exact norm_nonneg _) (Ne.symm azero)
  have hb := bound u₁
  rw [Au₁,← ha] at hb
  have K0 : 0≤K := by
    by_contra neg
    push Not at neg
    linarith [mul_neg_of_neg_of_pos neg apos,norm_nonneg (B u₁)]
  have normB : ‖B u₁‖^2=(c₁^2+c₂^2)*a^2 := by
    rw [← real_inner_self_eq_norm_sq]
    have kk := frame c₁ c₂
    rw [← hB₁] at kk
    rw [hB₁,inner_add_right,real_inner_smul_right,real_inner_smul_right,← hB₁,kk.1,kk.2]
    ring
  have curvature : c₁^2+c₂^2≤K^2 := by
    have sq : ‖B u₁‖^2≤(K*a)^2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
    rw [normB,mul_pow] at sq
    exact le_of_mul_le_mul_right sq a2pos
  have tk0 : 0≤t*K := mul_nonneg t0 K0
  have Dpos : 0<1-t^2*(c₁^2+c₂^2) := by
    have h1 : t^2*(c₁^2+c₂^2)≤t^2*K^2 := mul_le_mul_of_nonneg_left curvature (sq_nonneg t)
    have h2 : t^2*K^2<1 := by nlinarith
    linarith
  have negative := tube_trace_coefficients t0 Dpos e1 e2 e3 e4
  have value : ⟪B v₁,w₁⟫+⟪B v₂,w₂⟫=a^2*(x₁*c₁+y₁*c₂+x₂*c₂-y₂*c₁) := by
    have g1 := (frame (x₁*c₁+y₁*c₂) (x₁*c₂-y₁*c₁)).1
    have g2 := (frame (x₂*c₁+y₂*c₂) (x₂*c₂-y₂*c₁)).2
    rw [← hBv₁] at g1
    rw [← hBv₂] at g2
    rw [g1,g2]
    ring
  rw [value]
  exact mul_nonpos_of_nonneg_of_nonpos a2pos.le negative

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.complex_real_cramer
#print axioms TwoAxisHelicoid.tube_trace_coefficients
#print axioms TwoAxisHelicoid.tube_shape_trace_nonpos
