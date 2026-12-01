import TwoAxisHelicoid.TubeRegionBarrier
import TwoAxisHelicoid.TubeTransitionSecond

/-!
Ingredients of the corner analysis of the product barrier.

* The second derivative of a product of two `C²` functions.
* Derivatives of the profile `tubeProfile ℓ` and its drift log-concavity
  `φ φ'' + k φ φ' ≤ φ'²` on `(0, ℓ]` when `k ℓ ≤ 1/4`.
* The algebraic sign lemma: on a conformal pair killed by
  `D(φ(g₁)φ(g₂)) = p₂q₁ Dg₁ + p₁q₂ Dg₂`, the trace of the product Hessian is
  `≤ 0` once `Σ D²g₁ ≤ k Σ (Dg₁ w)²`, `Σ D²g₂ ≤ 0` and the two profile
  inequalities hold.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Filter Topology Function Metric
open scoped Topology ContDiff RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-- First and second derivatives of a product. -/
theorem tube_mul_second {h₁ h₂ : 𝔼 → ℝ} {x : 𝔼} (s₁ : ContDiffAt ℝ 2 h₁ x)
    (s₂ : ContDiffAt ℝ 2 h₂ x) :
    fderiv ℝ (fun y => h₁ y*h₂ y) x=h₁ x•fderiv ℝ h₂ x+h₂ x•fderiv ℝ h₁ x ∧
      ∀ w : 𝔼,fderiv ℝ (fderiv ℝ (fun y => h₁ y*h₂ y)) x w w=
        h₁ x*fderiv ℝ (fderiv ℝ h₂) x w w+h₂ x*fderiv ℝ (fderiv ℝ h₁) x w w+
          2*(fderiv ℝ h₁ x w*fderiv ℝ h₂ x w) := by
  have near₁ : ∀ᶠ y in 𝓝 x,DifferentiableAt ℝ h₁ y :=
    (s₁.eventually (by simp)).mono fun y h => h.differentiableAt (by norm_num)
  have near₂ : ∀ᶠ y in 𝓝 x,DifferentiableAt ℝ h₂ y :=
    (s₂.eventually (by simp)).mono fun y h => h.differentiableAt (by norm_num)
  have first : fderiv ℝ (fun y => h₁ y*h₂ y)=ᶠ[𝓝 x]
      fun y => h₁ y•fderiv ℝ h₂ y+h₂ y•fderiv ℝ h₁ y := by
    filter_upwards [near₁,near₂] with y d1 d2
    exact (fderiv_mul d1 d2 : fderiv ℝ (fun y => h₁ y*h₂ y) y=_)
  refine ⟨first.self_of_nhds,fun w => ?_⟩
  rw [first.fderiv_eq]
  have dh₁ : HasFDerivAt h₁ (fderiv ℝ h₁ x) x := (s₁.differentiableAt (by norm_num)).hasFDerivAt
  have dh₂ : HasFDerivAt h₂ (fderiv ℝ h₂ x) x := (s₂.differentiableAt (by norm_num)).hasFDerivAt
  have F₁ : HasFDerivAt (fderiv ℝ h₁) (fderiv ℝ (fderiv ℝ h₁) x) x :=
    ((s₁.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have F₂ : HasFDerivAt (fderiv ℝ h₂) (fderiv ℝ (fderiv ℝ h₂) x) x :=
    ((s₂.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have prod : HasFDerivAt (fun y => h₁ y•fderiv ℝ h₂ y+h₂ y•fderiv ℝ h₁ y)
      ((h₁ x•fderiv ℝ (fderiv ℝ h₂) x+(fderiv ℝ h₁ x).smulRight (fderiv ℝ h₂ x))+
        (h₂ x•fderiv ℝ (fderiv ℝ h₁) x+(fderiv ℝ h₂ x).smulRight (fderiv ℝ h₁ x))) x :=
    (dh₁.smul F₂).add (dh₂.smul F₁)
  rw [prod.fderiv]
  simp only [_root_.add_apply,_root_.smul_apply,ContinuousLinearMap.smulRight_apply,smul_eq_mul]
  ring

theorem tubeProfile_deriv_eq (ℓ s : ℝ) :
    deriv (tubeProfile ℓ) s=deriv Real.smoothTransition (s/ℓ)*(1/ℓ) := by
  have hψ : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (s/ℓ)) (s/ℓ) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num) (s/ℓ)).hasDerivAt
  exact (hψ.comp s ((hasDerivAt_id s).div_const ℓ)).deriv

theorem tubeProfile_second_eq (ℓ s : ℝ) :
    deriv (deriv (tubeProfile ℓ)) s=deriv (deriv Real.smoothTransition) (s/ℓ)*(1/ℓ)*(1/ℓ) := by
  have eq : deriv (tubeProfile ℓ)=fun s => deriv Real.smoothTransition (s/ℓ)*(1/ℓ) :=
    funext (tubeProfile_deriv_eq ℓ)
  rw [eq]
  have d1 := (contDiff_infty_iff_deriv.mp (Real.smoothTransition.contDiff (n := ⊤))).2
  have hψ' : HasDerivAt (deriv Real.smoothTransition)
      (deriv (deriv Real.smoothTransition) (s/ℓ)) (s/ℓ) :=
    (d1.differentiable (by simp) (s/ℓ)).hasDerivAt
  exact ((hψ'.comp s ((hasDerivAt_id s).div_const ℓ)).mul_const (1/ℓ)).deriv

/-- The profile's slope vanishes to second order at the flat level. -/
theorem tubeProfile_flat_at_ell {ℓ : ℝ} (hℓ : 0<ℓ) :
    deriv (tubeProfile ℓ) ℓ=0 ∧ deriv (deriv (tubeProfile ℓ)) ℓ=0 := by
  have one : ℓ/ℓ=1 := div_self hℓ.ne'
  obtain ⟨a,b⟩ := tube_smoothTransition_deriv_of_one_le (le_refl (1:ℝ))
  rw [tubeProfile_deriv_eq,tubeProfile_second_eq,one,a,b]
  simp

/-- Drift log-concavity of the profile on `(0, ℓ]`. -/
theorem tubeProfile_second_ineq {ℓ s k : ℝ} (hℓ : 0<ℓ) (h0 : 0<s) (h1 : s≤ℓ) (hk : 0≤k)
    (hkℓ : k*ℓ≤1/4) :
    tubeProfile ℓ s*deriv (deriv (tubeProfile ℓ)) s+
      k*tubeProfile ℓ s*deriv (tubeProfile ℓ) s≤(deriv (tubeProfile ℓ) s)^2 := by
  rcases h1.lt_or_eq with h1|h1
  · rw [tubeProfile_second_eq,tubeProfile_deriv_eq]
    have t0 : 0<s/ℓ := div_pos h0 hℓ
    have t1 : s/ℓ<1 := (div_lt_one hℓ).2 h1
    have ineq := tube_smoothTransition_second_ineq t0 t1 (mul_nonneg hk hℓ.le) hkℓ
    unfold tubeProfile
    generalize Real.smoothTransition (s/ℓ)=p at ineq ⊢
    generalize deriv Real.smoothTransition (s/ℓ)=q at ineq ⊢
    generalize deriv (deriv Real.smoothTransition) (s/ℓ)=r at ineq ⊢
    have e : p*(r*(1/ℓ)*(1/ℓ))+k*p*(q*(1/ℓ))-(q*(1/ℓ))^2=
        (p*r+k*ℓ*p*q-q^2)/ℓ^2 := by
      field_simp
    have : (p*r+k*ℓ*p*q-q^2)/ℓ^2≤0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    linarith
  · subst h1
    obtain ⟨a,b⟩ := tubeProfile_flat_at_ell hℓ
    rw [a,b]
    simp

/-- The sign of the product Hessian on a pair killed by its gradient. -/
theorem tube_product_algebra {p₁ p₂ q₁ q₂ r₁ r₂ k G₁ G₂ a₁ a₂ b₁ b₂ : ℝ}
    (hp₁ : 0<p₁) (hp₂ : 0<p₂) (hq₁ : 0≤q₁) (hq₂ : 0≤q₂)
    (z₁ : q₁=0 → r₁=0) (z₂ : q₂=0 → r₂=0)
    (c₁ : p₁*r₁+k*p₁*q₁≤q₁^2) (c₂ : p₂*r₂≤q₂^2)
    (g₁ : G₁≤k*(a₁^2+a₂^2)) (g₂ : G₂≤0)
    (e₁ : p₂*q₁*a₁+p₁*q₂*b₁=0) (e₂ : p₂*q₁*a₂+p₁*q₂*b₂=0) :
    p₂*(r₁*(a₁^2+a₂^2)+q₁*G₁)+p₁*(r₂*(b₁^2+b₂^2)+q₂*G₂)+2*q₁*q₂*(a₁*b₁+a₂*b₂)≤0 := by
  rcases hq₂.lt_or_eq with q2|q2
  · have f₁ : p₁*q₂*b₁=-(p₂*q₁*a₁) := by linarith
    have f₂ : p₁*q₂*b₂=-(p₂*q₁*a₂) := by linarith
    have B : p₁^2*q₂^2*(b₁^2+b₂^2)=p₂^2*q₁^2*(a₁^2+a₂^2) := by
      have h1 : (p₁*q₂*b₁)^2=(p₂*q₁*a₁)^2 := by rw [f₁]; ring
      have h2 : (p₁*q₂*b₂)^2=(p₂*q₁*a₂)^2 := by rw [f₂]; ring
      nlinarith [h1,h2]
    have Cc : p₁*q₂*(a₁*b₁+a₂*b₂)=-(p₂*q₁*(a₁^2+a₂^2)) := by
      have : p₁*q₂*(a₁*b₁+a₂*b₂)=a₁*(p₁*q₂*b₁)+a₂*(p₁*q₂*b₂) := by ring
      rw [this,f₁,f₂]
      ring
    set A := a₁^2+a₂^2 with hA
    have A0 : 0≤A := by positivity
    have key : p₁*q₂^2*(p₂*(r₁*A+q₁*G₁)+p₁*(r₂*(b₁^2+b₂^2)+q₂*G₂)+2*q₁*q₂*(a₁*b₁+a₂*b₂))=
        p₁*p₂*q₂^2*r₁*A+p₁*p₂*q₁*q₂^2*G₁+r₂*p₂^2*q₁^2*A+p₁^2*q₂^3*G₂-2*p₂*q₁^2*q₂^2*A := by
      linear_combination r₂*B+2*q₁*q₂^2*Cc
    have t1 : p₁*p₂*q₁*q₂^2*G₁≤p₁*p₂*q₁*q₂^2*(k*A) :=
      mul_le_mul_of_nonneg_left g₁ (by positivity)
    have t2 : p₁^2*q₂^3*G₂≤0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) g₂
    have t3 : p₂*q₂^2*A*(p₁*r₁+k*p₁*q₁)≤p₂*q₂^2*A*q₁^2 :=
      mul_le_mul_of_nonneg_left c₁ (by positivity)
    have t4 : p₂*q₁^2*A*(p₂*r₂)≤p₂*q₁^2*A*q₂^2 :=
      mul_le_mul_of_nonneg_left c₂ (by positivity)
    have total : p₁*q₂^2*(p₂*(r₁*A+q₁*G₁)+p₁*(r₂*(b₁^2+b₂^2)+q₂*G₂)+
        2*q₁*q₂*(a₁*b₁+a₂*b₂))≤0 := by
      rw [key]
      nlinarith [t1,t2,t3,t4]
    by_contra h
    push Not at h
    have := mul_pos (by positivity : 0<p₁*q₂^2) h
    linarith
  · subst q2
    have r2 := z₂ rfl
    subst r2
    rcases hq₁.lt_or_eq with q1|q1
    · have a1 : a₁=0 := by
        have : p₂*q₁*a₁=0 := by linarith
        rcases mul_eq_zero.mp this with h|h
        · exact absurd h (by positivity)
        · exact h
      have a2 : a₂=0 := by
        have : p₂*q₁*a₂=0 := by linarith
        rcases mul_eq_zero.mp this with h|h
        · exact absurd h (by positivity)
        · exact h
      subst a1
      subst a2
      have : G₁≤0 := by simpa using g₁
      nlinarith [mul_nonneg hp₂.le q1.le]
    · subst q1
      have r1 := z₁ rfl
      subst r1
      simp

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.tube_mul_second
#print axioms TwoAxisHelicoid.tubeProfile_second_ineq
#print axioms TwoAxisHelicoid.tube_product_algebra
