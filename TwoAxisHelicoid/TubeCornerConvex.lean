import TwoAxisHelicoid.TubeProductBarrier
import TwoAxisHelicoid.TubeHessianFrame
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
Collar and mean convexity of the product barrier including the corner
`Σ ∩ sphere`.

Away from the double collar the barrier is a profile of `d` or of the ball
function. In the double collar `{d ≤ ℓ, f ≤ ℓ}` it is the product of the two
profiles: its gradient `p₂q₁ Dd + p₁q₂ Df` is nonzero by transversality
(`Dd(x)(x - x₀) < ‖x - x₀‖`), and its Hessian trace on conformal pairs killed
by the gradient is `≤ 0` by the k-condition for `d`, the concavity of `f`, the
drift log-concavity of the profile (`k ℓ ≤ 1/4`) and the product sign lemma.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Filter Topology Function Metric InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-- The k-condition for the distance at a regular collar point. -/
theorem tube_distance_k_condition {S : Set 𝔼} {x : 𝔼} (reg : TubeDistanceRegularAt S x)
    {k : ℝ} (tangential : ∀ u : 𝔼,fderiv ℝ (fun y => infDist y S) x u=0 →
      fderiv ℝ (fderiv ℝ (fun y => infDist y S)) x u u≤k*‖u‖^2)
    {w₁ w₂ : 𝔼} (orth : ⟪w₁,w₂⟫=0) (eq : ‖w₁‖=‖w₂‖) :
    fderiv ℝ (fderiv ℝ (fun y => infDist y S)) x w₁ w₁+
        fderiv ℝ (fderiv ℝ (fun y => infDist y S)) x w₂ w₂≤
      k*((fderiv ℝ (fun y => infDist y S) x w₁)^2+(fderiv ℝ (fun y => infDist y S) x w₂)^2) := by
  have sm : ContDiffAt ℝ ∞ (fun y => infDist y S) x := by
    unfold TubeDistanceRegularAt at reg
    exact reg.1
  have gr : ‖fderiv ℝ (fun y => infDist y S) x‖=1 := by
    unfold TubeDistanceRegularAt at reg
    exact reg.2.1
  have ker : fderiv ℝ (fderiv ℝ (fun y => infDist y S)) x
      ((toDual ℝ 𝔼).symm (fderiv ℝ (fun y => infDist y S) x))=0 := by
    unfold TubeDistanceRegularAt at reg
    exact reg.2.2.1
  have tr : ∀ w₁ w₂ : 𝔼,⟪w₁,w₂⟫=0 → ‖w₁‖=‖w₂‖ → fderiv ℝ (fun y => infDist y S) x w₁=0 →
      fderiv ℝ (fun y => infDist y S) x w₂=0 →
        fderiv ℝ (fderiv ℝ (fun y => infDist y S)) x w₁ w₁+
          fderiv ℝ (fderiv ℝ (fun y => infDist y S)) x w₂ w₂≤0 := by
    unfold TubeDistanceRegularAt at reg
    exact reg.2.2.2
  have dn : ∀ v,fderiv ℝ (fun y => infDist y S) x v=
      ⟪(toDual ℝ 𝔼).symm (fderiv ℝ (fun y => infDist y S) x),v⟫ := fun v => toDual_symm_apply.symm
  have unit : ‖(toDual ℝ 𝔼).symm (fderiv ℝ (fun y => infDist y S) x)‖=1 := by
    rw [LinearIsometryEquiv.norm_map,gr]
  have symm := ContDiffAt.isSymmSndFDerivAt sm (by simp)
  have H := tube_hessian_frame (fderiv ℝ (fderiv ℝ (fun y => infDist y S)) x) (fun v w => symm v w)
    unit (fun v => by rw [ker]; rfl)
    (fun u₁ u₂ h1 h2 o e => tr u₁ u₂ o e (by rw [dn]; exact h1) (by rw [dn]; exact h2))
    (fun u hu => tangential u (by rw [dn]; exact hu)) orth eq
  rw [dn w₁,dn w₂]
  exact H

variable {S Ω : Set 𝔼} {x₀ : 𝔼} {R ℓ : ℝ}

theorem tube_ball_function_fderiv_apply (x₀ : 𝔼) (R : ℝ) (x v : 𝔼) :
    fderiv ℝ (tubeBallFunction x₀ R) x v=-(1/R)*⟪x-x₀,v⟫ := by
  rw [show tubeBallFunction x₀ R=fun y => (R^2-‖y-x₀‖^2)/(2*R) from rfl,tube_ball_function_fderiv]
  simp only [_root_.smul_apply,innerSL_apply_apply,smul_eq_mul]

theorem tube_ball_function_second_apply (x₀ : 𝔼) (R : ℝ) (x w : 𝔼) :
    fderiv ℝ (fderiv ℝ (tubeBallFunction x₀ R)) x w w=-(1/R)*‖w‖^2 := by
  rw [show tubeBallFunction x₀ R=fun y => (R^2-‖y-x₀‖^2)/(2*R) from rfl]
  exact tube_ball_function_second x₀ R x w

/-- The sphere profile alone. -/
theorem tube_sphere_composite (hℓ : 0<ℓ) (hR : 0<R) {x : 𝔼} (fpos : 0<tubeBallFunction x₀ R x)
    (fsmall : tubeBallFunction x₀ R x<ℓ) (xne : x≠x₀) :
    fderiv ℝ (fun y => tubeProfile ℓ (tubeBallFunction x₀ R y)) x≠0 ∧
      ∀ w₁ w₂ : 𝔼,⟪w₁,w₂⟫=0 → ‖w₁‖=‖w₂‖ →
        fderiv ℝ (fun y => tubeProfile ℓ (tubeBallFunction x₀ R y)) x w₁=0 →
        fderiv ℝ (fun y => tubeProfile ℓ (tubeBallFunction x₀ R y)) x w₂=0 →
          fderiv ℝ (fderiv ℝ (fun y => tubeProfile ℓ (tubeBallFunction x₀ R y))) x w₁ w₁+
            fderiv ℝ (fderiv ℝ (fun y => tubeProfile ℓ (tubeBallFunction x₀ R y))) x w₂ w₂≤0 := by
  refine tube_comp_barrier (tubeProfile_contDiff ℓ)
    ((tubeBallFunction_contDiff x₀ R).contDiffAt.of_le (by simp)) ?_
    (tubeProfile_deriv_pos hℓ fpos fsmall) ?_
  · intro h
    have hx : (fderiv ℝ (tubeBallFunction x₀ R) x) (x-x₀)=0 := by
      rw [h]
      rfl
    rw [tube_ball_function_fderiv_apply,real_inner_self_eq_norm_sq] at hx
    have hn : 0<‖x-x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr xne)
    have hRi : 0<1/R := by positivity
    nlinarith [mul_pos hRi (pow_pos hn 2)]
  · intro w₁ w₂ _ _ _ _
    rw [tube_ball_function_second_apply,tube_ball_function_second_apply]
    have hRi : 0<1/R := by positivity
    nlinarith [mul_nonneg hRi.le (sq_nonneg ‖w₁‖),mul_nonneg hRi.le (sq_nonneg ‖w₂‖)]

theorem tubeProfile_deriv_nonneg_of_le {ℓ s : ℝ} (hℓ : 0<ℓ) (h0 : 0<s) (h1 : s≤ℓ) :
    0≤deriv (tubeProfile ℓ) s := by
  rcases h1.lt_or_eq with h1|h1
  · exact (tubeProfile_deriv_pos hℓ h0 h1).le
  · rw [h1,(tubeProfile_flat_at_ell hℓ).1]

theorem tubeProfile_second_zero_of_deriv_zero {ℓ s : ℝ} (hℓ : 0<ℓ) (h0 : 0<s) (h1 : s≤ℓ)
    (hq : deriv (tubeProfile ℓ) s=0) : deriv (deriv (tubeProfile ℓ)) s=0 := by
  rcases h1.lt_or_eq with h1|h1
  · exact absurd hq (tubeProfile_deriv_pos hℓ h0 h1).ne'
  · rw [h1,(tubeProfile_flat_at_ell hℓ).2]

theorem tubeProfile_eq_one_of_deriv_zero {ℓ s : ℝ} (hℓ : 0<ℓ) (h0 : 0<s) (h1 : s≤ℓ)
    (hq : deriv (tubeProfile ℓ) s=0) : tubeProfile ℓ s=1 := by
  rcases h1.lt_or_eq with h1|h1
  · exact absurd hq (tubeProfile_deriv_pos hℓ h0 h1).ne'
  · rw [h1,tubeProfile_of_ge hℓ le_rfl]

set_option maxHeartbeats 8000000 in
/-- Collar and mean convexity of the barrier, corners included. -/
theorem tubeBarrier_meanConvex_corner (hℓ : 0<ℓ) (hℓR : ℓ<R/2) (hΩ : IsOpen Ω) {k : ℝ}
    (hk : 0≤k) (hkℓ : k*ℓ≤1/4)
    (strong : ∀ x∈Ω,0 < infDist x S → infDist x S<2*ℓ →
      TubeDistanceRegularAt S x ∧ ∀ u : 𝔼,fderiv ℝ (fun y => infDist y S) x u=0 →
        fderiv ℝ (fderiv ℝ (fun y => infDist y S)) x u u≤k*‖u‖^2)
    (transversal : ∀ x∈Ω,infDist x S ≤ ℓ → R-‖x-x₀‖≤2*ℓ →
      fderiv ℝ (fun y => infDist y S) x (x-x₀)<‖x-x₀‖)
    {x : 𝔼} (pos : 0<tubeBarrier Ω S x₀ R ℓ x) (lt : tubeBarrier Ω S x₀ R ℓ x<1) :
    fderiv ℝ (tubeBarrier Ω S x₀ R ℓ) x≠0 ∧ ∀ w₁ w₂ : 𝔼,⟪w₁,w₂⟫=0 → ‖w₁‖=‖w₂‖ →
      fderiv ℝ (tubeBarrier Ω S x₀ R ℓ) x w₁=0 → fderiv ℝ (tubeBarrier Ω S x₀ R ℓ) x w₂=0 →
        fderiv ℝ (fderiv ℝ (tubeBarrier Ω S x₀ R ℓ)) x w₁ w₁+
          fderiv ℝ (fderiv ℝ (tubeBarrier Ω S x₀ R ℓ)) x w₂ w₂≤0 := by
  have hR : 0<R := by linarith
  obtain ⟨xΩ,xB,dpos⟩ := tubeBarrier_pos hR hℓ pos
  have cd : Continuous (fun y => infDist y S) := continuous_infDist_pt S
  have cf : Continuous (tubeBallFunction x₀ R) := (tubeBallFunction_contDiff x₀ R).continuous
  have fpos : 0<tubeBallFunction x₀ R x := (tubeBallFunction_pos_iff hR).2 xB
  by_cases far : ℓ< infDist x S
  · -- only the sphere profile is active
    have inner1 : tubeInnerFactor Ω S ℓ x=1 := by
      rw [tubeInnerFactor_of_mem xΩ,tubeProfile_of_ge hℓ far.le]
    have ballLt : tubeProfile ℓ (tubeBallFunction x₀ R x)<1 := by
      unfold tubeBarrier tubeBallFactor at lt
      rwa [inner1,one_mul] at lt
    have fsmall := tubeProfile_lt_one hℓ ballLt
    have eq : tubeBarrier Ω S x₀ R ℓ=ᶠ[𝓝 x] fun y => tubeProfile ℓ (tubeBallFunction x₀ R y) := by
      filter_upwards [hΩ.mem_nhds xΩ,cd.continuousAt.eventually (lt_mem_nhds far)] with y hy hy'
      unfold tubeBarrier tubeBallFactor
      rw [tubeInnerFactor_of_mem hy,tubeProfile_of_ge hℓ hy'.le,one_mul]
    have xne : x≠x₀ := by
      intro h
      rw [h,tubeBallFunction_self x₀ hR] at fsmall
      linarith
    exact tube_barrier_transfer eq (tube_sphere_composite hℓ hR fpos fsmall xne)
  by_cases inside : ℓ<tubeBallFunction x₀ R x
  · -- only the distance profile is active
    have ball1 : tubeBallFactor x₀ R ℓ x=1 := tubeProfile_of_ge hℓ inside.le
    have innerLt : tubeProfile ℓ (infDist x S)<1 := by
      unfold tubeBarrier at lt
      rwa [ball1,mul_one,tubeInnerFactor_of_mem xΩ] at lt
    have dsmall := tubeProfile_lt_one hℓ innerLt
    have eq : tubeBarrier Ω S x₀ R ℓ=ᶠ[𝓝 x] fun y => tubeProfile ℓ (infDist y S) := by
      filter_upwards [hΩ.mem_nhds xΩ,cf.continuousAt.eventually (lt_mem_nhds inside)] with y hy hy'
      unfold tubeBarrier tubeBallFactor
      rw [tubeInnerFactor_of_mem hy,tubeProfile_of_ge hℓ hy'.le,mul_one]
    obtain ⟨⟨sm,gr,_,tr⟩,_⟩ := strong x xΩ dpos (by linarith)
    apply tube_barrier_transfer eq
    refine tube_comp_barrier (tubeProfile_contDiff ℓ) (sm.of_le (by simp)) ?_
      (tubeProfile_deriv_pos hℓ dpos dsmall) tr
    intro h
    rw [h,norm_zero] at gr
    exact zero_ne_one gr
  -- the double collar
  push Not at far inside
  obtain ⟨reg,tang⟩ := strong x xΩ dpos (by linarith)
  have sm : ContDiffAt ℝ ∞ (fun y => infDist y S) x := by
    unfold TubeDistanceRegularAt at reg
    exact reg.1
  have gr : ‖fderiv ℝ (fun y => infDist y S) x‖=1 := by
    unfold TubeDistanceRegularAt at reg
    exact reg.2.1
  have eq : tubeBarrier Ω S x₀ R ℓ=ᶠ[𝓝 x]
      fun y => tubeProfile ℓ (infDist y S)*tubeProfile ℓ (tubeBallFunction x₀ R y) := by
    filter_upwards [hΩ.mem_nhds xΩ] with y hy
    unfold tubeBarrier tubeBallFactor
    rw [tubeInnerFactor_of_mem hy]
  have gd : ContDiffAt ℝ 2 (fun y => infDist y S) x := sm.of_le (by simp)
  have gf : ContDiffAt ℝ 2 (tubeBallFunction x₀ R) x :=
    (tubeBallFunction_contDiff x₀ R).contDiffAt.of_le (by simp)
  have s₁ : ContDiffAt ℝ 2 (fun y => tubeProfile ℓ (infDist y S)) x :=
    ((tubeProfile_contDiff ℓ).contDiffAt.comp x sm).of_le (by simp)
  have s₂ : ContDiffAt ℝ 2 (fun y => tubeProfile ℓ (tubeBallFunction x₀ R y)) x :=
    (((tubeProfile_contDiff ℓ).comp (tubeBallFunction_contDiff x₀ R)).contDiffAt).of_le (by simp)
  obtain ⟨D1,D2⟩ := tube_mul_second s₁ s₂
  have Dh₁ := (tube_comp_fderiv_eventually (tubeProfile_contDiff ℓ) gd).self_of_nhds
  have Dh₂ := (tube_comp_fderiv_eventually (tubeProfile_contDiff ℓ) gf).self_of_nhds
  have D2h₁ := tube_comp_second (tubeProfile_contDiff ℓ) gd
  have D2h₂ := tube_comp_second (tubeProfile_contDiff ℓ) gf
  have e2 : fderiv ℝ (tubeBarrier Ω S x₀ R ℓ)=ᶠ[𝓝 x]
      fderiv ℝ (fun y => tubeProfile ℓ (infDist y S)*tubeProfile ℓ (tubeBallFunction x₀ R y)) := by
    filter_upwards [eq.eventuallyEq_nhds] with y hy
    exact hy.fderiv_eq
  have Dδ : ∀ v,fderiv ℝ (tubeBarrier Ω S x₀ R ℓ) x v=
      tubeProfile ℓ (infDist x S)*deriv (tubeProfile ℓ) (tubeBallFunction x₀ R x)*
          (fderiv ℝ (tubeBallFunction x₀ R) x v)+
        tubeProfile ℓ (tubeBallFunction x₀ R x)*deriv (tubeProfile ℓ) (infDist x S)*
          (fderiv ℝ (fun y => infDist y S) x v) := by
    intro v
    rw [eq.fderiv_eq,D1,Dh₁,Dh₂]
    simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul]
    ring
  have D2δ : ∀ w,fderiv ℝ (fderiv ℝ (tubeBarrier Ω S x₀ R ℓ)) x w w=
      tubeProfile ℓ (infDist x S)*(deriv (deriv (tubeProfile ℓ)) (tubeBallFunction x₀ R x)*
          (fderiv ℝ (tubeBallFunction x₀ R) x w*fderiv ℝ (tubeBallFunction x₀ R) x w)+
        deriv (tubeProfile ℓ) (tubeBallFunction x₀ R x)*
          fderiv ℝ (fderiv ℝ (tubeBallFunction x₀ R)) x w w)+
      tubeProfile ℓ (tubeBallFunction x₀ R x)*(deriv (deriv (tubeProfile ℓ)) (infDist x S)*
          (fderiv ℝ (fun y => infDist y S) x w*fderiv ℝ (fun y => infDist y S) x w)+
        deriv (tubeProfile ℓ) (infDist x S)*fderiv ℝ (fderiv ℝ (fun y => infDist y S)) x w w)+
      2*(deriv (tubeProfile ℓ) (infDist x S)*fderiv ℝ (fun y => infDist y S) x w*
        (deriv (tubeProfile ℓ) (tubeBallFunction x₀ R x)*fderiv ℝ (tubeBallFunction x₀ R) x w)) := by
    intro w
    rw [e2.fderiv_eq,D2 w,D2h₁ w,D2h₂ w,Dh₁,Dh₂]
    simp only [_root_.smul_apply,smul_eq_mul]
  -- notation
  generalize hp₁ : tubeProfile ℓ (infDist x S)=p₁ at Dδ D2δ
  generalize hp₂ : tubeProfile ℓ (tubeBallFunction x₀ R x)=p₂ at Dδ D2δ
  generalize hq₁ : deriv (tubeProfile ℓ) (infDist x S)=q₁ at Dδ D2δ
  generalize hq₂ : deriv (tubeProfile ℓ) (tubeBallFunction x₀ R x)=q₂ at Dδ D2δ
  generalize hr₁ : deriv (deriv (tubeProfile ℓ)) (infDist x S)=r₁ at D2δ
  generalize hr₂ : deriv (deriv (tubeProfile ℓ)) (tubeBallFunction x₀ R x)=r₂ at D2δ
  have p₁pos : 0<p₁ := by rw [← hp₁]; exact (tubeProfile_pos_iff hℓ).2 dpos
  have p₂pos : 0<p₂ := by rw [← hp₂]; exact (tubeProfile_pos_iff hℓ).2 fpos
  have q₁0 : 0≤q₁ := by rw [← hq₁]; exact tubeProfile_deriv_nonneg_of_le hℓ dpos far
  have q₂0 : 0≤q₂ := by rw [← hq₂]; exact tubeProfile_deriv_nonneg_of_le hℓ fpos inside
  have z₁ : q₁=0 → r₁=0 := fun h => by
    rw [← hr₁]
    exact tubeProfile_second_zero_of_deriv_zero hℓ dpos far (by rw [hq₁]; exact h)
  have z₂ : q₂=0 → r₂=0 := fun h => by
    rw [← hr₂]
    exact tubeProfile_second_zero_of_deriv_zero hℓ fpos inside (by rw [hq₂]; exact h)
  have c₁ : p₁*r₁+k*p₁*q₁≤q₁^2 := by
    rw [← hp₁,← hr₁,← hq₁]
    exact tubeProfile_second_ineq hℓ dpos far hk hkℓ
  have c₂ : p₂*r₂≤q₂^2 := by
    have := tubeProfile_second_ineq hℓ fpos inside le_rfl (by linarith : (0:ℝ)*ℓ≤1/4)
    rw [hp₂,hr₂,hq₂] at this
    linarith
  refine ⟨?_,?_⟩
  · -- the gradient does not vanish
    intro h
    have hv : ∀ v,fderiv ℝ (tubeBarrier Ω S x₀ R ℓ) x v=0 := fun v => by rw [h]; rfl
    obtain ⟨n,hn⟩ : ∃ n,n=(toDual ℝ 𝔼).symm (fderiv ℝ (fun y => infDist y S) x) := ⟨_,rfl⟩
    have dn : ∀ v,fderiv ℝ (fun y => infDist y S) x v=⟪n,v⟫ := fun v => by
      rw [hn]
      exact toDual_symm_apply.symm
    have unit : ‖n‖=1 := by rw [hn,LinearIsometryEquiv.norm_map,gr]
    have dnn : fderiv ℝ (fun y => infDist y S) x n=1 := by
      rw [dn,real_inner_self_eq_norm_sq,unit,one_pow]
    obtain ⟨D,hD⟩ : ∃ D,D=fderiv ℝ (fun y => infDist y S) x (x-x₀) := ⟨_,rfl⟩
    have eqn := hv n
    rw [Dδ,tube_ball_function_fderiv_apply,dnn,real_inner_comm,← dn,← hD] at eqn
    have eqx := hv (x-x₀)
    rw [Dδ,tube_ball_function_fderiv_apply,real_inner_self_eq_norm_sq,← hD] at eqx
    have near : R-‖x-x₀‖≤2*ℓ := by
      have := tubeBallFunction_ge_half hR xB.le
      linarith
    have tv := transversal x xΩ far near
    rw [← hD] at tv
    rcases q₂0.lt_or_eq with q2|q2
    · have hRi : 0<1/R := by positivity
      have c : 0<p₁*q₂*(1/R) := by positivity
      have Dnn : 0≤D := by
        by_contra hneg
        push Not at hneg
        nlinarith [mul_nonneg p₂pos.le q₁0]
      have sq : D^2=‖x-x₀‖^2 := by
        have e1 : p₂*q₁=p₁*q₂*(1/R)*D := by linarith
        have e2 : p₂*q₁*D=p₁*q₂*(1/R)*‖x-x₀‖^2 := by linarith
        have : p₁*q₂*(1/R)*(D^2-‖x-x₀‖^2)=0 := by nlinarith
        have := (mul_eq_zero.mp this).resolve_left c.ne'
        linarith
      have : D=‖x-x₀‖ := by
        have := (sq_eq_sq₀ Dnn (norm_nonneg _)).mp sq
        exact this
      linarith
    · subst q2
      have q1 : q₁=0 := by
        have : p₂*q₁=0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left p₂pos.ne'
      have one₁ := tubeProfile_eq_one_of_deriv_zero hℓ dpos far (by rw [hq₁]; exact q1)
      have one₂ := tubeProfile_eq_one_of_deriv_zero hℓ fpos inside (by rw [hq₂])
      unfold tubeBarrier tubeBallFactor at lt
      rw [tubeInnerFactor_of_mem xΩ,one₁,one₂,mul_one] at lt
      exact lt_irrefl _ lt
  · -- the trace on conformal pairs killed by the gradient
    intro w₁ w₂ o e h₁ h₂
    rw [D2δ,D2δ]
    have k1 := tube_distance_k_condition reg tang o e
    have g2 : fderiv ℝ (fderiv ℝ (tubeBallFunction x₀ R)) x w₁ w₁+
        fderiv ℝ (fderiv ℝ (tubeBallFunction x₀ R)) x w₂ w₂≤0 := by
      rw [tube_ball_function_second_apply,tube_ball_function_second_apply]
      have hRi : 0<1/R := by positivity
      nlinarith [mul_nonneg hRi.le (sq_nonneg ‖w₁‖),mul_nonneg hRi.le (sq_nonneg ‖w₂‖)]
    rw [Dδ] at h₁ h₂
    have alg := tube_product_algebra (b₁ := fderiv ℝ (tubeBallFunction x₀ R) x w₁)
      (b₂ := fderiv ℝ (tubeBallFunction x₀ R) x w₂) p₁pos p₂pos q₁0 q₂0 z₁ z₂ c₁ c₂ k1 g2
      (by linarith [h₁]) (by linarith [h₂])
    nlinarith [alg]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.tube_distance_k_condition
#print axioms TwoAxisHelicoid.tubeBarrier_meanConvex_corner
