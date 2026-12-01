import TwoAxisHelicoid.TubeDistanceRegular
import TwoAxisHelicoid.ConformalBarrierDisk
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
Rigidity of the mean convexity of the parallel surfaces of a minimal surface,
and the planar alternative of interior avoidance (branch-point study §4.1,
step 5).

On the parallel surface at distance `t > 0` the Hessian of the distance has
trace `-2a²tκ²/(1-t²κ²)` on conformal pairs (`tube_shape_trace_nonpos`). The
equality case: a vanishing trace on one nonzero conformal pair forces `κ = 0`,
so the Weingarten map vanishes (`tube_interior_avoid_shape_trace_rigid`), and
then the whole Hessian of the distance vanishes at that point
(`tube_interior_avoid_rigid_at`, `tube_interior_avoid_rigid_compact`).

`tube_interior_avoid_parallel_planar`: a conformal harmonic disk lying in a
parallel surface `{d = c}`, where the distance is regular and rigid, lies in
an affine plane. On the open disk `d∘X` is constant, so its gradient and
Laplacian vanish; the Laplacian is the Hessian trace on the conformal pair
`(X_x, X_y)`, which is orthogonal to `∇d`; rigidity (or `DX = 0` at branch
points) gives `D(∇d∘X) = 0`, so the unit normal `∇d∘X` is constant and
`⟪∇d, X⟫` is constant.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Filter Topology Function Metric InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-- The equality case of the parallel-surface trace coefficients. -/
theorem tube_interior_avoid_trace_coefficients_rigid {t c₁ c₂ x₁ y₁ x₂ y₂ : ℝ} (t0 : 0 < t)
    (e1 : x₁*(1+t*c₁)+y₁*(t*c₂)=1) (e2 : x₁*(t*c₂)+y₁*(1-t*c₁)=0)
    (e3 : x₂*(1+t*c₁)+y₂*(t*c₂)=0) (e4 : x₂*(t*c₂)+y₂*(1-t*c₁)=1)
    (zero : x₁*c₁+y₁*c₂+x₂*c₂-y₂*c₁=0) : c₁=0 ∧ c₂=0 := by
  have key : (1-t^2*(c₁^2+c₂^2))*(x₁*c₁+y₁*c₂+x₂*c₂-y₂*c₁)=-2*t*(c₁^2+c₂^2) := by
    linear_combination (c₁*(1-t*c₁)-t*c₂^2)*e1+(-c₁*t*c₂+c₂*(1+t*c₁))*e2+
      (c₂*(1-t*c₁)+c₁*t*c₂)*e3+(-t*c₂^2-c₁*(1+t*c₁))*e4
  rw [zero,mul_zero] at key
  have sum0 : c₁^2+c₂^2=0 := by
    have h : t*(c₁^2+c₂^2)=0 := by linarith
    exact (mul_eq_zero.mp h).resolve_left t0.ne'
  have s1 : c₁^2=0 := by nlinarith [sq_nonneg c₁,sq_nonneg c₂]
  have s2 : c₂^2=0 := by nlinarith [sq_nonneg c₁,sq_nonneg c₂]
  exact ⟨(pow_eq_zero_iff two_ne_zero).mp s1,(pow_eq_zero_iff two_ne_zero).mp s2⟩

section Linear

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

set_option maxHeartbeats 1000000 in
/-- **Equality case of `tube_shape_trace_nonpos`.** At positive parallel
distance, a vanishing Hessian trace on one nonzero conformal pair of the
parallel tangent plane forces the Weingarten map to vanish. -/
theorem tube_interior_avoid_shape_trace_rigid (A B : ℂ →L[ℝ] E)
    (range : ∀ u,∃ u',A u'=B u)
    (symmetric : ∀ u v,⟪B u,A v⟫=⟪B v,A u⟫)
    (minimal : ∀ u₁ u₂,⟪A u₁,A u₂⟫=0 → ‖A u₁‖=‖A u₂‖ → ⟪B u₁,A u₁⟫+⟪B u₂,A u₂⟫=0)
    {t : ℝ} (t0 : 0 < t) {v₁ v₂ : ℂ} (orthogonal : ⟪A v₁+t•B v₁,A v₂+t•B v₂⟫=0)
    (equal : ‖A v₁+t•B v₁‖=‖A v₂+t•B v₂‖) (nonzero : A v₁+t•B v₁≠0)
    (zero : ⟪B v₁,A v₁+t•B v₁⟫+⟪B v₂,A v₂+t•B v₂⟫=0) : ∀ u,B u=0 := by
  obtain ⟨w₁,hw₁⟩ : ∃ w,w=A v₁+t•B v₁ := ⟨_,rfl⟩
  obtain ⟨w₂,hw₂⟩ : ∃ w,w=A v₂+t•B v₂ := ⟨_,rfl⟩
  rw [← hw₁,← hw₂] at orthogonal equal zero
  rw [← hw₁] at nonzero
  obtain ⟨a,ha⟩ : ∃ a : ℝ,a=‖w₁‖ := ⟨_,rfl⟩
  have na₂ : ‖w₂‖=a := by rw [ha,equal]
  have i11 : ⟪w₁,w₁⟫=a^2 := by rw [ha]; exact real_inner_self_eq_norm_sq w₁
  have i22 : ⟪w₂,w₂⟫=a^2 := by rw [real_inner_self_eq_norm_sq,na₂]
  have azero : a≠0 := by rw [ha]; exact norm_ne_zero_iff.mpr nonzero
  have a2pos : 0 < a^2 := by positivity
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
  have value : ⟪B v₁,w₁⟫+⟪B v₂,w₂⟫=a^2*(x₁*c₁+y₁*c₂+x₂*c₂-y₂*c₁) := by
    have g1 := (frame (x₁*c₁+y₁*c₂) (x₁*c₂-y₁*c₁)).1
    have g2 := (frame (x₂*c₁+y₂*c₂) (x₂*c₂-y₂*c₁)).2
    rw [← hBv₁] at g1
    rw [← hBv₂] at g2
    rw [g1,g2]
    ring
  rw [value] at zero
  have X0 : x₁*c₁+y₁*c₂+x₂*c₂-y₂*c₁=0 := (mul_eq_zero.mp zero).resolve_left a2ne
  obtain ⟨c10,c20⟩ := tube_interior_avoid_trace_coefficients_rigid t0 e1 e2 e3 e4 X0
  have B₁0 : B u₁=0 := by rw [hB₁,c10,c20]; simp
  have B₂0 : B u₂=0 := by rw [hB₂,c10,c20]; simp
  intro u
  obtain ⟨p,q,_,hu⟩ := expandA u
  rw [hu,map_add,map_smul,map_smul,B₁0,B₂0,smul_zero,smul_zero,add_zero]

end Linear

/-- The equality case for a normal coordinate of either sign. -/
theorem tube_interior_avoid_signed_shape_rigid {A B : ℂ →L[ℝ] 𝔼} {N : 𝔼} {Z : 𝔼 →L[ℝ] ℂ}
    {σ t τ : ℝ} (hσ : σ=1 ∨ σ=-1) (ht : τ=σ*t) (t0 : 0 < t)
    (range : ∀ u,∃ u',A u'=B u) (symmetric : ∀ u v,⟪B u,A v⟫=⟪B v,A u⟫)
    (minimal : ∀ u₁ u₂,⟪A u₁,A u₂⟫=0 → ‖A u₁‖=‖A u₂‖ → ⟪B u₁,A u₁⟫+⟪B u₂,A u₂⟫=0)
    (tangent : ∀ w,⟪N,w⟫=0 → w=A (Z w)+τ•B (Z w))
    {w₁ w₂ : 𝔼} (orth : ⟪w₁,w₂⟫=0) (eq : ‖w₁‖=‖w₂‖) (h₁ : ⟪N,w₁⟫=0) (h₂ : ⟪N,w₂⟫=0)
    (nonzero : w₁≠0) (zero : σ*⟪B (Z w₁),w₁⟫+σ*⟪B (Z w₂),w₂⟫=0) : ∀ u,B u=0 := by
  obtain ⟨v₁,hv₁⟩ : ∃ v,v=Z w₁ := ⟨_,rfl⟩
  obtain ⟨v₂,hv₂⟩ : ∃ v,v=Z w₂ := ⟨_,rfl⟩
  have r₁ := tangent w₁ h₁
  have r₂ := tangent w₂ h₂
  rw [← hv₁] at r₁ zero
  rw [← hv₂] at r₂ zero
  rcases hσ with rfl|rfl
  · rw [one_mul] at ht
    rw [ht] at r₁ r₂
    rw [one_mul,one_mul] at zero
    rw [r₁,r₂] at orth eq
    rw [r₁] at nonzero
    rw [r₁,r₂] at zero
    exact tube_interior_avoid_shape_trace_rigid A B range symmetric minimal t0 orth eq nonzero zero
  · have r₁' : w₁=A v₁+t•(-B) v₁ := by
      rw [r₁,ht]
      show A v₁+(-1*t)•B v₁=A v₁+t•-(B v₁)
      rw [neg_one_mul,neg_smul,smul_neg]
    have r₂' : w₂=A v₂+t•(-B) v₂ := by
      rw [r₂,ht]
      show A v₂+(-1*t)•B v₂=A v₂+t•-(B v₂)
      rw [neg_one_mul,neg_smul,smul_neg]
    have range' : ∀ u,∃ u',A u'=(-B) u := fun u => by
      obtain ⟨u',hu'⟩ := range u
      exact ⟨-u',by rw [map_neg,hu']; rfl⟩
    have symmetric' : ∀ u v,⟪(-B) u,A v⟫=⟪(-B) v,A u⟫ := fun u v => by
      show ⟪-(B u),A v⟫=⟪-(B v),A u⟫
      rw [inner_neg_left,inner_neg_left,symmetric]
    have minimal' : ∀ u₁ u₂,⟪A u₁,A u₂⟫=0 → ‖A u₁‖=‖A u₂‖ →
        ⟪(-B) u₁,A u₁⟫+⟪(-B) u₂,A u₂⟫=0 := fun u₁ u₂ o n => by
      show ⟪-(B u₁),A u₁⟫+⟪-(B u₂),A u₂⟫=0
      rw [inner_neg_left,inner_neg_left,← neg_add,minimal u₁ u₂ o n,neg_zero]
    have value : -1*⟪B v₁,w₁⟫+-1*⟪B v₂,w₂⟫=⟪(-B) v₁,w₁⟫+⟪(-B) v₂,w₂⟫ := by
      show _=⟪-(B v₁),w₁⟫+⟪-(B v₂),w₂⟫
      rw [inner_neg_left,inner_neg_left]
      ring
    rw [value] at zero
    rw [r₁',r₂'] at orth eq
    rw [r₁'] at nonzero
    rw [r₁',r₂'] at zero
    have vanish := tube_interior_avoid_shape_trace_rigid A (-B) range' symmetric' minimal' t0
      orth eq nonzero zero
    intro u
    have h : -(B u)=0 := vanish u
    exact neg_eq_zero.mp h

/-- Rigidity of the mean convexity at `x`: a vanishing Hessian trace of the
distance on a nonzero conformal pair orthogonal to its gradient forces the
Hessian to vanish. -/
def tube_interior_avoid_rigid_at (S : Set 𝔼) (x : 𝔼) : Prop :=
  ∀ w₁ w₂ : 𝔼,⟪w₁,w₂⟫=0 → ‖w₁‖=‖w₂‖ → w₁≠0 → fderiv ℝ (fun y => infDist y S) x w₁=0 →
    fderiv ℝ (fun y => infDist y S) x w₂=0 →
      fderiv ℝ (fderiv ℝ (fun y => infDist y S)) x w₁ w₁+
        fderiv ℝ (fderiv ℝ (fun y => infDist y S)) x w₂ w₂=0 →
      fderiv ℝ (fderiv ℝ (fun y => infDist y S)) x=0

/-- Rigidity from a signed normal coordinate with the parallel-surface
structure of its Hessian. -/
theorem tube_interior_avoid_rigid_of_signed {S : Set 𝔼} {x : 𝔼} {τ : 𝔼 → ℝ} {σ : ℝ}
    (hσ : σ=1 ∨ σ=-1) (eq : (fun y => infDist y S)=ᶠ[𝓝 x] fun y => σ*τ y)
    (smooth : ContDiffAt ℝ ∞ τ x) {n : 𝔼} (grad : fderiv ℝ τ x=innerSL ℝ n)
    {A B : ℂ →L[ℝ] 𝔼} {Z : 𝔼 →L[ℝ] ℂ}
    (hess : ∀ w,fderiv ℝ (fderiv ℝ τ) x w=innerSL ℝ (B (Z w)))
    (range : ∀ u,∃ u',A u'=B u) (symmetric : ∀ u v,⟪B u,A v⟫=⟪B v,A u⟫)
    (minimal : ∀ u₁ u₂,⟪A u₁,A u₂⟫=0 → ‖A u₁‖=‖A u₂‖ → ⟪B u₁,A u₁⟫+⟪B u₂,A u₂⟫=0)
    (tangent : ∀ w,⟪n,w⟫=0 → w=A (Z w)+τ x•B (Z w))
    (signed : τ x=σ*|τ x|) (τne : τ x≠0) : tube_interior_avoid_rigid_at S x := by
  have σne : σ≠0 := by rcases hσ with rfl|rfl <;> norm_num
  have near1 : ∀ᶠ y in 𝓝 x,DifferentiableAt ℝ τ y :=
    ((smooth.of_le (by simp : (1:WithTop ℕ∞)≤∞)).eventually (by simp)).mono
      fun y h => h.differentiableAt (by norm_num)
  have dτ2 : DifferentiableAt ℝ (fderiv ℝ τ) x :=
    (smooth.fderiv_right (m := 1) (by simp)).differentiableAt (by norm_num)
  have d1 : fderiv ℝ (fun y => infDist y S) x=σ•fderiv ℝ τ x := by
    rw [eq.fderiv_eq]
    exact fderiv_const_mul near1.self_of_nhds σ
  have firstNear : fderiv ℝ (fun y => infDist y S)=ᶠ[𝓝 x] fun y => σ•fderiv ℝ τ y := by
    filter_upwards [eq.eventuallyEq_nhds,near1] with y hy hd
    rw [hy.fderiv_eq]
    exact fderiv_const_mul hd σ
  have d2 : fderiv ℝ (fderiv ℝ (fun y => infDist y S)) x=σ•fderiv ℝ (fderiv ℝ τ) x := by
    rw [firstNear.fderiv_eq]
    exact fderiv_fun_const_smul dτ2 σ
  intro w₁ w₂ orth equal nonzero z₁ z₂ zero
  have k (w : 𝔼) (hw : fderiv ℝ (fun y => infDist y S) x w=0) : ⟪n,w⟫=0 := by
    rw [d1,grad] at hw
    change σ*⟪n,w⟫=0 at hw
    exact (mul_eq_zero.mp hw).resolve_left σne
  rw [d2] at zero ⊢
  change σ*fderiv ℝ (fderiv ℝ τ) x w₁ w₁+σ*fderiv ℝ (fderiv ℝ τ) x w₂ w₂=0 at zero
  rw [hess w₁,hess w₂,innerSL_apply_apply,innerSL_apply_apply] at zero
  have vanish := tube_interior_avoid_signed_shape_rigid hσ signed (abs_pos.mpr τne) range
    symmetric minimal tangent orth equal (k w₁ z₁) (k w₂ z₂) nonzero zero
  have zeroτ : fderiv ℝ (fderiv ℝ τ) x=0 := by
    refine ContinuousLinearMap.ext fun w => ?_
    simp only [hess w,vanish,map_zero,zero_apply]
  rw [zeroτ,smul_zero]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ}

set_option maxHeartbeats 4000000 in
/-- Rigidity of the distance near each surface point, off the surface. -/
theorem tube_interior_avoid_rigid_near (embedded : IsClosedEmbedding Y)
    (regular : ∀ q,RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    (m₀ : M) :
    ∃ ρ>0,∀ y∈ball (coordinateToEuclidean (Y m₀)) ρ,
      0 < infDist y (range (coordinateToEuclidean ∘ Y)) →
        tube_interior_avoid_rigid_at (range (coordinateToEuclidean ∘ Y)) y := by
  have hr := regular m₀
  have hm₀ : m₀∈(chartAt ℂ m₀).source := mem_chart_source ℂ m₀
  obtain ⟨ζ,τ,_,near⟩ := tube_local_normal_distance embedded hr hm₀
  obtain ⟨ρ₀,ρ₀pos,hρ₀⟩ := Metric.mem_nhds_iff.mp near
  refine ⟨ρ₀,ρ₀pos,?_⟩
  intro y hy dpos
  obtain ⟨target,sτ,_,_,grad,hess,_,tang,hd⟩ := hρ₀ hy
  have absNear : (fun x => infDist x (range (coordinateToEuclidean ∘ Y)))=ᶠ[𝓝 y]
      fun x => |τ x| := by
    filter_upwards [isOpen_ball.mem_nhds hy] with x hx
    exact (hρ₀ hx).2.2.2.2.2.2.2.2
  have meanZero : coordinateMeanCurvature (Y ∘ (chartAt ℂ m₀).symm) (ζ y)=0 :=
    embedded_minimal_surface_parameter embedded.isEmbedding regular minimal (hr (ζ y) target).1
  have τne : τ y≠0 := by
    intro h0
    rw [hd,h0,abs_zero] at dpos
    exact lt_irrefl _ dpos
  obtain ⟨σ,hσ,eqNear,signed⟩ : ∃ σ : ℝ,(σ=1 ∨ σ=-1) ∧
      ((fun x => infDist x (range (coordinateToEuclidean ∘ Y)))=ᶠ[𝓝 y] fun x => σ*τ x) ∧
      τ y=σ*|τ y| := by
    rcases lt_or_gt_of_ne τne with neg|pos
    · refine ⟨-1,Or.inr rfl,?_,by rw [abs_of_neg neg]; ring⟩
      filter_upwards [absNear,sτ.continuousAt.eventually (gt_mem_nhds neg)] with x hx hneg
      rw [hx,abs_of_neg hneg]
      ring
    · refine ⟨1,Or.inl rfl,?_,by rw [abs_of_pos pos]; ring⟩
      filter_upwards [absNear,sτ.continuousAt.eventually (lt_mem_nhds pos)] with x hx hpos
      rw [hx,abs_of_pos hpos]
      ring
  exact tube_interior_avoid_rigid_of_signed hσ eqNear sτ grad hess
    (tube_chart_normal_derivative_tangent hr target) (tube_chart_shape_symmetric hr target)
    (tube_chart_shape_minimal hr target meanZero) tang signed τne

/-- Rigidity of the distance on a compact set, at small positive distance. -/
theorem tube_interior_avoid_rigid_compact (embedded : IsClosedEmbedding Y)
    (regular : ∀ q,RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    {C : Set 𝔼} (compact : IsCompact C) :
    ∃ r>0,∀ x∈C,0 < infDist x (range (coordinateToEuclidean ∘ Y)) →
      infDist x (range (coordinateToEuclidean ∘ Y)) < r →
        tube_interior_avoid_rigid_at (range (coordinateToEuclidean ∘ Y)) x := by
  choose ρ ρpos hρ using tube_interior_avoid_rigid_near embedded regular minimal
  have Tc : IsCompact (cthickening 1 C∩range (coordinateToEuclidean ∘ Y)) :=
    compact.cthickening.inter_right (tube_surface_isClosed embedded)
  have cover : cthickening 1 C∩range (coordinateToEuclidean ∘ Y)⊆
      ⋃ m,ball (coordinateToEuclidean (Y m)) (ρ m) := by
    rintro q ⟨_,m,rfl⟩
    exact mem_iUnion.mpr ⟨m,mem_ball_self (ρpos m)⟩
  obtain ⟨δ,δpos,hδ⟩ := lebesgue_number_lemma_of_metric Tc (fun m => isOpen_ball) cover
  refine ⟨min δ 1,lt_min δpos one_pos,?_⟩
  intro x hx dpos dsmall
  have ne : (range (coordinateToEuclidean ∘ Y)).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h,infDist_empty] at dpos
    exact lt_irrefl _ dpos
  obtain ⟨_,⟨m,rfl⟩⟩ := ne
  obtain ⟨q,hdist,_⟩ := tube_exists_nearest embedded ⟨m⟩ x
  have close : dist x (coordinateToEuclidean (Y q)) < min δ 1 := by rw [← hdist]; exact dsmall
  have qT : coordinateToEuclidean (Y q)∈cthickening 1 C∩range (coordinateToEuclidean ∘ Y) := by
    refine ⟨mem_cthickening_of_dist_le _ x 1 C hx ?_,q,rfl⟩
    rw [dist_comm]
    exact (lt_of_lt_of_le close (min_le_right _ _)).le
  obtain ⟨m',hm'⟩ := hδ _ qT
  apply hρ m' x (hm' ?_) dpos
  rw [mem_ball]
  exact lt_of_lt_of_le close (min_le_left _ _)

/-- A real-linear map on the plane is determined by its values at `1` and `I`. -/
theorem tube_interior_avoid_clm_decomp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : ℂ →L[ℝ] F) (w : ℂ) : L w=w.re•L 1+w.im•L Complex.I := by
  have hw : w=w.re•(1:ℂ)+w.im•Complex.I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [hw]
  rw [map_add,map_smul,map_smul]

/-- **The planar alternative.** A conformal harmonic disk lying in a parallel
surface `{d = c}`, at whose interior points the distance is regular and rigid,
lies in an affine plane: `⟪n₀, X z⟫ = a` with `n₀` a unit vector. -/
theorem tube_interior_avoid_parallel_planar {S : Set 𝔼} {X : ℂ → 𝔼} {c : ℝ}
    (continuousX : ContinuousOn X (closedBall (0:ℂ) 1))
    (smoothX : ∀ z∈ball (0:ℂ) 1,ContDiffAt ℝ 2 X z)
    (conformal : ∀ z∈ball (0:ℂ) 1,⟪fderiv ℝ X z 1,fderiv ℝ X z Complex.I⟫=0 ∧
      ‖fderiv ℝ X z 1‖=‖fderiv ℝ X z Complex.I‖)
    (harmonic : ∀ z∈ball (0:ℂ) 1,planeSecondPartial X z 1+planeSecondPartial X z Complex.I=0)
    (parallel : ∀ z∈closedBall (0:ℂ) 1,infDist (X z) S=c)
    (regular : ∀ z∈ball (0:ℂ) 1,TubeDistanceRegularAt S (X z))
    (rigid : ∀ z∈ball (0:ℂ) 1,tube_interior_avoid_rigid_at S (X z)) :
    ∃ n₀ : 𝔼,‖n₀‖=1 ∧ ∃ a : ℝ,∀ z∈closedBall (0:ℂ) 1,⟪n₀,X z⟫=a := by
  -- the composite is locally constant on the open disk
  have germ (z : ℂ) (hz : z∈ball (0:ℂ) 1) :
      ((fun y => infDist y S) ∘ X) =ᶠ[𝓝 z] fun _ => c := by
    filter_upwards [isOpen_ball.mem_nhds hz] with y hy
    exact parallel y (ball_subset_closedBall hy)
  have firstZero (z : ℂ) (hz : z∈ball (0:ℂ) 1) :
      fderiv ℝ ((fun y => infDist y S) ∘ X) z=0 := by
    rw [(germ z hz).fderiv_eq,fderiv_const_apply]
  have secondZero (z : ℂ) (hz : z∈ball (0:ℂ) 1) (e : ℂ) :
      planeSecondPartial ((fun y => infDist y S) ∘ X) z e=0 := by
    have inner : (fun y => fderiv ℝ ((fun y => infDist y S) ∘ X) y e) =ᶠ[𝓝 z]
        fun _ => (0:ℝ) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with y hy
      simp [firstZero y hy]
    unfold planeSecondPartial
    rw [inner.fderiv_eq]
    simp
  -- the derivative of the gradient field along the disk vanishes
  have smoothD (z : ℂ) (hz : z∈ball (0:ℂ) 1) : ContDiffAt ℝ 2 (fun y => infDist y S) (X z) :=
    (regular z hz).1.of_le (by simp)
  have gradDeriv (z : ℂ) (hz : z∈ball (0:ℂ) 1) :
      HasFDerivAt (fun y => fderiv ℝ (fun y => infDist y S) (X y))
        ((fderiv ℝ (fderiv ℝ (fun y => infDist y S)) (X z)).comp (fderiv ℝ X z)) z :=
    (((smoothD z hz).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasFDerivAt.comp z ((smoothX z hz).differentiableAt (by norm_num)).hasFDerivAt
  have chain (z : ℂ) (hz : z∈ball (0:ℂ) 1) (e : ℂ) :
      fderiv ℝ ((fun y => infDist y S) ∘ X) z e=
        fderiv ℝ (fun y => infDist y S) (X z) (fderiv ℝ X z e) := by
    rw [fderiv_comp z ((smoothD z hz).differentiableAt (by norm_num))
      ((smoothX z hz).differentiableAt (by norm_num))]
    rfl
  have flat (z : ℂ) (hz : z∈ball (0:ℂ) 1) :
      (fderiv ℝ (fderiv ℝ (fun y => infDist y S)) (X z)).comp (fderiv ℝ X z)=0 := by
    have tangent (e : ℂ) : fderiv ℝ (fun y => infDist y S) (X z) (fderiv ℝ X z e)=0 := by
      have h := chain z hz e
      rw [firstZero z hz,zero_apply] at h
      exact h.symm
    have traceZero : fderiv ℝ (fderiv ℝ (fun y => infDist y S)) (X z) (fderiv ℝ X z 1)
        (fderiv ℝ X z 1)+fderiv ℝ (fderiv ℝ (fun y => infDist y S)) (X z)
        (fderiv ℝ X z Complex.I) (fderiv ℝ X z Complex.I)=0 := by
      have s1 := planeSecondPartial_comp (smoothD z hz) (smoothX z hz) 1
      have s2 := planeSecondPartial_comp (smoothD z hz) (smoothX z hz) Complex.I
      rw [secondZero z hz 1] at s1
      rw [secondZero z hz Complex.I] at s2
      have lin : fderiv ℝ (fun y => infDist y S) (X z) (planeSecondPartial X z 1)+
          fderiv ℝ (fun y => infDist y S) (X z) (planeSecondPartial X z Complex.I)=0 := by
        rw [← map_add,harmonic z hz,map_zero]
      linarith
    by_cases vanish : fderiv ℝ X z 1=0
    · have vanishI : fderiv ℝ X z Complex.I=0 := by
        rw [← norm_eq_zero,← (conformal z hz).2,vanish,norm_zero]
      have DX0 : fderiv ℝ X z=0 := by
        refine ContinuousLinearMap.ext fun w => ?_
        rw [tube_interior_avoid_clm_decomp (fderiv ℝ X z) w,vanish,vanishI]
        simp
      rw [DX0]
      exact ContinuousLinearMap.comp_zero _
    · rw [rigid z hz _ _ (conformal z hz).1 (conformal z hz).2 vanish (tangent 1) (tangent Complex.I)
        traceZero]
      exact ContinuousLinearMap.zero_comp _
  -- the gradient field is constant on the disk
  have zero₀ : (0:ℂ)∈ball (0:ℂ) 1 := mem_ball_self one_pos
  have gradConst (z : ℂ) (hz : z∈ball (0:ℂ) 1) :
      fderiv ℝ (fun y => infDist y S) (X z)=fderiv ℝ (fun y => infDist y S) (X 0) := by
    apply (convex_ball (0:ℂ) 1).is_const_of_fderivWithin_eq_zero
      (fun y hy => (gradDeriv y hy).differentiableAt.differentiableWithinAt) _ hz zero₀
    intro y hy
    rw [fderivWithin_of_isOpen isOpen_ball hy,(gradDeriv y hy).fderiv,flat y hy]
  -- the normal coordinate of the disk is constant
  obtain ⟨G,hG⟩ : ∃ G : 𝔼 →L[ℝ] ℝ,G=fderiv ℝ (fun y => infDist y S) (X 0) := ⟨_,rfl⟩
  have heightDeriv (z : ℂ) (hz : z∈ball (0:ℂ) 1) :
      HasFDerivAt (fun y => G (X y)) (G.comp (fderiv ℝ X z)) z :=
    G.hasFDerivAt.comp z ((smoothX z hz).differentiableAt (by norm_num)).hasFDerivAt
  have heightFlat (z : ℂ) (hz : z∈ball (0:ℂ) 1) : G.comp (fderiv ℝ X z)=0 := by
    refine ContinuousLinearMap.ext fun e => ?_
    rw [ContinuousLinearMap.comp_apply,hG,← gradConst z hz,← chain z hz e,firstZero z hz]
  have heightBall : EqOn (fun y => G (X y)) (fun _ => G (X 0)) (ball (0:ℂ) 1) := by
    intro z hz
    show G (X z)=G (X 0)
    apply (convex_ball (0:ℂ) 1).is_const_of_fderivWithin_eq_zero
      (fun y hy => (heightDeriv y hy).differentiableAt.differentiableWithinAt) _ hz zero₀
    intro y hy
    rw [fderivWithin_of_isOpen isOpen_ball hy,(heightDeriv y hy).fderiv,heightFlat y hy]
  have heightClosed := heightBall.of_subset_closure (G.continuous.comp_continuousOn continuousX)
    continuousOn_const ball_subset_closedBall (closure_ball (0:ℂ) one_ne_zero).symm.subset
  refine ⟨(toDual ℝ 𝔼).symm G,?_,G (X 0),fun z hz => ?_⟩
  · rw [LinearIsometryEquiv.norm_map,hG]
    exact (regular 0 zero₀).2.1
  · rw [toDual_symm_apply]
    exact heightClosed hz

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.tube_interior_avoid_shape_trace_rigid
#print axioms TwoAxisHelicoid.tube_interior_avoid_signed_shape_rigid
#print axioms TwoAxisHelicoid.tube_interior_avoid_rigid_of_signed
#print axioms TwoAxisHelicoid.tube_interior_avoid_rigid_near
#print axioms TwoAxisHelicoid.tube_interior_avoid_rigid_compact
#print axioms TwoAxisHelicoid.tube_interior_avoid_parallel_planar
