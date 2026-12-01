import TwoAxisHelicoid.TubeShapeTrace
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
Transfer of the barrier properties from a signed normal coordinate to the
distance function.

`TubeDistanceRegularAt S x` collects the four facts about `d = infDist · S`
used by the conformal barrier maximum principle: `d` is `C^∞` at `x`, its
gradient has length one, its Hessian kills the gradient direction, and the
Hessian has nonpositive trace on every conformal pair orthogonal to the
gradient. They follow when `d = σ τ` near `x` with `σ = ±1` and `τ` a normal
coordinate.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Filter Topology Function Metric InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-- The one-sided distance properties used by the conformal barrier. -/
def TubeDistanceRegularAt (S : Set 𝔼) (x : 𝔼) : Prop :=
  ContDiffAt ℝ ∞ (fun y => infDist y S) x ∧ ‖fderiv ℝ (fun y => infDist y S) x‖=1 ∧
    fderiv ℝ (fderiv ℝ (fun y => infDist y S)) x
      ((toDual ℝ 𝔼).symm (fderiv ℝ (fun y => infDist y S) x))=0 ∧
    ∀ w₁ w₂ : 𝔼,⟪w₁,w₂⟫=0 → ‖w₁‖=‖w₂‖ → fderiv ℝ (fun y => infDist y S) x w₁=0 →
      fderiv ℝ (fun y => infDist y S) x w₂=0 →
        fderiv ℝ (fderiv ℝ (fun y => infDist y S)) x w₁ w₁+
          fderiv ℝ (fderiv ℝ (fun y => infDist y S)) x w₂ w₂≤0

theorem tube_toDual_symm_innerSL (v : 𝔼) : (toDual ℝ 𝔼).symm (innerSL ℝ v)=v := by
  have h : innerSL ℝ v=toDual ℝ 𝔼 v := by
    ext w
    rw [toDual_apply_apply,innerSL_apply_apply]
  rw [h,LinearIsometryEquiv.symm_apply_apply]

theorem tube_smul_innerSL (σ : ℝ) (v : 𝔼) : σ•innerSL ℝ v=innerSL ℝ (σ•v) := by
  ext w
  change σ*⟪v,w⟫=⟪σ•v,w⟫
  rw [real_inner_smul_left]

/-- The trace inequality for a normal coordinate of either sign. -/
theorem tube_signed_shape_trace {A B : ℂ →L[ℝ] 𝔼} {N : 𝔼} {Z : 𝔼 →L[ℝ] ℂ} {σ t τ K : ℝ}
    (hσ : σ=1 ∨ σ=-1) (ht : τ=σ*t) (t0 : 0≤t) (small : t*K<1)
    (range : ∀ u,∃ u',A u'=B u) (symmetric : ∀ u v,⟪B u,A v⟫=⟪B v,A u⟫)
    (minimal : ∀ u₁ u₂,⟪A u₁,A u₂⟫=0 → ‖A u₁‖=‖A u₂‖ → ⟪B u₁,A u₁⟫+⟪B u₂,A u₂⟫=0)
    (bound : ∀ u,‖B u‖≤K*‖A u‖)
    (tangent : ∀ w,⟪N,w⟫=0 → w=A (Z w)+τ•B (Z w))
    {w₁ w₂ : 𝔼} (orth : ⟪w₁,w₂⟫=0) (eq : ‖w₁‖=‖w₂‖) (h₁ : ⟪N,w₁⟫=0) (h₂ : ⟪N,w₂⟫=0) :
    σ*⟪B (Z w₁),w₁⟫+σ*⟪B (Z w₂),w₂⟫≤0 := by
  obtain ⟨v₁,hv₁⟩ : ∃ v,v=Z w₁ := ⟨_,rfl⟩
  obtain ⟨v₂,hv₂⟩ : ∃ v,v=Z w₂ := ⟨_,rfl⟩
  have r₁ := tangent w₁ h₁
  have r₂ := tangent w₂ h₂
  rw [← hv₁] at r₁ ⊢
  rw [← hv₂] at r₂ ⊢
  rcases hσ with rfl|rfl
  · rw [one_mul] at ht
    rw [ht] at r₁ r₂
    rw [r₁,r₂] at orth eq
    rw [one_mul,one_mul,r₁,r₂]
    exact tube_shape_trace_nonpos A B range symmetric minimal bound t0 small orth eq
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
    have bound' : ∀ u,‖(-B) u‖≤K*‖A u‖ := fun u => by
      show ‖-(B u)‖≤_
      rw [norm_neg]
      exact bound u
    have value : -1*⟪B v₁,w₁⟫+-1*⟪B v₂,w₂⟫=⟪(-B) v₁,w₁⟫+⟪(-B) v₂,w₂⟫ := by
      show _=⟪-(B v₁),w₁⟫+⟪-(B v₂),w₂⟫
      rw [inner_neg_left,inner_neg_left]
      ring
    rw [r₁',r₂'] at orth eq
    rw [value,r₁',r₂']
    exact tube_shape_trace_nonpos A (-B) range' symmetric' minimal' bound' t0 small orth eq

/-- The barrier properties of the distance, from a signed normal coordinate. -/
theorem tube_regular_of_signed {S : Set 𝔼} {x : 𝔼} {τ : 𝔼 → ℝ} {σ : ℝ} (hσ : σ=1 ∨ σ=-1)
    (eq : (fun y => infDist y S)=ᶠ[𝓝 x] fun y => σ*τ y) (smooth : ContDiffAt ℝ ∞ τ x)
    {n : 𝔼} (unit : ‖n‖=1) (grad : fderiv ℝ τ x=innerSL ℝ n)
    (kernel : fderiv ℝ (fderiv ℝ τ) x n=0)
    (trace : ∀ w₁ w₂ : 𝔼,⟪w₁,w₂⟫=0 → ‖w₁‖=‖w₂‖ → ⟪n,w₁⟫=0 → ⟪n,w₂⟫=0 →
      σ*fderiv ℝ (fderiv ℝ τ) x w₁ w₁+σ*fderiv ℝ (fderiv ℝ τ) x w₂ w₂≤0) :
    TubeDistanceRegularAt S x := by
  have σabs : |σ|=1 := by rcases hσ with rfl|rfl <;> norm_num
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
  refine ⟨?_,?_,?_,?_⟩
  · exact (contDiffAt_const.mul smooth).congr_of_eventuallyEq eq
  · rw [d1,grad,norm_smul,innerSL_apply_norm,unit,Real.norm_eq_abs,σabs,mul_one]
  · rw [d1,grad,d2,tube_smul_innerSL,tube_toDual_symm_innerSL]
    change σ•(fderiv ℝ (fderiv ℝ τ) x (σ•n))=0
    rw [map_smul,kernel,smul_zero,smul_zero]
  · intro w₁ w₂ orth equal z₁ z₂
    have k (w : 𝔼) (hw : fderiv ℝ (fun y => infDist y S) x w=0) : ⟪n,w⟫=0 := by
      rw [d1,grad] at hw
      change σ*⟪n,w⟫=0 at hw
      exact (mul_eq_zero.mp hw).resolve_left σne
    rw [d2]
    change σ*fderiv ℝ (fderiv ℝ τ) x w₁ w₁+σ*fderiv ℝ (fderiv ℝ τ) x w₂ w₂≤0
    exact trace w₁ w₂ orth equal (k w₁ z₁) (k w₂ z₂)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.tube_signed_shape_trace
#print axioms TwoAxisHelicoid.tube_regular_of_signed
