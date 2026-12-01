import Mathlib.Analysis.InnerProductSpace.Dual

/-!
The k-condition for a distance-type Hessian.

Let `H` be a symmetric bilinear form on a real inner product space with
`H n = 0` for a unit vector `n`, nonpositive trace on every conformal pair
orthogonal to `n`, and `H u u ≤ k ‖u‖²` for `u ⊥ n`. Then for every conformal
pair `(w₁, w₂)`,
`H w₁ w₁ + H w₂ w₂ ≤ k (⟪n, w₁⟫² + ⟪n, w₂⟫²)`.
The pair is first rotated in its plane so that `w₁ ⊥ n`; the trace
condition is then applied to `(‖u‖ w₁, ‖w₁‖ u)` with `u` the tangential
part of `w₂`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem tube_bilinear_expand (H : E →L[ℝ] E →L[ℝ] ℝ) (symm : ∀ v w,H v w=H w v) (a b : ℝ)
    (v w : E) : H (a•v+b•w) (a•v+b•w)=a^2*H v v+2*a*b*H v w+b^2*H w w := by
  simp only [map_add,map_smul,_root_.add_apply,_root_.smul_apply,smul_eq_mul]
  rw [symm w v]
  ring

/-- The special case of a pair whose first vector is orthogonal to `n`. -/
theorem tube_hessian_frame_special (H : E →L[ℝ] E →L[ℝ] ℝ) (symm : ∀ v w,H v w=H w v)
    {n : E} (unit : ‖n‖=1) (kernel : ∀ v,H n v=0)
    (trace : ∀ u₁ u₂ : E,⟪n,u₁⟫=0 → ⟪n,u₂⟫=0 → ⟪u₁,u₂⟫=0 → ‖u₁‖=‖u₂‖ →
      H u₁ u₁+H u₂ u₂≤0)
    {k : ℝ} (bound : ∀ u,⟪n,u⟫=0 → H u u≤k*‖u‖^2) {w₁ w₂ : E} (h₁ : ⟪n,w₁⟫=0)
    (orth : ⟪w₁,w₂⟫=0) (eq : ‖w₁‖=‖w₂‖) : H w₁ w₁+H w₂ w₂≤k*⟪n,w₂⟫^2 := by
  obtain ⟨α,hα⟩ : ∃ α,α=⟪n,w₂⟫ := ⟨_,rfl⟩
  rw [← hα]
  obtain ⟨u,hu⟩ : ∃ u,u=w₂-α•n := ⟨_,rfl⟩
  have nn : ⟪n,n⟫=1 := by rw [real_inner_self_eq_norm_sq,unit,one_pow]
  have nu : ⟪n,u⟫=0 := by
    rw [hu,inner_sub_right,real_inner_smul_right,nn,← hα]
    ring
  have w2 : w₂=u+α•n := by rw [hu]; abel
  have Hw2 : H w₂ w₂=H u u := by
    have := tube_bilinear_expand H symm 1 α u n
    rw [one_smul] at this
    rw [w2,this,symm u n,kernel,kernel]
    ring
  have w1u : ⟪w₁,u⟫=0 := by
    rw [hu,inner_sub_right,real_inner_smul_right,real_inner_comm n w₁,h₁,orth]
    ring
  have pyth : ‖w₂‖^2=‖u‖^2+α^2 := by
    rw [w2,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
    simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,nn,
      real_inner_comm n u,nu]
    ring
  rw [Hw2]
  have t := trace (‖u‖•w₁) (‖w₁‖•u) (by rw [real_inner_smul_right,h₁,mul_zero])
    (by rw [real_inner_smul_right,nu,mul_zero])
    (by rw [real_inner_smul_left,real_inner_smul_right,w1u,mul_zero,mul_zero])
    (by rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_norm,abs_norm,mul_comm])
  have e1 : H (‖u‖•w₁) (‖u‖•w₁)=‖u‖^2*H w₁ w₁ := by
    simp only [map_smul,_root_.smul_apply,smul_eq_mul]
    ring
  have e2 : H (‖w₁‖•u) (‖w₁‖•u)=‖w₁‖^2*H u u := by
    simp only [map_smul,_root_.smul_apply,smul_eq_mul]
    ring
  rw [e1,e2] at t
  have b1 := bound w₁ h₁
  rcases (norm_nonneg w₁).lt_or_eq with apos|azero
  · have a2 : 0<‖w₁‖^2 := by positivity
    have key : ‖w₁‖^2*(H w₁ w₁+H u u)≤‖w₁‖^2*(k*α^2) := by
      have e : ‖u‖^2=‖w₁‖^2-α^2 := by rw [eq]; linarith
      rw [e] at t
      nlinarith
    exact le_of_mul_le_mul_left key a2
  · have z1 : w₁=0 := norm_eq_zero.mp azero.symm
    have z2 : w₂=0 := norm_eq_zero.mp (by rw [← eq]; exact azero.symm)
    have a0 : α=0 := by rw [hα,z2,inner_zero_right]
    have uz : u=0 := by rw [hu,z2,a0,zero_smul,sub_zero]
    rw [uz,z1,a0]
    simp

/-- The k-condition for a symmetric form killing a unit vector. -/
theorem tube_hessian_frame (H : E →L[ℝ] E →L[ℝ] ℝ) (symm : ∀ v w,H v w=H w v)
    {n : E} (unit : ‖n‖=1) (kernel : ∀ v,H n v=0)
    (trace : ∀ u₁ u₂ : E,⟪n,u₁⟫=0 → ⟪n,u₂⟫=0 → ⟪u₁,u₂⟫=0 → ‖u₁‖=‖u₂‖ →
      H u₁ u₁+H u₂ u₂≤0)
    {k : ℝ} (bound : ∀ u,⟪n,u⟫=0 → H u u≤k*‖u‖^2) {w₁ w₂ : E} (orth : ⟪w₁,w₂⟫=0)
    (eq : ‖w₁‖=‖w₂‖) : H w₁ w₁+H w₂ w₂≤k*(⟪n,w₁⟫^2+⟪n,w₂⟫^2) := by
  obtain ⟨α₁,h₁⟩ : ∃ a,a=⟪n,w₁⟫ := ⟨_,rfl⟩
  obtain ⟨α₂,h₂⟩ : ∃ a,a=⟪n,w₂⟫ := ⟨_,rfl⟩
  rw [← h₁,← h₂]
  by_cases zero : α₁=0
  · have := tube_hessian_frame_special H symm unit kernel trace bound (h₁ ▸ zero) orth eq
    rw [← h₂] at this
    rw [zero]
    linarith
  -- rotate the pair in its plane
  have q1 : ⟪n,α₂•w₁-α₁•w₂⟫=0 := by
    rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right,← h₁,← h₂]
    ring
  have q2 : ⟪n,α₁•w₁+α₂•w₂⟫=α₁^2+α₂^2 := by
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,← h₁,← h₂]
    ring
  have nw : ‖w₁‖^2=‖w₂‖^2 := by rw [eq]
  have o' : ⟪α₂•w₁-α₁•w₂,α₁•w₁+α₂•w₂⟫=0 := by
    simp only [inner_add_right,inner_sub_left,real_inner_smul_left,real_inner_smul_right,
      real_inner_comm w₁ w₂,orth]
    rw [real_inner_self_eq_norm_sq w₁,real_inner_self_eq_norm_sq w₂,nw]
    ring
  have n' : ‖α₂•w₁-α₁•w₂‖=‖α₁•w₁+α₂•w₂‖ := by
    have s1 : ‖α₂•w₁-α₁•w₂‖^2=(α₁^2+α₂^2)*‖w₁‖^2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
        real_inner_comm w₁ w₂,orth]
      rw [real_inner_self_eq_norm_sq w₁,real_inner_self_eq_norm_sq w₂,← nw]
      ring
    have s2 : ‖α₁•w₁+α₂•w₂‖^2=(α₁^2+α₂^2)*‖w₁‖^2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
        real_inner_comm w₁ w₂,orth]
      rw [real_inner_self_eq_norm_sq w₁,real_inner_self_eq_norm_sq w₂,← nw]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (s1.trans s2.symm)
  have sp := tube_hessian_frame_special H symm unit kernel trace bound q1 o' n'
  rw [q2] at sp
  have e1 : H (α₂•w₁-α₁•w₂) (α₂•w₁-α₁•w₂)=α₂^2*H w₁ w₁-2*α₂*α₁*H w₁ w₂+α₁^2*H w₂ w₂ := by
    have := tube_bilinear_expand H symm α₂ (-α₁) w₁ w₂
    rw [neg_smul,← sub_eq_add_neg] at this
    rw [this]
    ring
  have e2 := tube_bilinear_expand H symm α₁ α₂ w₁ w₂
  rw [e1,e2] at sp
  have pos : 0<α₁^2+α₂^2 := by positivity
  have key : (α₁^2+α₂^2)*(H w₁ w₁+H w₂ w₂)≤(α₁^2+α₂^2)*(k*(α₁^2+α₂^2)) := by nlinarith
  exact le_of_mul_le_mul_left key pos

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.tube_hessian_frame
