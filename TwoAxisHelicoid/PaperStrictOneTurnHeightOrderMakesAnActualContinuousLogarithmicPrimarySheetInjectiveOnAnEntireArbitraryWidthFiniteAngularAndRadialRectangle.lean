import TwoAxisHelicoid.PlaneOrientationRay
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function
open scoped Topology

private theorem ordered_at_positive_integer_steps {V:ℝ}(h:Icc (0:ℝ) V→ℝ)
    (one:∀u v:Icc (0:ℝ) V,v.val=u.val+1 → h u<h v):
    ∀k:ℕ,∀u v:Icc (0:ℝ) V,v.val=u.val+(k:ℝ)+1 → h u<h v := by
  intro k
  induction k with
  | zero =>
    intro u v eq
    exact one u v (by simpa using eq)
  | succ k ih =>
    intro u v eq
    rw [Nat.cast_succ] at eq
    let m:Icc (0:ℝ) V:=⟨u.val+(k:ℝ)+1,add_nonneg (add_nonneg u.property.1 (Nat.cast_nonneg _)) zero_le_one,by linarith only [v.property.2,eq]⟩
    exact (ih u m rfl).trans (one m v (by dsimp only [m];linarith only [eq]))

/-- If the first and last heights for every complete turn are strictly
ordered, projection data separate all points of the whole strip. -/
theorem strict_height_order_after_one_turn_makes_the_full_finite_logarithmic_projection_rectangle_injective
    {M:Type*}(P:M→ℂ)(h:M→ℝ){W V:ℝ}(F:Icc (0:ℝ) W×Icc (0:ℝ) V→M){a:ℂ}(nz:a≠0)
    (proj:∀z,P (F z)=(Real.exp z.1.val:ℂ)*orientationRay (z.2.val:OrientationCircle)*a)
    (order:(∀(r:Icc (0:ℝ) W)(u v:Icc (0:ℝ) V),v.val=u.val+1 → h (F (r,u))<h (F (r,v))) ∨
      (∀(r:Icc (0:ℝ) W)(u v:Icc (0:ℝ) V),v.val=u.val+1 → h (F (r,v))<h (F (r,u)))):
    Injective F := by
  rintro ⟨r,u⟩ ⟨s,v⟩ equal
  have eq:=congrArg P equal
  rw [proj,proj] at eq
  have peeled:=mul_right_cancel₀ nz eq
  have normed:=congrArg norm peeled
  simp only [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,orientationRay_norm,mul_one] at normed
  have rs:r=s:=Subtype.ext (Real.exp_injective normed)
  subst s
  have phase:=mul_left_cancel₀ (show (Real.exp r.val:ℂ)≠0 by exact_mod_cast (Real.exp_pos r.val).ne') peeled
  have rayEq:(u.val:OrientationCircle)=(v.val:OrientationCircle):=orientationCircleHomeomorph.injective (Subtype.ext phase)
  have diff:((v.val-u.val:ℝ):OrientationCircle)=0:=by rw [AddCircle.coe_sub,←rayEq,sub_self]
  obtain ⟨k,hk⟩:=(AddCircle.coe_eq_zero_iff (1:ℝ)).mp diff
  have kr:(k:ℝ)=v.val-u.val:=by simpa only [zsmul_eq_mul,mul_one] using hk
  have distinct(i j:Icc (0:ℝ) V)(m:ℕ)(step:j.val=i.val+(m:ℝ)+1):F (r,i)≠F (r,j):=by
    intro e
    rcases order with asc|desc
    · exact (ordered_at_positive_integer_steps (fun t=>h (F (r,t))) (asc r) m i j step).ne (congrArg h e)
    · have dec:=ordered_at_positive_integer_steps (fun t=> -h (F (r,t))) (fun b c plus=>neg_lt_neg (desc r b c plus)) m i j step
      exact dec.ne (congrArg (fun x=> -h x) e)
  cases k with
  | ofNat m =>
    cases m with
    | zero =>
      have uv:u=v:=Subtype.ext (by simpa using (sub_eq_zero.mp (show v.val-u.val=0 by simpa using kr.symm)).symm)
      exact Prod.ext rfl uv
    | succ m =>
      have step:v.val=u.val+(m:ℝ)+1:=by
        change (((m+1:ℕ):ℤ):ℝ)=v.val-u.val at kr
        rw [Int.cast_natCast,Nat.cast_add,Nat.cast_one] at kr
        linarith only [kr]
      exact False.elim (distinct u v m step equal)
  | negSucc m =>
    have step:u.val=v.val+(m:ℝ)+1:=by simp only [Int.cast_negSucc,Nat.cast_succ] at kr;linarith only [kr]
    exact False.elim (distinct v u m step equal.symm)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.strict_height_order_after_one_turn_makes_the_full_finite_logarithmic_projection_rectangle_injective
