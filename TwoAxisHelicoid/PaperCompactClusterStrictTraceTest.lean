import TwoAxisHelicoid.PaperQuadraticTwoPlaneTest
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace

/-- A physical smooth test with a strictly positive trace on every tangent
two-plane and strict local maximum along the specified closed set. -/
def HasStrictTwoPlaneMaximum (Z:Set E3) (p:E3) : Prop :=
  ∃ (ρ:ℝ) (F:E3→ℝ), 0<ρ ∧ ContDiff ℝ ∞ F ∧
    (∀y∈ball p ρ,∀v w:E3,inner ℝ v w=0→‖v‖=‖w‖→
      ‖v‖^2≤fderiv ℝ (fderiv ℝ F) y v v+fderiv ℝ (fderiv ℝ F) y w w) ∧
    ∀y∈Z∩ball p ρ,y≠p→F y<F p

/-- A compact locally isolated portion of a closed set has a strict convex
upper contact, including when the norm has several maximizers. -/
theorem compact_isolated_piece_has_strict_two_plane_maximum {Z K:Set E3}
    (kc:IsCompact K) (ne:K.Nonempty)
    (localK:∀ p∈K,∀ᶠ y in 𝓝 p, y∈Z→y∈K) :
    ∃ p∈K,HasStrictTwoPlaneMaximum Z p := by
  obtain ⟨p,pk,largest⟩:=kc.exists_isMaxOn ne continuous_norm.continuousOn
  obtain ⟨ρ,rp,near⟩:=Metric.mem_nhds_iff.mp (localK p pk)
  let F:=singularQuadraticTest (-p) 0 0
  refine ⟨p,pk,ρ,F,rp,singularQuadraticTest_smooth _ _ _,?_,?_⟩
  · intro y _ v w _ _
    change ‖v‖^2≤fderiv ℝ (fderiv ℝ (singularQuadraticTest (-p) 0 0)) y v v+_
    rw [singularQuadraticTest_hessian,singularQuadraticTest_hessian]
    nlinarith only [sq_nonneg ‖v‖,sq_nonneg ‖w‖]
  · rintro y ⟨zy,yr⟩ yp
    have bound:‖y‖≤‖p‖:=largest (near yr zy)
    have plus:=norm_add_sq_real y p
    have minus:=norm_sub_sq_real y p
    have sep:0<‖y-p‖^2:=sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr yp))
    have pp:=norm_add_sq_real p p
    rw [real_inner_self_eq_norm_sq] at pp
    simp only [F,singularQuadraticTest,zero_mul,sub_zero,sub_neg_eq_add,real_inner_self_eq_norm_sq]
    nlinarith only [plus,minus,pp,sep,pow_le_pow_left₀ (norm_nonneg y) bound 2]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.compact_isolated_piece_has_strict_two_plane_maximum
