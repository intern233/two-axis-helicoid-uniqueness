import TwoAxisHelicoid.PaperGeneralSpinHomologyClauses
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Topology CategoryTheory
open scoped Topology Manifold
variable {X:Type} [TopologicalSpace X]

theorem surgery_affine_curve_edge_reversed (f : C(ℝ,X)) (a b:ℝ) :
    affineCurveEdge f b a = affineCurveEdge f a b :=by
  let p:=affineCurveSegment f a b
  have eq:affineCurveEdge f b a=generalPathEdgeClass p.symm:=by
    apply generalPathEdgeClass_congr_points
    intro t
    change affineCurveSegment f b a t=affineCurveSegment f a b (unitInterval.symm t)
    rw [affineCurveSegment_apply,affineCurveSegment_apply]
    congr 1
    change (1-t.val)*b+t.val*a=(1-(1-t.val))*a+(1-t.val)*b
    ring
  rw [eq,generalPathEdgeClass_symm]
  exact neg_eq_of_add_eq_zero_left (ZModModule.add_self _)

theorem single_curve_reversal_local_homology (u w:C(ℝ,X))
    (up:Periodic u 1) (wp:Periodic w 1) (a b c d x₁ x₂ x₃:ℝ)
    (ext₁:∀t,affineCurveSegment w 0 x₁ t=affineCurveSegment u a b t)
    (ext₂:∀t,affineCurveSegment w x₂ x₃ t=affineCurveSegment u d c t)
    {S:Set X} (simple:IsSimplyConnected S)
    (old₁:range (affineCurveSegment u b c)⊆S)
    (old₂:range (affineCurveSegment u (a+1) d)⊆S)
    (new₁:range (affineCurveSegment w x₁ x₂)⊆S)
    (new₂:range (affineCurveSegment w 1 x₃)⊆S) :
    affineCurveEdge w 0 1=affineCurveEdge u 0 1 :=by
  have tips {f g:C(ℝ,X)} {k l m n:ℝ} (h:∀t,affineCurveSegment f k l t=affineCurveSegment g m n t) :
      f k=g m ∧ f l=g n :=
    ⟨(affineCurveSegment f k l).source.symm.trans ((h 0).trans (affineCurveSegment g m n).source),
     (affineCurveSegment f k l).target.symm.trans ((h 1).trans (affineCurveSegment g m n).target)⟩
  obtain ⟨h₀,h₁⟩:=tips ext₁
  obtain ⟨h₂,h₃⟩:=tips ext₂
  have h₄:w 1=u (a+1):=by rw [up];exact (by simpa only [zero_add] using wp 0 : w 1=w 0).trans h₀
  let n₁:Path (u b) (u d):=(affineCurveSegment w x₁ x₂).cast h₁.symm h₂.symm
  let n₂:Path (u (a+1)) (u c):=(affineCurveSegment w 1 x₃).cast h₄.symm h₃.symm
  have patch:=generalPathEdgeClass_patch_four (affineCurveSegment u b c) (affineCurveSegment u (a+1) d) n₁ n₂ simple old₁ old₂ new₁ new₂
  have e₁:generalPathEdgeClass n₁=affineCurveEdge w x₁ x₂:=generalPathEdgeClass_congr_points (fun _=>rfl)
  have e₂:generalPathEdgeClass n₂=affineCurveEdge w 1 x₃:=generalPathEdgeClass_congr_points (fun _=>rfl)
  rw [e₁,e₂,surgery_affine_curve_edge_reversed w x₃ 1] at patch
  change affineCurveEdge w x₁ x₂+affineCurveEdge w x₃ 1=affineCurveEdge u b c+affineCurveEdge u (a+1) d at patch
  rw [surgery_affine_curve_edge_reversed u d (a+1)] at patch
  have ep:affineCurveEdge w 0 x₁=affineCurveEdge u a b:=generalPathEdgeClass_congr_points ext₁
  have eq:affineCurveEdge w x₂ x₃=affineCurveEdge u d c:=generalPathEdgeClass_congr_points ext₂
  rw [surgery_affine_curve_edge_reversed u c d] at eq
  rw [affineCurveEdge_periodic_cut u up a b,affineCurveEdge_join u b c (a+1),affineCurveEdge_join u c d (a+1),
    affineCurveEdge_join w 0 x₁ 1,affineCurveEdge_join w x₁ x₂ 1,affineCurveEdge_join w x₂ x₃ 1,ep,eq]
  calc
    _ = affineCurveEdge u a b+affineCurveEdge u c d+(affineCurveEdge w x₁ x₂+affineCurveEdge w x₃ 1):=by abel
    _ = _ :=by rw [patch];abel
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.single_curve_reversal_local_homology
