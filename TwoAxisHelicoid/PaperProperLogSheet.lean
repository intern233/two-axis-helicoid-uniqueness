import TwoAxisHelicoid.PaperCoveringSheetClosed
import TwoAxisHelicoid.PaperLogCoveringExterior

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Topology Filter
open scoped Topology

/-- An actual embedded multi-valued graph on a full log-radius half-plane
is proper after restricting to a fixed smaller exterior. The underlying
surface can have vertical tangencies away from the graph, even in the
same exterior. -/
theorem log_sheet_truncation_is_proper {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyPathConnectedSpace X] (a : ℝ) (π : X → ℂ) (cp : Continuous π)
    (j : {z:ℂ // a<z.re} → X) (cj : Continuous j) (ij : Injective j)
    (projection : ∀ q, π (j q)=exp (q:ℂ))
    (regular : ∀ q, ∃ V : Set X, IsOpen V ∧ j q∈V ∧ V.InjOn π) :
    IsProperMap (j ∘ insideLogHalfPlane a) := by
  let U := {x:X | Real.exp a < ‖π x‖}
  let K := {x:X | Real.exp (a+1) ≤ ‖π x‖}
  have ou : IsOpen U := isOpen_lt continuous_const cp.norm
  let _ := ou.locallyPathConnectedSpace
  have ck : IsClosed K := isClosed_le continuous_const cp.norm
  have sub : K⊆U := fun x hx => (Real.exp_lt_exp.mpr (lt_add_one a)).trans_le hx
  let p : U → {w:ℂ // Real.exp a < ‖w‖} := fun x => ⟨π x.1,x.2⟩
  let s : {z:ℂ // a<z.re} → U := fun q => ⟨j q, by
    change Real.exp a < ‖π (j q)‖
    rw [projection,norm_exp]
    exact Real.exp_lt_exp.mpr q.2⟩
  have cover : IsCoveringMap (p ∘ s) := by
    convert! log_half_plane_covers_exterior a using 1
    funext q
    exact Subtype.ext (projection q)
  have injp : ∀ q, ∃ V : Set U, IsOpen V ∧ s q∈V ∧ V.InjOn p := by
    intro q
    obtain ⟨W,w,qw,iw⟩ := regular q
    exact ⟨Subtype.val ⁻¹' W, w.preimage continuous_subtype_val,qw,fun x hx y hy h =>
      Subtype.ext (iw hx hy (congrArg Subtype.val h))⟩
  have ce := covering_sheet_closed_embedding (j:=s) (π:=p) (cj.subtype_mk _) 
    (fun _ _ h => ij (congrArg Subtype.val h)) ((cp.comp continuous_subtype_val).subtype_mk _) cover injp
  have ht : ∀ q,((s ∘ insideLogHalfPlane a) q:X)∈K := by
    intro q
    change Real.exp (a+1) ≤ ‖π (j (insideLogHalfPlane a q))‖
    rw [projection,norm_exp,Real.exp_le_exp]
    change a+1 ≤ ((q:ℂ)+((a+1:ℝ):ℂ)).re
    simp only [add_re,ofReal_re]
    linarith [q.2]
  exact (closed_sheet_inside_closed_region (ce.comp (inside_log_half_plane_closed_embedding a))
    ck sub ht).isProperMap

end TwoAxisHelicoid.Paper
