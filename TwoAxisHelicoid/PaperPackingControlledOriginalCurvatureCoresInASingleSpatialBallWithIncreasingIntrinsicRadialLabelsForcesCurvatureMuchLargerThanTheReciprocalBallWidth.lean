import TwoAxisHelicoid.PaperIntrinsicPhysicalPointSelection
import Mathlib.Tactic
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
private theorem compact_ball_forces_two_close_normalized_centers (A:ℝ){η:ℝ}(hp:0<η):
    ∃N:ℕ,∀F:Fin (N+1)→E3,(∀k,‖F k‖≤A)→∃j k:Fin (N+1),j≠k ∧ dist (F j) (F k)<η := by
  classical
  let V:=closedBall (0:E3) A
  let O:=fun v:V=>ball (v:E3) (η/2)
  have cover:V⊆⋃v:V,O v:=fun v hv=>mem_iUnion.mpr ⟨⟨v,hv⟩,mem_ball_self (half_pos hp)⟩
  obtain ⟨T,cover⟩:=(isCompact_closedBall (0:E3) A).elim_finite_subcover O (fun _=>isOpen_ball) cover
  refine ⟨T.card,?_⟩
  intro F inside
  have locate(k:Fin (T.card+1)):∃v:T,F k∈O v.val:=by
    obtain ⟨v,hv,vx⟩:=mem_iUnion₂.mp (cover (mem_closedBall.mpr (by simpa only [dist_zero_right] using inside k)))
    exact ⟨⟨v,hv⟩,vx⟩
  choose cell has using locate
  by_contra! sep
  have inj:Injective cell:=by
    intro j k eq
    by_contra ne
    have d₁:=mem_ball.mp (has j)
    have d₂:=mem_ball.mp (eq ▸ has k : F k∈O (cell j).val)
    have tri:=dist_triangle_right (F j) (F k) ((cell j).val:E3)
    linarith only [sep j k ne,d₁,d₂,tri]
  have bd:=Fintype.card_le_of_injective cell inj
  simp only [Fintype.card_fin,Fintype.card_coe] at bd
  omega

/-- Uniform packing after translation and dilation. Labels can be measured
from a moving material point. Close pairs are tested in the genuine
curvature ball about the first of the two centers. -/
theorem packed_curvature_cores_with_separated_material_labels_and_all_sheet_capture_cannot_all_have_bounded_width_times_curvature {K H:ℝ}(kp:0<K)(hp:0<H):
    ∃N:ℕ,∀{M:Type*}(X:M→E3)(κ label:M→ℝ)(w:E3){e:ℝ},0<e→∀(b:ℝ)(F:Fin (N+1)→M),
      (∀j,dist (X (F j)) w≤K*e)→(∀j,0<κ (F j))→
      (∀j,|label (F j)-(b+(j.val:ℝ)*((4*K+1)*e))|≤K*e)→
      (∀j k,dist (X (F k)) (X (F j))<(κ (F j))⁻¹→|label (F j)-label (F k)|≤K*e)→
      ∃j,H<e*κ (F j) := by
  obtain ⟨N,packing⟩:=compact_ball_forces_two_close_normalized_centers K (inv_pos.mpr hp)
  refine ⟨N,?_⟩
  intro M X κ label w e ep b F bound pos loc capture
  let Z:=fun t:Fin (N+1)=>e⁻¹ • (X (F t)-w)
  have inside(j:Fin (N+1)):‖Z j‖≤K:=by
    rw [show ‖Z j‖=e⁻¹*dist (X (F j)) w by simp only [Z,norm_smul,Real.norm_of_nonneg (inv_pos.mpr ep).le,dist_eq_norm]]
    rw [←div_eq_inv_mul,div_le_iff₀ ep]
    exact bound j
  obtain ⟨j,k,ne,near⟩:=packing Z inside
  have eq:dist (Z j) (Z k)=e⁻¹*dist (X (F k)) (X (F j)):=by
    rw [show dist (Z j) (Z k)=_ from dist_smul₀ _ _ _,Real.norm_of_nonneg (inv_pos.mpr ep).le,dist_sub_right,dist_comm]
  rw [eq,←div_eq_inv_mul,div_lt_iff₀ ep] at near
  by_contra! small
  have close:dist (X (F k)) (X (F j))<(κ (F j))⁻¹:=by
    apply near.trans_le
    rw [←div_eq_inv_mul,div_le_iff₀ hp,←div_eq_inv_mul,le_div_iff₀ (pos j)]
    exact small j
  have bd:=abs_le.mp (capture j k close)
  have far(i h:Fin (N+1))(lt:i<h):K*e<label (F h)-label (F i):=by
    have jump:(i.val:ℝ)+1≤(h.val:ℝ):=by exact_mod_cast (show i.val+1≤h.val from lt)
    have pp:0<(4*K+1)*e:=mul_pos (by linarith) ep
    nlinarith only [(abs_le.mp (loc i)).2,(abs_le.mp (loc h)).1,mul_le_mul_of_nonneg_right jump pp.le,mul_pos kp ep,ep]
  rcases lt_or_gt_of_ne ne with lt|gt
  · linarith only [far j k lt,bd.1]
  · linarith only [far k j gt,bd.2]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.packed_curvature_cores_with_separated_material_labels_and_all_sheet_capture_cannot_all_have_bounded_width_times_curvature
