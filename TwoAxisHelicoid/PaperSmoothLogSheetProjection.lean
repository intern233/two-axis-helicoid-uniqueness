import TwoAxisHelicoid.LogarithmicGraphCoordinates
import TwoAxisHelicoid.ThinSlabPropII13CM1Bridge

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Topology Filter Metric
open scoped Topology ContDiff

/-- On a genuine smooth log-parametrized graph inside an embedded
regular two-surface, the physical horizontal projection is locally
injective on the entire surface, including nearby points whose
membership in the graph is initially unknown. -/
theorem horizontal_projection_regular_on_log_sheet {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ} (embedded : IsClosedEmbedding Y)
    (regular : ∀ p,RegularImmersionChart Y (chartAt ℂ p))
    {j : ℂ → M} {u : ℂ → ℝ} {D : Set ℂ} (op : IsOpen D)
    (cj : ContinuousOn j D) (smooth : ∀ z∈D,ContDiffAt ℝ ∞ u z)
    (graph : ∀ z∈D,Y (j z)=logarithmicGraph u z) {a : ℂ} (ha : a∈D) :
    ∃ V : Set M, IsOpen V ∧ j a∈V ∧ V.InjOn (spatialGraphProjection 0 1 ∘ Y) := by
  let w₀ := exp a
  let b := fun w:ℂ => logarithmicGraphBranch a (w-w₀)
  have center : b w₀=a := by simp [b,logarithmicGraphBranch_center]
  have pos : 0<‖w₀‖/2 := half_pos (norm_pos_iff.mpr (exp_ne_zero a))
  have inv (w : ℂ) (hw : w∈ball w₀ (‖w₀‖/2)) :
      ContDiffAt ℝ ∞ b w ∧ exp (b w)=w := by
    have small : w-w₀∈ball (0:ℂ) (‖w₀‖/2) := by simpa only [mem_ball,dist_zero_right,dist_eq_norm,sub_zero] using hw
    have h := logarithmicGraphBranch_control small
    have h1 : ContDiffAt ℝ ∞ (logarithmicGraphBranch a) (w-w₀) := h.2.1.contDiffAt.restrict_scalars ℝ
    have h2 : ContDiffAt ℝ ∞ (fun z:ℂ => z-w₀) w := contDiffAt_id.sub contDiffAt_const
    have composed := h1.comp w h2
    exact ⟨composed,
      h.2.2.trans (by dsimp [w₀]; abel)⟩
  have cb := (inv w₀ (mem_ball_self pos)).1.continuousAt
  have good : b ⁻¹' D ∈ 𝓝 w₀ := cb.preimage_mem_nhds (op.mem_nhds (center ▸ ha))
  obtain ⟨r,rp,inside⟩ := Metric.mem_nhds_iff.mp (inter_mem good (ball_mem_nhds w₀ pos))
  let σ := j ∘ b
  let v := u ∘ b
  have cσ : ContinuousOn σ (ball w₀ r) := by
    intro w hw
    exact (cj.continuousAt (op.mem_nhds (inside hw).1)).comp
      (inv w (inside hw).2).1.continuousAt |>.continuousWithinAt
  have hg (w : ℂ) (hw : w∈ball w₀ r) : Y (σ w)=euclideanGraph v w ∧ ContDiffAt ℝ ∞ v w := by
    have h := inv w (inside hw).2
    refine ⟨?_,(smooth (b w) (inside hw).1).comp w h.1⟩
    simpa only [σ,v,comp_apply,logarithmicGraph,euclideanGraph,h.2] using graph (b w) (inside hw).1
  have opV := thinSlab_smooth_graph_image_isOpen embedded regular cσ hg
  have proj (w : ℂ) (hw : w∈ball w₀ r) : (spatialGraphProjection 0 1 ∘ Y) (σ w)=w := by
    rw [comp_apply,(hg w hw).1]
    simp [euclideanGraph,spatialGraphProjection,Complex.equivRealProdCLM_symm_apply]
  refine ⟨σ '' ball w₀ r,opV,⟨w₀,mem_ball_self rp,by simp [σ,center]⟩,?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ same
  exact congrArg σ ((proj x hx).symm.trans (same.trans (proj y hy)))

end TwoAxisHelicoid.Paper
