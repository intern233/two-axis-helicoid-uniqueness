import TwoAxisHelicoid.PaperSmoothMarkInImmersedChart
import TwoAxisHelicoid.PaperOrderedDiskMaterialEmbeddings
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold
open scoped Topology ContDiff Manifold RealInnerProductSpace

theorem material_graph_projecting_to_identity_has_open_image
    {M:Type*} [TopologicalSpace M] [ChartedSpace ℂ M] {Z:M→E3}
    (ambient:∀q:M,let e:=chartAt ℂ q;ContDiffAt ℝ ∞ (Z ∘ e.symm) (e q) ∧ Injective (fderiv ℝ (Z ∘ e.symm) (e q)))
    {f:ℂ→M} {U:Set ℂ} (op:IsOpen U) (cf:ContinuousOn f U)
    (sm:ContDiffOn ℝ ∞ (Z ∘ f) U) {P:E3→L[ℝ]ℂ} {c:E3} (project:∀z∈U,P (Z (f z)-c)=z):
    IsOpen (f '' U):=by
  apply continuous_regular_material_disk_has_open_image ambient op cf
  intro w hw
  have h:=sm.contDiffAt (op.mem_nhds hw)
  refine ⟨h,?_⟩
  have fix:(fun z:ℂ=>P (Z (f z)-c))=ᶠ[𝓝 w] id:=Filter.eventually_of_mem (op.mem_nhds hw) project
  have der:=P.hasFDerivAt.comp w ((h.differentiableAt (by simp)).hasFDerivAt.sub_const c)
  have eq:P.comp (fderiv ℝ (Z ∘ f) w)=ContinuousLinearMap.id ℝ ℂ:=der.fderiv.symm.trans (fix.fderiv_eq.trans fderiv_id)
  intro u v uv
  have same:P (fderiv ℝ (Z ∘ f) w u)=P (fderiv ℝ (Z ∘ f) w v):=congrArg P uv
  change (P.comp (fderiv ℝ (Z ∘ f) w)) u=(P.comp (fderiv ℝ (Z ∘ f) w)) v at same
  rw [eq] at same;exact same

/-- The graph is a whole component inside any smaller spatial set whose projection
is contained strictly inside its parameter disk. -/
theorem material_parameter_disk_traps_component {M:Type*} [TopologicalSpace M] [T2Space M]
    (f:ℂ→M) {r d:ℝ} (room:d<r) (cf:ContinuousOn f (ball 0 r)) (op:IsOpen (f '' ball 0 r))
    {W:Set M} (inside:∀z∈ball (0:ℂ) r,f z∈W→‖z‖≤d) {p:M} (inW:p∈W) (inD:p∈f '' ball 0 r):
    connectedComponentIn W p⊆f '' ball 0 r:=by
  let K:=f '' closedBall (0:ℂ) d
  let V:=f '' ball (0:ℂ) r
  let C:=connectedComponentIn W p
  have kc:IsCompact K:=(isCompact_closedBall _ _).image_of_continuousOn (cf.mono (closedBall_subset_ball room))
  have kv:K⊆V:=image_mono (closedBall_subset_ball room)
  have cover:C⊆K∪Vᶜ:=by
    intro q hq
    by_cases qv:q∈V
    · obtain ⟨z,zr,rfl⟩:=qv
      exact Or.inl ⟨z,mem_closedBall_zero_iff.mpr (inside z zr (connectedComponentIn_subset _ _ hq)),rfl⟩
    · exact Or.inr qv
  have all: C⊆K:=(isPreconnected_iff_subset_of_disjoint_closed.mp isPreconnected_connectedComponentIn K Vᶜ kc.isClosed op.isClosed_compl cover
    (by rw [←not_nonempty_iff_eq_empty];rintro ⟨q,qc,qk,qn⟩;exact qn (kv qk))).resolve_right (fun h=>h (mem_connectedComponentIn inW) inD)
  exact all.trans kv
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.material_graph_projecting_to_identity_has_open_image
#print axioms TwoAxisHelicoid.Paper.material_parameter_disk_traps_component
