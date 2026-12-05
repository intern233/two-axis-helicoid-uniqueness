import TwoAxisHelicoid.PaperCompactUltrafilterLimitsOfConnectedMaterialSets
import TwoAxisHelicoid.PaperFirstMergerDetachedMaterialLevelArmsAtEverySubcriticalRadius
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology RealInnerProductSpace

/-- Connected level arms with moving seeds and actual contacts on a fixed
sphere yield a compact connected subset of the trace of the prescribed
material class, entirely at the limiting seed height. -/
theorem compact_connected_slice_in_the_trace_of_one_material_class
    {M:Type*}[TopologicalSpace M](l:Ultrafilter ℕ)(Y:ℕ→M→E3)(ct:∀i,Continuous (Y i))
    (C:ℕ→Set M)(p:ℕ→M)(cv:Tendsto (fun i=>Y i (p i)) (l:Filter ℕ) (𝓝 0))(F:E3→L[ℝ]ℝ)(b:ℝ)
    (arms:∀ᶠ i in (l:Filter ℕ),∃Q:Set M,IsPreconnected Q ∧ p i∈Q ∧
      (∀v∈Q,‖Y i v‖≤b ∧ v∈C i ∧ F (Y i v)=F (Y i (p i))) ∧ ∃v∈Q,‖Y i v‖=b):
    ∃K:Set E3,IsCompact K ∧ IsConnected K ∧ 0∈K ∧
      K⊆closedBall 0 b ∩ F ⁻¹' {0} ∩ materialSetTrace l (fun i=>Y i '' C i) ∧ ∃w∈K,‖w‖=b:=by
  classical
  let good:=fun (i:ℕ)(W:Set M × M)=>IsPreconnected W.1 ∧ p i∈W.1 ∧
    (∀v∈W.1,‖Y i v‖≤b ∧ v∈C i ∧ F (Y i v)=F (Y i (p i))) ∧ W.2∈W.1 ∧ ‖Y i W.2‖=b
  have existsPair:∀ᶠ i in (l:Filter ℕ),∃W,good i W:=by
    filter_upwards [arms] with i ⟨Q,conn,root,all,v,vq,vu⟩
    exact ⟨(Q,v),conn,root,all,vq,vu⟩
  let pair:=fun i=>if h:∃W,good i W then h.choose else (∅,p i)
  have valid:∀ᶠ i in (l:Filter ℕ),good i (pair i):=existsPair.mono (fun i h=>by simpa only [pair,dite_eq_left h] using h.choose_spec)
  let T:=fun i=>Y i '' (pair i).1
  let K:=materialSetTrace l T
  have conf:∀ᶠ i in (l:Filter ℕ),T i⊆closedBall 0 b:=by
    filter_upwards [valid] with i ok
    intro y hy
    obtain ⟨v,hv,eq⟩:=hy
    rw [←eq]
    exact mem_closedBall_zero_iff.mpr ((ok.2.2.1 v hv).1)
  have toBall:K⊆closedBall 0 b:=by
    intro x hx
    by_contra off
    obtain ⟨i,inc,y,iy,miss⟩:=(conf.and (hx _ (isClosed_closedBall.isOpen_compl.mem_nhds off))).exists
    exact miss (inc iy)
  have seed:0∈K:=materialSetTrace_contains_marked_limit (valid.mono fun i h=>show Y i (p i)∈T i from ⟨_,h.2.1,rfl⟩) cv
  have conn:=materialSetTrace_preconnected_of_compact_confinement l T (isCompact_closedBall _ _) conf
    (valid.mono fun i h=>h.1.image _ (ct i).continuousOn)
  let Z:=fun i=>Y i (pair i).2
  have sp:∀ᶠ i in (l:Filter ℕ),Z i∈sphere 0 b:=valid.mono fun i h=>mem_sphere_zero_iff_norm.mpr h.2.2.2.2
  obtain ⟨w,wm,wlim⟩:=(isCompact_sphere (0:E3) b).ultrafilter_le_nhds' (l.map Z) (show sphere 0 b∈l.map Z from sp)
  have wk:w∈K:=materialSetTrace_contains_marked_limit (valid.mono fun i h=>show Z i∈T i from ⟨_,h.2.2.2.1,rfl⟩) wlim
  refine ⟨K,(isCompact_closedBall (0:E3) b).of_isClosed_subset (materialSetTrace_closed l T) toBall,⟨⟨0,seed⟩,conn⟩,
    seed,?_,w,wk,mem_sphere_zero_iff_norm.mp wm⟩
  intro x hx
  have lim:Tendsto (fun i=>F (Y i (p i))) (l:Filter ℕ) (𝓝 (F x)):=by
    apply tendsto_def.mpr
    intro U nb
    filter_upwards [valid,hx (F ⁻¹' U) (F.continuous.continuousAt.preimage_mem_nhds nb)] with i ok ⟨_,⟨v,vq,rfl⟩,near⟩
    change F (Y i v)∈U at near
    rwa [(ok.2.2.1 v vq).2.2] at near
  have zero:F x=0:=by simpa only [map_zero] using tendsto_nhds_unique lim (F.continuous.continuousAt.tendsto.comp cv)
  refine ⟨⟨toBall hx,zero⟩,?_⟩
  intro U nb
  filter_upwards [valid,hx U nb] with i ok ⟨_,⟨v,vq,rfl⟩,near⟩
  exact ⟨_,⟨v,(ok.2.2.1 v vq).2.1,rfl⟩,near⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.compact_connected_slice_in_the_trace_of_one_material_class

