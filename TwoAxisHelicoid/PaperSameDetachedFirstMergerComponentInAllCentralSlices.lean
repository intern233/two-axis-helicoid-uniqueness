import TwoAxisHelicoid.PaperBothFirstMergerTracesSpanEveryCentralPlane
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology RealInnerProductSpace

/-- The trace of the one closed subcritical component selected by the
initially separated material seed. -/
def FirstMergerRawBlowdown.seedTrace {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)(b:ℝ):Set E3:=
  let Y:=fun (i:ℕ)(w:s.carrier)=>a i • coordinateToEuclidean (s.position w)
  materialSetTrace D.l (fun i=>Y i '' closure (connectedComponentIn ((Y i) ⁻¹' ball 0 b) (D.marks.point i)))

theorem FirstMergerRawBlowdown.seed_trace_in_detached_trace_below_threshold
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a){b:ℝ}(below:b≤1):
    D.seedTrace b⊆D.detachedTrace b:=by
  let _ : LocallyConnectedSpace s.carrier:=ChartedSpace.locallyConnectedSpace ℂ _
  let Y:=fun (i:ℕ)(w:s.carrier)=>a i • coordinateToEuclidean (s.position w)
  intro x hx U nb
  filter_upwards [hx U nb] with i ⟨_,⟨v,vc,rfl⟩,near⟩
  let W:=(Y i) ⁻¹' ball 0 b
  let C:=connectedComponentIn W core
  let V:=connectedComponentIn W (D.marks.point i)
  have ct:Continuous (Y i):=(continuous_const (y:=a i)).smul (coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous)
  have sep:V⊆Cᶜ:=by
    intro q qv qc
    have eq:V=C:=(connectedComponentIn_eq qv).trans (connectedComponentIn_eq qc).symm
    have pin:D.marks.point i∈V:=mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨q,qv⟩)
    have pc:D.marks.point i∈C:=eq ▸ pin
    exact below.not_gt ((D.marks.exactOpen i b).mp pc)
  refine ⟨Y i v,⟨v,?_,rfl⟩,near⟩
  exact closure_minimal sep (isOpen_ball.preimage ct).connectedComponentIn.isClosed_compl vc

theorem FirstMergerRawBlowdown.seed_and_core_traces_coincide_above_threshold
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a){b:ℝ}(above:1<b):
    D.seedTrace b=D.coreTrace b:=by
  unfold seedTrace coreTrace
  dsimp only
  congr 1
  funext i
  rw [←connectedComponentIn_eq ((D.marks.exactOpen i b).mpr above)]

theorem FirstMergerRawBlowdown.the_same_seed_trace_has_arms_in_every_central_plane
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)(F:HelicoidSpatialFrame)
    {b:ℝ}(bp:0<b)(b1:b≤1):
    ∃K:Set E3,IsCompact K ∧ IsConnected K ∧ 0∈K ∧
      K⊆closedBall 0 b ∩ (blowdownFrameLinearHeight F) ⁻¹' {0} ∩ D.seedTrace b ∧ ∃w∈K,‖w‖=b:=by
  let Y:=fun (i:ℕ)(v:s.carrier)=>a i • coordinateToEuclidean (s.position v)
  let C:=fun i=>closure (connectedComponentIn ((Y i) ⁻¹' ball 0 b) (D.marks.point i))
  have ct(i):Continuous (Y i):=(continuous_const (y:=a i)).smul (coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous)
  apply compact_connected_slice_in_the_trace_of_one_material_class D.l Y ct C D.marks.point (D.marks.collapsed.mono_left D.finer)
    (blowdownFrameLinearHeight F) b
  apply D.finer
  filter_upwards [D.marks.exact_seed_component_level_arms bp b1] with i row
  obtain ⟨Q,con,root,all,last⟩:=row F
  exact ⟨Q,con,root,fun q h=>⟨(all q h).1,(all q h).2.2⟩,last⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.FirstMergerRawBlowdown.seed_trace_in_detached_trace_below_threshold
#print axioms TwoAxisHelicoid.Paper.FirstMergerRawBlowdown.seed_and_core_traces_coincide_above_threshold
#print axioms TwoAxisHelicoid.Paper.FirstMergerRawBlowdown.the_same_seed_trace_has_arms_in_every_central_plane

