import TwoAxisHelicoid.PaperTheTwoSpecifiedMergerArmsHaveOneCommonSpatialLimit
import TwoAxisHelicoid.PaperCompactUltrafilterLimitsOfConnectedMaterialSets
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric
open scoped Topology NNReal

def TwoArmFirstMergerContact.trace {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}{D:FirstMergerRawBlowdown s core a}
    (C:TwoArmFirstMergerContact D)(p:ℕ→s.carrier):Set E3:=materialSetTrace D.l (fun i=>
      (fun q=>a i • coordinateToEuclidean (s.position q)) '' connectedComponentIn (C.domain i) (p i))

/-- Both distinct marked material components span, in their own compact
connected traces, from the origin to the very same true unit-sphere point.
Each entire trace stays in the closed unit ball of the original support. -/
theorem TwoArmFirstMergerContact.both_compact_connected_traces_span_origin_and_common_sphere_contact
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}{D:FirstMergerRawBlowdown s core a}(C:TwoArmFirstMergerContact D):
    ∀T:Set E3,T=C.trace (fun _=>core) ∨ T=C.trace D.marks.point→
      IsCompact T ∧ IsConnected T ∧ T⊆closedBall 0 1∩D.L ∧ (0:E3)∈T ∧ C.x∈T:=by
  let Y:=fun (i:ℕ)(w:s.carrier)=>a i • coordinateToEuclidean (s.position w)
  have proof (p q:ℕ→s.carrier)(pl:Tendsto (fun i=>Y i (p i)) (D.l:Filter ℕ) (𝓝 0))
      (ql:Tendsto (fun i=>Y i (q i)) (D.l:Filter ℕ) (𝓝 C.x))
      (present:∀ᶠ i in (D.l:Filter ℕ),q i∈connectedComponentIn (C.domain i) (p i)):
      let T:=C.trace p
      IsCompact T ∧ IsConnected T ∧ T⊆closedBall 0 1∩D.L ∧ (0:E3)∈T ∧ C.x∈T:=by
    intro T
    let A:=fun i=>Y i '' connectedComponentIn (C.domain i) (p i)
    have origin:(0:E3)∈T:=materialSetTrace_contains_marked_limit (present.mono fun i h=>
      show Y i (p i)∈A i from mem_image_of_mem _ (mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨q i,h⟩))) pl
    have contact:C.x∈T:=materialSetTrace_contains_marked_limit (present.mono fun i h=>
      show Y i (q i)∈A i from mem_image_of_mem _ h) ql
    have raw:∀ᶠ i in (D.l:Filter ℕ),∀y∈A i,‖y‖<1+(C.gap i:ℝ):=by
      filter_upwards [C.windows] with i ⟨W,h,_,_,_⟩ y value
      obtain ⟨z,zm,rfl⟩:=value
      exact mem_ball_zero_iff.mp (W.confined (h ▸ (connectedComponentIn_subset _ _ zm)))
    have keep:∀ᶠ i in (D.l:Filter ℕ),A i⊆closedBall (0:E3) 2:=raw.mono fun i hi y hy=>
      mem_closedBall_zero_iff.mpr (by linarith only [hi y hy,(C.bounds i).2])
    have con:IsPreconnected T:=materialSetTrace_preconnected_of_compact_confinement D.l A (isCompact_closedBall _ _) keep
      (.of_forall fun i=>isPreconnected_connectedComponentIn.image _ (((continuous_const (y:=a i)).smul
        (coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous)).continuousOn))
    have sub:T⊆closedBall (0:E3) 1∩D.L:=by
      intro y hit
      refine ⟨mem_closedBall_zero_iff.mpr ?_,?_⟩
      · by_contra! large
        let d:=(‖y‖-1)/2
        have dp:0<d:=half_pos (sub_pos.mpr large)
        have sm:1+d<‖y‖:=by dsimp [d];linarith
        have ny:{v:E3|1+d<‖v‖}∈𝓝 y:=(isOpen_lt continuous_const continuous_norm).mem_nhds sm
        obtain ⟨i,⟨v,va,high⟩,bd,gap⟩:=((hit _ ny).and (raw.and ((C.vanishes.mono_left D.finer).eventually_lt_const dp))).exists
        exact (show 1+d<‖v‖ from high).not_ge (by linarith only [bd v va,gap])
      · by_contra miss
        obtain ⟨U,near,away⟩:=D.outside y miss
        obtain ⟨i,⟨v,⟨w,_,rfl⟩,inU⟩,avoids⟩:=((hit _ near).and (D.finer away)).exists
        exact avoids w inU
    have compact:IsCompact T:=(isCompact_closedBall (0:E3) 1).of_isClosed_subset (materialSetTrace_closed D.l A) (fun y hy=>(sub hy).1)
    exact ⟨compact,⟨⟨0,origin⟩,con⟩,sub,origin,contact⟩
  rintro T (rfl|rfl)
  · have pl:Tendsto (fun i=>Y i core) (D.l:Filter ℕ) (𝓝 0):=by
      simpa only [zero_smul] using (D.marks.shrinks.mono_left D.finer).smul_const (coordinateToEuclidean (s.position core))
    apply proof _ C.left pl C.leftConverges
    filter_upwards [C.windows] with i ⟨W,h,_,v,_⟩
    rw [h,v];exact W.leftSide.1
  · apply proof _ C.right (D.marks.collapsed.mono_left D.finer) C.rightConverges
    filter_upwards [C.windows] with i ⟨W,h,_,_,v⟩
    rw [h,v];exact W.rightSide.1
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.TwoArmFirstMergerContact.both_compact_connected_traces_span_origin_and_common_sphere_contact
