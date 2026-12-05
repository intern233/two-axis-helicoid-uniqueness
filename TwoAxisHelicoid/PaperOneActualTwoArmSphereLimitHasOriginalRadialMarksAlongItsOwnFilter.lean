import TwoAxisHelicoid.PaperPersistentGenuineRadialContactOfBothDesignatedFirstMergerArms
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric
open scoped Topology NNReal

/-- The same common contact of the chosen macroscopic components is the
limit of the points where both original components actually attach. -/
theorem FirstMergerRawBlowdown.has_radially_marked_common_two_arm_contact {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}
    (D:FirstMergerRawBlowdown s core a):∃C:TwoArmFirstMergerContact D,∀ᶠ i in (D.l:Filter ℕ),TrueRadialTwoArmMark s core (D.marks.point i) (C.edge i) (C.domain i):=by
  let Y:=fun (i:ℕ)(w:s.carrier)=>a i • coordinateToEuclidean (s.position w)
  obtain ⟨ε,H,edge,left,right,et,eb,decorated⟩:=D.persistent_common_radial_two_arm_windows
  have rows:∀ᶠ i in (D.l:Filter ℕ),∃W:FirstMergerTwoArmWindow core (D.marks.point i) (Y i) (1-(ε i:ℝ)) (1+(ε i:ℝ)) (ε i),H i=W.domain ∧ edge i=W.edge ∧ left i=W.left ∧ right i=W.right:=decorated.mono fun _ ⟨W,ha,ea,la,ra,_⟩=>⟨W,ha,ea,la,ra⟩
  have mark:=decorated.mono fun _ ⟨_,_,_,_,_,d⟩=>d
  let E:=fun i=>Y i (edge i)
  have shell:∀ᶠ i in (D.l:Filter ℕ),1-(ε i:ℝ)≤‖E i‖ ∧ ‖E i‖<1+(ε i:ℝ):=by
    filter_upwards [rows] with i ⟨W,_,atEdge,_,_⟩
    change 1-(ε i:ℝ)≤‖Y i (edge i)‖ ∧ ‖Y i (edge i)‖<1+(ε i:ℝ)
    rw [atEdge]
    exact ⟨W.edgeBand.2,mem_ball_zero_iff.mp (W.windowConfined W.edgeBand.1)⟩
  have within:∀ᶠ i in (D.l:Filter ℕ),E i∈closedBall (0:E3) 2:=shell.mono fun i hi=>
    mem_closedBall_zero_iff.mpr (by linarith only [hi.2,(eb i).2])
  obtain ⟨x,_,cv⟩:=(isCompact_closedBall (0:E3) 2).ultrafilter_le_nhds' (D.l.map E) within
  have lim:Tendsto E (D.l:Filter ℕ) (𝓝 x):=cv
  have ev:=et.mono_left D.finer
  have down:Tendsto (fun i=>1-(ε i:ℝ)) (D.l:Filter ℕ) (𝓝 1):=by simpa only [sub_zero] using (tendsto_const_nhds (x:=(1:ℝ))).sub ev
  have up:Tendsto (fun i=>1+(ε i:ℝ)) (D.l:Filter ℕ) (𝓝 1):=by simpa only [add_zero] using (tendsto_const_nhds (x:=(1:ℝ))).add ev
  have unit:‖x‖=1:=le_antisymm (le_of_tendsto_of_tendsto lim.norm up (shell.mono fun _ h=>h.2.le))
    (le_of_tendsto_of_tendsto down lim.norm (shell.mono fun _ h=>h.1))
  have supported:x∈D.L:=by
    by_contra miss
    obtain ⟨U,nb,avoid⟩:=D.outside x miss
    obtain ⟨i,hit,skip⟩:=((lim.eventually nb).and (D.finer avoid)).exists
    exact skip (edge i) hit
  have delta:∀ᶠ i in (D.l:Filter ℕ),dist (Y i (left i)) (E i)≤(ε i:ℝ) ∧ dist (Y i (right i)) (E i)≤(ε i:ℝ):=by
    filter_upwards [rows] with i ⟨W,_,atEdge,atLeft,atRight⟩
    dsimp only [E]
    rw [atEdge,atLeft,atRight]
    exact ⟨W.diameter_bound W.leftSide.2 W.edgeBand.1,W.diameter_bound W.rightSide.2 W.edgeBand.1⟩
  have follows (f:ℕ→E3)(close:∀ᶠ i in (D.l:Filter ℕ),dist (f i) (E i)≤(ε i:ℝ)):Tendsto f (D.l:Filter ℕ) (𝓝 x):=by
    apply Metric.tendsto_nhds.mpr
    intro b bp
    filter_upwards [close,ev.eventually_lt_const (half_pos bp),(Metric.tendsto_nhds.mp lim) _ (half_pos bp)] with i bd small near
    linarith only [dist_triangle (f i) (E i) x,bd,small,near]
  exact ⟨⟨ε,et,eb,H,edge,left,right,rows,x,unit,supported,lim,follows _ (delta.mono fun _ h=>h.1),
    follows _ (delta.mono fun _ h=>h.2)⟩,mark⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.FirstMergerRawBlowdown.has_radially_marked_common_two_arm_contact

