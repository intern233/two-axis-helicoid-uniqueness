import TwoAxisHelicoid.PaperOneMaterialLabelPersistsOnOriginalSubdisk
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function
open scoped Topology
/-- Original ambient positions admitting a simultaneous limit of moving
measurements on the very same samples form a closed subset of space. -/
theorem positions_with_a_fixed_limit_of_index_dependent_observations_are_closed
    {E Q G:Type*}[PseudoMetricSpace E][PseudoMetricSpace G][Nonempty Q]
    (l:Ultrafilter ℕ)(fine:(l:Filter ℕ)≤atTop)(X:ℕ→Q→E)(D:ℕ→Q→G)(u:G):
    IsClosed {x:E|∃q:ℕ→Q,Tendsto (fun i=>X i (q i)) (l:Filter ℕ) (𝓝 x) ∧
      Tendsto (fun i=>D i (q i)) (l:Filter ℕ) (𝓝 u)}:=by
  apply isOpen_compl_iff.mp
  apply Metric.isOpen_iff.mpr
  intro x miss
  let Y:=fun i q=>(X i q,D i q)
  obtain ⟨r,rp,avoid⟩:=uniform_neighborhood_of_converging_seeds l fine Y (fun _ _=>False) (isCompact_singleton (x:=(x,u))) (by
    intro y hy q cv
    obtain rfl:y=(x,u):=hy
    obtain ⟨qx,qu⟩:=(Prod.tendsto_iff _ _).mp cv
    exact False.elim (miss ⟨q,qx,qu⟩))
  refine ⟨r,rp,?_⟩
  rintro v near ⟨q,qv,qu⟩
  have conv:Tendsto (fun i=>Y i (q i)) (l:Filter ℕ) (𝓝 (v,u)):=qv.prodMk_nhds qu
  have inB:(v,u)∈ball (x,u) r:=by
    change dist (v,u) (x,u)<r
    rw [Prod.dist_eq,dist_self,max_lt_iff];exact ⟨near,rp⟩
  obtain ⟨i,skip,hit⟩:=(avoid.and (conv.eventually (isOpen_ball.mem_nhds inB))).exists
  exact skip _ rfl (q i) hit
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.positions_with_a_fixed_limit_of_index_dependent_observations_are_closed
