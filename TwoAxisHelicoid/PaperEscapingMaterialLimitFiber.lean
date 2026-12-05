import TwoAxisHelicoid.PaperUniformSeedNeighborhood
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Separation.Regular
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology

/-- All simultaneously realized limits of original labels above one prescribed
spatial point; the same ultrafilter is used for the positions and the labels. -/
def materialLimitFiber {E Q G:Type*}[TopologicalSpace E][TopologicalSpace G]
    (l:Filter ℕ)(X:ℕ→Q→E)(g:Q→G)(x:E):Set G:=
  {u|∃q:ℕ→Q,Tendsto (fun i=>X i (q i)) l (𝓝 x) ∧ Tendsto (fun i=>g (q i)) l (𝓝 u)}

theorem material_limit_fiber_is_closed {E Q G:Type*}[PseudoMetricSpace E][PseudoMetricSpace G][Nonempty Q]
    (l:Ultrafilter ℕ)(fine:(l:Filter ℕ)≤atTop)(X:ℕ→Q→E)(g:Q→G)(x:E):
    IsClosed (materialLimitFiber l X g x):=by
  apply isOpen_compl_iff.mp
  apply Metric.isOpen_iff.mpr
  intro u missing
  let Y:=fun i q=>(X i q,g q)
  obtain ⟨r,rp,avoid⟩:=uniform_neighborhood_of_converging_seeds l fine Y (fun _ _=>False) (isCompact_singleton (x:=(x,u))) (by
    intro z hz q cv
    obtain rfl: z=(x,u):=hz
    obtain ⟨a,b⟩:=(Prod.tendsto_iff _ _).mp cv
    exact False.elim (missing ⟨q,a,b⟩))
  refine ⟨r,rp,?_⟩
  rintro v vu ⟨q,qx,qv⟩
  have cv:Tendsto (fun i=>Y i (q i)) (l:Filter ℕ) (𝓝 (x,v)):=qx.prodMk_nhds qv
  have pair:(x,v)∈ball (x,u) r:=by
    change dist (x,v) (x,u)<r
    rw [Prod.dist_eq,dist_self,max_lt_iff];exact ⟨rp,vu⟩
  obtain ⟨i,skip,hit⟩:=(avoid.and (cv.eventually (isOpen_ball.mem_nhds pair))).exists
  exact skip _ rfl (q i) hit

theorem material_limit_fiber_eventually_in_open {E Q G:Type*}[PseudoMetricSpace E][TopologicalSpace G][Nonempty Q]
    (l:Ultrafilter ℕ)(fine:(l:Filter ℕ)≤atTop)(X:ℕ→Q→E)(g:Q→G)(x:E)
    (compactLabels:∀q:ℕ→Q,Tendsto (fun i=>X i (q i)) (l:Filter ℕ) (𝓝 x)→∃u:G,Tendsto (fun i=>g (q i)) (l:Filter ℕ) (𝓝 u))
    {U:Set G}(op:IsOpen U)(covers:materialLimitFiber l X g x⊆U):
    ∃r>0,∀ᶠ i in (l:Filter ℕ),∀q:Q,dist (X i q) x<r→g q∈U:=by
  obtain ⟨r,rp,use⟩:=uniform_neighborhood_of_converging_seeds l fine X (fun _ q=>g q∈U) (isCompact_singleton (x:=x)) (by
    intro z hz q input
    obtain rfl:z=x:=hz
    obtain ⟨u,lu⟩:=compactLabels q input
    exact lu.eventually (op.mem_nhds (covers ⟨q,input,lu⟩)))
  exact ⟨r,rp,use.mono (fun i h=>h x rfl)⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.material_limit_fiber_is_closed
#print axioms TwoAxisHelicoid.Paper.material_limit_fiber_eventually_in_open
