import TwoAxisHelicoid.TwoAxisLeafDoubleSheet
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology

/-- A family of sets indexed by a filter finer than the natural tails admits a single choice converging to x whenever each neighborhood is eventually hit. Empty fibers away from the filter are allowed. -/
theorem eventually_hit_metric_balls_admit_convergent_choice {E:Type*} [PseudoMetricSpace E]
    {l:Filter ℕ} (finer:l≤atTop) (V:ℕ→Set E) (x:E)
    (near:∀ ε>0,∀ᶠ j in l,∃ y∈V j,dist x y<ε) :
    ∃ f:ℕ→E,Tendsto f l (𝓝 x) ∧ ∀ᶠ j in l,f j∈V j := by
  classical
  let d:=fun j=>infDist x (V j)
  let e:=fun j:ℕ=>(1:ℝ)/((j:ℝ)+1)
  have ep(j):0<e j:=by dsimp [e]; positivity
  have h(j)(h:(V j).Nonempty):∃ y∈V j,dist x y<d j+e j:=
    (infDist_lt_iff h).mp (lt_add_of_pos_right _ (ep j))
  let f:=fun j=>if exists_:(V j).Nonempty then Classical.choose (h j exists_) else x
  have chosen(j)(v:(V j).Nonempty):f j∈V j ∧ dist x (f j)<d j+e j:=by
    simpa only [f,dite_eq_left v] using Classical.choose_spec (h j v)
  have eventuallyNonempty:∀ᶠ j in l,(V j).Nonempty:=(near 1 zero_lt_one).mono fun _ ⟨v,hv,_⟩=>⟨v,hv⟩
  have small:Tendsto e l (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat.mono_left finer
  refine ⟨f,Metric.tendsto_nhds.mpr ?_,eventuallyNonempty.mono (fun j hj=>(chosen j hj).1)⟩
  intro ε pos
  filter_upwards [near (ε/2) (half_pos pos),small.eventually_lt_const (half_pos pos)] with j z bound
  obtain ⟨y,hy,disty⟩:=z
  have best:d j≤dist x y:=infDist_le_dist_of_mem hy
  have close:dist x (f j)<d j+e j:=(chosen j ⟨y,hy⟩).2
  rw [dist_comm]
  linarith

/-- In ambient space every regular point in the closure of the genuinely double points is genuinely double for the same sequence and the very same ultrafilter. No uniform curvature, sheet convergence, or neighboring marking is required in this closedness argument. -/
theorem hasDoubleNormalSheets_of_mem_closure_at_regular_point
    {s:PaperSurface} {N:s.carrier→E3} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    {S L:Set E3} {x:E3} (reg:x∈L \ S) (cl:x∈closure {z:E3|HasDoubleNormalSheets s N a l S L z}) :
    HasDoubleNormalSheets s N a l S L x := by
  classical
  let X:=fun j (q:s.carrier)=>a j • coordinateToEuclidean (s.position q)
  let V:=fun j=>{v:E3×ℝ|∃ p q:s.carrier,v.1=X j p ∧ v.2≠0 ∧ X j q=v.1+v.2 • N p}
  have near(ε:ℝ)(ep:0<ε):∀ᶠ j in (l:Filter ℕ),∃ v∈V j,dist (x,(0:ℝ)) v<ε:=by
    obtain ⟨y,yz,xy⟩:=Metric.mem_closure_iff.mp cl (ε/2) (half_pos ep)
    obtain ⟨_,p,q,t,px,tz,pair⟩:=yz
    filter_upwards [Metric.tendsto_nhds.mp px (ε/2) (half_pos ep),Metric.tendsto_nhds.mp tz ε ep,pair] with j jp jt match_
    refine ⟨(X j (p j),t j),⟨p j,q j,rfl,match_.1,match_.2⟩,?_⟩
    rw [Prod.dist_eq]
    apply max_lt
    · have h:=dist_triangle x y (X j (p j))
      have bound:dist y (X j (p j))<ε/2:=by simpa only [dist_comm] using jp
      linarith
    · simpa only [dist_comm] using jt
  obtain ⟨f,lim,ev⟩:=eventually_hit_metric_balls_admit_convergent_choice finer V (x,0) near
  obtain ⟨j,hj⟩:=ev.exists
  obtain ⟨p₀,_,_,_,_⟩:=hj
  let get:=fun j=>if h:f j∈V j then Classical.choose h else p₀
  let get2:=fun j=>if h:f j∈V j then Classical.choose (Classical.choose_spec h) else p₀
  have pair(j)(h:f j∈V j): (f j).1=X j (get j) ∧ (f j).2≠0 ∧ X j (get2 j)=(f j).1+(f j).2 • N (get j):=by
    simpa only [get,get2,dite_eq_left h] using Classical.choose_spec (Classical.choose_spec h)
  have fstLim:Tendsto (fun j=>(f j).1) (l:Filter ℕ) (𝓝 x):=continuous_fst.continuousAt.tendsto.comp lim
  have sndLim:Tendsto (fun j=>(f j).2) (l:Filter ℕ) (𝓝 0):=continuous_snd.continuousAt.tendsto.comp lim
  refine ⟨reg,get,get2,fun j=>(f j).2,fstLim.congr' (ev.mono fun j h=>(pair j h).1),sndLim,?_⟩
  filter_upwards [ev] with j hj
  exact ⟨(pair j hj).2.1,(pair j hj).2.2.trans (by rw [(pair j hj).1])⟩

end TwoAxisHelicoid.Paper
