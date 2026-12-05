import TwoAxisHelicoid.PaperIdealCircleInvolutionFiniteFixed
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped Topology
/-- A continuous tail whose sequences have cluster points in a finite
set has a single actual endpoint. The proof uses compactness supplied by
the subsequence hypothesis and the intermediate value property. -/
theorem continuous_tail_single_finite_cluster {E:Type*}[MetricSpace E]
    (X:ℝ→E)(K:Set E)(finite:K.Finite)
    (smooth:∃T:ℝ,ContinuousOn X (Ici T))
    (clusters:∀q:ℕ→ℝ,Tendsto q atTop atTop → ∃p∈K,∃j:ℕ→ℕ,StrictMono j ∧
      Tendsto (fun n=>X (q (j n))) atTop (𝓝 p)):
    ∃p∈K,Tendsto X atTop (𝓝 p):=by
  obtain ⟨p,pk,j,mono,con⟩:=clusters (fun n:ℕ=>(n:ℝ)) tendsto_natCast_atTop_atTop
  refine ⟨p,pk,Metric.tendsto_nhds.mpr ?_⟩
  intro ε ep
  by_contra bad
  have far:∃ᶠ t:ℝ in atTop,ε≤dist (X t) p:=by simpa only [Filter.Frequently,not_le] using bad
  obtain ⟨δ,rangeD,avoid⟩:=(Ioo_infinite ep).exists_notMem_finite (finite.image (fun w=>dist w p))
  obtain ⟨T,ct⟩:=smooth
  let z(n:ℕ):ℝ:=(j n:ℝ)
  have inf:Tendsto z atTop atTop:=tendsto_natCast_atTop_atTop.comp mono.tendsto_atTop
  have close:∀ᶠ n in atTop,dist (X (z n)) p<δ:=con.eventually (Metric.ball_mem_nhds p rangeD.1)
  have existsHit(n:ℕ):∃x:ℝ,(n:ℝ)≤x ∧ dist (X x) p=δ:=by
    obtain ⟨k,slow,base⟩:=(close.and (inf.eventually_ge_atTop (max T n))).exists
    obtain ⟨b,larg,xb⟩:=(far.and_eventually (eventually_ge_atTop (z k))).exists
    have sub:Icc (z k) b⊆Ici T:=fun t ht=>(le_max_left T _).trans (base.trans ht.1)
    have cont:ContinuousOn (fun t=>dist (X t) p) (Icc (z k) b):=(continuous_id.dist continuous_const).continuousOn.comp (ct.mono sub) (mapsTo_univ _ _)
    obtain ⟨t,tt,eq⟩:=intermediate_value_Icc xb cont (show δ∈Icc (dist (X (z k)) p) (dist (X b) p) from ⟨slow.le,rangeD.2.le.trans larg⟩)
    exact ⟨t,(le_max_right T _).trans (base.trans tt.1),eq⟩
  choose q qb qe using existsHit
  have qinf:Tendsto q atTop atTop:=tendsto_atTop_mono qb tendsto_natCast_atTop_atTop
  obtain ⟨v,vk,i,_,cv⟩:=clusters q qinf
  have dl:=cv.dist (tendsto_const_nhds (x:=p))
  have cons:Tendsto (fun n=>dist (X (q (i n))) p) atTop (𝓝 δ):=tendsto_const_nhds.congr' (.of_forall fun n=>(qe (i n)).symm)
  exact avoid ⟨v,vk,tendsto_nhds_unique dl cons⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.continuous_tail_single_finite_cluster

