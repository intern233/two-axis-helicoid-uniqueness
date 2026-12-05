import TwoAxisHelicoid.PaperCompactUltrafilterLimitsOfConnectedMaterialSets
import TwoAxisHelicoid.PaperNormalizedIntrinsicPath
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology

/-- The full spatial trace of pointed surfaces admitting uniformly short material paths
in bounded windows has uniformly short paths in the trace from the origin to each bounded point. -/
theorem short_material_paths_to_all_points_in_a_physical_ball_survive_as_short_paths_in_the_entire_spatial_trace
    {I M:Type*}[TopologicalSpace M](l:Ultrafilter I)(Z:I→M→E3)(q:I→M)
    (centers:∀i,Z i (q i)=0)(cl:∀i,IsClosed (range (Z i))){T C:ℝ}(cp:0≤C)
    (capture:∀ᶠ i in (l:Filter I),∀w:M,‖Z i w‖<T→HasShortPhysicalPath (Z i) (q i) w C)
    (x:E3)(member:x∈materialSetTrace l (fun i=>range (Z i)))(inside:‖x‖<T):
    ∃γ:Path (0:E3) x,LipschitzWith ⟨C,cp⟩ γ ∧ ∀t,γ t∈materialSetTrace l (fun i=>range (Z i)):=by
  classical
  have nearest(i:I):∃w:M,∀u:M,dist (Z i w) x≤dist (Z i u) x:=by
    obtain ⟨_,⟨w,rfl⟩,eq⟩:=(cl i).exists_infDist_eq_dist ⟨_,mem_range_self (q i)⟩ x
    refine ⟨w,fun u=>?_⟩
    rw [dist_comm _ x,dist_comm (Z i u) x,←eq]
    exact infDist_le_dist_of_mem (mem_range_self u)
  choose w near using nearest
  have conv:Tendsto (fun i=>Z i (w i)) (l:Filter I) (𝓝 x):=by
    rw [Metric.tendsto_nhds]
    intro ε ep
    filter_upwards [member (ball x ε) (ball_mem_nhds _ ep)] with i hit
    obtain ⟨_,⟨u,rfl⟩,distU⟩:=hit
    exact (near i u).trans_lt (mem_ball.mp distU)
  have paths:∀ᶠ i in (l:Filter I),HasShortPhysicalPath (Z i) (q i) (w i) C:=by
    filter_upwards [capture,conv.norm.eventually_lt_const inside] with i takePoint hnear
    exact takePoint (w i) hnear
  let P(i:I):=HasShortPhysicalPath (Z i) (q i) (w i) C
  let F:=fun (i:I)(t:unitInterval)=>if h:P i then Z i (h.choose t) else 0
  have lip(i:I):LipschitzWith ⟨C,cp⟩ (F i):=by
    by_cases ok:P i
    · obtain ⟨K,cap,lip⟩:=ok.choose_spec
      have eq:F i=Z i ∘ ok.choose:=by funext t;simp only [F,dite_eq_left ok,comp_apply]
      rw [eq];exact lip.weaken cap
    · have eq:F i=fun _=>0:=by funext t;simp only [F,dite_eq_right ok]
      rw [eq];exact (LipschitzWith.const (0:E3)).weaken cp
  have zero(i:I):F i 0=0:=by
    by_cases h:P i
    · simp only [F,dite_eq_left h,Path.source,centers]
    · simp only [F,dite_eq_right h]
  have right:∀ᶠ i in (l:Filter I),F i 1=Z i (w i):=paths.mono fun i hi=>by change P i at hi;simp only [F,dite_eq_left hi,Path.target]
  have present(i:I)(t:unitInterval):F i t∈range (Z i):=by
    by_cases h:P i
    · simp only [F,dite_eq_left h];exact mem_range_self _
    · rw [show F i t=0 by simp only [F,dite_eq_right h],←centers i];exact mem_range_self _
  have bounded(i:I)(t:unitInterval):F i t∈closedBall (0:E3) C:=by
    have d:dist t (0:unitInterval)≤1:=by rw [Subtype.dist_eq];change dist (t:ℝ) 0≤1;simpa only [Real.dist_eq,sub_zero,abs_of_nonneg t.2.1] using t.2.2
    have bound:=(lip i).dist_le_mul t 0
    change dist (F i t) (F i 0)≤C*dist t 0 at bound
    rw [zero] at bound
    exact mem_closedBall.mpr (bound.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left d cp))
  have limit(t:unitInterval):∃v:E3,Tendsto (fun i=>F i t) (l:Filter I) (𝓝 v):=by
    obtain ⟨v,_,cv⟩:=(isCompact_closedBall (0:E3) C).ultrafilter_le_nhds' (l.map (fun i=>F i t)) (show ∀ᶠ i in (l:Filter I),F i t∈closedBall (0:E3) C from .of_forall (fun i=>bounded i t))
    exact ⟨v,cv⟩
  choose f cv using limit
  have lf:LipschitzWith ⟨C,cp⟩ f:=LipschitzWith.of_dist_le_mul (fun t u=>le_of_tendsto_of_tendsto ((cv t).dist (cv u)) tendsto_const_nhds (.of_forall fun i=>(lip i).dist_le_mul t u))
  have f0:f 0=0:=tendsto_nhds_unique (cv 0) (by simpa only [zero] using (tendsto_const_nhds (x:=(0:E3)) (f:=(l:Filter I))))
  have f1:f 1=x:=tendsto_nhds_unique (cv 1) (conv.congr' (right.mono fun _ h=>h.symm))
  exact ⟨⟨⟨f,lf.continuous⟩,f0,f1⟩,lf,fun t=>materialSetTrace_contains_marked_limit (.of_forall fun i=>present i t) (cv t)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.short_material_paths_to_all_points_in_a_physical_ball_survive_as_short_paths_in_the_entire_spatial_trace
