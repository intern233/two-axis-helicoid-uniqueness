import TwoAxisHelicoid.HolomorphicDiskNormalFamily
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric
open scoped Topology
theorem locally_bounded_real_observables_with_an_eventual_uniform_oscillation_modulus_have_an_actual_continuous_locally_uniform_limit_on_the_prescribed_ultrafilter
    (l:Ultrafilter ℕ)(F:ℕ→ℂ→ℝ)
    (bounds:∀x:ℂ,∃M:ℝ,∀ᶠ i in (l:Filter ℕ),|F i x|≤M)
    (osc:∀x:ℂ,∀η>0,∃d>0,∀ᶠ i in (l:Filter ℕ),∀y∈ball x d,dist (F i y) (F i x)≤η):
    ∃f:ℂ→ℝ,Continuous f ∧ TendstoLocallyUniformlyOn F f (l:Filter ℕ) univ:=by
  classical
  have point(x:ℂ):∃y:ℝ,Tendsto (fun i=>F i x) (l:Filter ℕ) (𝓝 y):=by
    obtain ⟨M,bound⟩:=bounds x
    obtain ⟨y,_,lim⟩:=(isCompact_Icc (a:= -M) (b:=M)).ultrafilter_le_nhds' (l.map (fun i=>F i x)) (bound.mono fun i hi=>abs_le.mp hi)
    exact ⟨y,lim⟩
  choose f lim using point
  have modulus(x:ℂ)(η:ℝ)(ep:0<η):∃d>0,(∀ᶠ i in (l:Filter ℕ),∀y∈ball x d,dist (F i y) (F i x)≤η) ∧ ∀y∈ball x d,dist (f y) (f x)≤η:=by
    obtain ⟨d,dp,bd⟩:=osc x η ep
    exact ⟨d,dp,bd,fun y hy=>le_of_tendsto ((lim y).dist (lim x)) (bd.mono (fun _ b=>b y hy))⟩
  refine ⟨f,continuous_iff_continuousAt.mpr ?_,?_⟩
  · intro x
    apply Metric.continuousAt_iff.mpr
    intro ε ep
    obtain ⟨d,dp,_,modu⟩:=modulus x (ε/2) (half_pos ep)
    exact ⟨d,dp,fun _ hy=>(modu _ hy).trans_lt (half_lt_self ep)⟩
  · apply Metric.tendstoLocallyUniformlyOn_iff.mpr
    intro ε ep x _
    obtain ⟨d,dp,bd,modu⟩:=modulus x (ε/4) (by positivity)
    refine ⟨ball x d,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ dp),?_⟩
    filter_upwards [bd,(Metric.tendsto_nhds.mp (lim x) (ε/4) (by positivity))] with i osc' close y hy
    have a:=dist_triangle (f y) (f x) (F i y)
    have b:=dist_triangle (f x) (F i x) (F i y)
    rw [dist_comm (f x) (F i x),dist_comm (F i x) (F i y)] at b
    linarith only [a,b,osc' y hy,modu y hy,close,ep]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.locally_bounded_real_observables_with_an_eventual_uniform_oscillation_modulus_have_an_actual_continuous_locally_uniform_limit_on_the_prescribed_ultrafilter
