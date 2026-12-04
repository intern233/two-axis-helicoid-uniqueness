import TwoAxisHelicoid.PaperParabolicSeparationLowerBound
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Complex MeasureTheory
open scoped ContDiff Interval

theorem parabolic_tail_integral_diverges (v:ℝ→ℝ) {L ε:ℝ} (lp:0<L) (ep:0<ε) (cv:ContinuousOn v (Ici L))
    (lower:∀t,L≤t→ε/t≤v t):Tendsto (fun R:ℝ=>∫s in L..R,v s) atTop atTop:=by
  apply tendsto_atTop.mpr
  intro B
  filter_upwards [eventually_ge_atTop L,Real.tendsto_log_atTop.eventually_ge_atTop (B/ε+Real.log L)] with R lr logR
  have Rp:=lp.trans_le lr
  have K:uIcc L R⊆Ici L:=by rw [uIcc_of_le lr];exact fun _ h=>h.1
  have ci:ContinuousOn (fun x:ℝ=>ε/x) (uIcc L R):=continuousOn_const.div continuousOn_id (fun x h=>(lp.trans_le (K h)).ne')
  have cmp:=intervalIntegral.integral_mono_on (μ:=volume) lr (ci.intervalIntegrable) ((cv.mono K).intervalIntegrable) (fun t ht=>lower t ht.1)
  have eq:(∫x in L..R,ε/x)=ε*(Real.log R-Real.log L):=by
    calc (∫x in L..R,ε/x)=ε*(∫x in L..R,x⁻¹):=by simp only [div_eq_mul_inv,intervalIntegral.integral_const_mul]
         _=_:=by rw [integral_inv_of_pos lp Rp,Real.log_div Rp.ne' lp.ne']
  rw [eq] at cmp
  have t:B/ε≤Real.log R-Real.log L:=by linarith
  exact ((div_le_iff₀ ep).mp t).trans (by linarith)

theorem parabolic_positive_separation_integral {X α:ℝ} (ap:0<α) (a:ℂ→Fin 2→Fin 2→ℝ) (b:ℂ→Fin 2→ℝ)
    (w:ℂ→ℝ) (smooth:ContDiffOn ℝ 2 w (parabolicWedge X α))
    (positive:∀z∈parabolicWedge X α,0<w z) (solution:∀z∈parabolicWedge X α,parabolicOp a b w z=0)
    (close:parabolicExponentialCoefficients a b X α) {x:ℝ} (xp:0<x) (xd:X<x):
    Tendsto (fun t:ℝ=>∫s in (0:ℝ)..t,w ((x+s:ℝ):ℂ)) atTop atTop:=by
  obtain ⟨ε,ep,lower⟩:=parabolic_positive_separation_lower ap a b w smooth positive solution close
  obtain ⟨N,lo⟩:=eventually_atTop.mp lower
  let M:=max x N
  have xm:x≤M:=le_max_left ..
  have mp:=xp.trans_le xm
  let v (r:ℝ):ℝ:=w (r:ℂ)
  have cv:ContinuousOn v (Ici x):=by
    intro q hq
    have qp:0<q:=xp.trans_le hq
    have inU:(q:ℂ)∈parabolicWedge X α:=⟨xd.trans_le hq,(by change |(0:ℝ)|<q^(1+α);rw [abs_zero];exact Real.rpow_pos_of_pos qp _)⟩
    exact (((smooth _ inU).contDiffAt ((parabolicWedge_open _ ap.le).mem_nhds inU)).continuousAt.comp Complex.continuous_ofReal.continuousAt).continuousWithinAt
  have tail:=parabolic_tail_integral_diverges v mp ep (cv.mono (Ici_subset_Ici.mpr xm)) (fun t mt=>lo t ((le_max_right x N).trans mt))
  have shift:Tendsto (fun t:ℝ=>x+t) atTop atTop:=tendsto_atTop.mpr (fun c=>by filter_upwards [eventually_ge_atTop (c-x)] with u h;linarith)
  apply tendsto_atTop.mpr
  intro C
  let init:=∫s in x..M,v s
  filter_upwards [shift.eventually (eventually_ge_atTop M),(tail.comp shift).eventually_ge_atTop (C-init)] with t mt ht
  change C-init≤∫s in M..(x+t),v s at ht
  change M≤x+t at mt
  have integr {p q:ℝ} (p0:x≤p) (pq:p≤q):IntervalIntegrable v volume p q:=(cv.mono (by rw [uIcc_of_le pq];exact fun _ h=>p0.trans h.1)).intervalIntegrable
  have join:=intervalIntegral.integral_add_adjacent_intervals (integr le_rfl xm) (integr xm mt)
  change C≤∫s in (0:ℝ)..t,v (x+s)
  rw [intervalIntegral.integral_comp_add_left,add_zero,←join]
  linarith
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.parabolic_positive_separation_integral
