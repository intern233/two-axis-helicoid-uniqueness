import TwoAxisHelicoid.PaperFilledFiniteIntrinsicEnd
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.IntermediateValue

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology

theorem escaping_cauchy_ball_avoids_compact {M:Type*} [MetricSpace M] [LocallyCompactSpace M]
    {u:ℕ→M} (cu:CauchySeq u) (no:¬∃ q,Tendsto u atTop (𝓝 q)) {K:Set M} (kc:IsCompact K) :
    ∃ d:ℝ,0<d ∧ ∀ᶠ n in atTop,∀ q:M,dist q (u n)<d → q∉K := by
  obtain ⟨O,op,sub,comp⟩:=exists_isOpen_superset_and_isCompact_closure kc
  obtain ⟨d,dp,th⟩:=kc.exists_thickening_subset_open op sub
  have out:∀ᶠ n in atTop,u n∉closure O:=by
    by_contra missing
    have hits:∃ᶠ n in atTop,u n∈closure O:=by simpa only [Filter.Frequently] using missing
    obtain ⟨p,_,cv⟩:=comp.isSeqCompact.exists_tendsto_of_frequently_mem hits cu
    exact no ⟨p,cv⟩
  refine ⟨d,dp,out.mono ?_⟩
  intro n hn q near inside
  exact hn (subset_closure (th (mem_thickening_iff.mpr ⟨q,inside,(dist_comm _ _).trans_lt near⟩)))

/-- A nonconvergent Cauchy end approaching a local separating surface
with its zero set covered by one intrinsic compact set stays on a single
side, uniformly on a fixed-radius tube around the tail. -/
theorem nonconvergent_cauchy_one_side {M V:Type*} [MetricSpace M] [LocallyCompactSpace M] [MetricSpace V]
    (X:M→V) (lip:LipschitzWith 1 X) {u:ℕ→M} (cu:CauchySeq u) (no:¬∃ q,Tendsto u atTop (𝓝 q))
    {z:V} (cv:Tendsto (X ∘ u) atTop (𝓝 z)) (h:V→ℝ) {O:Set V} (onh:O∈𝓝 z) (cont:ContinuousOn h O)
    {K:Set M} (kc:IsCompact K) (zeros:∀q:M,X q∈O → h (X q)=0 → q∈K)
    (paths:∀ p q:M,∀ d:ℝ,dist q p<d → ∃ γ:Path p q,∀ t,dist (γ t) p<d) :
    ∃ (σ d:ℝ), (σ=1 ∨ σ= -1) ∧ 0<d ∧
      ∀ᶠ n in atTop,∀ q:M,dist q (u n)<d → 0<σ*h (X q) := by
  obtain ⟨b,bp,away⟩:=escaping_cauchy_ball_avoids_compact cu no kc
  obtain ⟨r,rp,sub⟩:=Metric.mem_nhds_iff.mp onh
  let d:=min b (r/2)
  have dp:0<d:=lt_min bp (half_pos rp)
  obtain ⟨N,near⟩:=Metric.cauchySeq_iff.mp cu (d/2) (half_pos dp)
  have spatial:∀ᶠ n in atTop,dist (X (u n)) z<r/2:=cv.eventually (ball_mem_nhds _ (half_pos rp))
  obtain ⟨j,hj,out,sj⟩:=((eventually_ge_atTop N).and (away.and spatial)).exists
  have domain (q:M) (hq:dist q (u j)<d):X q∈O:=by
    apply sub
    have cx:dist (X q) (X (u j))≤dist q (u j):=by simpa using lip.dist_le_mul q (u j)
    change dist (X q) z<r
    linarith only [dist_triangle (X q) (X (u j)) z,cx,hq,min_le_right b (r/2),sj]
  have nonzero (q:M) (hq:dist q (u j)<d):h (X q)≠0:=fun e=>out q (hq.trans_le (min_le_left _ _)) (zeros q (domain q hq) e)
  have center:=nonzero (u j) (by simpa using dp)
  obtain ⟨σ,sign,start⟩:∃ σ:ℝ,(σ=1 ∨ σ= -1) ∧ 0<σ*h (X (u j)):=by
    rcases center.lt_or_gt with l|g
    · exact ⟨-1,Or.inr rfl,by simpa using l⟩
    · exact ⟨1,Or.inl rfl,by simpa using g⟩
  refine ⟨σ,d/2,sign,half_pos dp,?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  intro q close
  have hq:dist q (u j)<d:=by linarith only [dist_triangle q (u n) (u j),near n hn j hj,close]
  obtain ⟨γ,tube⟩:=paths (u j) q d hq
  let f:=fun t:unitInterval=>σ*h (X (γ t))
  have cf:Continuous f:=continuous_const.mul (cont.comp_continuous (lip.continuous.comp γ.continuous)
    (fun t=>domain _ (tube t)))
  by_contra! bad
  have at0:0≤f 0:=by simpa [f] using start.le
  have at1:f 1≤0:=by simpa [f] using bad
  obtain ⟨t,zero⟩:=intermediate_value_univ₂ (a:=(1:unitInterval)) (b:=(0:unitInterval)) cf
    (continuous_const (y:=(0:ℝ))) at1 at0
  have sig:σ≠0:=by rcases sign with rfl|rfl <;> norm_num
  exact nonzero (γ t) (tube t) ((mul_eq_zero.mp zero).resolve_left sig)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.escaping_cauchy_ball_avoids_compact
#print axioms TwoAxisHelicoid.Paper.nonconvergent_cauchy_one_side
