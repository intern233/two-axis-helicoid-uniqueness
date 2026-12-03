import TwoAxisHelicoid.CompactParameterLevelGraph
import Mathlib.Tactic

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric

/-- A transverse scalar equation with a bounded residual and a uniform contraction has a unique continuous root over the entire compact parameter set. The inequalities need only hold on the indicated height interval. -/
theorem compact_transverse_contraction_root {Z:Type*} [TopologicalSpace Z] [T2Space Z]
    {K:Set Z} (cK:IsCompact K) {h:ℝ} (hn:0≤h) (F:ℝ×Z→ℝ)
    (cF:ContinuousOn F (Icc (-h) h ×ˢ K))
    (start:∀ z∈K,|F (0,z)|≤h/2)
    (lip:∀ z∈K,∀ a∈Icc (-h) h,∀ b∈Icc (-h) h,|F (a,z)-F (b,z)|≤1/2*|a-b|) :
    ∃ u:Z→ℝ,ContinuousOn u K ∧ ∀ z∈K,u z∈Icc (-h) h ∧ F (u z,z)=u z ∧
      ∀ t∈Icc (-h) h,F (t,z)=t → t=u z := by
  let H:=fun q:ℝ×Z=>q.1-F q
  have cH:ContinuousOn H (Icc (-h) h ×ˢ K):=continuous_fst.continuousOn.sub cF
  have mono (z:Z) (hz:z∈K):StrictMonoOn (fun t=>H (t,z)) (Icc (-h) h):=by
    intro a ha b hb h
    have l:=lip z hz b hb a ha
    rw [abs_of_nonneg (sub_nonneg.mpr h.le)] at l
    have l':=le_trans (le_abs_self _) l
    change a-F (a,z)<b-F (b,z)
    linarith
  have zero:(0:ℝ)∈Icc (-h) h:=⟨neg_nonpos.mpr hn,hn⟩
  have ends (z:Z) (hz:z∈K):H (-h,z)≤0 ∧ (0:ℝ)≤H (h,z):=by
    have ord:-h≤h:=by linarith
    have l:=lip z hz (-h) (left_mem_Icc.mpr ord) 0 zero
    have r:=lip z hz h (right_mem_Icc.mpr ord) 0 zero
    rw [sub_zero,abs_neg,abs_of_nonneg hn] at l
    rw [sub_zero,abs_of_nonneg hn] at r
    obtain ⟨s₁,s₂⟩:=abs_le.mp (start z hz)
    obtain ⟨l₁,_⟩:=abs_le.mp l
    obtain ⟨_,r₂⟩:=abs_le.mp r
    change -h-F (-h,z)≤0 ∧ 0≤h-F (h,z)
    constructor <;> linarith
  obtain ⟨u,cu,data⟩:=compact_parameter_level_graph cK (by linarith : -h≤h) cH mono (s:=fun _=>0) continuousOn_const ends
  refine ⟨u,cu,?_⟩
  intro z hz
  obtain ⟨hu,eq⟩:=data z hz
  refine ⟨hu,sub_eq_zero.mp eq |>.symm,?_⟩
  intro t ht st
  exact (mono z hz).injOn ht hu ((sub_eq_zero.mpr st.symm).trans eq.symm)

end TwoAxisHelicoid.Paper
