import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecificLimits.Basic
noncomputable section
namespace TwoAxisHelicoid.Paper
open Filter Set Metric Topology
open scoped Topology
/-- Two cluster values approached along a single real interval force
the exact intermediate level arbitrarily close to its finite endpoint. -/
theorem along_one_real_radius_all_strict_intermediate_levels_occur_exactly
    {r h u v t:ℝ}(rh:r<h){f:ℝ→ℝ}(cont:ContinuousOn f (Ioo r h))
    {a b:ℕ→ℝ}(insideA:∀k,r<a k)(insideB:∀k,r<b k)
    (al:Tendsto a atTop (𝓝 r))(bl:Tendsto b atTop (𝓝 r))
    (fa:Tendsto (f ∘ a) atTop (𝓝 u))(fb:Tendsto (f ∘ b) atTop (𝓝 v))
    (lo:u<t)(hi:t<v):
    ∃c:ℕ→ℝ,(∀k,r<c k ∧ c k<h ∧ f (c k)=t) ∧ Tendsto c atTop (𝓝 r):=by
  let e(n:ℕ):ℝ:=1/((n:ℝ)+1)
  have ep(n:ℕ):0<e n:=by dsimp [e];positivity
  have chosen(n:ℕ):∃c:ℝ,r<c ∧ c<h ∧ c<r+e n ∧ f c=t:=by
    let m:=min h (r+e n)
    have rm:r<m:=lt_min rh (lt_add_of_pos_right _ (ep n))
    obtain ⟨i,small,low⟩:=((al.eventually (gt_mem_nhds rm)).and (fa.eventually (gt_mem_nhds lo))).exists
    obtain ⟨j,near,high⟩:=((bl.eventually (gt_mem_nhds rm)).and (fb.eventually (lt_mem_nhds hi))).exists
    have sub:Ioo r m⊆Ioo r h:=fun x hx=>⟨hx.1,hx.2.trans_le (min_le_left _ _)⟩
    obtain ⟨c,obs,eq⟩:=isPreconnected_Ioo.intermediate_value (show a i∈Ioo r m from ⟨insideA i,small⟩)
      (show b j∈Ioo r m from ⟨insideB j,near⟩) (cont.mono sub) (show t∈Icc (f (a i)) (f (b j)) from ⟨low.le,high.le⟩)
    exact ⟨c,obs.1,(sub obs).2,obs.2.trans_le (min_le_right _ _),eq⟩
  choose c low high small exactLevel using chosen
  refine ⟨c,fun n=>⟨low n,high n,exactLevel n⟩,tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  apply squeeze_zero (fun _=>dist_nonneg) _ tendsto_one_div_add_atTop_nhds_zero_nat
  intro n
  rw [Real.dist_eq,abs_of_pos (sub_pos.mpr (low n))]
  have row:=small n
  change c n<r+1/((n:ℝ)+1) at row
  linarith
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.along_one_real_radius_all_strict_intermediate_levels_occur_exactly
