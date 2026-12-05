import TwoAxisHelicoid.PaperContinuousBlowdownLabel
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology
/-- Open tests of successively finer resolution select one fixed direction
near the connected endpoint of the scale interval. Distinct labels need only
be incompatible in the limit of arbitrarily fine tests. -/
theorem one_direction_on_all_scales_for_refining_open_tests {I:Type*} (U:ℕ→I→Set ℝ)
    (op:∀m i,IsOpen (U m i)) (refine:∀k m, k≤m→∀i,U m i⊆U k i)
    (cover:∀m,∀a:ℕ→ℝ,(∀i,0<a i)→Tendsto a atTop (𝓝 0)→∃i j,a i∈U m j)
    (separate:∀a:ℕ→ℝ,(∀i,0<a i)→Tendsto a atTop (𝓝 0)→
      ∃k,∀i j,a k∈U k i→a k∈U k j→i=j):
    ∃j:I,∀m:ℕ,∃δ>0,∀t∈Ioo (0:ℝ) δ,t∈U m j:=by
  classical
  have coverage(m:ℕ):∃δ>0,∀t∈Ioo (0:ℝ) δ,∃j,t∈U m j:=by
    by_contra! no
    choose a ha fail using fun i:ℕ=>no (1/((i:ℝ)+1)) (by positivity)
    have sh:Tendsto a atTop (𝓝 0):=squeeze_zero (fun i=>(ha i).1.le) (fun i=>(ha i).2.le) tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨i,j,mem⟩:=cover m a (fun i=>(ha i).1) sh
    exact fail i j mem
  have sep:∃m:ℕ,∃δ>0,∀t∈Ioo (0:ℝ) δ,∀i j,t∈U m i→t∈U m j→i=j:=by
    by_contra! no
    choose a ha i j mem₁ mem₂ diff using fun k:ℕ=>no k (1/((k:ℝ)+1)) (by positivity)
    have sh:Tendsto a atTop (𝓝 0):=squeeze_zero (fun k=>(ha k).1.le) (fun k=>(ha k).2.le) tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨k,only⟩:=separate a (fun k=>(ha k).1) sh
    exact diff k (only _ _ (mem₁ k) (mem₂ k))
  obtain ⟨m₀,δ,dp,alone⟩:=sep
  obtain ⟨δ',dp',every⟩:=coverage m₀
  obtain ⟨j,R,rp,stable⟩:=unique_open_label_on_small_scales (U m₀) (op m₀) (by
    intro a pos sh
    obtain ⟨i,lo⟩:=(sh.eventually (gt_mem_nhds (lt_min dp dp'))).exists
    have small:a i<δ:=lo.trans_le (min_le_left _ _)
    obtain ⟨j,hj⟩:=every _ ⟨pos i,lo.trans_le (min_le_right _ _)⟩
    exact ⟨i,j,hj,fun k hk=>alone _ ⟨pos i,small⟩ k j hk hj⟩)
  refine ⟨j,?_⟩
  intro m
  obtain ⟨ρ,sp,present⟩:=coverage (max m m₀)
  refine ⟨min R ρ,lt_min rp sp,?_⟩
  intro t mem
  obtain ⟨k,hk⟩:=present t ⟨mem.1,mem.2.trans_le (min_le_right _ _)⟩
  have same:k=j:=(stable t ⟨mem.1,mem.2.trans_le (min_le_left _ _)⟩).2 k
    (refine _ _ (le_max_right _ _) k hk)
  exact same ▸ refine m _ (le_max_left _ _) k hk
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_direction_on_all_scales_for_refining_open_tests
