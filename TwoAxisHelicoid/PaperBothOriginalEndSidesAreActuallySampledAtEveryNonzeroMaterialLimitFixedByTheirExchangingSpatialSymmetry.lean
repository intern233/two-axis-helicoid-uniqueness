import TwoAxisHelicoid.PaperNonzeroMaterialSamplesHaveRoundIdealLabels
import TwoAxisHelicoid.PaperTwoAxisBlowdownStructure
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric
open scoped Topology
/-- At a nonzero spatial limit fixed by the third rotation, a single
sample supplies two actual material samples, on the same scales and
ultrafilter, with the two opposite tail labels. -/
theorem both_sides_of_a_cut_are_sampled_at_every_actual_nonzero_spatial_limit_fixed_by_the_side_exchanging_rotation
    {M C:Set E3}(closed:IsClosed C)(orig:(0:E3)∈C)(scaled:∀ p ∈ C, ∀ t : ℝ, 0 < t → t • p ∈ C)
    (J:M≃ₜM)(act:∀p,(J p:E3)=halfTurnY_E3 (p:E3))(tag:M→ℝ)(signs:∀p,tag p=1 ∨ tag p= -1)
    {K:Set M}(ck:IsCompact K)(switches:∀p∉K,(p:E3)∉C→tag (J p)= -tag p)
    {a:ℕ→ℝ}(ap:∀i,0<a i){l:Ultrafilter ℕ}(sh:Tendsto a (l:Filter ℕ) (𝓝 0))
    {x:E3}(off:x∉C)(fixed:halfTurnY_E3 x=x)(p:ℕ→M)
    (pc:Tendsto (fun i=>a i • (p i:E3)) (l:Filter ℕ) (𝓝 x)):
    ∀u:ℝ,u=1 ∨ u= -1 → ∃q:ℕ→M,Tendsto (fun i=>a i • (q i:E3)) (l:Filter ℕ) (𝓝 x) ∧
      Tendsto (fun i=>tag (q i)) (l:Filter ℕ) (𝓝 u):=by
  have nz:x≠0:=fun h=>off (h ▸ orig)
  have far:=nonzero_spatial_blowdown_samples_tendsto_cocompact ap sh nz pc
  have compare:(fun i=>tag (J (p i)))=ᶠ[(l:Filter ℕ)] fun i=> -(tag (p i)):=by
    filter_upwards [far.eventually ck.compl_mem_cocompact,pc.eventually (closed.isOpen_compl.mem_nhds off)] with i esc away
    exact switches _ esc (fun h=>away (scaled _ h _ (ap i)))
  have rotated:Tendsto (fun i=>a i • (J (p i):E3)) (l:Filter ℕ) (𝓝 x):=by
    have cv:=halfTurnY_E3.continuous.continuousAt.tendsto.comp pc
    rw [fixed] at cv
    exact cv.congr (fun i=>by simp only [comp_apply,map_smul,act])
  have alternative:∀ᶠ i in (l:Filter ℕ),tag (p i)=1 ∨ tag (p i)= -1:=.of_forall (fun i=>signs _)
  obtain ⟨w,sw,val⟩:∃w:ℝ,(w=1 ∨ w= -1) ∧ (fun i=>tag (p i))=ᶠ[(l:Filter ℕ)] fun _=>w:=by
    rcases l.eventually_or.mp alternative with h|h
    · exact ⟨1,Or.inl rfl,h⟩
    · exact ⟨-1,Or.inr rfl,h⟩
  have cv:Tendsto (fun i=>tag (p i)) (l:Filter ℕ) (𝓝 w):=tendsto_const_nhds.congr' val.symm
  intro u su
  by_cases eq:u=w
  · exact ⟨p,pc,eq ▸ cv⟩
  have other:u= -w:=by rcases su with rfl|rfl <;> rcases sw with rfl|rfl <;> norm_num at *
  exact ⟨fun i=>J (p i),rotated,other ▸ cv.neg.congr' compare.symm⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.both_sides_of_a_cut_are_sampled_at_every_actual_nonzero_spatial_limit_fixed_by_the_side_exchanging_rotation
