import TwoAxisHelicoid.PaperOmittedRealSegment
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Filter Metric Topology
open scoped Topology

/-- In every neighbourhood of an isolated essential singularity,
the original holomorphic function takes a value on every prescribed
nontrivial complex line segment. -/
theorem an_isolated_nonmeromorphic_holomorphic_function_hits_every_prescribed_segment_in_every_deleted_neighborhood
    (H:ℂ→ℂ){R:ℝ}(pos:0<R)
    (hol:AnalyticOnNhd ℂ H {z:ℂ|0<‖z‖ ∧ ‖z‖<R})(no:¬MeromorphicAt H 0)
    (V:Set ℂ)(nv:V∈𝓝 (0:ℂ))(a b:ℂ)(bn:b≠0):
    ∃z∈V,0<‖z‖ ∧ ‖z‖<R ∧ ∃x∈Icc (-1:ℝ) 1,H z=a+b*(x:ℂ):=by
  by_contra! missing
  let F:=fun z=>(H z-a)/b
  have small:{z:ℂ|z∈V ∧ 0<‖z‖ ∧ ‖z‖<R}∈𝓝[≠] (0:ℂ):=by
    have rad:{z:ℂ|‖z‖<R}∈𝓝 (0:ℂ):=(isOpen_lt continuous_norm continuous_const).mem_nhds (by simpa using pos)
    filter_upwards [mem_nhdsWithin_of_mem_nhds nv,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds rad] with z zv zn zr
    exact ⟨zv,norm_pos_iff.mpr (show z≠0 from zn),zr⟩
  have fm:MeromorphicAt F 0:=meromorphic_of_avoided_real_segment (show (-1:ℝ)<1 by norm_num) (by
    filter_upwards [small] with z h
    exact ((hol z h.2).differentiableAt.sub_const _).div_const _) (by
    filter_upwards [small] with z h
    intro x hx eq
    apply missing z h.1 h.2.1 h.2.2 x hx
    change (H z-a)/b=(x:ℂ) at eq
    have e:=(div_eq_iff bn).mp eq
    linear_combination e)
  apply no
  apply ((MeromorphicAt.const a (0:ℂ)).add ((MeromorphicAt.const b 0).mul fm)).congr
  filter_upwards with z
  change a+b*((H z-a)/b)=H z
  field_simp [bn]
  ring
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_isolated_nonmeromorphic_holomorphic_function_hits_every_prescribed_segment_in_every_deleted_neighborhood
