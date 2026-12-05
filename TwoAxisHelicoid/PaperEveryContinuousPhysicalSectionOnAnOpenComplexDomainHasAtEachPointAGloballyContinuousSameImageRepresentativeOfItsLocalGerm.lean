import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex
theorem a_continuous_section_on_an_open_complex_domain_has_a_globally_continuous_same_image_representative_of_each_interior_germ {Y:Type*}[TopologicalSpace Y]{U:Set ℂ}(op:IsOpen U){z:ℂ}(zu:z∈U)
    {g:ℂ→Y}(cg:ContinuousOn g U):∃G:C(ℂ,Y),(∀t,∃w∈U,G t=g w) ∧ (G:ℂ→Y)=ᶠ[𝓝 z] g:=by
  obtain ⟨r,rp,inside⟩:=Metric.mem_nhds_iff.mp (op.mem_nhds zu)
  let d:=r/2
  have dp:0<d:=half_pos rp
  let b(t:ℂ):=max d ‖t-z‖
  let a(t:ℂ):=d/b t
  have bp(t:ℂ):0<b t:=dp.trans_le (le_max_left _ _)
  have cb:Continuous b:=continuous_const.max (continuous_id.sub continuous_const).norm
  have ca:Continuous a:=continuous_const.div cb (fun t=>(bp t).ne')
  let f(t:ℂ):=z+a t • (t-z)
  have cf:Continuous f:=continuous_const.add (ca.smul (continuous_id.sub continuous_const))
  have mem(t:ℂ):f t∈U:=by
    apply inside
    rw [mem_ball,dist_eq_norm,show f t-z=a t • (t-z) by dsimp [f];abel,norm_smul,Real.norm_of_nonneg (div_pos dp (bp t)).le]
    apply lt_of_le_of_lt _ (half_lt_self rp)
    change d/b t*‖t-z‖≤d
    exact (mul_le_mul_of_nonneg_left (le_max_right d _) (div_pos dp (bp t)).le).trans_eq (div_mul_cancel₀ d (bp t).ne')
  let G:C(ℂ,Y):=⟨g ∘ f,cg.comp_continuous cf mem⟩
  refine ⟨G,fun t=>⟨f t,mem t,rfl⟩,?_⟩
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self dp : z∈ball z d)] with t ht
  have near:‖t-z‖≤d:=(show ‖t-z‖<d by simpa only [mem_ball,dist_eq_norm] using ht).le
  change g (f t)=g t
  simp only [f,a,b,max_eq_left near,div_self dp.ne',one_smul,add_sub_cancel]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_continuous_section_on_an_open_complex_domain_has_a_globally_continuous_same_image_representative_of_each_interior_germ
