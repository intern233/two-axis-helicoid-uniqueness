import TwoAxisHelicoid.PaperRegularRealHeightComponentsSeparateEveryExactComplexFiberOnTheActualAnnulus
import Mathlib.Topology.Algebra.Module.Cardinality
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex TopologicalSpace
open scoped Topology

/-- A residual set of pairs of heights has infinitely many exact
material preimages in each prescribed ideal window. Every two distinct
such preimages lie on different connected components of their regular
real level in the same annulus. -/
theorem residual_complex_heights_have_infinitely_many_distinct_regular_level_components_in_each_ideal_window
    {r t:ℝ}(rp:0<r)(rt:r<t)(F:ℂ→ℂ)
    (an:AnalyticOnNhd ℂ F {z:ℂ|r<‖z‖ ∧ ‖z‖<t})
    (cluster:∀u:ℂ,‖u‖=r→∀V∈𝓝 u,∀w:ℂ,∀ε>0,∃z∈V,r<‖z‖ ∧ ‖z‖<t ∧ ‖F z-w‖<ε):
    let Ω:Set ℂ:={z|r<‖z‖ ∧ ‖z‖<t}
    let h:=fun z:Ω=>(F z).re
    ∃G:Set ℂ,IsGδ G ∧ Dense G ∧ ∀w∈G,
      (∀p q:h ⁻¹' {w.re},(F p.val).im=w.im→(F q.val).im=w.im→q∈connectedComponent p→p=q) ∧
      ∀u:ℂ,‖u‖=r→∀V∈𝓝 u,∀d>r,{z:ℂ|z∈V ∧ z∈Ω ∧ ‖z‖<d ∧ F z=w}.Infinite:=by
  classical
  intro Ω h
  obtain ⟨S,sg,sd,all⟩:=a_residual_set_of_exact_complex_values_occurs_at_every_mark_of_the_same_annulus rp rt F an cluster
  have ru:‖(r:ℂ)‖=r:=by rw [norm_real,Real.norm_eq_abs,abs_of_pos rp]
  obtain ⟨p,_,pr,pt,near⟩:=cluster (r:ℂ) ru univ univ_mem 0 (1/4) (by norm_num)
  obtain ⟨q,_,qr,qt,far⟩:=cluster (r:ℂ) ru univ univ_mem 1 (1/4) (by norm_num)
  have non:∃p q:Ω,h p≠h q:=by
    refine ⟨⟨p,pr,pt⟩,⟨q,qr,qt⟩,?_⟩
    change (F p).re≠(F q).re
    rw [sub_zero] at near
    have lo: (F p).re < 1/4 := (Complex.re_le_norm _).trans_lt near
    have hi:= (Complex.abs_re_le_norm (F q-1)).trans_lt far
    rw [sub_re,one_re] at hi
    linarith only [lo,(abs_lt.mp hi).1]
  obtain ⟨B,bc,reg⟩:=all_but_countably_many_real_levels_of_a_true_annular_height_separate_each_exact_complex_fiber rp rt F an non
  let T:=Complex.re ⁻¹' Bᶜ
  have tg:IsGδ T:=bc.isGδ_compl.preimage continuous_re
  have td:Dense T:=by
    change Dense (Complex.re ⁻¹' Bᶜ)
    rw [dense_iff_closure_eq,Complex.closure_preimage_re]
    rw [(bc.dense_compl ℝ).closure_eq];rfl
  refine ⟨S∩T,sg.inter tg,Dense.inter_of_Gδ sg tg sd td,?_⟩
  intro w hw
  refine ⟨fun p q ip iq same=>reg w.re hw.2 p q (ip.trans iq.symm) same,?_⟩
  intro u hu V nv d rd
  let E:Set ℂ:={z|z∈V ∧ z∈Ω ∧ ‖z‖<d ∧ F z=w}
  have cl:u∈closure E:=by
    apply mem_closure_iff_nhds.mpr
    intro W nw
    obtain ⟨z,⟨zV,zW⟩,zr,cut,val⟩:=all w hw.1 u hu (V∩W) (inter_mem nv nw) d rd
    exact ⟨z,zW,zV,⟨zr,cut.trans_le (min_le_left _ _)⟩,cut.trans_le (min_le_right _ _),val⟩
  intro fin
  have closed:IsClosed E:=fin.isClosed
  rw [closed.closure_eq] at cl
  have impossible:=cl.2.1.1
  rw [hu] at impossible
  exact lt_irrefl _ impossible
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.residual_complex_heights_have_infinitely_many_distinct_regular_level_components_in_each_ideal_window
