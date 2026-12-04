import TwoAxisHelicoid.PaperSpinEmbeddedArcLift
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology
open scoped Topology ContDiff

def spinArcBlend (b f g:ℝ→ℝ) (t:ℝ):ℝ := (1-b t)*f t+b t*g t

theorem spin_arc_blend_positive {b f g:ℝ→ℝ} {t:ℝ}
    (sb:ContDiffAt ℝ ∞ b t) (sf:ContDiffAt ℝ ∞ f t) (sg:ContDiffAt ℝ ∞ g t)
    (unit:b t∈Icc 0 1) (db:0≤deriv b t) (df:0<deriv f t) (dg:0<deriv g t) (order:f t≤g t) :
    ContDiffAt ℝ ∞ (spinArcBlend b f g) t ∧ 0<deriv (spinArcBlend b f g) t := by
  have d₁:=(sb.differentiableAt (by simp)).hasDerivAt
  have d₂:=(sf.differentiableAt (by simp)).hasDerivAt
  have d₃:=(sg.differentiableAt (by simp)).hasDerivAt
  refine ⟨((contDiffAt_const.sub sb).mul sf).add (sb.mul sg),?_⟩
  have dv:=(((d₁.const_sub 1).mul d₂).add (d₁.mul d₃)).deriv
  change 0<deriv ((fun x=>1-b x)*f+b*g) t
  rw [dv]
  have p:(1-b t)*deriv f t+b t*deriv g t>0 := by
    rcases eq_or_lt_of_le unit.1 with e|e
    · rw [←e];simpa using df
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr unit.2) df.le) (mul_pos e dg)
  nlinarith [mul_nonneg db (sub_nonneg.mpr order)]

def spinArcTransition (a b t:ℝ):ℝ:=Real.smoothTransition ((t-a)/(b-a))
theorem spin_arc_transition_properties {a b:ℝ} (ab:a<b) :
    ContDiff ℝ ∞ (spinArcTransition a b) ∧
    (∀t,spinArcTransition a b t∈Icc 0 1 ∧ 0≤deriv (spinArcTransition a b) t) ∧
    (∀t<a,spinArcTransition a b =ᶠ[𝓝 t] 0) ∧ (∀t>b,spinArcTransition a b =ᶠ[𝓝 t] 1) := by
  have denom:0<b-a :=sub_pos.mpr ab
  refine ⟨Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _),?_,?_,?_⟩
  · intro t
    refine ⟨⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩,?_⟩
    apply Monotone.deriv_nonneg
    intro r s rs
    exact Real.smoothTransition.monotone (div_le_div_of_nonneg_right (sub_le_sub_right rs _) denom.le)
  · intro t h;filter_upwards [gt_mem_nhds h] with x hx
    exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx.le) denom.le)
  · intro t h;filter_upwards [lt_mem_nhds h] with x hx
    exact Real.smoothTransition.one_of_one_le ((one_le_div denom).mpr (sub_le_sub_right hx.le a))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_arc_blend_positive
