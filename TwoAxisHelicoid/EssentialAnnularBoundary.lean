module

public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

public section
namespace TwoAxisHelicoid
open Complex Topology
open scoped unitInterval

/-- Any two continuous logarithms of a path have the same total
increment. Their initial values may be different. -/
theorem interval_exp_lift_increment (f g : C(I,ℂ)) (same : ∀ s, exp (f s)=exp (g s)) :
    f 1-f 0=g 1-g 0 := by
  let D (s : I) := f s-g s
  let π := fun w : ℂ => (⟨exp w,exp_ne_zero w⟩:{z : ℂ // z≠0})
  have cov : IsCoveringMap π := Complex.isCoveringMap_exp
  have one (s : I) : exp (D s)=1 := by change exp (f s-g s)=1; rw [exp_sub,same,div_self (exp_ne_zero _)]
  have const : D=(fun _ : I => D 0) := cov.eq_of_comp_eq (f.continuous.sub g.continuous) continuous_const
    (funext fun s => Subtype.ext ((one s).trans (one 0).symm)) (0:I) rfl
  have endEq : f 1-g 1=f 0-g 0 := congrFun const 1
  linear_combination endEq

/-- An annulus between a round puncture circle and a peripheral curve
fixes the logarithmic increment on the actual boundary curve. The two
parameter edges need only agree; no fixed base point is required during
the deformation. The round circle may have either orientation. -/
theorem annular_collar_coordinate_increment (H : C(I × I,ℂ)) (non : ∀ q, H q≠0)
    {c κ : ℂ} (rad : c≠0) (turn : κ≠0)
    (round : ∀ s : I, H (0,s)=c*exp (κ*((s:ℝ):ℂ)))
    (seam : ∀ r : I, H (r,1)=H (r,0)) :
    (∃ F : C(I,ℂ), (∀ s, exp (F s)=H (1,s)) ∧ F 1-F 0=κ) ∧
      ¬∃ k : C(I,ℂ), (∀ s, exp (k s)=H (1,s)) ∧ k 1=k 0 := by
  let E := {z : ℂ // z≠0}
  let π := fun w : ℂ => (⟨exp w,exp_ne_zero w⟩:E)
  have cov : IsCoveringMap π := Complex.isCoveringMap_exp
  let A : C(I × I,E) := ⟨fun q => ⟨H q,non q⟩,H.continuous.subtype_mk _⟩
  let b : C(I,ℂ) := ⟨fun s => log c+κ*((s:ℝ):ℂ),continuous_const.add
    (continuous_const.mul (continuous_ofReal.comp continuous_subtype_val))⟩
  have starts (s : I) : A (0,s)=π (b s) := Subtype.ext (by
    change H (0,s)=exp (log c+κ*((s:ℝ):ℂ))
    rw [round,exp_add,exp_log rad])
  let G := cov.liftHomotopy A b starts
  have lift (r s : I) : exp (G (r,s))=H (r,s) :=
    congrArg Subtype.val (congrFun (cov.liftHomotopy_lifts A b starts) (r,s))
  let S (s : I) : C(I,ℂ) := ⟨fun r => G (r,s),G.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have sides := interval_exp_lift_increment (S 1) (S 0) (fun r => (lift r 1).trans ((seam r).trans (lift r 0).symm))
  change G (1,1)-G (0,1)=G (1,0)-G (0,0) at sides
  have bottom (s : I) : G (0,s)=b s := cov.liftHomotopy_zero A b starts s
  rw [bottom,bottom] at sides
  change G (1,1)-(log c+κ*((((1:I):ℝ):ℂ)))=G (1,0)-(log c+κ*((((0:I):ℝ):ℂ))) at sides
  simp only [show ((1:unitInterval):ℝ)=1 from rfl,show ((0:unitInterval):ℝ)=0 from rfl,ofReal_one,ofReal_zero,mul_one,mul_zero,add_zero] at sides
  let F : C(I,ℂ) := ⟨fun s => G (1,s),G.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have inc : F 1-F 0=κ := by
    change G (1,1)-G (1,0)=κ
    linear_combination sides
  refine ⟨⟨F,lift 1,inc⟩,?_⟩
  rintro ⟨k,lifts,fixed⟩
  have e := interval_exp_lift_increment F k (fun s => (lift 1 s).trans (lifts s).symm)
  rw [inc,fixed,sub_self] at e
  exact turn e

end TwoAxisHelicoid
