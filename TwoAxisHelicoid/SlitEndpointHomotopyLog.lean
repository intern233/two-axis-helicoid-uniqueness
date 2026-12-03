module

public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Topology.Homotopy.Lifting

public section

namespace TwoAxisHelicoid
open Complex Set Topology
open scoped unitInterval Topology

/-- Lift a square homotopy that ends at one. If the tracks of both
endpoints stay in the complex slit plane, the resulting logarithm at the
initial time agrees with the principal logarithm at both endpoints. -/
theorem homotopy_log_with_two_principal_endpoints {F : I × I → ℂ}
    (cont : Continuous F) (non : ∀ q, F q≠0) (finish : ∀ s, F (s,1)=1)
    (sides : ∀ r, F (0,r)∈slitPlane ∧ F (1,r)∈slitPlane) :
    ∃ L : C(I,ℂ), (∀ s, exp (L s)=F (s,0)) ∧ L 0=log (F (0,0)) ∧ L 1=log (F (1,0)) := by
  let E := {w : ℂ // w≠0}
  let π := fun w : ℂ => (⟨exp w,exp_ne_zero w⟩:E)
  have cov : IsCoveringMap π := Complex.isCoveringMap_exp
  let H : C(I × I,E) := ⟨fun p => ⟨F (p.2,σ p.1),non _⟩,
    (cont.comp (continuous_snd.prodMk (unitInterval.continuous_symm.comp continuous_fst))).subtype_mk _⟩
  let base : C(I,ℂ) := ContinuousMap.const _ 0
  have atZero (s : I) : H (0,s)=π (base s) := Subtype.ext (by
    change F (s,σ 0)=exp 0
    rw [unitInterval.symm_zero,finish,exp_zero])
  let G := cov.liftHomotopy H base atZero
  have expG (r s : I) : exp (G (r,s))=F (s,σ r) := congrArg Subtype.val (congrFun (cov.liftHomotopy_lifts H base atZero) (r,s))
  have atSide (s : I) (slit : ∀ r, F (s,r)∈slitPlane) :
      (fun r : I => G (r,s))=(fun r : I => log (F (s,σ r))) := by
    have ce : Continuous (fun r : I => F (s,σ r)) := cont.comp (continuous_const.prodMk unitInterval.continuous_symm)
    have cl : Continuous (fun r : I => log (F (s,σ r))) := continuous_iff_continuousAt.mpr fun r =>
      (continuousAt_clog (slit (σ r))).comp_of_eq ce.continuousAt rfl
    refine cov.eq_of_comp_eq (G.continuous.comp (continuous_id.prodMk continuous_const)) cl ?_ (0:I) ?_
    · funext r
      apply Subtype.ext
      exact (expG r s).trans (exp_log (non (s,σ r))).symm
    · rw [unitInterval.symm_zero,finish,log_one]
      exact cov.liftHomotopy_zero H base atZero s
  refine ⟨⟨fun s => G (1,s),G.continuous.comp (continuous_const.prodMk continuous_id)⟩,?_,?_,?_⟩
  · intro s
    simpa only [ContinuousMap.coe_mk,unitInterval.symm_one] using expG 1 s
  · simpa only [ContinuousMap.coe_mk,unitInterval.symm_one] using congrFun (atSide 0 (fun r => (sides r).1)) 1
  · simpa only [ContinuousMap.coe_mk,unitInterval.symm_one] using congrFun (atSide 1 (fun r => (sides r).2)) 1

end TwoAxisHelicoid
