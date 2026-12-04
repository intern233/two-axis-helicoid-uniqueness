import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Tactic

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology
open scoped ContDiff Topology

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Apply the tangent functor in one fixed parameter direction, retaining
the original orbit as well as its variation. -/
def spatialTangentFamily (F : ℝ × P → E) (v : P) (q : ℝ × P) : E × E :=
  (F q, fderiv ℝ F q (0,v))

def spatialTangentField (V : E → E) (q : E × E) : E × E :=
  (V q.1, fderiv ℝ V q.1 q.2)

private theorem eval_derivative (F : ℝ × P → E) (w d : ℝ × P) {q : ℝ × P}
    (sm : ContDiffAt ℝ ∞ F q) :
    fderiv ℝ (fun y => fderiv ℝ F y w) q d = fderiv ℝ (fderiv ℝ F) q d w := by
  have h : DifferentiableAt ℝ (fderiv ℝ F) q :=
    (sm.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  exact DFunLike.congr_fun (((ContinuousLinearMap.apply ℝ E w).hasFDerivAt.comp q h.hasFDerivAt).fderiv) d

theorem spatialTangentFamily_smoothAt (F : ℝ × P → E) (v : P) {q : ℝ × P}
    (sm : ContDiffAt ℝ ∞ F q) : ContDiffAt ℝ ∞ (spatialTangentFamily F v) q := by
  refine sm.prodMk ?_
  exact (ContinuousLinearMap.apply ℝ E (0,v)).contDiff.contDiffAt.comp q
    (sm.fderiv_right (m := ∞) (by simp))

theorem spatialTangentField_smoothAt (V : E → E) {q : E × E}
    (sm : ContDiffAt ℝ ∞ V q.1) : ContDiffAt ℝ ∞ (spatialTangentField V) q := by
  refine (sm.comp q contDiffAt_fst).prodMk ?_
  exact ((sm.fderiv_right (m := ∞) (by simp)).comp q contDiffAt_fst).clm_apply contDiffAt_snd

/-- The actual spatial derivative of a smooth local family of orbits
solves the prolonged autonomous equation, at the same point and on the
same time interval. This statement iterates on product spaces. -/
theorem spatialTangentFamily_satisfies_ode (F : ℝ × P → E) (V : E → E)
    {q : ℝ × P} (sm : ContDiffAt ℝ ∞ F q) (dv : DifferentiableAt ℝ V (F q))
    (ode : ∀ᶠ y in 𝓝 q, fderiv ℝ F y (1,0) = V (F y)) (v : P) :
    fderiv ℝ (spatialTangentFamily F v) q (1,0) =
      spatialTangentField V (spatialTangentFamily F v q) := by
  have ds := sm.differentiableAt (by simp)
  have d2 : DifferentiableAt ℝ (fun y => fderiv ℝ F y (0,v)) q :=
    ((spatialTangentFamily_smoothAt F v sm).snd).differentiableAt (by simp)
  have swap := (sm.isSymmSndFDerivAt (by norm_num)).eq (1,0) (0,v)
  have heq := Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) ode
  have rhs := fderiv_comp q dv ds
  have dtime : fderiv ℝ (fun y => fderiv ℝ F y (1,0)) q (0,v) =
      fderiv ℝ V (F q) (fderiv ℝ F q (0,v)) := by
    exact DFunLike.congr_fun (heq.trans rhs) _
  change fderiv ℝ (fun y => (F y,fderiv ℝ F y (0,v))) q (1,0) = _
  rw [ds.fderiv_prodMk d2]
  apply Prod.ext
  · exact ode.self_of_nhds
  · exact (eval_derivative F (0,v) (1,0) sm).trans (swap.trans
      ((eval_derivative F (1,0) (0,v) sm).symm.trans dtime))

#print axioms spatialTangentFamily_satisfies_ode
end TwoAxisHelicoid.Paper
