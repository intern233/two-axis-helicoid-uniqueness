import TwoAxisHelicoid.PaperSpinMarkedJacobian
import TwoAxisHelicoid.PaperSpinSmallLinearJetExtension
import Mathlib.Analysis.SpecialFunctions.Complex.Log
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Complex
open scoped Topology ContDiff Manifold ComplexConjugate unitInterval

def spinPlaneMatrix (a b:ℂ):SpinPlaneLinear:=a • ContinuousLinearMap.id ℝ ℂ+b • Complex.conjCLE.toContinuousLinearMap

theorem spinPlaneMatrix_apply (a b z:ℂ):spinPlaneMatrix a b z=a*z+b*conj z:=rfl

theorem spinPlaneMatrix_injective {a b:ℂ} (pos:‖b‖<‖a‖):Injective (spinPlaneMatrix a b):=by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  by_contra nonzero
  have nz:=norm_pos_iff.mpr nonzero
  have eq:a*v= -(b*conj v):=eq_neg_of_add_eq_zero_left hv
  have norm:=congrArg norm eq
  rw [norm_mul,norm_neg,norm_mul,Complex.norm_conj] at norm
  exact (mul_lt_mul_of_pos_right pos nz).ne' norm

def spinPlaneMatrixEquiv (a b:ℂ) (pos:‖b‖<‖a‖):ℂ ≃L[ℝ] ℂ:=
  (LinearEquiv.ofBijective (spinPlaneMatrix a b).toLinearMap ⟨spinPlaneMatrix_injective pos,
    (LinearMap.injective_iff_surjective (f:=(spinPlaneMatrix a b).toLinearMap)).mp (spinPlaneMatrix_injective pos)⟩).toContinuousLinearEquiv

/-- Every positive real planar matrix lies on a continuous path of invertible
real matrices starting at the identity, including arbitrary shear. -/
theorem spin_positive_matrix_path (T:SpinPlaneLinear) (positive:0<LinearMap.det T.toLinearMap):
    ∃ P:unitInterval→ℂ ≃L[ℝ] ℂ,
      Continuous (fun t=>(P t).toContinuousLinearMap) ∧
      (P 0).toContinuousLinearMap=ContinuousLinearMap.id ℝ ℂ ∧ (P 1).toContinuousLinearMap=T := by
  let a:=spinMarkDz T
  let b:=spinMarkDbar T
  have pos:‖b‖<‖a‖:=(spinMark_positive_det_iff T).mp positive
  have an:a≠0:=fun n=>by rw [n,norm_zero] at pos;exact (norm_nonneg _).not_gt pos
  let g:=b/a
  have small:‖g‖<1:=by rw [show ‖g‖=‖b‖/‖a‖ from norm_div _ _,div_lt_one (norm_pos_iff.mpr an)];exact pos
  let A:=fun t:unitInterval=>Complex.exp ((t.val:ℂ)*Complex.log a)
  let B:=fun t:unitInterval=>A t*((t.val:ℂ)*g)
  have nz(t):A t≠0:=Complex.exp_ne_zero _
  have ca:Continuous A:=Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const)
  have cb:Continuous B:=ca.mul ((Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const)
  have sign(t:unitInterval):‖B t‖<‖A t‖:=by
    rw [show ‖B t‖=‖A t‖*‖(t.val:ℂ)*g‖ from norm_mul _ _,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg t.2.1]
    have le:t.val*‖g‖≤‖g‖:=mul_le_of_le_one_left (norm_nonneg _) t.2.2
    exact (mul_lt_mul_of_pos_left (le.trans_lt small) (norm_pos_iff.mpr (nz t))).trans_eq (mul_one _)
  let P:=fun t=>spinPlaneMatrixEquiv (A t) (B t) (sign t)
  refine ⟨P,(ca.smul continuous_const).add (cb.smul continuous_const),?_,?_⟩
  · ext z
    change A 0*z+B 0*conj z=z
    simp [A,B]
  · ext z
    change A 1*z+B 1*conj z=T z
    have A1:A 1=a:=by simp [A,Complex.exp_log an]
    have B1:B 1=b:=by dsimp only [B];rw [A1];simp [g];field_simp
    rw [A1,B1]
    exact (spinMark_split T z).symm

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_positive_matrix_path
