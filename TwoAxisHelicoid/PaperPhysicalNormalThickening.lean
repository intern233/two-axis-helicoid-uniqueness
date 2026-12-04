import TwoAxisHelicoid.PaperUniformLocalInverseJets
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology
open scoped ContDiff Topology RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- Append an orthogonal unit normal to the physical chart differential.
The inverse estimate uses the max norm on the actual product chart. -/
theorem orthogonal_normal_extension (A : ℂ→L[ℝ]H) (n : H) (unit : ‖n‖=1)
    (normal : ∀ v, inner ℝ (A v) n=0) {c : ℝ} (cp : 0<c) (speed : ∀ v, c*‖v‖≤‖A v‖)
    (dim : Module.finrank ℝ H = 3) :
    ∃ e : (ℂ × ℝ) ≃L[ℝ] H, (∀ q : ℂ × ℝ, e q = A q.1 + q.2 • n) ∧
      ‖(e.symm : H→L[ℝ](ℂ × ℝ))‖ ≤ (min c 1)⁻¹ := by
  let L := A.coprod ((ContinuousLinearMap.id ℝ ℝ).smulRight n)
  have val (q : ℂ × ℝ) : L q = A q.1 + q.2 • n := rfl
  have hc : 0 < min c 1 := lt_min cp zero_lt_one
  have lo (q : ℂ × ℝ) : min c 1 * ‖q‖ ≤ ‖L q‖ := by
    have eq : ‖L q‖^2 = ‖A q.1‖^2 + ‖q.2‖^2 := by
      rw [val,norm_add_sq_real,real_inner_smul_right,normal,norm_smul,unit];ring
    have h1 : ‖A q.1‖≤‖L q‖ := by nlinarith only [eq,sq_nonneg ‖q.2‖,norm_nonneg (L q),norm_nonneg (A q.1)]
    have h2 : ‖q.2‖≤‖L q‖ := by nlinarith only [eq,sq_nonneg ‖A q.1‖,norm_nonneg (L q),norm_nonneg q.2]
    change min c 1 * max ‖q.1‖ ‖q.2‖ ≤ _
    rw [mul_max_of_nonneg _ _ hc.le]
    exact max_le (((mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans (speed _)).trans h1)
      ((mul_le_of_le_one_left (norm_nonneg _) (min_le_right _ _)).trans h2)
  have inj : Injective L := by
    intro q r eq
    have h := lo (q-r)
    rw [map_sub,eq,sub_self,norm_zero] at h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right h hc))
  have dims : Module.finrank ℝ (ℂ × ℝ) = Module.finrank ℝ H := by
    rw [Module.finrank_prod,Complex.finrank_real_complex,Module.finrank_self,dim]
  let e := (L.toLinearMap.linearEquivOfInjective inj dims).toContinuousLinearEquiv
  refine ⟨e,val,ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hc.le) fun v => ?_⟩
  have h := lo (e.symm v)
  change min c 1 * ‖e.symm v‖ ≤ ‖e (e.symm v)‖ at h
  rw [e.apply_symm_apply] at h
  rwa [←div_eq_inv_mul,le_div_iff₀ hc,mul_comm]

#print axioms orthogonal_normal_extension
end TwoAxisHelicoid.Paper
