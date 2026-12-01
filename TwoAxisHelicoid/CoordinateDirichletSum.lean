import TwoAxisHelicoid.CoordinateEnergyApproximation

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Filter MeasureTheory
open scoped ContDiff Topology BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasureSpace E] [BorelSpace E]
  [MeasureTheory.Measure.IsAddHaarMeasure (volume : Measure E)]
  {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem coordinate_dirichlet_integrable
    {a : ι → ι → E → ℝ} (directions : ι → E)
    (continuousA : ∀ i j,Continuous (a i j))
    {f : E → ℝ} (smooth : ContDiff ℝ 1 f) (compact : HasCompactSupport f) :
    Integrable (fun x => ∑ i,∑ j,a i j x*fderiv ℝ f x (directions i)*fderiv ℝ f x (directions j)) := by
  have cd (i : ι) : Continuous (fun x => fderiv ℝ f x (directions i)) :=
    (smooth.continuous_fderiv (by norm_num)).clm_apply continuous_const
  apply integrable_finsetSum _
  intro i _
  apply integrable_finsetSum _
  intro j _
  exact (((continuousA i j).mul (cd i)).mul (cd j)).integrable_of_hasCompactSupport
    ((compact.fderiv_apply (𝕜 := ℝ) (directions i)).mul_left.mul_right)

/-- Disjoint derivative supports remove all cross terms for any actual
coordinate metric energy, even when the functions have nested supports. -/
theorem coordinate_dirichlet_disjoint_sum
    {a : ι → ι → E → ℝ} (directions : ι → E)
    (continuousA : ∀ i j,Continuous (a i j))
    {f : κ → E → ℝ} (smooth : ∀ k,ContDiff ℝ 1 (f k))
    (compact : ∀ k,HasCompactSupport (f k))
    (disjoint : ∀ x,Pairwise (fun k l => fderiv ℝ (f k) x=0 ∨ fderiv ℝ (f l) x=0))
    (c : κ → ℝ) :
    coordinateQuadraticEnergy a (fun _ => 0) directions (fun x => ∑ k,c k*f k x)=
      ∑ k,c k^2*coordinateQuadraticEnergy a (fun _ => 0) directions (f k) := by
  classical
  have derivative (x v : E) : fderiv ℝ (fun y => ∑ k,c k*f k y) x v=
      ∑ k,c k*fderiv ℝ (f k) x v := by
    have h := HasFDerivAt.fun_sum (u := Finset.univ) (fun k _ =>
      (((smooth k).differentiable (by norm_num)) x).hasFDerivAt.const_smul (c k))
    have equality := congrArg (fun D : E →L[ℝ] ℝ => D v) h.fderiv
    simpa [Pi.smul_apply,smul_eq_mul] using! equality
  have product (x v w : E) :
      (∑ k,c k*fderiv ℝ (f k) x v)*(∑ k,c k*fderiv ℝ (f k) x w)=
        ∑ k,c k^2*fderiv ℝ (f k) x v*fderiv ℝ (f k) x w := by
    rw [Fintype.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_eq_single k]
    · ring
    · intro l _ different
      rcases disjoint x (Ne.symm different) with left | right
      · simp only [left,_root_.zero_apply,mul_zero,zero_mul]
      · simp only [right,_root_.zero_apply,mul_zero]
    · intro missing
      exact False.elim (missing (Finset.mem_univ _))
  have integrand (x : E) :
      (∑ i,∑ j,a i j x*fderiv ℝ (fun y => ∑ k,c k*f k y) x (directions i)*
        fderiv ℝ (fun y => ∑ k,c k*f k y) x (directions j))=
        ∑ k,c k^2*(∑ i,∑ j,a i j x*fderiv ℝ (f k) x (directions i)*
          fderiv ℝ (f k) x (directions j)) := by
    simp_rw [derivative,mul_assoc,product,Finset.mul_sum]
    conv_lhs =>
      arg 2
      ext i
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  unfold coordinateQuadraticEnergy
  simp only [zero_mul,sub_zero]
  simp_rw [integrand]
  rw [integral_finsetSum _ (fun k _ =>
    (coordinate_dirichlet_integrable directions continuousA (smooth k) (compact k)).const_mul (c k^2))]
  apply Finset.sum_congr rfl
  intro k _
  exact integral_const_mul _ _

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.coordinate_dirichlet_disjoint_sum
