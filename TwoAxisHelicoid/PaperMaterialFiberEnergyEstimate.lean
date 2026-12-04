import TwoAxisHelicoid.PaperMaterialUniformFiberError

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex
open scoped NormalGraphNorms

/-- A material chart's complete quadratic energy is compared to the Jacobi
density of its base test. Both constants are independent of the number of
actual sheets and of all of their rank displacements. -/
theorem material_fiber_energy_estimates {S:Finset ℤ} (T:ℤ→ℂ→ℝ) (φ:ℂ→ℝ) (z:ℂ)
    {M P μ:ℝ} (big:1≤M) (small:μ≤1) (pot:|P|≤M)
    (val:|φ z|≤M) (ex:|fderiv ℝ φ z 1|≤M) (ey:|fderiv ℝ φ z I|≤M)
    (v:|(∑ s∈S,(T s z)^2)-(φ z)^2|≤μ*(8*M^4))
    (x:|(∑ s∈S,(fderiv ℝ (T s) z 1)^2)-(fderiv ℝ φ z 1)^2|≤μ*(8*M^4))
    (y:|(∑ s∈S,(fderiv ℝ (T s) z I)^2)-(fderiv ℝ φ z I)^2|≤μ*(8*M^4)) :
    (∑ s∈S,‖graphHeightJet (T s) z‖^2)≤45*M^4 ∧
    (∑ s∈S,(planeGradientSq (T s) z-P*(T s z)^2))≤
      planeGradientSq φ z-P*(φ z)^2+μ*((2+M)*(8*M^4)) := by
  let E:=μ*(8*M^4)
  have m0:0≤M:=zero_le_one.trans big
  have ec:E≤8*M^4:=by simpa [E] using mul_le_mul_of_nonneg_right small (show 0≤8*M^4 by positivity)
  have sq {a:ℝ} (h:|a|≤M):a^2≤M^2:=by
    simpa using (sq_le_sq₀ (abs_nonneg a) m0).mpr h
  have sub:M^2≤M^4:=by nlinarith only [sq_nonneg (M^2-1),sq_nonneg (M-1),big]
  have a:= (abs_le.mp v).2
  have b:= (abs_le.mp x).2
  have c:= (abs_le.mp y).2
  constructor
  · calc
      _ ≤ ∑ s∈S,((T s z)^2+2*((fderiv ℝ (T s) z 1)^2+(fderiv ℝ (T s) z I)^2)) :=
        Finset.sum_le_sum fun s _=>material_plane_jet_square (T s) z
      _ = (∑ s∈S,(T s z)^2)+2*((∑ s∈S,(fderiv ℝ (T s) z 1)^2)+(∑ s∈S,(fderiv ℝ (T s) z I)^2)) := by
        simp only [Finset.sum_add_distrib,←Finset.mul_sum]
      _ ≤ _ := by dsimp [E] at ec; linarith [sq val,sq ex,sq ey]
  · have av:=mul_le_mul pot v (abs_nonneg _) m0
    rw [←abs_mul] at av
    simp only [Finset.sum_sub_distrib,←Finset.mul_sum,planeGradientSq,planePartial,Finset.sum_add_distrib]
    nlinarith only [b,c,(abs_le.mp av).1]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.material_fiber_energy_estimates
