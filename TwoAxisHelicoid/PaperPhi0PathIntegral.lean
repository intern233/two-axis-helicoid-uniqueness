import TwoAxisHelicoid.PaperPhi0Holomorphic
import TwoAxisHelicoid.PiecewiseComplexPeriods

/-! Literal real path integrals of the model Weierstrass differential.
Paths may pass through either removable finite-coordinate singularity.
Every edge has its actual derivative and continuous endpoint velocity. -/

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set

theorem X0global_coordinate_differential {z : ℂ} (hz : z∉certifiedPeriodPair.lattice)
    (j : Fin 3) :
    HasFDerivAt (fun w => X0global w j) (realCoefficientDerivative (paperPhi0 z j)) z := by
  convert (ContinuousLinearMap.proj j : (Fin 3 → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp z
    (X0global_differential_all hz) using 1
  · rfl
  · ext w
    rfl

theorem paperPhi0_path_integral {x y : ℂ}
    (c : PiecewiseComplexPath certifiedPeriodPair.latticeᶜ x y) (j : Fin 3) :
    (c.integral (fun z => paperPhi0 z j)).re=X0global y j-X0global x j := by
  apply c.integral_re_eq_sub
  · exact (continuous_apply j).continuousOn.comp paperPhi0_analytic.continuousOn
      (mapsTo_univ _ _)
  · intro z hz
    exact X0global_coordinate_differential hz j

theorem paperPhi0_closed_path_real_period {x : ℂ}
    (c : PiecewiseComplexPath certifiedPeriodPair.latticeᶜ x x) :
    ∀ j : Fin 3, (c.integral (fun z => paperPhi0 z j)).re=0 := by
  intro j
  rw [paperPhi0_path_integral,sub_self]

theorem paperPhi0_path_integral_independent {x y : ℂ}
    (c d : PiecewiseComplexPath certifiedPeriodPair.latticeᶜ x y) :
    ∀ j : Fin 3, (c.integral (fun z => paperPhi0 z j)).re=
      (d.integral (fun z => paperPhi0 z j)).re := by
  intro j
  rw [paperPhi0_path_integral,paperPhi0_path_integral]

/-- The normalization point is literally 1, and the formula is valid
for every finite piecewise C1 path in the full punctured lattice plane. -/
theorem X0global_eq_real_path_integral {z : ℂ}
    (c : PiecewiseComplexPath certifiedPeriodPair.latticeᶜ 1 z) :
    X0global z=fun j => (c.integral (fun w => paperPhi0 w j)).re := by
  ext j
  rw [paperPhi0_path_integral]
  simp [X0global]

end TwoAxisHelicoid.Paper

#print axioms TwoAxisHelicoid.Paper.paperPhi0_path_integral
#print axioms TwoAxisHelicoid.Paper.paperPhi0_path_integral_independent
#print axioms TwoAxisHelicoid.Paper.X0global_eq_real_path_integral
