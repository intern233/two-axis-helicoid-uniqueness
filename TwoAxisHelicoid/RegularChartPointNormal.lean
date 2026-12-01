import TwoAxisHelicoid.EuclideanUnitChartNormal

namespace TwoAxisHelicoid
open Complex Matrix Set Topology
open scoped RealInnerProductSpace

private theorem point_cartesian_inner (a b : Fin 3 → ℝ) :
    ⟪coordinateToEuclidean a,coordinateToEuclidean b⟫=a ⬝ᵥ b := by
  rw [coordinateToEuclidean_apply,coordinateToEuclidean_apply,
    EuclideanSpace.inner_toLp_toLp,star_trivial,dotProduct_comm]

/-- The actual derivative of a regular chart supplies a Cartesian
unit normal. This is a construction from its cross product. -/
theorem regular_chart_has_unit_normal {X : ℂ → Fin 3 → ℝ} {z : ℂ}
    (regular : Function.Injective (fderiv ℝ X z)) :
    ∃ N : Fin 3 → ℝ, N ⬝ᵥ N=1 ∧ ∀ v : ℂ, fderiv ℝ X z v ⬝ᵥ N=0 := by
  let n := euclideanUnitChartNormal X z
  let N := surfaceCartesianEquiv n
  have actual : coordinateToEuclidean N=n := surfaceEuclidean_toCartesian n
  refine ⟨N,?_,?_⟩
  · rw [←point_cartesian_inner,actual,real_inner_self_eq_norm_sq,
      show ‖n‖=1 from euclideanUnitChartNormal_unit regular,one_pow]
  · intro v
    rw [←point_cartesian_inner,actual]
    exact (chartEuclideanTangent_iff_unitNormal (F:=X)
      (e:=OpenPartialHomeomorph.refl ℂ) regular (coordinateToEuclidean (fderiv ℝ X z v))).mp
        ⟨v,rfl⟩

/-- An actual nonzero vertical tangent forces the constructed normal
to be horizontal. No normal field or orientation is assumed. -/
theorem vertical_tangent_has_horizontal_unit_normal {X : ℂ → Fin 3 → ℝ} {z v : ℂ}
    (regular : Function.Injective (fderiv ℝ X z)) {t : ℝ} (nonzero : t≠0)
    (vertical : fderiv ℝ X z v=t • (![0,0,1] : Fin 3 → ℝ)) :
    ∃ N : Fin 3 → ℝ, N ⬝ᵥ N=1 ∧ N 2=0 ∧
      ∀ w : ℂ, fderiv ℝ X z w ⬝ᵥ N=0 := by
  obtain ⟨N,unit,normal⟩ := regular_chart_has_unit_normal regular
  refine ⟨N,unit,?_,normal⟩
  have equation := normal v
  rw [vertical,smul_dotProduct] at equation
  have zero : t*N 2=0 := by
    simpa [dotProduct,Fin.sum_univ_succ] using equation
  exact (mul_eq_zero.mp zero).resolve_left nonzero

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.vertical_tangent_has_horizontal_unit_normal
