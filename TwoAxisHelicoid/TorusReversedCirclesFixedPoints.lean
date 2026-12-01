import TwoAxisHelicoid.TorusNegationPeriodFixedPoints

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Complex Topology Function

theorem torus_reversing_independent_circles_four_fixed_points
    (L : PeriodPair) (f : PeriodTorus L → PeriodTorus L) (cf : Continuous f)
    (u v : OrientationCircle → PeriodTorus L) (ξ η : ℝ → ℂ)
    (cξ : Continuous ξ) (cη : Continuous η)
    (lξ : ∀ t, periodTorusProjection L (ξ t)=u (t : OrientationCircle))
    (lη : ∀ t, periodTorusProjection L (η t)=v (t : OrientationCircle))
    (a b : ℂ) (ha : a∈L.lattice) (hb : b∈L.lattice)
    (pξ : ∀ t, ξ (t+1)=ξ t+a) (pη : ∀ t, η (t+1)=η t+b)
    (independent : LinearIndependent ℝ ![a,b])
    (k : OrientationCircle → OrientationCircle) (degree : HasOrientationCircleDegree k (-1))
    (ru : ∀ q, f (u q)=u (k q)) (rv : ∀ q, f (v q)=v (k q)) :
    ∃ q : Fin 2 × Fin 2 → PeriodTorus L, Injective q ∧ ∀ i, f (q i)=q i := by
  obtain ⟨w,hw⟩ := (Quotient.mk_surjective : Surjective (periodTorusProjection L))
    (f (periodTorusProjection L 0))
  obtain ⟨F,cF,_,lift⟩ := torus_continuous_map_has_lift L L cf 0 w hw
  obtain ⟨A,action⟩ := continuous_torus_lift_has_linear_period_action L L f F cF lift
  have na : A a= -a := by
    have eigen := torus_circle_equivariance_period_eigenvector L f F cF lift A action
      u ξ cξ lξ a ha pξ k (-1) degree ru
    simpa only [Int.cast_neg,Int.cast_one,neg_one_smul] using eigen
  have nb : A b= -b := by
    have eigen := torus_circle_equivariance_period_eigenvector L f F cF lift A action
      v η cη lη b hb pη k (-1) degree rv
    simpa only [Int.cast_neg,Int.cast_one,neg_one_smul] using eigen
  let P : PeriodPair := ⟨a,b,independent⟩
  have negative (z : ℂ) : A z= -z := by
    have coordinates : (P.basis.repr z 0) • a+(P.basis.repr z 1) • b=z := by
      simpa only [Fin.sum_univ_two,PeriodPair.basis_zero,PeriodPair.basis_one] using P.basis.sum_repr z
    have image := congrArg A coordinates
    rw [map_add,map_smul,map_smul,na,nb,smul_neg,smul_neg] at image
    rw [← image]
    linear_combination -coordinates
  apply torus_negative_period_four_fixed_points L f F cF lift
  intro ω member z
  rw [action ω member,negative,sub_eq_add_neg]

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.torus_reversing_independent_circles_four_fixed_points
