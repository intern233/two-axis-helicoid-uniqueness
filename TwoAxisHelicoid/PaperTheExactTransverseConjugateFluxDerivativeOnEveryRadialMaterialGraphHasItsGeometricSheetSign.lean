import TwoAxisHelicoid.PaperTheTruePhysicalEndCompanionHasTheSameAmbientGeometricUnitNormalOnTheEntireOriginalSurface
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex Matrix InnerProductSpace
open scoped Matrix Topology RealInnerProductSpace ContDiff Manifold

/-- Pointwise radial conormal identity, allowing unrestricted slope on
the second sheet. The test direction is perpendicular to the radial
base direction and to the direction of the graph. -/
theorem the_radial_conjugate_derivative_has_the_precise_signed_vertical_normal_factor
    (m d ν:E3)(k:ℝ)(mu:‖m‖=1)(du:‖d‖=1)(orth:inner ℝ d m=0)
    (tangent:inner ℝ (d+k • m) ν=0) :
    inner ℝ (coordinateToEuclidean (-(surfaceCartesianEquiv ν ⨯₃ surfaceCartesianEquiv (d+k • m))))
      (coordinateToEuclidean (surfaceCartesianEquiv m ⨯₃ surfaceCartesianEquiv d)) =
        -(1+k^2)*inner ℝ ν m := by
  rw [map_neg,inner_neg_left,disk_cartesian_inner,cross_dot_cross]
  have om:inner ℝ m d=0:=(real_inner_comm d m).trans orth
  simp only [← disk_cartesian_inner,surfaceEuclidean_toCartesian,inner_add_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,mu,du,one_pow,orth,om,mul_zero,zero_add,add_zero,mul_one]
  rw [inner_add_left,real_inner_smul_left,real_inner_comm ν d,real_inner_comm ν m] at tangent
  nlinarith only [congrArg (fun x:ℝ=> k*x) tangent]

/-- Physical differentiation on the very same original material branch.
The Weierstrass conormal relation is applied only outside its true compact
core. No conformal parametrization of the radial graph is presupposed. -/
theorem the_true_end_companion_on_a_differentiable_material_radial_graph_obeys_the_signed_conjugate_flux_identity
    (s:PaperSurface){K:Set s.carrier}{Q:s.carrier→Fin 3→ℝ}{ν:E3→E3}
    (normal:IsGeometricUnitNormalField s.image ν)
    (law:∀ (p:ℂ→s.carrier) (u:ℂ),p u∉K→DifferentiableAt ℝ (s.position ∘ p) u→
      DifferentiableAt ℝ (Q ∘ p) u ∧ ∀v:ℂ,
        fderiv ℝ (Q ∘ p) u v= -(surfaceCartesianEquiv (ν (coordinateToEuclidean (s.position (p u)))) ⨯₃ fderiv ℝ (s.position ∘ p) u v))
    {a:ℝ}{p:ℂ→s.carrier}{z:ℂ}
    (off:p z∉K)(dx:DifferentiableAt ℝ (s.position ∘ p) z)
    (m d:E3)(mu:‖m‖=1)(du:‖d‖=1)(orth:inner ℝ d m=0)
    (k:ℝ)(radial:a • coordinateToEuclidean (fderiv ℝ (s.position ∘ p) z 1)=d+k • m) :
    let B:=coordinateToEuclidean (surfaceCartesianEquiv m ⨯₃ surfaceCartesianEquiv d)
    let F:=fun w:ℂ=>inner ℝ B (a • coordinateToEuclidean (Q (p w)))
    DifferentiableAt ℝ F z ∧
    fderiv ℝ F z 1= -(1+k^2)*inner ℝ (ν (coordinateToEuclidean (s.position (p z)))) m := by
  intro B F
  obtain ⟨dy,companion⟩:=law p z off dx
  let A:=coordinateToEuclidean
  let X:=A ∘ s.position ∘ p
  let N:=ν (X z)
  have dX:=coordinateToEuclidean.hasFDerivAt.comp z dx.hasFDerivAt
  have tangent:inner ℝ (d+k • m) N=0:=by
    change inner ℝ _ (ν (coordinateToEuclidean (s.position (p z))))=0
    rw [←radial,real_inner_smul_left]
    have perpendicular:=normal.perpendicular X z _ dX (Filter.Eventually.of_forall fun w=>⟨p w,rfl⟩) 1
    change inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ p) z 1)) _=0 at perpendicular
    exact mul_eq_zero_of_right a perpendicular
  have scaled:a • (fderiv ℝ (s.position ∘ p) z 1)=surfaceCartesianEquiv (d+k • m):=by rw [←radial,map_smul];rfl
  have dQ:HasFDerivAt F _ z:=(innerSL ℝ B).hasFDerivAt.comp z ((coordinateToEuclidean.hasFDerivAt.comp z dy.hasFDerivAt).const_smul a)
  refine ⟨dQ.differentiableAt,?_⟩
  rw [dQ.fderiv]
  change inner ℝ B (a • coordinateToEuclidean (fderiv ℝ (Q ∘ p) z 1))=_
  rw [companion 1,←map_smul,smul_neg,←map_smul,scaled,real_inner_comm]
  exact the_radial_conjugate_derivative_has_the_precise_signed_vertical_normal_factor m d N k mu du orth tangent
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_true_end_companion_on_a_differentiable_material_radial_graph_obeys_the_signed_conjugate_flux_identity

