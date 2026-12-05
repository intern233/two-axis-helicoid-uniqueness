import TwoAxisHelicoid.PaperContinuityAndTransverseMaterialProjectionForceTheGenuineRadialGraphToBeDifferentiable
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex Matrix InnerProductSpace
open scoped Matrix Topology RealInnerProductSpace ContDiff Manifold
/-- The actual end conjugate on a continuous radial material graph has
a transverse derivative with the strict sign of the actual normal.
The original material graph may have arbitrary finite slope. -/
theorem the_true_conjugate_of_a_continuous_radial_material_graph_has_signed_transverse_real_derivative
    (s:PaperSurface){K:Set s.carrier}{Q:s.carrier→Fin 3→ℝ}{ν:E3→E3}
    (normal:IsGeometricUnitNormalField s.image ν)
    (law:∀ (p:ℂ→s.carrier) (u:ℂ),p u∉K→DifferentiableAt ℝ (s.position ∘ p) u→
      DifferentiableAt ℝ (Q ∘ p) u ∧ ∀v:ℂ,
        fderiv ℝ (Q ∘ p) u v= -(surfaceCartesianEquiv (ν (coordinateToEuclidean (s.position (p u)))) ⨯₃ fderiv ℝ (s.position ∘ p) u v))
    {a:ℝ}(ha:0<a){p:ℝ→s.carrier}{h:ℝ→ℝ}{r:ℝ}(b d m:E3)
    (mu:‖m‖=1)(du:‖d‖=1)(orth:inner ℝ d m=0)
    (off:p r∉K)(cp:ContinuousAt p r)(ch:ContinuousAt h r)
    (angle:inner ℝ m (ν (coordinateToEuclidean (s.position (p r))))≠0)
    (proj:∀ᶠ t in 𝓝 r,a • coordinateToEuclidean (s.position (p t))=b+t • d+h t • m) :
    let B:=coordinateToEuclidean (surfaceCartesianEquiv m ⨯₃ surfaceCartesianEquiv d)
    let F:=fun t:ℝ=>inner ℝ B (a • coordinateToEuclidean (Q (p t)))
    HasDerivAt F (-(1+(deriv h r)^2)*inner ℝ (ν (coordinateToEuclidean (s.position (p r)))) m) r := by
  intro B F
  let z:ℂ:=r
  let p':=p ∘ Complex.re
  let h':=h ∘ Complex.re
  have re:z.re=r:=rfl
  have near:ContinuousAt Complex.re z:=Complex.continuous_re.continuousAt
  have c':ContinuousAt p' z:=cp.comp near
  have hcont:ContinuousAt h' z:=ch.comp near
  have pro':∀ᶠ w in 𝓝 z,a • coordinateToEuclidean (s.position (p' w))=b+w.re • d+h' w • m:=near proj
  obtain ⟨dx,dh,rad⟩:=a_continuous_transverse_original_radial_material_graph_has_the_actual_scaled_radial_derivative s normal ha b d m c' hcont angle pro'
  let k:=fderiv ℝ h' z 1
  obtain ⟨df,sg⟩:=the_true_end_companion_on_a_differentiable_material_radial_graph_obeys_the_signed_conjugate_flux_identity s normal law (p:=p') (z:=z) off dx m d mu du orth k rad
  have inclusion:HasDerivAt ((↑):ℝ→ℂ) 1 r:=Complex.ofRealCLM.hasFDerivAt.hasDerivAt
  have hr:=dh.hasFDerivAt.comp_hasDerivAt r inclusion
  have fr:=df.hasFDerivAt.comp_hasDerivAt r inclusion
  change HasDerivAt h k r at hr
  rw [hr.deriv]
  rw [sg] at fr
  exact fr
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_true_conjugate_of_a_continuous_radial_material_graph_has_signed_transverse_real_derivative

