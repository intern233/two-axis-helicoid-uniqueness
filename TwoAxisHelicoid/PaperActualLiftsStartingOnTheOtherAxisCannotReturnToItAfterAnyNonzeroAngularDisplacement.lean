import TwoAxisHelicoid.PaperTransverseWindingLiftsWithTheSameOriginalEndpointsHaveEqualAngularIncrements
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Metric Filter Topology Complex
open scoped Topology
/-- A genuine reflected path starting on the transverse material line
cannot meet that line again after any nonzero signed amount of projected
angular travel. The starting radius can be arbitrarily large and the
threshold is uniform in the number of half-turns. -/
theorem a_reflected_true_transverse_ray_lift_cannot_return_to_its_fixed_line_after_a_nonzero_turn
    (s:PaperSurface)(m:E3)(mn:m≠0)(line:∀t:ℝ,t • m∈s.image)
    (P:E3→ℂ)(cp:Continuous P)(ker:∀v:E3,P v=0 ↔ v∈range (fun t:ℝ=>t • m))
    (H:s.carrier≃ₜs.carrier)(conjH:∀q,P (coordinateToEuclidean (s.position (H q)))=star (P (coordinateToEuclidean (s.position q)))):
    let X:=coordinateToEuclidean ∘ s.position
    ∃D:ℝ,0<D ∧ ∀(r:ℝ),D≤r→∀(γ:C(unitInterval,s.carrier))(θ:C(unitInterval,ℝ)),
      (∀t,P (X (γ t))=(r:ℂ)*Complex.exp ((θ t:ℂ)*I))→H (γ 0)=γ 0→
      θ 1≠θ 0→H (γ 1)≠γ 1:=by
  intro X
  change ∀q,P (X (H q))=star (P (X q)) at conjH
  obtain ⟨D,dp,cmp⟩:=two_original_material_paths_with_the_same_endpoints_have_the_same_logarithmic_increment_at_large_radius s m mn line P cp ker
  refine ⟨D,dp,?_⟩
  intro r rd γ θ pr start move finish
  let w:C(unitInterval,ℂ):=⟨fun t=>(Real.log r:ℂ)+(θ t:ℂ)*I,by fun_prop⟩
  let v:C(unitInterval,ℂ):=⟨fun t=>star (w t),continuous_star.comp w.continuous⟩
  let δ:C(unitInterval,s.carrier):=⟨fun t=>H (γ t),H.continuous.comp γ.continuous⟩
  have rp:0<r:=dp.trans_le rd
  have eqw(t:unitInterval):Complex.exp (w t)=P (X (γ t)):=by
    change Complex.exp ((Real.log r:ℂ)+(θ t:ℂ)*I)=_
    rw [Complex.exp_add,←Complex.ofReal_exp,Real.exp_log rp,pr]
  have eqv(t:unitInterval):Complex.exp (v t)=P (X (δ t)):=by
    change Complex.exp (star (w t))=P (X (H (γ t)))
    rw [conjH,←eqw]
    exact Complex.exp_conj _
  have size(t:unitInterval):‖P (X (γ t))‖=r:=by
    rw [pr,norm_mul,Complex.norm_real,Real.norm_of_nonneg rp.le,Complex.norm_exp]
    simp
  have far(t:unitInterval):D≤‖P (X (γ t))‖ ∧ D≤‖P (X (δ t))‖:=by
    change D≤‖P (X (γ t))‖ ∧ D≤‖P (X (H (γ t)))‖
    rw [conjH,norm_star,size]
    exact ⟨rd,rd⟩
  have eq:=cmp γ δ w v far (fun t=>⟨eqw t,eqv t⟩) start.symm finish.symm
  have im:=congrArg Complex.im eq
  simp [v,w] at im
  exact move (by linarith only [im])
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_reflected_true_transverse_ray_lift_cannot_return_to_its_fixed_line_after_a_nonzero_turn
