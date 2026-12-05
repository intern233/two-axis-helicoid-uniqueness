import TwoAxisHelicoid.PaperOppositeTrueRadialMaterialSheetsDevelopQuantitativelySeparatedTransverseConjugateFlux
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex Matrix InnerProductSpace
open scoped Matrix Topology RealInnerProductSpace ContDiff Manifold
/-- The actual endpoint distances in the single-valued end conjugate control the full radial interval between two specified opposite material sections. -/
theorem the_transverse_flux_of_two_opposite_radial_sheets_is_bounded_by_the_sum_of_their_actual_companion_distances_at_the_two_prescribed_endpoints
    (s:PaperSurface){K:Set s.carrier}{Q:s.carrier→Fin 3→ℝ}{ν:E3→E3}
    (normal:IsGeometricUnitNormalField s.image ν)
    (law:∀ (p:ℂ→s.carrier) (u:ℂ),p u∉K→DifferentiableAt ℝ (s.position ∘ p) u→
      DifferentiableAt ℝ (Q ∘ p) u ∧ ∀v:ℂ,
        fderiv ℝ (Q ∘ p) u v= -(surfaceCartesianEquiv (ν (coordinateToEuclidean (s.position (p u)))) ⨯₃ fderiv ℝ (s.position ∘ p) u v))
    {a:ℝ}(ha:0<a)(b d m:E3)(mu:‖m‖=1)(du:‖d‖=1)(orth:inner ℝ d m=0)
    (p q:ℝ→s.carrier)(h j:ℝ→ℝ){lo hi c:ℝ}(range:lo<hi)
    (cp:∀r∈Icc lo hi,ContinuousAt p r ∧ ContinuousAt q r ∧ ContinuousAt h r ∧ ContinuousAt j r)
    (off:∀r∈Icc lo hi,p r∉K ∧ q r∉K)
    (proj:∀r∈Icc lo hi,∀ᶠ t in 𝓝 r,
      a • coordinateToEuclidean (s.position (p t))=b+t • d+h t • m ∧
      a • coordinateToEuclidean (s.position (q t))=b+t • d+j t • m)
    (opp:∀r∈Icc lo hi,inner ℝ (ν (coordinateToEuclidean (s.position (p r)))) m*
      inner ℝ (ν (coordinateToEuclidean (s.position (q r)))) m<0)
    (tilt:∀r∈Ioo lo hi,c≤|inner ℝ (ν (coordinateToEuclidean (s.position (p r)))) m|) :
    let Y:=fun u:s.carrier=>a • coordinateToEuclidean (Q u)
    c*(hi-lo)≤dist (Y (p hi)) (Y (q hi))+dist (Y (p lo)) (Y (q lo)):=by
  intro Y
  let B:=coordinateToEuclidean (surfaceCartesianEquiv m ⨯₃ surfaceCartesianEquiv d)
  let δ:=fun r=>inner ℝ B (Y (p r))-inner ℝ B (Y (q r))
  have arc:=every_pair_of_genuine_oppositely_oriented_radial_material_sheets_has_linear_transverse_conjugate_flux_separation s normal law ha b d m mu du orth p q h j range cp off proj opp tilt
  change c*(hi-lo)≤|δ hi-δ lo| at arc
  have bn:‖B‖=1:=by
    have sq:=cross3_norm_sq m d
    change ‖B‖^2=‖m‖^2*‖d‖^2-inner ℝ m d^2 at sq
    rw [mu,du,real_inner_comm d m,orth] at sq
    nlinarith only [sq,norm_nonneg B]
  have point (r:ℝ):|δ r|≤dist (Y (p r)) (Y (q r)):=by
    change |inner ℝ B _-inner ℝ B _|≤_
    rw [←inner_sub_right,dist_eq_norm]
    simpa only [bn,one_mul] using abs_real_inner_le_norm B (Y (p r)-Y (q r))
  exact arc.trans ((abs_sub _ _).trans (add_le_add (point hi) (point lo)))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_transverse_flux_of_two_opposite_radial_sheets_is_bounded_by_the_sum_of_their_actual_companion_distances_at_the_two_prescribed_endpoints
