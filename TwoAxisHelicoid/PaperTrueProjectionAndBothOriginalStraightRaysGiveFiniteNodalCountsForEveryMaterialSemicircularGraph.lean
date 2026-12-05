import TwoAxisHelicoid.PaperActualTransverseSemicircularGraphsWithOneSignEdgesHaveFinitelyManyOpenAndClosedSignDomains
import TwoAxisHelicoid.PaperAFullClosedMaterialSemicircleSheetIsInjectiveFromItsExactTruePolarProjection
import TwoAxisHelicoid.PaperEveryTrueRadialEdgeOfAnExteriorSheetHasOneSignedHeightClassOnTheWholeRay
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Function InnerProductSpace Complex
open scoped Topology RealInnerProductSpace unitInterval
/-- On each true material sheet over the polar semicircle bounded by actual
straight rays, both signs of the spatial height have finitely many interior
domains. All edge comparisons, analytic zero counts and injectivity follow
from the original material projection and the genuine transversal normal. -/
theorem the_true_polar_projection_over_two_straight_rays_gives_injectivity_and_finite_nodal_domains_for_either_signed_height
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {m:E3}(mu:‖m‖=1)
    (tilt:∀κ>0,∀ε>0,∃R>0,∀p:s.carrier,let y:=coordinateToEuclidean (s.position p)
      R≤‖y‖→κ≤‖‖y‖⁻¹ • y-inner ℝ (‖y‖⁻¹ • y) m • m‖→‖N y-m‖<ε ∨ ‖N y+m‖<ε)
    (P:E3→L[ℝ]ℂ)(iso:∀v,‖fixedNormalProjection m v‖=‖P v‖)
    (β:C(unitInterval,E3))(geom:∀t,inner ℝ m (β t)=0 ∧ P (β t)=Complex.exp (((Real.pi*(t:ℝ):ℝ):ℂ)*Complex.I))
    (line0:∀a:ℝ,a • β 0∈s.image)(line1:∀a:ℝ,a • β 1∈s.image)
    {B:ℝ}(bp:0<B)(G:C(unitInterval×Ici B,s.carrier)):
    let X:=coordinateToEuclidean ∘ s.position
    (∀t:unitInterval,∀r:Ici B,fixedNormalProjection m (X (G (t,r)))=(r:ℝ) • β t ∧
      |inner ℝ m (X (G (t,r)))|≤(r:ℝ)/2 ∧ inner ℝ m (N (X (G (t,r))))≠0)→
    Injective G ∧ ∀(h:E3→L[ℝ]ℝ),(∀v,|h v|=|inner ℝ m v|)→
      let O:={p|0<h (X (G p))}
      ((connectedComponentIn (O∩openMaterialPolarStrip B)) '' (O∩openMaterialPolarStrip B)).Finite:=by
  intro X gd
  obtain ⟨nc,unit,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  have pm:P m=0:=norm_eq_zero.mp (by rw [←iso,fixedNormalProjection_apply,projectedTangentVelocity];simp [mu])
  have pp(v:E3):P (fixedNormalProjection m v)=P v:=by rw [fixedNormalProjection_apply,projectedTangentVelocity,map_sub,map_smul,pm,smul_zero,sub_zero]
  have pr(t:unitInterval)(r:Ici B):P (X (G (t,r)))=(r:ℂ)*Complex.exp (((Real.pi*(t:ℝ):ℝ):ℂ)*Complex.I):=by
    rw [←pp (X (G (t,r))),(gd t r).1,map_smul,(geom t).2]
    rfl
  have inj:=the_exact_semicircular_polar_projection_makes_the_whole_closed_material_sheet_injective (P ∘ X) bp G pr
  refine ⟨inj,?_⟩
  intro h hs O
  have edge(t:unitInterval)(line:∀a:ℝ,a • β t∈s.image):
      (∀r:Ici B,0<h (X (G (t,r)))) ∨ (∀r:Ici B,h (X (G (t,r)))≤0):=by
    let g:C(Ici B,s.carrier):=⟨fun r=>G (t,r),G.continuous.comp (continuous_const.prodMk continuous_id)⟩
    exact either_every_point_on_the_genuine_projected_radial_edge_has_positive_signed_height_or_every_height_is_nonpositive
      s (N ∘ X) nc unit orth mu (geom t).1 line g (fun r=>(gd t r).2.2) (fun r=>(gd t r).1) h hs
  exact (a_genuine_transverse_semicircular_sheet_with_one_sign_edges_has_finitely_many_open_and_closed_positive_domains
    s normal mu tilt P iso h hs bp G inj (fun t r=>⟨pr t r,(gd t r).2.1.trans (by have := bp.le.trans (show B≤(r:ℝ) from r.2);linarith),(gd t r).2.2⟩)
    (edge 0 line0) (edge 1 line1)).2
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_true_polar_projection_over_two_straight_rays_gives_injectivity_and_finite_nodal_domains_for_either_signed_height
