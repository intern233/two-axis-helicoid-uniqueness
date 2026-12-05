import TwoAxisHelicoid.PaperTheActualHeightOnAnyTrueTransverseCompactSemicircleHasFiniteZerosOrIsIdenticallyZero
import TwoAxisHelicoid.PaperTrueSemicircularSheetsWithFiniteInnerZerosAndOneSignEdgesHaveFinitelyManyInteriorDomains
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Function InnerProductSpace Complex
open scoped Topology RealInnerProductSpace unitInterval
/-- Only the actual sheet data and the signs of its two infinite edges
are needed. All zero counting on the compact arc, interior openness,
and asymptotic angular slope estimates are proved from the surface. -/
theorem a_genuine_transverse_semicircular_sheet_with_one_sign_edges_has_finitely_many_open_and_closed_positive_domains
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {m:E3}(mu:‖m‖=1)
    (tilt:∀κ>0,∀ε>0,∃R>0,∀p:s.carrier,let y:=coordinateToEuclidean (s.position p)
      R≤‖y‖→κ≤‖‖y‖⁻¹ • y-inner ℝ (‖y‖⁻¹ • y) m • m‖→‖N y-m‖<ε ∨ ‖N y+m‖<ε)
    (P:E3→L[ℝ]ℂ)(iso:∀v,‖fixedNormalProjection m v‖=‖P v‖)
    (h:E3→L[ℝ]ℝ)(habs:∀v,|h v|=|inner ℝ m v|){B:ℝ}(bp:0<B)(G:C(unitInterval×Ici B,s.carrier))(inj:Injective G):
    let X:=coordinateToEuclidean ∘ s.position
    (∀t:unitInterval,∀r:Ici B,P (X (G (t,r)))=(r:ℂ)*Complex.exp (((Real.pi*(t:ℝ):ℝ):ℂ)*Complex.I) ∧
      |inner ℝ m (X (G (t,r)))|≤(r:ℝ) ∧ inner ℝ m (N (X (G (t,r))))≠0) →
    let H:=fun z=>h (X (G z))
    ((∀r,0<H (0,r)) ∨ (∀r,H (0,r)≤0)) → ((∀r,0<H (1,r)) ∨ (∀r,H (1,r)≤0)) →
    let O:={x|0<H x}
    ((fun p=>connectedComponentIn O p) '' O).Finite ∧
      ((fun p=>connectedComponentIn (O∩openMaterialPolarStrip B) p) '' (O∩openMaterialPolarStrip B)).Finite:=by
  intro X data H left right O
  let r:Ici B:=⟨B,show B≤B from le_rfl⟩
  let γ:C(unitInterval,s.carrier):=⟨fun t=>G (t,r),G.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have dich:=the_height_on_a_true_transverse_compact_semicircle_has_finitely_many_zeros_or_vanishes_identically s normal P iso h B γ
    (fun t=>⟨(data t r).1,(data t r).2.2⟩)
  obtain ⟨nc,unit,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  exact true_semicircular_material_sheets_have_finitely_many_nodal_domains_if_the_inner_arc_has_finitely_many_zeros s (N ∘ X) nc unit orth mu tilt P iso h habs bp G data inj left right (dich.imp_right (fun e t=>(e t).le))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_genuine_transverse_semicircular_sheet_with_one_sign_edges_has_finitely_many_open_and_closed_positive_domains
