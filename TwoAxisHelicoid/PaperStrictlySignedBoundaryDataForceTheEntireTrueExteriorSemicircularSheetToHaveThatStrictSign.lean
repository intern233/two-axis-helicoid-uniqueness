import TwoAxisHelicoid.PaperAWholePhysicalSemicircularSheetInheritsTheExactSignedLowerBoundOfItsBoundary
import TwoAxisHelicoid.PaperARealAffineHeightOnTheOriginalSurfaceCannotTouchItsLowerBoundInsideASheet
import TwoAxisHelicoid.PaperOpenPointsOfATrueExteriorSemicircularGraphAreInteriorMaterialPoints
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function InnerProductSpace Complex
open scoped Topology RealInnerProductSpace unitInterval
/-- Strict boundary data on the actual three finite sides and asymptotically
horizontal tangent planes give a strictly signed sheet at every exterior radius. -/
theorem strictly_positive_height_on_the_three_actual_edges_forces_positive_height_on_the_entire_exterior_semicircular_sheet
    (s:PaperSurface)(N:s.carrier→E3)(nc:Continuous N)(unit:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    {m:E3}(mu:‖m‖=1)
    (tilt:∀κ>0,∀ε>0,∃R>0,∀p:s.carrier,let y:=coordinateToEuclidean (s.position p)
      R≤‖y‖→κ≤‖‖y‖⁻¹ • y-inner ℝ (‖y‖⁻¹ • y) m • m‖→‖N p-m‖<ε ∨ ‖N p+m‖<ε)
    (P:E3→L[ℝ]ℂ)(piso:∀v,‖fixedNormalProjection m v‖=‖P v‖)
    (h:E3→L[ℝ]ℝ)(habs:∀v,|h v|=|inner ℝ m v|){B:ℝ}(bp:0<B)(G:C(unitInterval×Ici B,s.carrier)):
    let X:=coordinateToEuclidean ∘ s.position
    (∀t:unitInterval,∀r:Ici B,P (X (G (t,r)))=(r:ℂ)*Complex.exp (((Real.pi*(t:ℝ):ℝ):ℂ)*Complex.I) ∧
      |inner ℝ m (X (G (t,r)))|≤(r:ℝ) ∧ inner ℝ m (N (G (t,r)))≠0)→
    (∀r:Ici B,0<h (X (G (0,r))) ∧ 0<h (X (G (1,r))))→
    (∀t:unitInterval,0<h (X (G (t,⟨B,show B≤B from le_rfl⟩))))→
    (∃p q:s.carrier,h (X p)≠h (X q))→∀t:unitInterval,∀r:Ici B,0<h (X (G (t,r))):=by
  intro X data edges base varies
  have ge:=a_true_exterior_semicircular_sheet_preserves_its_given_nonpositive_boundary_height_bound
    s N nc unit orth mu tilt P piso h habs bp G data (fun r=>⟨(edges r).1.le,(edges r).2.le⟩) 0 le_rfl (fun t=>(base t).le)
  have onRange:∀q∈range G,0≤h (X q):=by
    rintro _ ⟨⟨t,r⟩,rfl⟩
    exact ge t r
  intro t r
  rcases eq_or_lt_of_le t.2.1 with ht|ht
  · have e:t=0:=Subtype.ext ht.symm
    simpa only [e] using (edges r).1
  rcases eq_or_lt_of_le t.2.2 with he|he
  · have e:t=1:=Subtype.ext he
    simpa only [e] using (edges r).2
  rcases eq_or_lt_of_le (show B≤(r:ℝ) from r.2) with hr|hr
  · have e:r=⟨B,show B≤B from le_rfl⟩:=Subtype.ext hr.symm
    simpa only [e] using base t
  exact a_nonconstant_linear_physical_height_is_strictly_above_its_lower_bound_inside_any_material_region s h varies onRange _
    (a_true_transverse_semicircular_graph_contains_a_material_neighborhood_at_every_interior_parameter
      s N nc unit orth mu P piso bp G (fun a b=>⟨(data a b).1,(data a b).2.2⟩) t ht he r hr)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.strictly_positive_height_on_the_three_actual_edges_forces_positive_height_on_the_entire_exterior_semicircular_sheet
