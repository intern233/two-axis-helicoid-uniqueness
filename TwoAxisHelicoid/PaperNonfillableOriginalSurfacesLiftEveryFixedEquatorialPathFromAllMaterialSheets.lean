import TwoAxisHelicoid.PaperAnyFixedEquatorialProjectedPathLiftsFromEveryHighRadiusMaterialSheet
import TwoAxisHelicoid.PaperTheOriginalSurfaceFlattensOutsideEveryAxisConeAndEveryGenuineCompanionIsSublinear
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function InnerProductSpace Matrix
open scoped Topology Manifold ContDiff RealInnerProductSpace unitInterval
/-- Directly from the nonfillable original two-axis geometry, every material
sheet over a sufficiently large equatorial cylinder carries the lift of any
fixed projected path, including any prescribed finite number of turns. -/
theorem raw_nonfillable_two_axis_original_surface_lifts_every_fixed_equatorial_path_from_all_its_material_sheets
    (s:PaperSurface)    {M:Set E3}(hs:s.image=M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {CS:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N CS)
    (no:letI:=CS
      ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))

    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position):
    let X:=coordinateToEuclidean ∘ s.position
    ∃m:E3,(m=e1 ∨ m=e3) ∧ ∀β:C(unitInterval,E3),(∀t,inner ℝ (β t) m=0)→(∀t,1/2≤‖β t‖ ∧ ‖β t‖≤2)→
    ∀ε>0,∃B>0,∀r≥B,∀p:s.carrier,fixedNormalProjection m (X p)=r • β 0→|inner ℝ m (X p)|≤r/2→
      ∃γ:C(unitInterval,s.carrier),γ 0=p ∧ ∀t:unitInterval,fixedNormalProjection m (X (γ t))=r • β t ∧
        |inner ℝ m (X (γ t)-X p)|≤ε*r:=by
  intro X
  obtain ⟨m,axis,_,flat,_⟩:=one_actual_axis_has_unconditional_off_cone_flatness_and_sublinear_original_conjugates s hs normal hS no horizontal vertical
  have mu:‖m‖=1:=by rcases axis with rfl|rfl <;> norm_num [EuclideanSpace.norm_eq,e1,e3,Fin.sum_univ_three]
  obtain ⟨nc,unit,orth⟩:=original_geometric_normal_in_physical_chart s hs normal
  refine ⟨m,axis,?_⟩
  intro β tangent size
  apply every_fixed_projected_equatorial_path_lifts_from_every_material_sheet_with_sublinear_height_error s (N ∘ X) nc unit orth mu _ β tangent size
  intro κ kp ε ep
  obtain ⟨R,rp,control⟩:=flat κ kp ε ep
  exact ⟨R,rp,fun q big away=>(control q big away).2⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_nonfillable_two_axis_original_surface_lifts_every_fixed_equatorial_path_from_all_its_material_sheets
