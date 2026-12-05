import TwoAxisHelicoid.PaperTheTrueProperTwoAxisProjectionHasOnlyFinitelyManyExceptionalMaterialCylinderRadiiInEveryBoundedInterval
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Function Complex Metric InnerProductSpace Matrix
open scoped Topology ContDiff Manifold Matrix
/-- Properness of the actual orthogonal projection gives, at all but
finitely many radii in every bounded range, a genuine compact circular
section through the four marked physical ray points. There is no
regularity or existence premise for the chosen circular component. -/
theorem all_but_locally_finitely_many_actual_projection_cylinders_have_one_regular_circle_through_the_four_physical_rays
    (s:PaperSurface)(horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    (proper:IsProperMap (physicalTwoAxisPlaneProjection s))(B:ℝ):
    ∃D:Set ℝ,D.Finite ∧ ∀r:ℝ,0<r → r≤B → r∉D →
      let T:={q:s.carrier // ‖physicalTwoAxisPlaneProjection s q‖=r}
      ∃p:T,s.position p.1=![r,0,0] ∧
        Nonempty ((connectedComponent p)≃ₜsphere (0:ℂ) 1) ∧
        ∃a∈connectedComponent p,∃b∈connectedComponent p,∃c∈connectedComponent p,
        s.position a.1=![-r,0,0] ∧ s.position b.1=![0,0,r] ∧ s.position c.1=![0,0,-r]:=by
  obtain ⟨D,fin,all⟩:=all_but_finitely_many_bounded_positive_radii_give_true_regular_cylinders_of_the_original_proper_projection s proper B
  refine ⟨D,fin,?_⟩
  intro r rp b off T
  obtain ⟨u,eq⟩:=horizontal r
  have realP:physicalTwoAxisPlaneProjection s u=(r:ℂ):=by
    apply Complex.ext <;> simp [physicalTwoAxisPlaneProjection,eq]
  let p:T:=⟨u,by rw [realP,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp]⟩
  have cz:IsCompact {q:s.carrier|‖physicalTwoAxisPlaneProjection s q‖=r}:=by
    convert proper.isCompact_preimage (isCompact_sphere (0:ℂ) r) using 1
    ext w
    simp only [mem_ofPred_eq,mem_preimage,mem_sphere,dist_zero_right]
  let _:CompactSpace T:=isCompact_iff_compactSpace.mp cz
  have comp:IsCompact (connectedComponent p):=isClosed_connectedComponent.isCompact
  have charts:=all r rp b off
  exact ⟨p,eq,compact_regular_component_is_circle p (fun q _=>charts q) comp,
    the_actual_compact_regular_cylinder_circle_through_the_positive_horizontal_ray_contains_all_four_axial_points
      s horizontal vertical rp p eq (fun q _=>charts q) comp⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.all_but_locally_finitely_many_actual_projection_cylinders_have_one_regular_circle_through_the_four_physical_rays
