import TwoAxisHelicoid.PaperAllCriticalRadiiOfAnActualTwoAxisProjectionAreLocallyConstantOnItsOriginalMaterialCriticalSet
import TwoAxisHelicoid.PaperOneActualCompactRegularCylindricalSectionOfTheOriginalSurfaceContainsAllFourGenuineStraightRayPoints
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Function Complex Metric InnerProductSpace
open scoped Topology ContDiff Manifold
theorem the_physical_two_axis_radius_square_is_the_square_norm_of_the_true_projection
    (s:PaperSurface)(p:s.carrier):
    physicalTwoAxisRadiusSq s p=‖physicalTwoAxisPlaneProjection s p‖^2:=by
  rw [Complex.sq_norm,Complex.normSq_apply]
  rfl

/-- On every bounded interval of radii, only finitely many positive physical
cylinders can fail to give real local charts on their entire original
material sections. Properness is used on the full original surface. -/
theorem all_but_finitely_many_bounded_positive_radii_give_true_regular_cylinders_of_the_original_proper_projection
    (s:PaperSurface)(proper:IsProperMap (physicalTwoAxisPlaneProjection s))(B:ℝ):
    ∃D:Set ℝ,D.Finite ∧ ∀r:ℝ,0<r → r≤B → r∉D →
      ∀q:{u:s.carrier // ‖physicalTwoAxisPlaneProjection s u‖=r},
        ∃k:OpenPartialHomeomorph {u:s.carrier // ‖physicalTwoAxisPlaneProjection s u‖=r} ℝ,q∈k.source:=by
  classical
  let P:=physicalTwoAxisPlaneProjection s
  let h:=physicalTwoAxisRadiusSq s
  let K:=P ⁻¹' closedBall (0:ℂ) B
  let U:=fun p:s.carrier=>{q:s.carrier|¬HasPlanarRealCoordinateAt h q→h q=h p}
  have compact:IsCompact K:=proper.isCompact_preimage (isCompact_closedBall _ _)
  obtain ⟨t,_,cover⟩:=compact.elim_nhds_subcover U (fun p _=>the_actual_two_axis_radius_square_has_locally_one_value_on_its_nonregular_material_locus s p)
  let D:=((fun p:s.carrier=>‖P p‖) '' (t:Set s.carrier))
  refine ⟨D,t.finite_toSet.image _,?_⟩
  intro r rp upper good q
  have bound:q.val∈K:=mem_closedBall_zero_iff.mpr (q.property.le.trans upper)
  have regular:HasPlanarRealCoordinateAt h q:=by
    by_contra bad
    obtain ⟨v,ht,uv⟩:=mem_iUnion₂.mp (cover bound)
    have sq:=uv bad
    change physicalTwoAxisRadiusSq s q.val=physicalTwoAxisRadiusSq s v at sq
    rw [the_physical_two_axis_radius_square_is_the_square_norm_of_the_true_projection,
      the_physical_two_axis_radius_square_is_the_square_norm_of_the_true_projection] at sq
    have eq:= (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp sq
    exact good ⟨v,ht,eq.symm.trans q.property⟩
  obtain ⟨e,src,desc⟩:=regular
  let J:ℂ≃ₜℝ×ℝ:=Complex.equivRealProdCLM.toHomeomorph.trans (Homeomorph.addRight (-(r^2), (0:ℝ)))
  let k:=e.trans J.toOpenPartialHomeomorph
  have ks:(q:s.carrier)∈k.source:=⟨src,mem_univ _⟩
  have line:k.IsImage {v:s.carrier|‖P v‖=r} ({0} ×ˢ (univ:Set ℝ)):=by
    intro u inside
    change ((e u).re+ -(r^2)=0 ∧ (e u).im+0∈(univ:Set ℝ)) ↔ ‖P u‖=r
    rw [desc u inside.1]
    change (physicalTwoAxisRadiusSq s u+ -(r^2)=0 ∧ _) ↔ _
    rw [the_physical_two_axis_radius_square_is_the_square_norm_of_the_true_projection]
    simp only [mem_univ,and_true,←sub_eq_add_neg,sub_eq_zero]
    exact sq_eq_sq₀ (norm_nonneg _) rp.le
  obtain ⟨chart,atQ,_⟩:=line_chart_on_slice q k ks line
  exact ⟨chart,atQ⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_physical_two_axis_radius_square_is_the_square_norm_of_the_true_projection
#print axioms TwoAxisHelicoid.Paper.all_but_finitely_many_bounded_positive_radii_give_true_regular_cylinders_of_the_original_proper_projection
