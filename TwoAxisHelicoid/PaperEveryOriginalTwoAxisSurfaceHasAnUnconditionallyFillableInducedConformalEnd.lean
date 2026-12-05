import TwoAxisHelicoid.PaperATruePositiveModulusEndCannotSupportTheUniformTransverseGeometryOfAnOriginalTwoAxisSurface
import TwoAxisHelicoid.PaperTheTwoGenuineOppositeAngularSheetsConvergeToDifferentPrescribedIdealMarks
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace Manifold ContDiff
/-- For the two actual coordinate axes the induced conformal structure of the
original properly embedded punctured torus extends across its unique puncture.
This is uniform in its chosen geometric normal and compatible complex atlas.
No external end theorem, curvature estimate, or conformal end chart is assumed. -/
theorem every_actual_two_axis_punctured_torus_has_a_conformal_one_point_filling_for_its_given_induced_complex_structure
    (s:PaperSurface){M:Set E3}(hs:s.image=M)
    {N:E3→E3}(normal:IsGeometricUnitNormalField M N){S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)(vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position):
    letI:=S
    ∃T:ChartedSpace ℂ (OnePoint M),letI:=T
      IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M):=by
  let _:=S
  by_contra no
  let X:=coordinateToEuclidean ∘ s.position
  have ei:IsClosedEmbedding X:=surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  let j:s.carrier≃ₜM:=ei.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hs)
  have jp(q:s.carrier):(j q:E3)=coordinateToEuclidean (s.position q):=rfl
  obtain ⟨d,r,R,rp,rR,atlas,core,target,rad,cofinal⟩:=raw_nonfillable_surface_has_finite_modulus_collar ⟨s,hs⟩ hS no
  obtain ⟨m,axis,_,flat,_⟩:=one_actual_axis_has_unconditional_off_cone_flatness_and_sublinear_original_conjugates s hs normal hS no horizontal vertical
  have mu:‖m‖=1:=by rcases axis with rfl|rfl <;> norm_num [EuclideanSpace.norm_eq,e1,e3,Fin.sum_univ_three]
  apply a_positive_modulus_material_end_of_the_original_two_axis_surface_is_incompatible_with_its_actual_axial_tilt_limit
    s hs j jp normal hS horizontal vertical axis mu _ d rp rR atlas core target rad cofinal
  intro κ kp ε ep
  obtain ⟨A,ap,est⟩:=flat κ kp ε ep
  exact ⟨A,ap,fun q large cone=>(est q large cone).2⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_actual_two_axis_punctured_torus_has_a_conformal_one_point_filling_for_its_given_induced_complex_structure
