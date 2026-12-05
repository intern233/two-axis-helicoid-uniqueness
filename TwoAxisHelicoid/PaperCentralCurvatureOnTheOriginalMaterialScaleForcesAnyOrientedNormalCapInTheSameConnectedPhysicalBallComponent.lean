import TwoAxisHelicoid.PaperOmissionOfANorthNormalCapOnOnlyTheSeedComponentOfAnExteriorBallBoundsItsActualCentralMaterialCurvature
import TwoAxisHelicoid.PaperTheActualNormalsOfEveryProperlyEmbeddedUnmarkedMinimalPuncturedTorusApproachEveryPointOfTheUnitSphere
import TwoAxisHelicoid.PaperRawEuclideanInducedMetric
import TwoAxisHelicoid.MinimalNonpositiveCurvature
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Function Filter Metric Topology Manifold Bundle
open scoped Topology Manifold ContDiff RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- A physical ball disjoint from a fixed core cannot have large central
curvature on its own scale while missing any prescribed oriented normal cap. -/
theorem any_exterior_material_ball_component_omitting_a_given_oriented_normal_cap_has_inverse_radius_curvature_at_its_seed
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S) (n:E3) (unit:‖n‖=1) (ε:ℝ) (ep:0<ε):
    ∃ A B:ℝ,0≤A ∧ 0<B ∧ ∀(p:s.carrier)(r:ℝ),0<r → A+r<‖coordinateToEuclidean (s.position p)‖ →
    (∀q∈connectedComponentIn ((coordinateToEuclidean ∘ s.position) ⁻¹' ball (coordinateToEuclidean (s.position p)) r) p,
        ε≤dist (N (coordinateToEuclidean (s.position q))) n) →
    r*surfaceCurvatureScale s.position p≤B:=by
  obtain ⟨R,proper,align⟩:=paper_proper_rotation_with_prescribed_physical_height_axis n unit
  obtain ⟨_,normalP,T,hT,_⟩:=a_proper_rotation_transports_an_unmarked_original_induced_atlas_and_normal_without_any_end_hypothesis ⟨s,hs⟩ normal hS R proper
  let F:HelicoidSpatialFrame:=⟨paperRotationCoordinates R,paperRotationCoordinates_inner R,0⟩
  let Z:=s.transport F
  let X:=coordinateToEuclidean ∘ s.position
  have pos(q:s.carrier):coordinateToEuclidean (Z.position q)=R (X q):=by
    change coordinateToEuclidean (0 + paperRotationCoordinates R (s.position q))=R (X q)
    rw [zero_add];rfl
  have im:Z.image=R '' M:=by
    ext y
    constructor
    · rintro ⟨q,rfl⟩
      exact ⟨X q,hs ▸ ⟨q,rfl⟩,(pos q).symm⟩
    · rintro ⟨v,vm,rfl⟩
      obtain ⟨q,rfl⟩:=hs.symm ▸ vm
      exact ⟨q,pos q⟩
  have same:coordinateToEuclidean ∘ Z.position=R ∘ X:=funext pos
  have original(q:s.carrier)(v w:TangentSpace 𝓘(ℝ,ℂ) q):
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) X q v) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) X q w)=s.physicalInducedMetric.inner q v w:=rfl
  have measured(q:s.carrier)(v w:TangentSpace 𝓘(ℝ,ℂ) q):
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) (R ∘ X) q v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) (R ∘ X) q w)=s.physicalInducedMetric.inner q v w:=by
    have chain:mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) (R ∘ X) q=R.toContinuousLinearEquiv.toContinuousLinearMap.comp (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) X q):=
      ((R.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.hasMFDerivAt).comp q
        ((s.physical_position_smooth_immersion.1.mdifferentiable (by simp) q).hasMFDerivAt)).mfderiv
    rw [chain];exact R.inner_map_map _ _
  have rotated(q:s.carrier)(v w:TangentSpace 𝓘(ℝ,ℂ) q):
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) (coordinateToEuclidean ∘ Z.position) q v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) (coordinateToEuclidean ∘ Z.position) q w)=s.physicalInducedMetric.inner q v w:=by
    rw [same]
    exact measured q v w
  have scale(q:s.carrier):surfaceCurvatureScale Z.position q=surfaceCurvatureScale s.position q:=
    (minimal_nonpos_curv_scale_eq s.physicalInducedMetric Z.smooth rotated q (Z.regular_charts q)).trans
      (minimal_nonpos_curv_scale_eq s.physicalInducedMetric s.smooth original q (s.regular_charts q)).symm
  obtain ⟨A,B,an,bp,estimate⟩:=omission_of_a_north_normal_cap_on_just_the_seed_component_of_an_exterior_ball_controls_its_actual_central_curvature
    Z im normalP hT (1-ε^2/2) (by nlinarith [sq_pos_of_pos ep])
  refine ⟨A,B,an,bp,?_⟩
  intro p r rp outside miss
  rw [←scale]
  apply estimate p r rp (by rw [pos,R.norm_map];exact outside)
  intro q hq
  have regEq:((coordinateToEuclidean ∘ Z.position) ⁻¹' ball (coordinateToEuclidean (Z.position p)) r :Set s.carrier)=X ⁻¹' ball (X p) r:=by
    ext w
    change dist (coordinateToEuclidean (Z.position w)) (coordinateToEuclidean (Z.position p))<r ↔ dist (X w) (X p)<r
    rw [pos w,pos p,R.dist_map]
  have near:q∈connectedComponentIn (X ⁻¹' ball (X p) r) p:=regEq ▸ hq
  let m:=N (X q)
  have unitM:‖m‖=1:=normal.unit _ (hs ▸ ⟨q,rfl⟩)
  have d:=miss q near
  change ε≤dist m n at d
  rw [dist_eq_norm] at d
  have square:=sq_le_sq₀ ep.le (norm_nonneg (m-n))|>.mpr d
  have dot:=norm_sub_sq_real m n
  rw [unitM,unit] at dot
  change (R (N (R.symm (coordinateToEuclidean (Z.position q))))) 2≤_
  rw [pos q,R.symm_apply_apply]
  have ip:(R m) 2=inner ℝ m n:=by rw [←align,←R.inner_map_map,R.apply_symm_apply,inner_e3]
  change (R m) 2≤_
  rw [ip];linarith
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.any_exterior_material_ball_component_omitting_a_given_oriented_normal_cap_has_inverse_radius_curvature_at_its_seed
