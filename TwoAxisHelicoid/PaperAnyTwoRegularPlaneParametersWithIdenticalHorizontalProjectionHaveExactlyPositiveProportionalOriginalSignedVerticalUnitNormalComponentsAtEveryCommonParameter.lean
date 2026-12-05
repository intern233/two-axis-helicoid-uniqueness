import TwoAxisHelicoid.PaperEveryActualPrimaryLeafInsideASlabOfNonflatPositiveHeightsHasOneSmoothProperEmbeddedPlaneDomainStraighteningPreservingItsExactHorizontalProjectionAndAllOrderedFibers
import TwoAxisHelicoid.PaperRigidSpatialFramesTransportTheActualOrientedCrossProductAndMetric
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace Matrix
open scoped RealInnerProductSpace Topology ContDiff Matrix
/-- The oriented horizontal Jacobian is unchanged by altering the vertical component of either tangent. Thus straightening a slab preserves the sign of the *original* oriented unit normal at each material parameter without a chosen oriented ambient frame. -/
theorem preserving_the_horizontal_projection_of_a_regular_plane_parameter_multiplies_its_actual_signed_vertical_unit_normal_component_by_a_strictly_positive_number
    {n:E3}(un:‖n‖=1)(Y Z:ℂ→Fin 3→ℝ){p:ℂ}
    (yd:DifferentiableAt ℝ Y p)(zd:DifferentiableAt ℝ Z p)(yi:Injective (fderiv ℝ Y p))(zi:Injective (fderiv ℝ Z p))
    (proj:∀w,concentrationPlaneProjection un (coordinateToEuclidean (Y w))=concentrationPlaneProjection un (coordinateToEuclidean (Z w))):
    ∃c>0,inner ℝ n (euclideanUnitChartNormal Y p)=c*inner ℝ n (euclideanUnitChartNormal Z p):=by
  let P:=concentrationPlaneProjection un
  let A:=fderiv ℝ Y p
  let B:=fderiv ℝ Z p
  let m:=surfaceCartesianEquiv n
  have eq:(P ∘ coordinateToEuclidean) ∘ Y=(P ∘ coordinateToEuclidean) ∘ Z:=funext proj
  have dY:HasFDerivAt ((P ∘ coordinateToEuclidean) ∘ Y) (P.comp (coordinateToEuclidean.comp A)) p:=P.hasFDerivAt.comp p (coordinateToEuclidean.hasFDerivAt.comp p yd.hasFDerivAt)
  have dZ:HasFDerivAt ((P ∘ coordinateToEuclidean) ∘ Z) (P.comp (coordinateToEuclidean.comp B)) p:=P.hasFDerivAt.comp p (coordinateToEuclidean.hasFDerivAt.comp p zd.hasFDerivAt)
  have D:P.comp (coordinateToEuclidean.comp A)=P.comp (coordinateToEuclidean.comp B):=(eq ▸ dY).unique dZ
  have line(v:ℂ):∃s:ℝ,A v=B v+s • m:=by
    have image:P (coordinateToEuclidean (A v))=P (coordinateToEuclidean (B v)):=congrArg (fun f:ℂ→L[ℝ]ℂ=>f v) D
    obtain e:=a_spatial_point_with_prescribed_projection_is_the_exact_normal_displacement_from_its_planar_foot un (coordinateToEuclidean (A v)) (coordinateToEuclidean (B v)) image
    refine ⟨inner ℝ n (coordinateToEuclidean (A v))-inner ℝ n (coordinateToEuclidean (B v)),?_⟩
    apply surfaceCartesianEquiv.symm.injective
    change coordinateToEuclidean (A v)=coordinateToEuclidean (B v+_ • m)
    rw [map_add,map_smul]
    exact e
  obtain ⟨a,ea⟩:=line 1
  obtain ⟨b,eb⟩:=line I
  have triple:inner ℝ n (coordinateToEuclidean (surfaceTangentCross Y p))=inner ℝ n (coordinateToEuclidean (surfaceTangentCross Z p)):=by
    rw [inner_eq_dot,inner_eq_dot]
    change m ⬝ᵥ ((A 1) ⨯₃ (A I))=m ⬝ᵥ ((B 1) ⨯₃ (B I))
    rw [ea,eb]
    simp [cross_apply,dotProduct,Fin.sum_univ_three]
    ring
  let u:=coordinateToEuclidean (surfaceTangentCross Y p)
  let v:=coordinateToEuclidean (surfaceTangentCross Z p)
  have nzU:0<‖u‖:=by
    by_contra! fail
    have z:u=0:=norm_le_zero_iff.mp fail
    have one:=euclideanUnitChartNormal_unit yi
    change ‖‖u‖⁻¹ • u‖=1 at one
    simp [z] at one
  have nzV:0<‖v‖:=by
    by_contra! fail
    have z:v=0:=norm_le_zero_iff.mp fail
    have one:=euclideanUnitChartNormal_unit zi
    change ‖‖v‖⁻¹ • v‖=1 at one
    simp [z] at one
  refine ⟨‖v‖/‖u‖,div_pos nzV nzU,?_⟩
  change inner ℝ n (‖u‖⁻¹ • u)=_ * inner ℝ n (‖v‖⁻¹ • v)
  rw [real_inner_smul_right,real_inner_smul_right,show inner ℝ n u=inner ℝ n v from triple]
  field_simp

/-- A projectively regular physical parameter is transverse to the vertical line. -/
theorem the_actual_continuously_oriented_unit_normal_of_a_regular_physical_parameter_has_nonzero_vertical_component_at_every_projectively_regular_point
    {n:E3}(un:‖n‖=1)(Y:ℂ→Fin 3→ℝ){p:ℂ}(yd:DifferentiableAt ℝ Y p)(yi:Injective (fderiv ℝ Y p))
    (tr:Injective (fderiv ℝ (concentrationPlaneProjection un ∘ (coordinateToEuclidean ∘ Y)) p)):
    inner ℝ n (euclideanUnitChartNormal Y p)≠0:=by
  intro zero
  let e:=OpenPartialHomeomorph.refl ℂ
  have t:n∈chartEuclideanTangent Y e p:=(chartEuclideanTangent_iff_unitNormal (F:=Y) (e:=e) (z:=p) yi n).mpr zero
  obtain ⟨v,hv⟩:=t
  change coordinateToEuclidean (fderiv ℝ Y p v)=n at hv
  let P:=concentrationPlaneProjection un
  have f:fderiv ℝ (P ∘ (coordinateToEuclidean ∘ Y)) p=P.comp (coordinateToEuclidean.comp (fderiv ℝ Y p)):=(P.hasFDerivAt.comp _ (coordinateToEuclidean.hasFDerivAt.comp _ yd.hasFDerivAt)).fderiv
  have null:fderiv ℝ (P ∘ (coordinateToEuclidean ∘ Y)) p v=fderiv ℝ (P ∘ (coordinateToEuclidean ∘ Y)) p 0:=by
    rw [map_zero,f];change P (coordinateToEuclidean (fderiv ℝ Y p v))=0
    exact (congrArg P hv).trans (concentrationPlaneProjection_properties un).2.1
  have vz:=tr null
  have nz:n≠0:=fun h=>by rw [h,norm_zero] at un;norm_num at un
  exact nz (by simpa only [vz,map_zero] using hv.symm)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.preserving_the_horizontal_projection_of_a_regular_plane_parameter_multiplies_its_actual_signed_vertical_unit_normal_component_by_a_strictly_positive_number
#print axioms TwoAxisHelicoid.Paper.the_actual_continuously_oriented_unit_normal_of_a_regular_physical_parameter_has_nonzero_vertical_component_at_every_projectively_regular_point

