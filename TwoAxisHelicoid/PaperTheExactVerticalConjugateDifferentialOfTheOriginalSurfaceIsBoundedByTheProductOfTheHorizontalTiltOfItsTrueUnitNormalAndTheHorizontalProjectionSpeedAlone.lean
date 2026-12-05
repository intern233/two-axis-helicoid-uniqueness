import TwoAxisHelicoid.PaperTwoGenuinePrimaryLeafSpiralsAroundASmallNonzeroFloorCircleAndTheirInitialConnectorHaveSimultaneousOriginalMaterialCopiesInOneFixedBufferedOffCoreEuclideanBallAndOneOriginalOpenDisk
import TwoAxisHelicoid.PaperTheTruePhysicalEndCompanionHasTheSameAmbientGeometricUnitNormalOnTheEntireOriginalSurface
import TwoAxisHelicoid.PaperOrientedTangentComplex
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology InnerProductSpace Complex Matrix
open scoped Topology RealInnerProductSpace ContDiff Matrix
/-- The scalar vertical area of two spatial vectors is bounded by the product of their horizontal lengths. Both vertical components cancel exactly. -/
theorem the_vertical_component_of_the_true_spatial_cross_product_is_bounded_by_the_product_of_the_two_horizontal_projected_lengths
    {n:E3}(un:‖n‖=1)(u v:E3):
    |inner ℝ n (cross3 u v)|≤‖concentrationPlaneProjection un u‖*‖concentrationPlaneProjection un v‖:=by
  let P:=concentrationPlaneProjection un
  let J:=concentrationPlaneInclusion un
  have expand(y:E3):y=J (P y)+inner ℝ n y • n:=by
    have pr:P y=P (J (P y)):=((concentrationPlaneProjection_properties un).1 _).symm
    have eq:=a_spatial_point_with_prescribed_projection_is_the_exact_normal_displacement_from_its_planar_foot un y (J (P y)) pr
    have h:inner ℝ n (J (P y))=0:=by rw [real_inner_comm];exact (normalReferencePlane_mem n _).mp ((normalReferencePlaneCoordinates un) _).property
    simpa only [h,sub_zero] using eq
  let a:=J (P u)
  let b:=J (P v)
  have triple(p q:E3)(s t:ℝ):inner ℝ n (cross3 (p+s • n) (q+t • n))=inner ℝ n (cross3 p q):=by
    rw [inner_eq_dot,inner_eq_dot]
    simp [cross3,cross_apply,dotProduct,Fin.sum_univ_three]
    ring
  have eq:inner ℝ n (cross3 u v)=inner ℝ n (cross3 a b):=by
    calc inner ℝ n (cross3 u v)=inner ℝ n (cross3 (a+inner ℝ n u • n) (b+inner ℝ n v • n)):=congrArg₂ (fun y z=>inner ℝ n (cross3 y z)) (expand u) (expand v)
         _=_:=triple _ _ _ _
  have normBound:‖cross3 a b‖≤‖a‖*‖b‖:=(sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp (by rw [cross3_norm_sq,mul_pow];linarith only [sq_nonneg (inner ℝ a b)])
  rw [eq]
  have cs:=abs_real_inner_le_norm n (cross3 a b)
  rw [un,one_mul] at cs
  exact (cs.trans normBound).trans_eq (congrArg₂ (·*·) ((concentrationPlaneProjection_properties un).2.2.2 _) ((concentrationPlaneProjection_properties un).2.2.2 _))

/-- On any differentiable real path of the true original surface outside the compact core, the vertical conjugate derivative is controlled by horizontal projection speed alone, with the sharper factor given by the true normal tilt. There is no bound on the vertical speed of the path. -/
theorem the_vertical_component_of_the_actual_original_end_conjugate_is_differentiable_along_every_regular_material_path_and_its_slope_is_controlled_by_horizontal_speed_times_true_normal_tilt
    (s:PaperSurface){K:Set s.carrier}{Y:s.carrier→Fin 3→ℝ}{N:E3→E3}
    (law:∀(q:ℂ→s.carrier)(w:ℂ),q w∉K→DifferentiableAt ℝ (s.position ∘ q) w→
      DifferentiableAt ℝ (Y ∘ q) w ∧ ∀v:ℂ,fderiv ℝ (Y ∘ q) w v= -(surfaceCartesianEquiv (N (coordinateToEuclidean (s.position (q w)))) ⨯₃ fderiv ℝ (s.position ∘ q) w v))
    {n:E3}(un:‖n‖=1)(a:ℝ)(p:ℝ→s.carrier){t:ℝ}(off:p t∉K)(dx:DifferentiableAt ℝ (s.position ∘ p) t):
    let P:=concentrationPlaneProjection un
    let X:=fun v:ℝ=>a • coordinateToEuclidean (s.position (p v))
    let F:=fun v:ℝ=>inner ℝ n (a • coordinateToEuclidean (Y (p v)))
    DifferentiableAt ℝ F t ∧ |deriv F t|≤‖P (N (coordinateToEuclidean (s.position (p t))))‖*‖deriv (P ∘ X) t‖:=by
  intro P X F
  let q:=p ∘ Complex.re
  let w:ℂ:=t
  have re:w.re=t:=rfl
  have d:(DifferentiableAt ℝ (s.position ∘ q) w):=by
    change DifferentiableAt ℝ ((s.position ∘ p) ∘ Complex.reCLM) w
    exact dx.comp w Complex.reCLM.differentiableAt
  obtain ⟨dy,conj⟩:=law q w off d
  have realInc:HasDerivAt ((↑):ℝ→ℂ) 1 t:=Complex.ofRealCLM.hasFDerivAt.hasDerivAt
  have incX:=d.hasFDerivAt.comp_hasDerivAt t realInc
  have incY:=dy.hasFDerivAt.comp_hasDerivAt t realInc
  let v:=a • coordinateToEuclidean (fderiv ℝ (s.position ∘ q) w 1)
  let m:=N (coordinateToEuclidean (s.position (p t)))
  have phys:HasDerivAt X v t:=(coordinateToEuclidean.hasFDerivAt.comp_hasDerivAt t incX).const_smul a
  have dP:HasDerivAt (P ∘ X) (P v) t:=P.hasFDerivAt.comp_hasDerivAt t phys
  let raw:=a • coordinateToEuclidean (fderiv ℝ (Y ∘ q) w 1)
  have hY:HasDerivAt (fun v:ℝ=>a • coordinateToEuclidean (Y (p v))) raw t:=(coordinateToEuclidean.hasFDerivAt.comp_hasDerivAt t incY).const_smul a
  have vF:HasDerivAt F (inner ℝ n raw) t:=(innerSL ℝ n).hasFDerivAt.comp_hasDerivAt t hY
  have id:raw= -(cross3 m v):=by
    dsimp only [raw,v]
    rw [conj 1,map_neg,smul_neg,cross3_smul_right]
    rfl
  refine ⟨vF.differentiableAt,?_⟩
  rw [vF.deriv,dP.deriv,id,inner_neg_right,abs_neg]
  exact the_vertical_component_of_the_true_spatial_cross_product_is_bounded_by_the_product_of_the_two_horizontal_projected_lengths un m v
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_vertical_component_of_the_true_spatial_cross_product_is_bounded_by_the_product_of_the_two_horizontal_projected_lengths
#print axioms TwoAxisHelicoid.Paper.the_vertical_component_of_the_actual_original_end_conjugate_is_differentiable_along_every_regular_material_path_and_its_slope_is_controlled_by_horizontal_speed_times_true_normal_tilt

