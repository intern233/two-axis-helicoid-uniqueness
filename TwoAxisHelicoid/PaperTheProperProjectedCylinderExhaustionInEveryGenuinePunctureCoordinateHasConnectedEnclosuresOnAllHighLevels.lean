import TwoAxisHelicoid.PaperEveryHighProperPunctureLevelCarriesASmallConnectedEnclosingContinuumOnItsExactLevel
import TwoAxisHelicoid.PaperPhysicalPlanarDiskFamily
import TwoAxisHelicoid.ComplexEndOnePointCharts
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace
/-- The cylindrical exhaustion has the projection radius as its side and
the two planes of height half its radius as its lids. -/
def originalProjectionCylinderRadius {n:E3}(u:‖n‖=1)(x:E3):ℝ:=
  max ‖concentrationPlaneProjection u x‖ (2*|inner ℝ x n|)
theorem original_projection_cylinder_radius_bounds {n:E3}(u:‖n‖=1):
    Continuous (originalProjectionCylinderRadius u) ∧
    (∀x,‖x‖≤2*originalProjectionCylinderRadius u x ∧ originalProjectionCylinderRadius u x≤2*‖x‖) ∧
    ∀a:ℝ,0<a→∀x,originalProjectionCylinderRadius u (a • x)=a*originalProjectionCylinderRadius u x:=by
  let P:=concentrationPlaneProjection u
  let J:=concentrationPlaneInclusion u
  let h:=fun x:E3=>inner ℝ x n
  have ch:Continuous h:=continuous_id.inner continuous_const
  refine ⟨P.continuous.norm.max (continuous_const.mul ch.abs),?_,?_⟩
  · intro x
    have eq:J (P x)=x-h x • n:=by
      change (((normalReferencePlaneCoordinates u) ((normalReferencePlaneCoordinates u).symm
        ((normalReferencePlane n).orthogonalProjectionOnto x)):normalReferencePlane n):E3)=_
      rw [LinearIsometryEquiv.apply_symm_apply,normalReferencePlane_projection u,fixedNormalProjection_apply];rfl
    have len:‖x‖≤‖P x‖+|h x|:=by
      calc ‖x‖=‖J (P x)+h x • n‖:=by rw [eq,sub_add_cancel]
           _ ≤ ‖J (P x)‖+‖h x • n‖:=norm_add_le _ _
           _ = _:=by rw [norm_smul,Real.norm_eq_abs,u,mul_one,(concentrationPlaneProjection_properties u).2.2.2]
    have l:‖P x‖≤originalProjectionCylinderRadius u x:=le_max_left _ _
    have r:2*|h x|≤originalProjectionCylinderRadius u x:=le_max_right _ _
    have hnorm:|h x|≤‖x‖:=by simpa only [h,u,mul_one] using abs_real_inner_le_norm x n
    exact ⟨by linarith [abs_nonneg (h x)],max_le (by linarith [(concentrationPlaneProjection_properties u).2.2.1 x,norm_nonneg x]) (by linarith)⟩
  · intro a ap x
    simp only [originalProjectionCylinderRadius,map_smul,norm_smul,Real.norm_of_nonneg ap.le,real_inner_smul_left,abs_mul,abs_of_pos ap,mul_max_of_nonneg _ _ ap.le]
    congr 1;ring

/-- Every sufficiently high level of the true cylinder exhaustion of the
original surface contains one compact connected material set separating
the puncture, inside any prescribed subdisk of its given coordinate. -/
theorem every_high_original_projection_cylinder_has_a_connected_enclosing_set_in_the_given_puncture_coordinate
    (s:PaperSurface){M:Type*}[TopologicalSpace M](j:s.carrier≃ₜM)(E:PuncturedComplexEnd M)
    {n:E3}(u:‖n‖=1){δ:ℝ}(dp:0<δ):
    ∃b:ℝ,∀t>b,∃D B:Set ℂ,IsOpen D ∧ 0∈D ∧ closure D⊆ball 0 δ ∧ IsCompact B ∧ IsConnected B ∧
      frontier D⊆B ∧ ∀z∈B,z∈E.coord.target ∧ ‖z‖<δ ∧
        originalProjectionCylinderRadius u (coordinateToEuclidean (s.position (j.symm (E.coord.symm z))))=t:=by
  let X:=coordinateToEuclidean ∘ s.position
  let Y:=X ∘ j.symm
  have emb:IsClosedEmbedding X:=surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  have proper:IsProperMap Y:=emb.isProperMap.comp j.symm.isProperMap
  let f:=originalProjectionCylinderRadius u ∘ Y ∘ E.coord.symm
  obtain ⟨cg,bound,_⟩:=original_projection_cylinder_radius_bounds u
  have plane:{z:ℂ|z≠0 ∧ ‖z‖<E.radius}=E.coord.target:=by
    rw [E.target_eq];ext z;change (z≠0 ∧ ‖z‖<E.radius)↔z∈ball 0 E.radius ∧ z∉{0}
    simp only [mem_ball_zero_iff,mem_singleton_iff];exact and_comm
  have cf:ContinuousOn f {z:ℂ|z≠0 ∧ ‖z‖<E.radius}:=by
    rw [plane]
    exact (cg.comp proper.continuous).comp_continuousOn E.coord.symm.continuousOn
  have cy:Tendsto (fun z:ℂ=>‖Y (E.coord.symm z)‖) (𝓝[≠] 0) atTop:=
    tendsto_norm_cocompact_atTop.comp (((isProperMap_iff_tendsto_cocompact.mp proper).2).comp E.from_zero)
  have esc:Tendsto f (𝓝[≠] 0) atTop:=by
    apply Filter.tendsto_atTop.mpr
    intro t
    filter_upwards [cy.eventually (eventually_ge_atTop (2*t))] with z high
    change t≤originalProjectionCylinderRadius u (Y (E.coord.symm z))
    linarith only [high,(bound (Y (E.coord.symm z))).1]
  obtain ⟨b,levels⟩:=every_high_level_of_a_continuous_puncture_exhaustion_has_a_connected_small_enclosing_continuum E.radius_pos f cf esc dp
  refine ⟨b,fun t big=>?_⟩
  obtain ⟨D,B,op,owns,bd,kb,connected,edge,actual⟩:=levels t big
  refine ⟨D,B,op,owns,bd,kb,connected,edge,?_⟩
  intro z zb
  obtain ⟨neq,small,value⟩:=actual z zb
  exact ⟨E.mem_target_of_ball_ne (mem_ball_zero_iff.mpr (small.trans_le (min_le_right _ _))) neq,small.trans_le (min_le_left _ _),value⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.original_projection_cylinder_radius_bounds
#print axioms TwoAxisHelicoid.Paper.every_high_original_projection_cylinder_has_a_connected_enclosing_set_in_the_given_puncture_coordinate
