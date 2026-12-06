import TwoAxisHelicoid.PaperEveryFarOriginalMarkInAThinFixedEquatorialConeHasAGenuinePathOnItsOwnPhysicalCylinderToHeightZeroWhoseOrientedNormalStaysInItsPrescribedPolarCap
import TwoAxisHelicoid.PaperWheneverTheTrueVerticalHeightOnAConformallyFilledUnmarkedOriginalSurfaceHasAPoleItsAbsoluteHeightGrowsAtLeastLinearlyAtEveryMaterialPointInEachClosedStrictGaussNormBand
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology RealInnerProductSpace

/-- A meromorphic vertical height of the physical end fixes the limiting
unoriented plane to be horizontal. Paths to zero height can therefore be
measured with the original Cartesian height and projection. -/
theorem every_genuine_meromorphic_vertical_height_on_an_unmarked_original_surface_has_actual_far_horizontal_cylinder_paths_to_zero_height_in_every_prescribed_cone
    {M:Set E3}(raw:IsEmbeddedMinimalPuncturedTorus M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    (E:PuncturedComplexEnd M)(W:ℂ→ℂ)(mer:MeromorphicAt W 0)(neg:meromorphicOrderAt W 0<0)
    (measure:∀ᶠ z in 𝓝[≠](0:ℂ),(W z).re=(E.coord.symm z:E3) 2) :
    ∃P:M→ℂ,Continuous P ∧ (∀p:M,‖P p‖≤‖(p:E3)‖ ∧ ‖P p‖^2=((p:E3) 0)^2+((p:E3) 1)^2) ∧
      ∀ε>0,∃A:ℝ,∃η>0,∀p:M,A<‖P p‖→|(p:E3) 2|≤η*‖P p‖→
       ∃q:M,(q:E3) 2=0 ∧ JoinedIn {v:M|‖P v‖=‖P p‖ ∧ |(v:E3) 2|<ε*‖P p‖} p q:=by
  obtain ⟨s,rfl⟩:=raw
  obtain ⟨u,pick⟩:=the_unmarked_original_has_a_single_choice_of_unoriented_plane_direction_at_each_scale_whose_physical_disks_are_sampled_to_all_orders_of_accuracy s normal
  obtain ⟨m,mu,_,fixed⟩:=every_geometrically_sampled_central_plane_choice_on_an_unmarked_original_surface_has_a_fixed_unoriented_limit_and_physically_samples_this_plane_at_all_scales s normal pick
  have parallel:=for_every_all_scale_sampled_normal_in_any_chosen_actual_gauss_field_every_meromorphic_height_primitive_on_an_unmarked_original_surface_has_parallel_physical_direction s normal mu fixed E e3 W mer neg (measure.mono fun z eq=>eq.trans (inner_e3 _).symm)
  have un:‖e3‖=1:=by apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp; rw [e3,norm_coord_sq];norm_num
  have absone:|inner ℝ e3 m|=1:=by
    have k:=congrArg norm parallel
    rw [norm_smul,mu,mul_one,Real.norm_eq_abs,un] at k
    exact k.symm
  have fixed3:originalPlaneNormalLimitAtAllScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) e3:=by
    rcases le_or_gt 0 (inner ℝ e3 m) with h|h
    · rw [abs_of_nonneg h] at absone
      rw [absone,one_smul] at parallel
      exact parallel.symm ▸ fixed
    · rw [abs_of_neg h] at absone
      have eq:inner ℝ e3 m=(-1:ℝ):=by linarith
      rw [eq,neg_one_smul] at parallel
      exact parallel.symm ▸ reversing_the_orientation_of_a_fixed_original_plane_preserves_every_actual_normal_and_material_sampling_limit fixed
  let P:=fun q:s.image=>concentrationPlaneProjection un (q:E3)
  let j:s.carrier≃ₜs.image:=(surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding).isEmbedding.toHomeomorph
  have jp(q:s.carrier):(j q:E3)=coordinateToEuclidean (s.position q):=rfl
  refine ⟨P,(concentrationPlaneProjection un).continuous.comp continuous_subtype_val,?_,?_⟩
  · intro q
    let v: E3:=q
    refine ⟨(concentrationPlaneProjection_properties un).2.2.1 v,?_⟩
    have ident:concentrationPlaneInclusion un (P q)=v-inner ℝ v e3 • e3:=by
      change (((normalReferencePlaneCoordinates un) ((normalReferencePlaneCoordinates un).symm
        ((normalReferencePlane e3).orthogonalProjectionOnto v)):normalReferencePlane e3):E3)=_
      rw [LinearIsometryEquiv.apply_symm_apply,normalReferencePlane_projection un,fixedNormalProjection_apply];rfl
    rw [←(concentrationPlaneProjection_properties un).2.2.2 (P q),ident,norm_sub_sq_real,norm_smul,un,mul_one,Real.norm_eq_abs,sq_abs,real_inner_smul_right,inner_e3]
    have ns : ‖v‖^2=v 0^2+v 1^2+v 2^2 := norm_coord_sq (WithLp.ofLp v)
    rw [ns]
    change _=(v 0)^2+(v 1)^2
    ring
  · intro ε ep
    obtain ⟨R,_,η,et,actual⟩:=every_distant_low_original_mark_reaches_height_zero_on_its_own_projection_cylinder_inside_an_arbitrarily_thin_height_cone_with_the_same_measured_oriented_normal_polar_cap_throughout s normal un fixed3 ep (show 0<(1:ℝ) by norm_num)
    refine ⟨R,η,et,?_⟩
    intro p far low
    let x:=j.symm p
    have jx:j x=p:=j.apply_symm_apply _
    have co:coordinateToEuclidean (s.position x)=(p:E3):=by rw [←jp,jx]
    obtain ⟨q,zero,γ,track⟩:=actual x (by simpa only [Function.comp_apply,co] using far.le)
      (by simpa only [Function.comp_apply,co,inner_e3] using low)
    refine ⟨j q,by simpa only [jp,Function.comp_apply,inner_e3] using zero,?_⟩
    rw [←jx]
    refine ⟨γ.map j.continuous,?_⟩
    intro t
    have g:=track t
    change ‖P (j (γ t))‖=‖P (j x)‖ ∧ |(j (γ t):E3) 2|<ε*‖P (j x)‖
    exact ⟨g.1,by simpa only [P,jp,Function.comp_apply,inner_e3] using g.2.1⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_genuine_meromorphic_vertical_height_on_an_unmarked_original_surface_has_actual_far_horizontal_cylinder_paths_to_zero_height_in_every_prescribed_cone
