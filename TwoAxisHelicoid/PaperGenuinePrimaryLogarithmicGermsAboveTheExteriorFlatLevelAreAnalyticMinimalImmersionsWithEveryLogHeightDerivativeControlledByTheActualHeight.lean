import TwoAxisHelicoid.PaperEveryGenuinePositivePrimaryGapLeafHasTwoJointPhysicalGraphsOnOneWholeSignedLogarithmicQuadrantWithStrictOneTurnInterleavingAndSquareRootHeightGrowth
import TwoAxisHelicoid.PaperAnyContinuousLiftToTheSameTruePrimaryLeafOfARealAnalyticTransverseProjectionParametrizationIsItselfAnalyticMinimalAndDifferentiatesIntoTheActualTangentPlane
set_option maxHeartbeats 1000000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff
theorem every_exterior_shallow_logarithmic_section_of_an_actual_nonflat_primary_leaf_is_an_analytic_minimal_immersion_with_logarithmic_height_gradient_bounded_by_its_true_height
    {s:PaperSurface}{o:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s o a){n:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν):
    let P:=concentrationPlaneProjection flat.1
    let H:=innerSL ℝ n
    ∃B>0,∃d>0,∃K>0,∀x∈D.L\D.P,¬IsFlatBlowdownPlane D.atlas n (H x) →
      ∀Y:C(ℂ,E3),(∀z,Y z∈D.atlas.leaf x) → ∀(b:ℂ),b≠0 → ∀z:ℂ,B<‖Y z‖ →
      H (Y z)∈Ioo (0:ℝ) (d*‖Y z‖) → (∀ᶠ t in 𝓝 z,P (Y t)=Complex.exp t*b) →
      AnalyticAt ℝ (Y:ℂ→E3) z ∧ coordinateMeanCurvature (surfaceCartesianEquiv ∘ Y) z=0 ∧ Injective (fderiv ℝ (Y:ℂ→E3) z) ∧
      ∀v:ℂ,|fderiv ℝ (H ∘ Y) z v|≤K*H (Y z)*‖v‖ := by
  intro P H
  have pn:∀v,‖P v‖≤‖v‖:=(concentrationPlaneProjection_properties flat.1).2.2.1
  have act(v:E3):H v=inner ℝ v n:=real_inner_comm v n
  have dec:=(the_signed_true_plane_frame_at_a_column_preserves_every_physical_distance_and_its_radian_fibers_are_exactly_the_colding_minicozzi_band_map flat.1 (Or.inl (rfl:(1:ℝ)=1))).1
  have split(v:E3):‖v‖≤‖P v‖+|H v|:=by
    calc ‖v‖=‖concentrationPlaneInclusion flat.1 (P v)+inner ℝ v n • n‖:=congrArg norm (dec v).symm
         _≤_ := (norm_add_le _ _).trans_eq (by rw [(concentrationPlaneProjection_properties flat.1).2.2.2,norm_smul,flat.1,mul_one,Real.norm_eq_abs,act])
  obtain ⟨m,B,η,K,fm,bp,ep,kp,tilt⟩:=the_tangent_tilt_of_every_far_equatorial_leaf_of_an_arbitrary_original_blowdown_is_controlled_by_its_relative_distance_from_every_parallel_flat_level s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside
  have parallel:=flat_blowdown_planes_parallel paper_unconditional_one_sided_disk_estimate s a D.marks.shrinks D.finer D.atlas D.singular D.regular D.hits D.outside fm flat
  have eq(v:E3):|inner ℝ v m|=|H v|:=by
    rw [act]
    rcases parallel with rfl|ng
    · rfl
    · rw [ng,inner_neg_right,abs_neg]
  refine ⟨B,bp,min η ((1/4)/K),lt_min ep (div_pos (by norm_num) kp),2*K,mul_pos (by norm_num) kp,?_⟩
  intro x xr nf Y member b bn z far hy proj
  have xp:=bp.trans far
  have eqtilt(v)(vt:v∈D.atlas.tangentPlane (Y z)):‖Y z‖*|H (coordinateToEuclidean v)|≤K*H (Y z)*‖coordinateToEuclidean v‖:=by
    have ez:=tilt (Y z) (D.atlas.leaf_subset_regular xr (member z)) far (by rw [eq,abs_of_pos hy.1];exact hy.2.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) xp.le)) 0 fm v vt
    rwa [sub_zero,eq,eq,abs_of_pos hy.1] at ez
  have mult:K*H (Y z)≤(1/4)*‖Y z‖:=calc
    _ ≤ K*(((1/4)/K)*‖Y z‖) :=mul_le_mul_of_nonneg_left (hy.2.le.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) xp.le)) kp.le
    _ = _ := by field_simp
  have kernel(v)(vt:v∈D.atlas.tangentPlane (Y z))(kill:P (coordinateToEuclidean v)=0):v=0:=by
    let u:=coordinateToEuclidean v
    have lo:‖u‖≤|H u|:=by simpa only [show P u=0 from kill,norm_zero,zero_add] using split u
    have bound:‖Y z‖*‖u‖≤(1/4*‖Y z‖)*‖u‖:=(mul_le_mul_of_nonneg_left lo xp.le).trans ((eqtilt v vt).trans (mul_le_mul_of_nonneg_right mult (norm_nonneg _)))
    have ze:‖u‖=0:=by
      by_contra ne
      have un:=lt_of_le_of_ne (norm_nonneg u) (Ne.symm ne)
      nlinarith only [bound,mul_pos xp un]
    simpa only [u,surfaceCartesian_toEuclidean,map_zero] using congrArg surfaceCartesianEquiv (norm_eq_zero.mp ze)
  obtain ⟨nc,nu,no⟩:=original_geometric_normal_in_physical_chart s rfl normal
  let N:=fun q:s.carrier=>ν (coordinateToEuclidean (s.position q))
  obtain ⟨single,_,_⟩:=every_point_at_a_nonflat_height_of_an_actual_blowdown_lies_in_a_single_topological_plane_with_nonclosed_physical_image s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside N nc nu no flat xr (act x ▸ nf)
  let _:=D.atlas.intrinsicLeafTopology xr
  let Z:ℂ→IntrinsicBlowdownLeaf D.atlas x:=fun t=>⟨Y t,member t⟩
  have emb:=D.atlas.single_leaf_position_isEmbedding D.finer xr (fun q rq=>D.regular q rq.2) D.hits N nc nu no single
  have cZ:Continuous Z:=emb.continuous_iff.mpr Y.continuous
  obtain ⟨ay,my,tangent⟩:=D.atlas.a_continuous_primary_leaf_lift_of_an_analytic_projected_germ_is_an_actual_analytic_minimal_parametrization_with_all_derivatives_in_its_true_tangent_plane xr P Z cZ.continuousAt (fun t=>Complex.exp t*b) ((analyticAt_cexp.restrictScalars (𝕜:=ℝ)).mul analyticAt_const) proj kernel
  let F:=fderiv ℝ (Y:ℂ→E3) z
  have ez:= (sublinear_sep_exp_hasFDerivAt z).const_smul b
  have peq:(P ∘ Y) =ᶠ[𝓝 z] (fun t=>b • Complex.exp t):=by
    filter_upwards [proj] with t ht
    exact ht.trans (mul_comm _ _)
  have dP:P.comp F=b • sublinearSepExpDeriv z:=((P.hasFDerivAt.comp z ay.differentiableAt.hasFDerivAt).congr_of_eventuallyEq peq.symm).unique ez
  have pd(v:ℂ):P (F v)=b*(v*Complex.exp z):=by
    have cp:=congrArg (fun f:ℂ→L[ℝ]ℂ=>f v) dP
    change P (F v)=b*(sublinearSepExpDeriv z v) at cp
    rwa [sublinear_sep_expDeriv_apply] at cp
  have phys(v:ℂ):‖P (F v)‖=‖P (Y z)‖*‖v‖:=by
    rw [pd,proj.self_of_nhds,norm_mul,norm_mul,norm_mul];ring
  refine ⟨ay,my,?_,?_⟩
  · intro v w equal
    have p:=congrArg P equal
    change P (F v)=P (F w) at p
    rw [pd,pd] at p
    exact mul_right_cancel₀ (Complex.exp_ne_zero z) (mul_left_cancel₀ bn p)
  · intro v
    have vt:=eqtilt _ (tangent v)
    simp only [surfaceEuclidean_toCartesian] at vt
    have bound:=log_sheet_physical_height_direction_bound P H pn split kp.le hy.1 (norm_pos_iff.mp xp) (by linarith only [mult,xp]) vt (phys v)
    have dh: fderiv ℝ (H ∘ Y) z=H.comp F:=(H.hasFDerivAt.comp z ay.differentiableAt.hasFDerivAt).fderiv
    rw [dh]
    exact bound
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_exterior_shallow_logarithmic_section_of_an_actual_nonflat_primary_leaf_is_an_analytic_minimal_immersion_with_logarithmic_height_gradient_bounded_by_its_true_height
