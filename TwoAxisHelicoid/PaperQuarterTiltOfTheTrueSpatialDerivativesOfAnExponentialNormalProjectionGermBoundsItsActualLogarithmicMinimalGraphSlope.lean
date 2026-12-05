import TwoAxisHelicoid.PaperThePhysicalHeightOfAnActualAnalyticMinimalSpatialParametrizationInExponentialNormalPlaneCoordinatesSatisfiesTheTrueLogarithmicMinimalGraphEquation
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff

theorem a_quarter_tilt_of_all_actual_spatial_derivatives_in_exponential_plane_coordinates_bounds_the_cartesian_slope_of_the_physical_height_by_one_half
    {m:E3}(unit:‖m‖=1){Y:ℂ→E3}{z:ℂ}(ay:AnalyticAt ℝ Y z)
    (proj:∀ᶠ t in 𝓝 z,concentrationPlaneProjection unit (Y t)=Complex.exp t)
    (tilt:∀v:ℂ,|inner ℝ (fderiv ℝ Y z v) m|≤‖fderiv ℝ Y z v‖/4):
    let h:=fun t=>inner ℝ (Y t) m
    fderiv ℝ h z 1 ^ 2 + fderiv ℝ h z I ^ 2 ≤ Real.exp (2*z.re)/4 := by
  intro h
  let P:=concentrationPlaneProjection unit
  let H:=innerSL ℝ m
  let D:=fderiv ℝ Y z
  have dy:=ay.differentiableAt.hasFDerivAt
  have peq:(P ∘ Y) =ᶠ[𝓝 z] Complex.exp:=proj
  have ep:P.comp D=sublinearSepExpDeriv z:=((P.hasFDerivAt.comp z dy).congr_of_eventuallyEq peq.symm).unique (sublinear_sep_exp_hasFDerivAt z)
  have derh:HasFDerivAt h (H.comp D) z:=(H.hasFDerivAt.comp z dy).congr_of_eventuallyEq (Filter.Eventually.of_forall fun v=>by
    change inner ℝ (Y v) m=inner ℝ m (Y v)
    exact real_inner_comm m (Y v))
  have decomp:=(the_signed_true_plane_frame_at_a_column_preserves_every_physical_distance_and_its_radian_fibers_are_exactly_the_colding_minicozzi_band_map unit (Or.inl (rfl:(1:ℝ)=1))).1
  have bound(v:ℂ)(nv:‖v‖=1): |fderiv ℝ h z v|≤Real.exp z.re/3:=by
    have tri:‖D v‖≤‖P (D v)‖+|inner ℝ (D v) m|:=by
      calc ‖D v‖=‖concentrationPlaneInclusion unit (P (D v))+inner ℝ (D v) m • m‖:=congrArg norm (decomp (D v)).symm
           _≤_ := (norm_add_le _ _).trans_eq (by rw [(concentrationPlaneProjection_properties unit).2.2.2,norm_smul,unit,mul_one,Real.norm_eq_abs])
    have pe:P (D v)=v*Complex.exp z:=(congrArg (fun L:ℂ→L[ℝ]ℂ=>L v) ep).trans (sublinear_sep_expDeriv_apply z v)
    rw [pe,norm_mul,nv,one_mul,Complex.norm_exp] at tri
    rw [derh.fderiv]
    change |inner ℝ m (D v)|≤_
    rw [real_inner_comm (D v) m]
    linarith only [tilt v,tri]
  have b₁:=abs_le.mp (bound 1 (norm_one))
  have b₂:=abs_le.mp (bound I Complex.norm_I)
  have sq₁:=sq_le_sq' b₁.1 b₁.2
  have sq₂:=sq_le_sq' b₂.1 b₂.2
  rw [two_mul,Real.exp_add]
  nlinarith only [sq₁,sq₂,sq_nonneg (Real.exp z.re)]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_quarter_tilt_of_all_actual_spatial_derivatives_in_exponential_plane_coordinates_bounds_the_cartesian_slope_of_the_physical_height_by_one_half
