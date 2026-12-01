import TwoAxisHelicoid.MinimalChartCurvatureScale

namespace TwoAxisHelicoid
open Complex Set Filter Topology
open scoped Topology ContDiff

/-- The physical curvature identity on an arbitrary open parameter
domain, with no global manifold or global regularity assumptions. -/
theorem local_minimal_normal_derivative_length {X : ℂ → Fin 3 → ℝ} {U : Set ℂ}
    (openU : IsOpen U)
    (regular : ∀ z∈U, ContDiffAt ℝ ∞ X z ∧ Function.Injective (fderiv ℝ X z))
    {z : ℂ} (inside : z∈U) (minimal : coordinateMeanCurvature X z=0) (v : ℂ) :
    ‖fderiv ℝ (euclideanUnitChartNormal X) z v‖=
      chartCurvatureScale X z*‖coordinateToEuclidean (fderiv ℝ X z v)‖ := by
  let e := OpenPartialHomeomorph.ofSet U openU
  have re : RegularImmersionChart X e := regular
  exact regular_minimal_chart_normal_derivative_length re inside minimal v

/-- A regular change of parameters preserves the exact normal-derivative
length, also when it reverses the orientation. -/
theorem chart_normal_derivative_length_of_change {X Y : ℂ → Fin 3 → ℝ}
    {k : ℂ → ℂ} {z : ℂ}
    (germ : X=ᶠ[𝓝 z] Y ∘ k) (sk : ContDiffAt ℝ 2 k z)
    (rx : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ 2 X w ∧ Function.Injective (fderiv ℝ X w))
    (ry : ∀ᶠ w in 𝓝 (k z), ContDiffAt ℝ 2 Y w ∧ Function.Injective (fderiv ℝ Y w))
    (v : ℂ) :
    ‖fderiv ℝ (euclideanUnitChartNormal X) z v‖=
      ‖fderiv ℝ (euclideanUnitChartNormal Y) (k z) (fderiv ℝ k z v)‖ := by
  let m := euclideanUnitChartNormal Y ∘ k
  let n := euclideanUnitChartNormal X
  have rX := rx.self_of_nhds
  have rY := ry.self_of_nhds
  have dm := (euclideanUnitChartNormal_contDiffAt rY.1 rY.2).differentiableAt one_ne_zero
  have dk := sk.differentiableAt two_ne_zero
  have diff := dm.hasFDerivAt.comp z dk.hasFDerivAt
  have nonzero : m z≠0 := by
    intro h
    have one : ‖m z‖=1 := euclideanUnitChartNormal_unit rY.2
    simp [h] at one
  have choice : ∀ᶠ w in 𝓝 z, n w=m w ∨ n w= -m w := by
    filter_upwards [eventually_eventually_nhds.mpr germ,rx,sk.continuousAt.tendsto.eventually ry,
      sk.eventually (by norm_num)] with w equal hx hy hk
    have cross := surfaceTangentCross_coordinate_change equal (hy.1.differentiableAt two_ne_zero)
      (hk.differentiableAt two_ne_zero)
    have nz : planeRealJacobian (fderiv ℝ k w)≠0 := by
      intro e
      rw [e,zero_smul] at cross
      exact surfaceTangentCross_ne_zero_of_injective hx.2 cross
    let a := planeRealJacobian (fderiv ℝ k w)
    let c := coordinateToEuclidean (surfaceTangentCross Y (k w))
    change (‖coordinateToEuclidean (surfaceTangentCross X w)‖⁻¹ •
      coordinateToEuclidean (surfaceTangentCross X w)=_ ∨
      ‖coordinateToEuclidean (surfaceTangentCross X w)‖⁻¹ •
      coordinateToEuclidean (surfaceTangentCross X w)=_)
    rw [cross,map_smul]
    have normalized (b : ℝ) (bp : 0<b) : ‖b • c‖⁻¹ • (b • c)=‖c‖⁻¹ • c := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos bp,mul_inv_rev,smul_smul,
        mul_assoc,inv_mul_cancel₀ bp.ne',mul_one]
    rcases lt_or_gt_of_ne nz with neg|pos
    · right
      have flip : a • c= -((-a) • c) := by simp
      change ‖a • c‖⁻¹ • (a • c)= -(‖c‖⁻¹ • c)
      rw [flip,norm_neg,smul_neg,normalized _ (neg_pos.mpr neg)]
    · left
      exact normalized a pos
  have sn := (euclideanUnitChartNormal_contDiffAt rX.1 rX.2).continuousAt
  rcases continuous_sign_choice_germ sn diff.continuousAt nonzero choice with pos|neg
  · rw [pos.fderiv_eq,diff.fderiv]
    rfl
  · rw [neg.fderiv_eq]
    change ‖fderiv ℝ (-(euclideanUnitChartNormal Y ∘ k)) z v‖=_
    rw [diff.neg.fderiv]
    exact norm_neg _

/-- Curvature computed from first and second fundamental forms is
preserved by a local regular reparametrization of a minimal immersion. -/
theorem local_minimal_curvature_scale_of_change {X Y : ℂ → Fin 3 → ℝ}
    {k : ℂ → ℂ} {z : ℂ} {U V : Set ℂ} (openU : IsOpen U) (openV : IsOpen V)
    (rx : ∀ w∈U, ContDiffAt ℝ ∞ X w ∧ Function.Injective (fderiv ℝ X w))
    (ry : ∀ w∈V, ContDiffAt ℝ ∞ Y w ∧ Function.Injective (fderiv ℝ Y w))
    (inside : z∈U) (target : k z∈V)
    (mx : coordinateMeanCurvature X z=0) (my : coordinateMeanCurvature Y (k z)=0)
    (germ : X=ᶠ[𝓝 z] Y ∘ k) (sk : ContDiffAt ℝ 2 k z) :
    chartCurvatureScale X z=chartCurvatureScale Y (k z) := by
  have normal := chart_normal_derivative_length_of_change germ sk
    (by filter_upwards [openU.mem_nhds inside] with w hw; exact ⟨(rx w hw).1.of_le (by norm_num),(rx w hw).2⟩)
    (by filter_upwards [openV.mem_nhds target] with w hw; exact ⟨(ry w hw).1.of_le (by norm_num),(ry w hw).2⟩) 1
  rw [local_minimal_normal_derivative_length openU rx inside mx,
    local_minimal_normal_derivative_length openV ry target my] at normal
  have differential := (((ry _ target).1.differentiableAt (by simp)).hasFDerivAt.comp z
    (sk.differentiableAt two_ne_zero).hasFDerivAt).congr_of_eventuallyEq germ
  have tangent : fderiv ℝ X z 1=fderiv ℝ Y (k z) (fderiv ℝ k z 1) :=
    congrArg (fun D : ℂ →L[ℝ] (Fin 3 → ℝ) => D 1) differential.fderiv
  rw [←tangent] at normal
  have nonzero : ‖coordinateToEuclidean (fderiv ℝ X z 1)‖≠0 := by
    intro zero
    have h := surfaceCartesianEquiv.symm.injective (norm_eq_zero.mp zero)
    have one := (rx z inside).2 (h.trans (map_zero _).symm)
    exact one_ne_zero one
  exact mul_right_cancel₀ nonzero normal

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.local_minimal_normal_derivative_length
#print axioms TwoAxisHelicoid.chart_normal_derivative_length_of_change
#print axioms TwoAxisHelicoid.local_minimal_curvature_scale_of_change
