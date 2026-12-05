import TwoAxisHelicoid.PaperSmoothSpatialTestLaplacian
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology
open scoped ContDiff
/-- A compact smooth spatial potential and its Hessian are bounded globally;
the same constant controls the negative trace on every conformal tangent pair. -/
theorem compact_spatial_test_bounded_with_lower_hessian
    (ψ:E3→ℝ) (sm:ContDiff ℝ ∞ ψ) (cp:HasCompactSupport ψ):
    ∃b>0,∃C>0,(∀y:E3,|ψ y|≤b) ∧ ∀y v w:E3,‖v‖=‖w‖→
      -(C*‖v‖^2)≤fderiv ℝ (fderiv ℝ ψ) y v v+fderiv ℝ (fderiv ℝ ψ) y w w:=by
  obtain ⟨b,bp,bound⟩:=(cp.isCompact_range sm.continuous).isBounded.exists_pos_norm_le
  let H:E3→(E3→L[ℝ]E3→L[ℝ]ℝ):=fderiv ℝ (fderiv ℝ ψ)
  have sh:Continuous H:=((sm.fderiv_right (m:=∞) (by simp)).fderiv_right (m:=∞) (by simp)).continuous
  have ch:HasCompactSupport H:=(cp.fderiv ℝ).fderiv ℝ
  let G:=fun p:E3×E3=>H p.1 p.2 p.2
  have cg:Continuous G:=((sh.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd
  have compact:IsCompact ((tsupport H) ×ˢ Metric.sphere (0:E3) 1):=ch.prod (isCompact_sphere _ _)
  obtain ⟨k,kp,bh⟩:=(compact.image cg).isBounded.exists_pos_norm_le
  have unit(y w:E3)(uw:‖w‖=1):|H y w w|≤k:=by
    by_cases hy:y∈tsupport H
    · exact bh _ ⟨(y,w),⟨hy,mem_sphere_zero_iff_norm.mpr uw⟩,rfl⟩
    · rw [image_eq_zero_of_notMem_tsupport hy]
      simpa using kp.le
  have neg(y v:E3):-(k*‖v‖^2)≤H y v v:=by
    by_cases vn:v=0
    · simp [vn]
    have vp:0<‖v‖:=norm_pos_iff.mpr vn
    let w:=‖v‖⁻¹ • v
    have uw:‖w‖=1:=by dsimp [w];rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr vp.le),inv_mul_cancel₀ vp.ne']
    have vw:‖v‖ • w=v:=smul_inv_smul₀ vp.ne' v
    have lower:= (abs_le.mp (unit y w uw)).1
    have eval:H y v v=‖v‖^2*(H y w w):=by
      conv_lhs=>rw [←vw];simp only [map_smul,smul_apply,smul_eq_mul]
      ring
    rw [eval]
    nlinarith [mul_le_mul_of_nonneg_left lower (sq_nonneg ‖v‖)]
  refine ⟨b,bp,2*k,by positivity,fun y=>?_,?_⟩
  · exact bound _ (mem_range_self y)
  · intro y v w eq
    change _≤H y v v+H y w w
    have hv:=neg y v
    have hw:=neg y w
    rw [←eq] at hw
    linarith
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.compact_spatial_test_bounded_with_lower_hessian
