import TwoAxisHelicoid.PlaneWeakIntegrationByParts
import TwoAxisHelicoid.AnalyticPlaneLaplacian
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Filter Topology MeasureTheory InnerProductSpace Laplacian
open scoped Topology ContDiff
theorem smooth_plane_laplacian_in_two_directions {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f:ℂ→E} {z:ℂ} (h:ContDiffAt ℝ ∞ f z):
    (Δ f) z=planePartial 1 (planePartial 1 f) z+planePartial I (planePartial I f) z:=by
  have e(v:ℂ):planePartial v (planePartial v f) z = fderiv ℝ (fderiv ℝ f) z v v:=by
    have d: DifferentiableAt ℝ (fderiv ℝ f) z:=(h.fderiv_right (m:=1) (by simp)).differentiableAt (by simp)
    have hd:=((ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp z d.hasFDerivAt).fderiv
    change fderiv ℝ ((ContinuousLinearMap.apply ℝ E v) ∘ fderiv ℝ f) z v=_
    rw [hd]
    rfl
  simp only [laplacian_eq_iteratedFDeriv_complexPlane,iteratedFDeriv_two_apply,e,Matrix.cons_val_zero,Matrix.cons_val_one]

/-- The two-dimensional Green identity on the actual Euclidean parameter
plane. Only the second test needs compact support. -/
theorem plane_smooth_compact_test_green_identity (φ η:ℂ→ℝ) (sf:ContDiff ℝ ∞ φ)
    (se:ContDiff ℝ ∞ η) (cf:HasCompactSupport φ):
    ∫z,η z*(Δ φ) z = ∫z,(Δ η) z*φ z:=by
  have ds(f:ℂ→ℝ)(h:ContDiff ℝ ∞ f)(v:ℂ):ContDiff ℝ ∞ (planePartial v f):=
    (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp (h.fderiv_right (m:=∞) (by simp))
  have dc(f:ℂ→ℝ)(h:HasCompactSupport f)(v:ℂ):HasCompactSupport (planePartial v f):=h.fderiv_apply ℝ v
  have integ(f g:ℂ→ℝ)(hf:ContDiff ℝ ∞ f)(hg:ContDiff ℝ ∞ g)(c:HasCompactSupport g):
      Integrable (fun z=>f z*g z) volume:=(hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport c.mul_left
  have ib(f g:ℂ→ℝ)(hf:ContDiff ℝ ∞ f)(hg:ContDiff ℝ ∞ g)(cg:HasCompactSupport g)(v:ℂ):
      (∫z,f z*planePartial v g z)= -(∫z,planePartial v f z*g z):=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ:=volume)
      (integ _ _ (ds _ hf v) hg cg) (integ _ _ hf (ds _ hg v) (dc _ cg v)) (integ _ _ hf hg cg)
      (fun z _=>hf.differentiable (by simp) z) (fun z _=>hg.differentiable (by simp) z)
  have green(v:ℂ):(∫z,η z*planePartial v (planePartial v φ) z)=(∫z,planePartial v (planePartial v η) z*φ z):=by
    rw [ib η _ se (ds _ sf v) (dc _ cf v) v,ib _ φ (ds _ se v) sf cf v,neg_neg]
  simp_rw [smooth_plane_laplacian_in_two_directions sf.contDiffAt,
    smooth_plane_laplacian_in_two_directions se.contDiffAt,mul_add,add_mul]
  rw [integral_add (integ _ _ se (ds _ (ds _ sf 1) 1) (dc _ (dc _ cf 1) 1))
    (integ _ _ se (ds _ (ds _ sf I) I) (dc _ (dc _ cf I) I)),
    integral_add (integ _ _ (ds _ (ds _ se 1) 1) sf cf) (integ _ _ (ds _ (ds _ se I) I) sf cf),
    green 1,green I]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.smooth_plane_laplacian_in_two_directions
#print axioms TwoAxisHelicoid.Paper.plane_smooth_compact_test_green_identity
