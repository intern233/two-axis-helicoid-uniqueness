import TwoAxisHelicoid.PaperIdealAnglePlaneGreenIdentity
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Filter Topology MeasureTheory InnerProductSpace Laplacian
open scoped Topology ContDiff
/-- Angular cutoff error is bounded by its fixed planar Laplacian in L¹
times the supremum of the spatial potential, independently of its support
location and of the scale of the original minimal surface. -/
theorem compact_angular_test_uniform_green_bound (η:ℂ→ℝ) (se:ContDiff ℝ ∞ η)
    (ce:HasCompactSupport η) (b:ℝ) (f:ℂ→ℝ) (sf:ContDiff ℝ ∞ f) (cf:HasCompactSupport f)
    (bound:∀z,|f z|≤b):
    |∫z,η z*(Δ f) z|≤b*∫z,|(Δ η) z|:=by
  have ds{g:ℂ→ℝ}(sg:ContDiff ℝ ∞ g)(v:ℂ):ContDiff ℝ ∞ (planePartial v g):=
    (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp (sg.fderiv_right (m:=∞) (by simp))
  have de:(Δ η)=fun z=>planePartial 1 (planePartial 1 η) z+planePartial I (planePartial I η) z:=
    funext fun _=>smooth_plane_laplacian_in_two_directions se.contDiffAt
  have smooth:Continuous (Δ η):=de ▸ ((ds (ds se 1) 1).continuous.add (ds (ds se I) I).continuous)
  have cp:HasCompactSupport (Δ η):=by
    rw [de]
    exact ((ce.fderiv_apply ℝ (1:ℂ)).fderiv_apply ℝ (1:ℂ)).add ((ce.fderiv_apply ℝ I).fderiv_apply ℝ I)
  have integ:Integrable (Δ η) volume:=smooth.integrable_of_hasCompactSupport cp
  have fi:Integrable (fun z=>(Δ η) z*f z) volume:=(smooth.mul sf.continuous).integrable_of_hasCompactSupport cf.mul_left
  rw [plane_smooth_compact_test_green_identity f η sf se cf]
  calc
    |∫z,(Δ η) z*f z|≤∫z,|(Δ η) z*f z|:=by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun z=>(Δ η) z*f z)
    _ ≤ ∫z,b*|(Δ η) z|:=integral_mono fi.abs (integ.abs.const_mul b) (fun z=>by rw [abs_mul,mul_comm];exact mul_le_mul_of_nonneg_right (bound z) (abs_nonneg _))
    _ = _:=integral_const_mul _ _
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.compact_angular_test_uniform_green_bound
