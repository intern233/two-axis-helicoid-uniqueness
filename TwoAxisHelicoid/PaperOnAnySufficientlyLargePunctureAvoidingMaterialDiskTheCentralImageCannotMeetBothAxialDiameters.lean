import TwoAxisHelicoid.PaperLargeBoundedDistortionDisksInTheTruePuncturedPlaneHaveUniformlySmallRelativeCentralOscillation
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Metric Set Filter Topology Function
open scoped Topology ContDiff
/-- The center can tend to zero arbitrarily fast. In a large embedded disk
of controlled distortion the fixed inner disk cannot meet both perpendicular
axial diameters of the omitted puncture. -/
theorem a_large_embedded_planar_disk_of_fixed_distortion_omitting_zero_cannot_meet_both_orthogonal_axes_on_its_central_unit_disk
    {K:ℝ}(kp:0<K):
    ∃B:ℝ,1<B ∧ ∀e:OpenPartialHomeomorph ℂ ℂ,closedBall (0:ℂ) B⊆e.source →
      (∀z∈ball (0:ℂ) B,e z≠0) →
      (∀z:ℂ,0<‖z‖→‖z‖≤B→ContDiffAt ℝ 1 e z) →
      (∀z:ℂ,0<‖z‖→‖z‖≤B→∀v:ℂ,‖fderiv ℝ e z v‖^2≤K*|(fderiv ℝ e z).det| *‖v‖^2) →
      ¬∃z∈closedBall (0:ℂ) 1,∃w∈closedBall (0:ℂ) 1,(e z).im=0 ∧ (e w).re=0:=by
  obtain ⟨B,bg,est⟩:=every_large_bounded_distortion_puncture_avoiding_disk_has_small_relative_central_oscillation kp (show (0:ℝ)<1/4 by norm_num)
  refine ⟨B,bg,?_⟩
  intro e dom om sm dist bad
  obtain ⟨z,hz,w,hw,real,imag⟩:=bad
  have lo:=est e dom om sm dist z hz
  have hi:=est e dom om sm dist w hw
  have realval:e z=((e z).re:ℂ):=Complex.ext rfl (by simpa only [ofReal_im] using real)
  have X:‖e z‖≤‖e z-e w‖:=by
    calc
      _=|(e z).re|:=by conv_lhs=>rw [realval,Complex.norm_real,Real.norm_eq_abs]
      _≤‖e z-e w‖:=by simpa only [sub_re,imag,sub_zero] using Complex.abs_re_le_norm (e z-e w)
  have t:=norm_sub_le_norm_sub_add_norm_sub (e z) (e 0) (e w)
  have a:=norm_sub_le_norm_sub_add_norm_sub (e 0) (e z) (0:ℂ)
  rw [norm_sub_rev (e 0) (e w)] at t
  rw [sub_zero,sub_zero,norm_sub_rev (e 0) (e z)] at a
  linarith only [lo,hi,X,t,a,norm_nonneg (e 0)]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_large_embedded_planar_disk_of_fixed_distortion_omitting_zero_cannot_meet_both_orthogonal_axes_on_its_central_unit_disk
