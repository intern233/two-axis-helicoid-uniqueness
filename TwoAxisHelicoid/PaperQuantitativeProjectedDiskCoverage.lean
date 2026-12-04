import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import TwoAxisHelicoid.PaperUnivalentScaleDisk
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology ContDiff NNReal
/-- A uniform projected lower differential bound and a smaller variation bound give
an actual disk in the image, with the radius of the witness proportional to the
distance of the target from the image of the center. -/
theorem quantitative_projected_disk_coverage {F:ℂ→ℂ} {b d:ℝ} (bp:0<b)
    (sm:∀z∈closedBall (0:ℂ) d,DifferentiableAt ℝ F z)
    (low:∀v:ℂ,b/4*‖v‖≤‖fderiv ℝ F 0 v‖)
    (small:∀z∈closedBall (0:ℂ) d,‖fderiv ℝ F z-fderiv ℝ F 0‖≤b/32):
    ∀y:ℂ,dist y (F 0)<(b/8)*d→∃z:ℂ,‖z‖≤(8/b)*dist y (F 0) ∧ F z=y:=by
  let D:=fderiv ℝ F 0
  have inj:Injective D:=by
    intro v w h
    have le:=low (v-w)
    change b/4*‖v-w‖≤‖D (v-w)‖ at le
    rw [map_sub,h,sub_self,norm_zero] at le
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right le (by positivity)))
  have onto:Surjective D:=LinearMap.injective_iff_surjective.mp inj
  let inv:D.NonlinearRightInverse:={
    toFun:=Function.surjInv onto
    nnnorm:=⟨4/b,by positivity⟩
    right_inv':=Function.rightInverse_surjInv onto
    bound':=by
      intro v
      have h:=low (Function.surjInv onto v)
      change b/4*‖Function.surjInv onto v‖≤‖D (Function.surjInv onto v)‖ at h
      rw [Function.rightInverse_surjInv onto v] at h
      change ‖Function.surjInv onto v‖≤4/b*‖v‖
      rw [div_mul_eq_mul_div,le_div_iff₀ bp];nlinarith only [h]}
  let C:ℝ≥0:=⟨b/32,by positivity⟩
  have approx:ApproximatesLinearOn F D (closedBall (0:ℂ) d) C:=by
    intro x hx y hy
    exact (convex_closedBall (0:ℂ) d).norm_image_sub_le_of_norm_fderiv_le' sm small hy hx
  intro y hy
  let ρ:ℝ:=(8/b)*dist y (F 0)
  have ρn:0≤ρ:=mul_nonneg (by positivity) dist_nonneg
  have ρd:ρ≤d:=by dsimp only [ρ];rw [div_mul_eq_mul_div,div_le_iff₀ bp];nlinarith only [hy]
  have good:=approx.surjOn_closedBall_of_nonlinearRightInverse inv ρn (closedBall_subset_closedBall ρd)
  have inside:y∈closedBall (F 0) (((inv.nnnorm:ℝ)⁻¹-C)*ρ):=by
    change dist y (F 0)≤((4/b)⁻¹-b/32)*((8/b)*dist y (F 0))
    rw [inv_div,←mul_assoc]
    have eq:(b/4-b/32)*(8/b)=7/4:=by field_simp;ring
    rw [eq];linarith [dist_nonneg (x:=y) (y:=F 0)]
  obtain ⟨z,hz,h⟩:=good inside
  exact ⟨z,mem_closedBall_zero_iff.mp hz,h⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.quantitative_projected_disk_coverage
