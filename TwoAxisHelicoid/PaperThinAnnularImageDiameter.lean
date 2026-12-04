import TwoAxisHelicoid.PlaneDistortionPowerModulus
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Real Set Filter Topology Metric MeasureTheory
open scoped Topology ContDiff
/-- In a thin annulus a genuinely injective, bounded-distortion parameter
has small diameter on the concentric half disk, uniformly in its radius. -/
theorem thin_annular_image_half_disk_diameter (e:OpenPartialHomeomorph ℂ ℂ)
    {R K r δ:ℝ} (Rp:0<R) (Kp:0≤K) (rp:0≤r) (dp:0<δ)
    (dom:closedBall (0:ℂ) R⊆e.source)
    (sm:∀z:ℂ,0<‖z‖→‖z‖≤R→ContDiffAt ℝ 1 e z)
    (dis:∀z:ℂ,0<‖z‖→‖z‖≤R→∀v:ℂ,‖fderiv ℝ e z v‖^2≤K*|(fderiv ℝ e z).det| *‖v‖^2)
    (ring:∀z∈ball (0:ℂ) R,r≤‖e z‖ ∧ ‖e z‖<r+δ)
    {z w:ℂ} (hz:z∈closedBall (0:ℂ) (R/2)) (hw:w∈closedBall (0:ℂ) (R/2)):
    dist (e z) (e w)^2≤16*π*K*(π*((r+δ)^2-r^2)):=by
  let U:=e '' ball (0:ℂ) R
  have dj:Disjoint U (ball (0:ℂ) r):=by
    apply Set.disjoint_left.mpr
    rintro _ ⟨y,hy,rfl⟩ inside
    exact (not_lt_of_ge (ring y hy).1) (mem_ball_zero_iff.mp inside)
  have inc:U∪ball (0:ℂ) r⊆ball (0:ℂ) (r+δ):=
    union_subset (fun _ ⟨y,hy,eq⟩=>eq ▸ mem_ball_zero_iff.mpr (ring y hy).2) (ball_subset_ball (by linarith))
  have total:=measureReal_mono (μ:=volume) inc measure_ball_lt_top.ne
  rw [measureReal_union dj isOpen_ball.measurableSet (plane_disk_image_measure_finite e dom)
    measure_ball_lt_top.ne] at total
  have vol (b:ℝ)(bp:0≤b):volume.real (ball (0:ℂ) b)=π*b^2:=by
    rw [measureReal_def,Complex.volume_ball,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal bp]
    simp [mul_comm]
  rw [vol r rp,vol (r+δ) (by linarith)] at total
  have area:planeDiskImageArea e R≤π*((r+δ)^2-r^2):=by
    change volume.real U≤_
    linarith
  have half:0≤planeDiskImageArea e (R/2):=ENNReal.toReal_nonneg
  exact (distorted_half_disk_distance e Rp Kp dom sm dis hz hw).trans
    (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.thin_annular_image_half_disk_diameter
