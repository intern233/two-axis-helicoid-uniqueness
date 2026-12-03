import TwoAxisHelicoid.CM1ConformalCompletion
import TwoAxisHelicoid.ConformalChartIntrinsicStability
import TwoAxisHelicoid.NormalVelocityLaplacian
import TwoAxisHelicoid.PaperStableLeafLogRadius

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Filter Topology Metric InnerProductSpace Laplacian
open scoped Topology ContDiff Manifold RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian

/-- The ordinary conformal length factor of an actual immersed minimal
disk identifies its Jacobi potential with twice the Euclidean Laplacian
of the logarithmic length factor. -/
theorem harmonic_disk_jacobi_eq_log_speed_laplacian {r:ℝ}
    {X:ℂ→EuclideanSpace ℝ (Fin 3)} (smooth:ContDiffOn ℝ ∞ X (cm1OpenDisk r))
    (harm:∀ z∈cm1OpenDisk r,HarmonicAt X z)
    (iso:∀ z∈cm1OpenDisk r,⟪fderiv ℝ X z 1,fderiv ℝ X z I⟫=0 ∧ ‖fderiv ℝ X z 1‖=‖fderiv ℝ X z I‖)
    (regular:∀ z∈cm1OpenDisk r, Function.Injective (fderiv ℝ X z))
    (z:cm1OpenDisk r) :
    jacobiPotentialDensity (surfaceCartesianEquiv ∘ X) z=
      2*(Δ (fun w=>Real.log ‖fderiv ℝ X w 1‖)) z := by
  let D := cm1OpenDisk r
  let g := euclideanChartMetric D X smooth regular
  let u := fun w:ℂ => Real.log ‖fderiv ℝ X w 1‖
  have ne (w:ℂ) (hw:w∈D) : fderiv ℝ X w 1≠0 := fun zero =>
    one_ne_zero (regular w hw (zero.trans (map_zero _).symm))
  have su : ContDiffOn ℝ ∞ u D := by
    intro w hw
    have sw := smooth.contDiffAt (D.isOpen.mem_nhds hw)
    have sd : ContDiffAt ℝ ∞ (fun y=>fderiv ℝ X y 1) w :=
      (sw.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
    exact ((sd.norm ℝ (ne w hw)).log (norm_ne_zero_iff.mpr (ne w hw))).contDiffWithinAt
  have speed (q:D) : Real.exp (2*u q)=‖fderiv ℝ X q 1‖^2 := by
    dsimp only [u]
    rw [two_mul,Real.exp_add,Real.exp_log (norm_pos_iff.mpr (ne q q.property)),sq]
  have inn (q:D) (v w:ℂ) : g.inner q v w=Real.exp (2*u q)*inner ℝ v w := by
    rw [speed]
    exact (euclideanChartMetric_inner D X smooth regular q v w).trans
      (conformal_linear_inner (fderiv ℝ X q) (iso q q.property).1 (iso q q.property).2 v w)
  have K := cm1_conformal_openDisk_gaussian g su inn z
  have J := (conformal_chart_gaussian_density D smooth harm iso regular z).2
  have ud := (su.contDiffAt (D.isOpen.mem_nhds z.property)).of_le (show (2:WithTop ℕ∞)≤∞ from by simp)
  change jacobiPotentialDensity (surfaceCartesianEquiv ∘ X) z=2*(Δ u) z
  rw [c2_plane_laplacian_columns ud]
  change surfaceGaussianCurvature g z * Real.exp (2*u z) =
    -(planePartial 1 (planePartial 1 u) z + planePartial I (planePartial I u) z) at K
  rw [speed] at K
  change (-2*surfaceGaussianCurvature g z)*‖fderiv ℝ X z 1‖^2=jacobiPotentialDensity (surfaceCartesianEquiv ∘ X) z at J
  linarith only [K,J]

end TwoAxisHelicoid.Paper
