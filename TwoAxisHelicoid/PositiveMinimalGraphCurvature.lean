import TwoAxisHelicoid.MinimalGraphConformalDisk
import TwoAxisHelicoid.FiniteGaussQuantitativeHeightCurvature

namespace TwoAxisHelicoid
open Complex Set Metric Filter Topology
open scoped Topology ContDiff

/-- A positive minimal graph has center curvature bounded by its actual
height divided by the square of the base disk radius. There is no input
curvature bound, slope bound, or oscillation bound. -/
theorem positive_minimal_graph_disk_curvature {u : ℂ → ℝ} {a : ℂ} {R : ℝ}
    (Rp : 0<R) (smooth : ∀ z∈ball a R, ContDiffAt ℝ ∞ u z)
    (minimal : ∀ z∈ball a R, MinimalGraphEquation u z)
    (positive : ∀ z∈ball a R, 0<u z) :
    chartCurvatureScale (euclideanGraph u) a≤1572864*u a/R^2 := by
  obtain ⟨φ,G,center,analytic,data⟩ := minimal_graph_actual_conformal_disk Rp smooth minimal
  let X := euclideanGraph u ∘ φ
  have derivative (w : ℂ) (hw : w∈ball 0 (R/64)) :
      HasFDerivAt X (nullRealDerivative (finiteGaussTriple (G w) 1)) w := (data w hw).2.2.2
  obtain ⟨sx,_,rx⟩ := actual_finite_gauss_primitive_regular isOpen_ball analytic derivative
  have origin : (0:ℂ)∈ball 0 (R/64) := mem_ball_self (by positivity)
  have target : φ 0∈ball a R := by rw [center]; exact mem_ball_self Rp
  have graphData (w : ℂ) (hw : w∈ball a R) :
      ContDiffAt ℝ ∞ (euclideanGraph u) w ∧ Function.Injective (fderiv ℝ (euclideanGraph u) w) :=
    ⟨euclideanGraph_contDiffAt (smooth w hw),euclideanGraph_immersion ((smooth w hw).differentiableAt (by simp))⟩
  have transport := local_minimal_curvature_scale_of_change isOpen_ball isOpen_ball
    (fun w hw => ⟨(sx w hw).contDiffAt,(rx w hw).1⟩) graphData origin target
    (rx 0 origin).2
    ((euclideanGraph_zero_mean_curvature_iff ((smooth _ target).of_le (by norm_num))).mpr (minimal _ target))
    (X:=X) (k:=φ) (Eventually.of_forall (fun _ => rfl))
    ((data 0 origin).2.2.1.of_le (by norm_num))
  rw [center] at transport
  have estimate := finite_gauss_positive_height_curvature (h:=0) (by positivity : 0<R/64)
    analytic derivative (fun w hw => by
      change 0<u (φ w)+0
      rw [add_zero]
      exact positive _ (ball_subset_ball (by linarith : R/2≤R) (data w hw).1))
  rw [transport] at estimate
  change chartCurvatureScale (euclideanGraph u) a≤384*(u (φ 0)+0)/(R/64)^2 at estimate
  rw [center,add_zero] at estimate
  convert estimate using 1; field_simp; ring

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.positive_minimal_graph_disk_curvature
