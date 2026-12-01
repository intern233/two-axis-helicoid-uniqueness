import TwoAxisHelicoid.MinimalGraphConformalDisk
import TwoAxisHelicoid.LocalFiniteGaussCurvature
import Mathlib.Analysis.Complex.Schwarz

namespace TwoAxisHelicoid
open Complex Set Metric Filter Topology
open scoped Topology ContDiff

/-- A curvature estimate for a minimal graph over an actual Euclidean
disk. The constant is deliberately coarse, but requires no height,
slope, stability, or curvature input. It follows from a constructed
conformal disk and the Schwarz estimate for its bounded Gauss function. -/
theorem minimal_graph_disk_curvature_bound {u : ℂ → ℝ} {a : ℂ} {R : ℝ}
    (Rp : 0<R) (smooth : ∀ z∈ball a R, ContDiffAt ℝ ∞ u z)
    (minimal : ∀ z∈ball a R, MinimalGraphEquation u z) :
    chartCurvatureScale (euclideanGraph u) a≤3072/R := by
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
  rw [←transport,local_actual_finite_gauss_curvature isOpen_ball analytic derivative origin]
  have bound : ‖deriv G 0‖≤12/(R/64) := Complex.norm_deriv_le_div_of_mapsTo_ball
    analytic.differentiableOn (fun w hw => by
      apply mem_closedBall.mpr
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans (by linarith [(data w hw).2.1,(data 0 origin).2.1]))
    (by positivity)
  calc
    _ ≤ 4*‖deriv G 0‖ := div_le_self (by positivity) (by nlinarith [normSq_nonneg (G 0)])
    _ ≤ 4*(12/(R/64)) := mul_le_mul_of_nonneg_left bound (by norm_num)
    _ = 3072/R := by ring

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.minimal_graph_disk_curvature_bound
