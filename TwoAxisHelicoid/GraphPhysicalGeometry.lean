import TwoAxisHelicoid.GraphMeanCurvature
import TwoAxisHelicoid.NormalHemisphereOrientation

namespace TwoAxisHelicoid
open Complex Set Filter Topology Matrix
open scoped Topology ContDiff RealInnerProductSpace ComplexConjugate

theorem euclideanGraph_immersion {u : ℂ → ℝ} {z : ℂ}
    (diff : DifferentiableAt ℝ u z) : Function.Injective (fderiv ℝ (euclideanGraph u) z) := by
  intro v w equal
  rw [euclideanGraph_fderiv diff,euclideanGraph_fderiv diff] at equal
  exact Complex.ext (congrFun equal 0) (congrFun equal 1)

/-- The spatial metric of a graph dominates its actual base-plane
metric, irrespective of how large the slope is. -/
theorem euclideanGraph_speed_lower {u : ℂ → ℝ} {z : ℂ}
    (diff : DifferentiableAt ℝ u z) (v : ℂ) :
    ‖v‖≤‖coordinateToEuclidean (fderiv ℝ (euclideanGraph u) z v)‖ := by
  rw [euclideanGraph_fderiv diff]
  have square : ‖coordinateToEuclidean ![v.re,v.im,fderiv ℝ u z v]‖^2=
      ‖v‖^2+(fderiv ℝ u z v)^2 := by
    rw [←real_inner_self_eq_norm_sq,coordinateToEuclidean_apply,
      EuclideanSpace.inner_toLp_toLp,star_trivial]
    simp only [dotProduct,Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,
      Fin.sum_univ_zero,add_zero]
    rw [←Complex.normSq_eq_norm_sq,normSq_apply]
    ring
  nlinarith [norm_nonneg v,norm_nonneg (coordinateToEuclidean ![v.re,v.im,fderiv ℝ u z v]),
    sq_nonneg (fderiv ℝ u z v)]

/-- The computed upward graph normal, expressed using the actual slope. -/
theorem euclideanGraph_unit_normal {u : ℂ → ℝ} {z : ℂ}
    (diff : DifferentiableAt ℝ u z) :
    unitCrossNormal (fderiv ℝ (euclideanGraph u) z 1) (fderiv ℝ (euclideanGraph u) z I)=
      (graphAreaWeight (graphSlope u 1 z) (graphSlope u I z))⁻¹ •
        ![-graphSlope u 1 z,-graphSlope u I z,1] := by
  rw [euclideanGraph_fderiv diff,euclideanGraph_fderiv diff]
  simp only [one_re,one_im,I_re,I_im]
  let p := graphSlope u 1 z
  let q := graphSlope u I z
  have cross : (![1,0,p] : Fin 3 → ℝ) ⨯₃ ![0,1,q]= ![-p,-q,1] := by
    ext j
    fin_cases j <;> simp [crossProduct]
  change unitCrossNormal ![1,0,p] ![0,1,q]=_
  unfold unitCrossNormal
  rw [cross]
  have square : (![-p,-q,1] : Fin 3 → ℝ) ⬝ᵥ ![-p,-q,1]=1+p^2+q^2 := by
    simp [dotProduct,Fin.sum_univ_succ]
    ring
  rw [square]
  rfl

/-- Reversing the parameter orientation puts every graph in the finite
Gauss hemisphere, with no assumed slope or curvature bound. -/
theorem reversed_graph_finite_gauss_hemisphere {u : ℂ → ℝ} {z : ℂ}
    (diff : DifferentiableAt ℝ u (conj z)) :
    unitCrossNormal (fderiv ℝ (euclideanGraph u ∘ conjCLE) z 1)
      (fderiv ℝ (euclideanGraph u ∘ conjCLE) z I) 2≤15/16 := by
  have identify (X : ℂ → Fin 3 → ℝ) (w : ℂ) :
      (euclideanUnitChartNormal X w) 2=
        unitCrossNormal (fderiv ℝ X w 1) (fderiv ℝ X w I) 2 := by
    rw [euclidean_chart_normal_eq_unitCross]
    rfl
  rw [←identify,euclideanUnitChartNormal_conj]
  change -(euclideanUnitChartNormal (euclideanGraph u) (conj z)) 2≤_
  rw [identify,euclideanGraph_unit_normal diff]
  change -((graphAreaWeight (graphSlope u 1 (conj z)) (graphSlope u I (conj z)))⁻¹*1)≤_
  have positive := inv_pos.mpr (graphAreaWeight_pos (graphSlope u 1 (conj z)) (graphSlope u I (conj z)))
  linarith

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.euclideanGraph_immersion
#print axioms TwoAxisHelicoid.euclideanGraph_speed_lower
#print axioms TwoAxisHelicoid.euclideanGraph_unit_normal
#print axioms TwoAxisHelicoid.reversed_graph_finite_gauss_hemisphere
