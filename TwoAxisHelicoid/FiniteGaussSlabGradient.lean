import TwoAxisHelicoid.FiniteGaussPositiveHeight

namespace TwoAxisHelicoid
open Complex Set Metric Filter Function Topology
open scoped ContDiff Topology RealInnerProductSpace

/-- A two-sided physical slab gives uniform tangent-height estimates on
the inner half of an actual conformal Gauss disk. The positive harmonic
estimate is applied on translated disks, rather than assumed globally. -/
theorem finite_gauss_slab_tangent_bound {F : ℂ → Fin 3 → ℝ} {G : ℂ → ℂ}
    {R h : ℝ} (positiveR : 0<R) (positiveH : 0<h)
    (analytic : AnalyticOnNhd ℂ G (ball 0 R))
    (derivative : ∀ z∈ball 0 R,HasFDerivAt F (nullRealDerivative (finiteGaussTriple (G z) 1)) z)
    (V : SurfaceEuclideanSpace)
    (slab : ∀ z∈ball 0 R,|⟪V,coordinateToEuclidean (F z-F 0)⟫|≤h)
    {q : ℂ} (inside : q∈ball 0 (R/2)) (v : ℂ) :
    |⟪V,coordinateToEuclidean (fderiv ℝ F q v)⟫|≤
      (48*h/R)*‖coordinateToEuclidean (fderiv ℝ F q v)‖ := by
  have positiveHalf : 0<R/2 := by positivity
  have full : q∈ball (0:ℂ) R := ball_subset_ball (by linarith) inside
  have shifted (z : ℂ) (hz : z∈ball (0:ℂ) (R/2)) : z+q∈ball (0:ℂ) R := by
    apply mem_ball_zero_iff.mpr
    have hq := mem_ball_zero_iff.mp inside
    have hzero := mem_ball_zero_iff.mp hz
    exact (norm_add_le z q).trans_lt (by linarith)
  let Q := fun z => F (z+q)-F q
  let J := fun z => G (z+q)
  have analyticJ : AnalyticOnNhd ℂ J (ball 0 (R/2)) := by
    intro z hz
    have shift : AnalyticAt ℂ (fun w : ℂ => w+q) z := analyticAt_id.add analyticAt_const
    exact AnalyticAt.comp (f := fun w : ℂ => w+q) (x := z)
      (analytic _ (shifted z hz)) shift
  have derivativeQ (z : ℂ) (hz : z∈ball (0:ℂ) (R/2)) :
      HasFDerivAt Q (nullRealDerivative (finiteGaussTriple (J z) 1)) z := by
    have actual := ((derivative _ (shifted z hz)).comp z
      ((hasFDerivAt_id z).add_const q)).sub_const (F q)
    simpa only [Q,J,Function.comp_apply,id_eq,ContinuousLinearMap.comp_id] using actual
  have side (z : ℂ) (hz : z∈ball (0:ℂ) (R/2)) :
      0 < ⟪V,coordinateToEuclidean (Q z)⟫+3*h := by
    have lo := (abs_le.mp (slab _ (shifted z hz))).1
    have hi := (abs_le.mp (slab q full)).2
    have difference : ⟪V,coordinateToEuclidean (Q z)⟫=
        ⟪V,coordinateToEuclidean (F (z+q)-F 0)⟫-
          ⟪V,coordinateToEuclidean (F q-F 0)⟫ := by
      simp only [Q,map_sub,inner_sub_right]
      ring
    rw [difference]
    linarith
  have bound := finite_gauss_positive_height_tangent_bound positiveHalf
    (by simp [Q]) analyticJ derivativeQ V side v
  have derivativeZero : fderiv ℝ Q 0=fderiv ℝ F q := by
    rw [(derivativeQ 0 (mem_ball_self positiveHalf)).fderiv,(derivative q full).fderiv]
    simp only [J,zero_add]
  rw [derivativeZero] at bound
  convert bound using 1
  ring

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.finite_gauss_slab_tangent_bound
