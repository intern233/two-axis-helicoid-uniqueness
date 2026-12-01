import TwoAxisHelicoid.MinimalFiniteGaussDifferential
import TwoAxisHelicoid.MinimalDiskHorizontalPrimitive
import TwoAxisHelicoid.QuantitativePlaneInverse

-- The inverse parameter regularity is retained for charts on immersed disks.

namespace TwoAxisHelicoid
open Complex Set Metric Filter Topology
open scoped Topology ContDiff

/-- A regular minimal disk with controlled physical speed and a finite
Gauss chart has an actual conformal parametrization on a uniform disk.
The constructed parameter is injective, maps into the given disk, and its entire differential
is the explicit Weierstrass differential of a bounded holomorphic map. -/
theorem minimal_disk_actual_developed_regular_embedding {X : ℂ → Fin 3 → ℝ} {a : ℂ} {R D r : ℝ}
    (Rp : 0 < R) (Dp : 0 ≤ D) (rp : 0 < r) (room : (37/2*D)*r < R/2)
    (data : ∀ z ∈ ball a R, ContDiffAt ℝ ∞ X z ∧ Function.Injective (fderiv ℝ X z) ∧
      coordinateMeanCurvature X z = 0)
    (bound : ∀ z ∈ ball a R, unitCrossNormal (fderiv ℝ X z 1) (fderiv ℝ X z I) 2 ≤ 15/16)
    (lower : ∀ z ∈ ball a R, ∀ v, ‖v‖ ≤ D*‖coordinateToEuclidean (fderiv ℝ X z v)‖) :
    ∃ (s g : ℂ → ℂ), s 0 = a ∧ InjOn s (ball 0 r) ∧ AnalyticOnNhd ℂ g (ball 0 r) ∧
      ∀ w ∈ ball 0 r, s w ∈ ball a (R/2) ∧ ‖g w‖ ≤ 6 ∧ g w = measuredChartGauss X (s w) ∧
        HasFDerivAt (X ∘ s) (nullRealDerivative (finiteGaussTriple (g w) 1)) w ∧
        DifferentiableAt ℝ s w := by
  classical
  let G := measuredChartGauss X
  let form := physicalHorizontalForm X
  have near (z : ℂ) (hz : z ∈ ball a R) : ∀ᶠ y in 𝓝 z,
      ContDiffAt ℝ ∞ X y ∧ Function.Injective (fderiv ℝ X y) ∧ coordinateMeanCurvature X y = 0 := by
    filter_upwards [isOpen_ball.mem_nhds hz] with y hy
    exact data y hy
  have localData (z : ℂ) (hz : z ∈ ball a R) :=
    minimal_chart_local_horizontal_development (near z hz) (bound z hz)
  obtain ⟨F, smoothF, dF⟩ := primitive_on_ball_of_local_c2 (fun z hz => (localData z hz).1)
  let T := fun z => F z-F a
  have zero : T a = 0 := sub_self _
  have smooth : ContDiffOn ℝ 2 T (ball a R) := smoothF.sub contDiffOn_const
  have dT (z : ℂ) (hz : z ∈ ball a R) : HasFDerivAt T (form z) z := (dF z hz).sub_const (F a)
  have bounded (z : ℂ) (hz : z ∈ ball a R) : ‖G z‖ ≤ 6 := (localData z hz).2.2.1
  have lowerT (z : ℂ) (hz : z ∈ ball a R) (v : ℂ) :
      ‖v‖ ≤ (37/2*D)*‖fderiv ℝ T z v‖ := by
    rw [(dT z hz).fderiv]
    have initial := lower z hz v
    rw [(localData z hz).2.2.2.2 v] at initial
    have square : normSq (G z) ≤ 36 := by
      rw [Complex.normSq_eq_norm_sq]
      nlinarith [bounded z hz, norm_nonneg (G z)]
    calc
      _ ≤ D*((1+normSq (G z))/2*‖form z v‖) := initial
      _ = ((1+normSq (G z))/2)*(D*‖form z v‖) := by ring
      _ ≤ (37/2)*(D*‖form z v‖) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg Dp (norm_nonneg _))
      _ = _ := by ring
  obtain ⟨s, start, branch⟩ := quantitative_plane_inverse_disk Rp (by positivity) rp room smooth lowerT
  rw [zero] at start branch
  have inside {w : ℂ} (hw : w ∈ ball 0 r) : s w ∈ ball a R :=
    ball_subset_ball (by linarith : R/2 ≤ R) (branch w hw).1
  have rightDerivative {w : ℂ} (hw : w ∈ ball 0 r) :
      (form (s w)).comp (ContinuousLinearMap.inverse (fderiv ℝ T (s w))) = ContinuousLinearMap.id ℝ ℂ := by
    have equal : id =ᶠ[𝓝 w] T ∘ s := by
      filter_upwards [isOpen_ball.mem_nhds hw] with v hv
      exact (branch v hv).2.1.symm
    exact (((dT _ (inside hw)).comp w (branch w hw).2.2).congr_of_eventuallyEq equal).unique
      (hasFDerivAt_id w)
  have holomorphic (w : ℂ) (hw : w ∈ ball 0 r) : DifferentiableAt ℂ (G ∘ s) w := by
    obtain ⟨q, derivative⟩ := (localData _ (inside hw)).2.1
    let A := (1 : ℂ →L[ℂ] ℂ).smulRight q
    have realDerivative : HasFDerivAt (G ∘ s) (A.restrictScalars ℝ) w := by
      convert derivative.comp w (branch w hw).2.2 using 1
      rw [ContinuousLinearMap.comp_assoc, rightDerivative hw, ContinuousLinearMap.comp_id]
      rfl
    exact (hasFDerivAt_of_restrictScalars ℝ realDerivative rfl).differentiableAt
  have injective : InjOn s (ball 0 r) := by
    intro u hu v hv equal
    calc
      u = T (s u) := (branch u hu).2.1.symm
      _ = T (s v) := congrArg T equal
      _ = v := (branch v hv).2.1
  refine ⟨s, G ∘ s, start, injective,
    (show DifferentiableOn ℂ (G ∘ s) (ball 0 r) from fun w hw =>
      (holomorphic w hw).differentiableWithinAt).analyticOnNhd isOpen_ball, ?_⟩
  intro w hw
  refine ⟨(branch w hw).1, bounded _ (inside hw), rfl, ?_⟩
  have physical := (data _ (inside hw)).1.differentiableAt (by simp)
  have derivative := physical.hasFDerivAt.comp w (branch w hw).2.2
  rw [minimal_chart_finite_gauss_differential (near _ (inside hw)) (bound _ (inside hw)),
    ContinuousLinearMap.comp_assoc, rightDerivative hw, ContinuousLinearMap.comp_id] at derivative
  exact ⟨derivative,(branch w hw).2.2.differentiableAt⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.minimal_disk_actual_developed_regular_embedding
