import TwoAxisHelicoid.PaperUniformBoundedGaussBilipschitz
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Metric
open scoped Topology

/-- The physical chart after undoing any positive dilation is injective on
a uniform disk. Its scaled distance from a puncture changes by less than
one half if the center has scaled distance at least one. -/
theorem unscaled_physical_gauss_charts_have_uniform_radial_control :
    ∃ r:ℝ,0<r ∧ r<1/4096 ∧ ∀ (a:ℝ),0<a → ∀ (X:ℂ→Fin 3→ℝ) (G:ℂ→ℂ)
      (y:SurfaceEuclideanSpace),AnalyticOnNhd ℂ G (ball 0 (1/4096)) →
      (∀ z∈ball (0:ℂ) (1/4096),‖G z‖≤6 ∧ HasFDerivAt X (nullRealDerivative (finiteGaussTriple (G z) 1)) z) →
      let Y:=fun z=>a⁻¹ • coordinateToEuclidean (X z)+y
      InjOn Y (ball 0 r) ∧ ((1:ℝ)≤a*‖Y 0‖ → ∀ z∈ball (0:ℂ) r,1/2≤a*‖Y z‖) := by
  obtain ⟨r,rp,rsmall,chord⟩:=bounded_gauss_patches_uniform_bilipschitz_subdisk
  refine ⟨r,rp,rsmall,?_⟩
  intro a ap X G y an data Y
  have der(z:ℂ)(hz:z∈ball (0:ℂ) (1/4096)):HasFDerivAt Y (a⁻¹ • coordinateToEuclidean.comp (nullRealDerivative (finiteGaussTriple (G z) 1))) z:=
    ((coordinateToEuclidean.hasFDerivAt.comp z (data z hz).2).const_smul a⁻¹).add_const y
  have bounds:=chord G Y a⁻¹ (inv_pos.mpr ap) an (fun z hz=>(data z hz).1) der
  have pos:0<a⁻¹/4:=by positivity
  constructor
  · intro z hz w hw h
    have lo:=(bounds z (ball_subset_closedBall hz) w (ball_subset_closedBall hw)).1
    rw [h,dist_self] at lo
    exact dist_le_zero.mp (nonpos_of_mul_nonpos_right lo pos)
  · intro center z hz
    have high:=(bounds 0 (mem_closedBall_self rp.le) z (ball_subset_closedBall hz)).2
    rw [dist_zero_left] at high
    have tri:=norm_sub_norm_le (Y 0) (Y z)
    rw [←dist_eq_norm] at tri
    have d:a*dist (Y 0) (Y z)≤20*‖z‖:=by
      calc
        _≤a*((20*a⁻¹)*‖z‖):=mul_le_mul_of_nonneg_left high ap.le
        _=20*‖z‖:=by field_simp
    have zz:‖z‖<1/4096:=(mem_ball_zero_iff.mp hz).trans rsmall
    linarith [mul_le_mul_of_nonneg_left tri ap.le]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.unscaled_physical_gauss_charts_have_uniform_radial_control
