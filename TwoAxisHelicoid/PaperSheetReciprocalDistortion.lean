import TwoAxisHelicoid.PaperFiniteDistortionEnergy

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric
open scoped Topology

/-- A locally open injective coordinate misses a fixed disk on every region
disjoint from the image's source neighborhood. The omitted disk and its size
are constructed from the coordinate itself. -/
theorem injective_sheet_omits_disk {α : Type*} [TopologicalSpace α]
    {W : α → ℂ} {p : α} {S V : Set α}
    (inj : InjOn W S) (vs : V ⊆ S) (vn : V ∈ 𝓝 p)
    (op : 𝓝 (W p) ≤ Filter.map W (𝓝 p)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q ∈ S, q ∉ V → δ ≤ ‖W q - W p‖ := by
  have neigh : W '' V ∈ 𝓝 (W p) := op (Filter.image_mem_map vn)
  obtain ⟨δ,dp,ball⟩ := Metric.mem_nhds_iff.mp neigh
  refine ⟨δ,dp,?_⟩
  intro q qs nq
  by_contra! small
  obtain ⟨v,vv,eq⟩ := ball (show W q ∈ Metric.ball (W p) δ by simpa only [mem_ball, dist_eq_norm] using small)
  exact nq (inj (vs vv) qs eq ▸ vv)

/-- Postcomposing with a reciprocal translated coordinate preserves bounded
real distortion. The real Jacobian and the squared operator norm scale by
the same conformal factor. -/
theorem holomorphic_postcomp_real_distortion {W F : ℂ → ℂ} {z : ℂ} {K : ℝ}
    (dw : DifferentiableAt ℝ W z) (df : DifferentiableAt ℂ F (W z))
    (bound : ‖fderiv ℝ W z‖ ^ 2 ≤ K * |(fderiv ℝ W z).det|) :
    ‖fderiv ℝ (F ∘ W) z‖ ^ 2 ≤ K * |(fderiv ℝ (F ∘ W) z).det| := by
  rw [fderiv_comp z (df.restrictScalars ℝ) dw]
  have comp := ContinuousLinearMap.opNorm_comp_le (fderiv ℝ F (W z)) (fderiv ℝ W z)
  have factor : ‖fderiv ℝ F (W z)‖ = ‖deriv F (W z)‖ := by
    rw [(df.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv]
    rw [ContinuousLinearMap.norm_restrictScalars]
    simp
  calc
    _ ≤ (‖fderiv ℝ F (W z)‖ * ‖fderiv ℝ W z‖)^2 :=
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr comp
    _ = ‖deriv F (W z)‖ ^ 2 * ‖fderiv ℝ W z‖ ^ 2 := by rw [factor,mul_pow]
    _ ≤ ‖deriv F (W z)‖ ^ 2 * (K * |(fderiv ℝ W z).det|) :=
      mul_le_mul_of_nonneg_left bound (sq_nonneg _)
    _ = _ := by
      change _ = K * |LinearMap.det ((fderiv ℝ F (W z)).toLinearMap.comp (fderiv ℝ W z).toLinearMap)|
      rw [LinearMap.det_comp,abs_mul]
      change _ = K * (|(fderiv ℝ F (W z)).det| * |(fderiv ℝ W z).det|)
      rw [holomorphic_real_jacobian df,abs_of_nonneg (sq_nonneg (‖deriv F (W z)‖))]
      ring

end TwoAxisHelicoid.Paper
