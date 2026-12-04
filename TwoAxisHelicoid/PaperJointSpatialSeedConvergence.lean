import TwoAxisHelicoid.PaperUniformRawNormal
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric
open scoped Topology

theorem locally_uniform_joint_at_regular_point {ι A B : Type*} [TopologicalSpace A] [PseudoMetricSpace B]
    {l : Filter ι} {Z : ι → A → B} {G : A → B} {U : Set A} (op : IsOpen U)
    (loc : TendstoLocallyUniformlyOn Z G l U) {x : A} (hx : x ∈ U) (ct : ContinuousAt G x) :
    Tendsto (fun k : ι × A => Z k.1 k.2) (l ×ˢ 𝓝 x) (𝓝 (G x)) := by
  have uniform : TendstoUniformlyOnFilter Z G l (𝓝 x) := by
    simpa only [op.nhdsWithin_eq hx] using (tendstoLocallyUniformlyOn_iff_filter.mp loc x hx)
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  have eg : Tendsto (fun k : ι × A => G k.2) (l ×ˢ 𝓝 x) (𝓝 (G x)) := ct.tendsto.comp tendsto_snd
  filter_upwards [Metric.tendstoUniformlyOnFilter_iff.mp uniform (ε/2) (half_pos ep),
    eg (ball_mem_nhds (G x) (half_pos ep))] with k near out
  have tri := dist_triangle (Z k.1 k.2) (G k.2) (G x)
  rw [dist_comm (Z k.1 k.2) (G k.2)] at tri
  exact tri.trans_lt (by linarith only [near,mem_ball.mp out])

theorem signed_normal_on_joint_parameters {ι P A M E : Type*} [PseudoMetricSpace P] [PseudoMetricSpace E]
    {l : Filter ι} {t : Filter A} {X : ι → M → P} {R : M → E}
    {x : P} {n : E} (uniform : ∀ ε > 0, ∃ ρ > 0, ∀ᶠ j in l, ∀ q, dist (X j q) x < ρ → dist (R q) n < ε)
    (π : ι → A → M) (loc : Tendsto (fun k : ι × A => X k.1 (π k.1 k.2)) (l ×ˢ t) (𝓝 x)) :
    Tendsto (fun k : ι × A => R (π k.1 k.2)) (l ×ˢ t) (𝓝 n) := by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  obtain ⟨ρ,rp,evt⟩ := uniform ε ep
  filter_upwards [tendsto_fst.eventually evt,loc (ball_mem_nhds x rp)] with k same near
  exact same _ near

theorem joint_physical_seeds_escape_compact {ι A M E : Type*} [TopologicalSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ι} {t : Filter A} {P : M → E} (ct : Continuous P) {K : Set M} (ck : IsCompact K)
    {a : ι → ℝ} (small : Tendsto a l (𝓝 0)) {x : E} (origin : x ≠ 0)
    (π : ι → A → M) (loc : Tendsto (fun k : ι × A => a k.1 • P (π k.1 k.2)) (l ×ˢ t) (𝓝 x)) :
    ∀ᶠ k : ι × A in l ×ˢ t, π k.1 k.2 ∉ K := by
  obtain ⟨b,bound⟩ := (ck.image ct).isBounded.subset_ball (0:E)
  let C := max 1 b
  have xp := norm_pos_iff.mpr origin
  have vanish : Tendsto (fun j => ‖a j‖ * C) l (𝓝 0) := by
    simpa only [norm_zero,zero_mul] using small.norm.mul_const C
  have high := loc.norm (Ioi_mem_nhds (half_lt_self xp))
  have low : ∀ᶠ k : ι × A in l ×ˢ t, ‖a k.1‖ * C < ‖x‖/2 := (show Tendsto (Prod.fst : ι × A → ι) (l ×ˢ t) l from tendsto_fst).eventually (vanish (Iio_mem_nhds (half_pos xp)))
  filter_upwards [high,low] with k big tiny
  intro qk
  have pk := bound (mem_image_of_mem P qk)
  have ub : ‖P (π k.1 k.2)‖ ≤ C := (show ‖P (π k.1 k.2)‖ < b by simpa only [mem_ball,dist_zero_right] using pk).le.trans (le_max_right _ _)
  change ‖x‖/2 < ‖a k.1 • P (π k.1 k.2)‖ at big
  rw [norm_smul] at big
  exact not_lt_of_ge (big.le.trans (mul_le_mul_of_nonneg_left ub (norm_nonneg _))) tiny
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.joint_physical_seeds_escape_compact

