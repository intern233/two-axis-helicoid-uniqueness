import TwoAxisHelicoid.PaperAlongOneOriginalUltrafilterEverySequenceOfPrimaryHotMarksAndEveryPointOfEachExpandingCompactPrimarySupportWindowCanBeResampledTogetherAtTheirPrescribedMagnificationWithVanishingRelativeErrors
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

theorem on_one_ultrafilter_resampling_both_the_core_and_a_primary_mark_with_vanishing_scale_relative_errors_preserves_its_true_normalized_position_and_positive_height_window
    (l:Ultrafilter ℕ){u v c:ℕ→E3}{t e:ℕ→ℝ}(tp:∀i,0<t i)(ez:Tendsto e (l:Filter ℕ) (𝓝 0))
    {w n:E3}(wh:inner ℝ w n=0){C H₀ H₁:ℝ}
    (bound:∀i,dist (u i) w≤C*t i)(level:∀i,inner ℝ (u i) n∈Icc (H₀*t i) (H₁*t i))
    (center:∀ᶠ i in (l:Filter ℕ),dist (c i) w≤t i*e i)
    (near:∀ᶠ i in (l:Filter ℕ),dist (v i) (u i)≤t i*e i):
    ∃z:E3,‖z‖≤C ∧ inner ℝ z n∈Icc H₀ H₁ ∧
      Tendsto (fun i=>(t i)⁻¹ • (u i-w)) (l:Filter ℕ) (𝓝 z) ∧
      Tendsto (fun i=>(t i)⁻¹ • (v i-c i)) (l:Filter ℕ) (𝓝 z):=by
  let P:=fun i=>(t i)⁻¹ • (u i-w)
  have norm(i:ℕ):‖P i‖≤C:=by
    rw [show ‖P i‖=(dist (u i) w)/(t i) by rw [dist_eq_norm,div_eq_inv_mul];exact norm_smul_of_nonneg (inv_pos.mpr (tp i)).le _]
    exact (div_le_iff₀ (tp i)).mpr (bound i)
  have bounded:closedBall (0:E3) C∈l.map P:=show ∀ᶠ i in (l:Filter ℕ),P i∈closedBall (0:E3) C from Eventually.of_forall (fun i=>mem_closedBall_zero_iff.mpr (norm i))
  obtain ⟨z,zm,cv⟩:=(isCompact_closedBall (0:E3) C).ultrafilter_le_nhds' (l.map P) bounded
  have lim:Tendsto P (l:Filter ℕ) (𝓝 z):=cv
  have hz:inner ℝ z n∈Icc H₀ H₁:=by
    apply isClosed_Icc.mem_of_tendsto (lim.inner (tendsto_const_nhds (x:=n)))
    refine Eventually.of_forall (fun i=>?_)
    have eq:inner ℝ (P i) n=inner ℝ (u i) n/(t i):=by dsimp only [P];rw [real_inner_smul_left,inner_sub_left,wh,sub_zero,div_eq_inv_mul]
    rw [eq]
    exact ⟨(le_div_iff₀ (tp i)).mpr (level i).1,(div_le_iff₀ (tp i)).mpr (level i).2⟩
  have van {q p:ℕ→E3}(hyp:∀ᶠ i in (l:Filter ℕ),dist (q i) (p i)≤t i*e i):
      Tendsto (fun i=>(t i)⁻¹ • (q i-p i)) (l:Filter ℕ) (𝓝 0):=by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) _ ez
    filter_upwards [hyp] with i hi
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr (tp i)).le,←dist_eq_norm,←div_eq_inv_mul]
    exact (div_le_iff₀ (tp i)).mpr (mul_comm (t i) (e i) ▸ hi)
  have total: Tendsto (fun i=>(P i+(t i)⁻¹ • (v i-u i))-(t i)⁻¹ • (c i-w)) (l:Filter ℕ) (𝓝 z):=by
    simpa only [add_zero,sub_zero] using (lim.add (van near)).sub (van center)
  refine ⟨z,mem_closedBall_zero_iff.mp zm,hz,lim,total.congr (fun i=>?_)⟩
  dsimp only [P]
  rw [←smul_add,←smul_sub]
  congr 1;abel
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.on_one_ultrafilter_resampling_both_the_core_and_a_primary_mark_with_vanishing_scale_relative_errors_preserves_its_true_normalized_position_and_positive_height_window
