import TwoAxisHelicoid.PaperEveryMaterialSampleNearAPositivePlaneOfAnIsolatedUnmarkedBlowdownIsDetachedFromTheCoreInEveryBoundedObservationBall
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric
open scoped Topology RealInnerProductSpace

/-- Along the same marked sequence, any path from a fixed base point must
leave a ball whose radius is an arbitrarily large multiple of the marked
physical radius, while the scalar companion exceeds that same multiple. -/
theorem a_detached_fast_radial_record_simultaneously_has_superlinear_original_observations_and_superlinear_material_path_detours
    {M:Type*}[TopologicalSpace M](X:M→E3)(F:M→ℝ)(core:M){p:ℕ→M}
    {k:Filter ℕ}{d b:ℕ→ℝ}(positive:∀i,0<d i)(ds:Tendsto d k (𝓝 0))(bs:Tendsto b k (𝓝 0))
    {x:E3}(unit:‖x‖=1)(cv:Tendsto (fun i=>d i • X (p i)) k (𝓝 x))
    (mark:Tendsto (fun i=>b i*(d i*F (p i))) k (𝓝 1))
    (detached:∀D:ℝ,∀ᶠ i in k,p i∉connectedComponentIn ((fun q=>d i • X q) ⁻¹' ball 0 D) core):
    ∀H>0,∀ᶠ i in k,H<‖X (p i)‖ ∧ H*(1+‖X (p i)‖)< |F (p i)| ∧
      ∀γ:Path core (p i),∃t,H*(1+‖X (p i)‖)<‖X (γ t)‖:=by
  have rad:Tendsto (fun i=>d i*‖X (p i)‖) k (𝓝 1):=by
    simpa only [norm_smul,Real.norm_of_nonneg (positive _).le,unit] using cv.norm
  have envelope:Tendsto (fun i=>d i*(1+‖X (p i)‖)) k (𝓝 1):=by
    simpa only [mul_add,mul_one,zero_add] using ds.add rad
  intro H hp
  have h0:Tendsto (fun i=>d i*H) k (𝓝 0):=by simpa only [zero_mul] using ds.mul_const H
  have small:Tendsto (fun i=>|b i| * (d i*(1+‖X (p i)‖))*H) k (𝓝 0):=by
    simpa only [abs_zero,zero_mul] using ((bs.abs.mul envelope).mul_const H)
  have large:Tendsto (fun i=>|b i*(d i*F (p i))|) k (𝓝 1):=by simpa only [abs_one] using mark.abs
  filter_upwards [h0.eventually_lt rad zero_lt_one,small.eventually_lt large zero_lt_one,
    envelope.eventually_lt_const (by norm_num: (1:ℝ)<2),detached (2*H)] with i hi strong width missing
  refine ⟨(mul_lt_mul_iff_right₀ (positive i)).mp hi,?_,?_⟩
  · rw [abs_mul,abs_mul,abs_of_pos (positive i)] at strong
    by_contra bad
    have le:=mul_le_mul_of_nonneg_left (le_of_not_gt bad) (mul_nonneg (abs_nonneg (b i)) (positive i).le)
    linarith only [strong,le]
  · intro γ
    by_contra bad
    push Not at bad
    apply missing
    refine (isPreconnected_range γ.continuous).subset_connectedComponentIn γ.source_mem_range ?_ γ.target_mem_range
    rintro _ ⟨t,rfl⟩
    change d i • X (γ t)∈ball (0:E3) (2*H)
    rw [mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg (positive i).le]
    calc
      d i*‖X (γ t)‖≤d i*(H*(1+‖X (p i)‖)):=mul_le_mul_of_nonneg_left (bad t) (positive i).le
      _=(d i*(1+‖X (p i)‖))*H:=by ring
      _<2*H:=mul_lt_mul_of_pos_right width hp
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_detached_fast_radial_record_simultaneously_has_superlinear_original_observations_and_superlinear_material_path_detours
