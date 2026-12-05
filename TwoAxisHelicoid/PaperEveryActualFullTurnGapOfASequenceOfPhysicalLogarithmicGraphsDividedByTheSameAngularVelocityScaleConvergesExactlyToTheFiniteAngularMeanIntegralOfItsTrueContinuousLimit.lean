import TwoAxisHelicoid.PaperEachLocallyBoundedNormalizationOfTheAngularVelocityOfActualShallowPhysicalMinimalGraphsOnMovingLogarithmicWindowsHasAContinuousLocallyUniformLimitWithoutAssumingAnyAngularDerivativeBoundsOfHigherOrder
import TwoAxisHelicoid.PaperCompactUniformTestIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex MeasureTheory
open scoped Topology ContDiff Interval
theorem the_full_turn_height_increment_divided_by_the_same_true_angular_velocity_scale_converges_to_the_exact_integral_of_the_locally_uniform_angular_limit
    (l:Ultrafilter ℕ)(h:ℕ→ℂ→ℝ)(w:ℕ→ℂ)(a:ℕ→ℝ)(v:ℂ→ℝ)(cv:Continuous v)
    (sm:∀R:ℝ,∀ᶠ i in (l:Filter ℕ),∀z∈ball (0:ℂ) R,ContDiffAt ℝ 2 (h i) (w i+z))
    (conv:TendstoLocallyUniformlyOn (fun i=>normalizedMaterialAngularVelocity (h i) (w i) (a i)) v (l:Filter ℕ) univ)
    (z:ℂ){T:ℝ}(tp:0<T):
    Tendsto (fun i=>(h i (w i+(z+T • I))-h i (w i+z))/a i) (l:Filter ℕ) (𝓝 (∫t in 0..T,v (z+t • I))):=by
  let γ(t:ℝ):=z+t • I
  have cg:Continuous γ:=continuous_const.add (continuous_id.smul continuous_const)
  let K:=γ '' Icc 0 T
  have ck:IsCompact K:=isCompact_Icc.image cg
  obtain ⟨B,bd⟩:=ck.exists_bound_of_continuousOn (f:=id) continuous_id.continuousOn
  have domain(t:ℝ)(ht:t∈Icc 0 T):γ t∈ball (0:ℂ) (B+1):=mem_ball_zero_iff.mpr ((bd (γ t) (mem_image_of_mem _ ht)).trans_lt (lt_add_one _))
  let f(i:ℕ)(t:ℝ):=normalizedMaterialAngularVelocity (h i) (w i) (a i) (γ t)
  let g(t:ℝ):=v (γ t)
  let path(i:ℕ)(t:ℝ):=h i (w i+γ t)/a i
  have fld:∀ᶠ i in (l:Filter ℕ),ContinuousOn (f i) (Icc 0 T) ∧ ∀t∈Icc 0 T,HasDerivAt (path i) (f i t) t:=by
    filter_upwards [sm (B+1)] with i good
    have line(t:ℝ):HasDerivAt (fun s:ℝ=>w i+γ s) I t:=by
      simpa only [γ,one_smul] using (((hasDerivAt_id' t).smul_const I).const_add z |>.const_add (w i))
    constructor
    · intro t ht
      let A(x:ℂ):=fderiv ℝ (h i) x I
      have s:ContDiffAt ℝ 1 A (w i+γ t):=((good _ (domain t ht)).fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const
      have ca:ContinuousAt (fun t:ℝ=>A (w i+γ t)) t:=ContinuousAt.comp' (g:=A) (f:=fun t:ℝ=>w i+γ t) s.continuousAt (line t).continuousAt
      exact (ca.div_const (a i)).continuousWithinAt
    · intro t ht
      exact (((good _ (domain t ht)).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (line t)).div_const (a i)
  have each:∀ᶠ i in (l:Filter ℕ),IntegrableOn (f i) (Ioc 0 T) volume:=fld.mono fun _ hi=>hi.1.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have uc: TendstoUniformlyOn (fun i=>normalizedMaterialAngularVelocity (h i) (w i) (a i)) v (l:Filter ℕ) K:=(tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact ck).mp (conv.mono (subset_univ _))
  have actu:TendstoUniformlyOn f g (l:Filter ℕ) (Ioc 0 T):=by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε ep
    exact (Metric.tendstoUniformlyOn_iff.mp uc ε ep).mono (fun i b t ht=>b _ (mem_image_of_mem _ (Ioc_subset_Icc_self ht)))
  have iv:=test_set_integrals_tendsto_of_uniform_convergence (μ:=volume) (S:=Ioc 0 T) (measure_Ioc_lt_top (a:=0) (b:=T)) (l:Filter ℕ) ((cv.comp cg).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self) each actu
  rw [intervalIntegral.integral_of_le tp.le]
  apply iv.congr'
  filter_upwards [fld] with i hi
  have int:IntervalIntegrable (f i) volume 0 T:=hi.1.intervalIntegrable_of_Icc tp.le
  have eq:=intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=path i) (f':=f i) (fun t ht=>hi.2 t (by simpa [uIcc_of_le tp.le] using ht)) int
  rw [intervalIntegral.integral_of_le tp.le] at eq
  simpa only [path,γ,zero_smul,add_zero,sub_div] using eq
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_full_turn_height_increment_divided_by_the_same_true_angular_velocity_scale_converges_to_the_exact_integral_of_the_locally_uniform_angular_limit
