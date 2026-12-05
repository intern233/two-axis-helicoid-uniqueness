import TwoAxisHelicoid.PaperThePositiveHolomorphicHeightOnARadiallyShrunkDiskIsExactlyThePoissonIntegralOfItsOwnPhysicalRadialProbabilityValuesOnTheFixedAngleSpace
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex MeasureTheory InnerProductSpace
open scoped Topology ENNReal BigOperators
/-- The radial probability laws on one compact angular interval admit a genuine common weak limit. Its fixed Poisson kernel integrals recover the real part of the original positive holomorphic function at every point of the open disk simultaneously. -/
theorem every_positive_holomorphic_function_on_the_full_unit_disk_has_one_actual_probability_measure_representing_its_real_part_on_the_entire_disk
    (F:ℂ→ℂ)(an:AnalyticOnNhd ℂ F (ball (0:ℂ) 1))(positive:∀z∈ball (0:ℂ) 1,0<(F z).re):
    ∃μ:ProbabilityMeasure HerglotzAngle,∀z∈ball (0:ℂ) 1,(F z).re=(F 0).re*(∫t,(angularHerglotzKernel z t).re ∂(μ:Measure HerglotzAngle)):=by
  classical
  let r(k:ℕ):ℝ:=1-1/((k:ℝ)+2)
  have rp(k:ℕ):0<r k:=by
    dsimp only [r]
    have pos:0<(k:ℝ)+2:=by positivity
    have :=(div_lt_one pos).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) k] : (1:ℝ)<k+2)
    linarith
  have r1(k:ℕ):r k<1:=by
    dsimp only [r]
    have :0<1/((k:ℝ)+2):=by positivity
    linarith
  have grow:Tendsto (fun k:ℕ=>(k:ℝ)+2) atTop atTop:=tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have zero:=tendsto_inv_atTop_zero.comp grow
  have near:Tendsto r atTop (𝓝 1):=by simpa only [r,one_div,Function.comp_apply,sub_zero] using (tendsto_const_nhds (x:=(1:ℝ))).sub zero
  choose ν data using fun i=>every_positive_holomorphic_disk_has_on_each_interior_radius_an_actual_probability_measure_representing_its_real_part_on_the_whole_rescaled_disk_by_fixed_unit_poisson_kernels F an positive (rp i) (r1 i)
  let l:Ultrafilter ℕ:=Ultrafilter.of atTop
  have finer:(l:Filter ℕ)≤atTop:=Ultrafilter.of_le _
  obtain ⟨μ,_,weak⟩:=(isCompact_univ (X:=ProbabilityMeasure HerglotzAngle)).ultrafilter_le_nhds' (l.map ν) (show (univ:Set (ProbabilityMeasure HerglotzAngle))∈(l.map ν:Filter _) from univ_mem)
  have lim:Tendsto ν (l:Filter ℕ) (𝓝 μ):=weak
  refine ⟨μ,?_⟩
  intro z hz
  let k:BoundedContinuousFunction HerglotzAngle ℝ:=BoundedContinuousFunction.mkOfCompact ⟨fun t=>(angularHerglotzKernel z t).re,Complex.continuous_re.comp (continuous_angularHerglotzKernel hz)⟩
  have conv:=ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp lim k
  have right:= (tendsto_const_nhds (x:=(F 0).re)).mul conv
  have rz:Tendsto (fun i=>(r i:ℂ)*z) (l:Filter ℕ) (𝓝 z):=by simpa only [Function.comp_apply,Complex.ofReal_one,one_mul] using (Complex.continuous_ofReal.continuousAt.tendsto.comp (near.mono_left finer)).mul_const z
  have left:Tendsto (fun i=>(F ((r i:ℂ)*z)).re) (l:Filter ℕ) (𝓝 (F z).re):=Complex.continuous_re.continuousAt.tendsto.comp ((an z hz).continuousAt.tendsto.comp rz)
  exact tendsto_nhds_unique left (right.congr (fun i=>(data i z hz).symm))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_positive_holomorphic_function_on_the_full_unit_disk_has_one_actual_probability_measure_representing_its_real_part_on_the_entire_disk
