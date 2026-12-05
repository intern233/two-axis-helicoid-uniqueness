import TwoAxisHelicoid.PaperPositivePoissonSamplingOnAnUnboundedColumnControlsTheFirstBoundaryMomentAndTheEntireUpperBoundarySecondMomentByItsPointwiseNonnegativeSeries
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex MeasureTheory InnerProductSpace
open scoped Topology ENNReal BigOperators
/-- Tonelli gives a single integrable real majorant almost everywhere for all finite partial sums of nonnegative integrable functions whose integrals are summable. -/
theorem positive_summable_integrals_supply_one_actual_integrable_majorant_of_all_finite_sums
    {X:Type*}[MeasurableSpace X](μ:Measure X)(p:ℕ→X→ℝ)(nn:∀k s,0≤p k s)
    (fi:∀k,Integrable (p k) μ)(sum:Summable (fun k=>∫s,p k s ∂μ)):
    ∃g:X→ℝ, Integrable g μ ∧ ∀ᵐs ∂μ,∀T:Finset ℕ,∑k∈T,p k s≤g s:=by
  let P(s:X):ℝ≥0∞:=∑'k,ENNReal.ofReal (p k s)
  have am(k:ℕ):AEMeasurable (fun s=>ENNReal.ofReal (p k s)) μ:=ENNReal.measurable_ofReal.comp_aemeasurable (fi k).aemeasurable
  have m:AEMeasurable P μ:=AEMeasurable.tsum am
  have none:∫⁻s,P s ∂μ≠⊤:=by
    dsimp only [P]
    rw [lintegral_tsum am]
    simp_rw [←ofReal_integral_eq_lintegral_ofReal (fi _) (Eventually.of_forall (nn _))]
    rw [←ENNReal.ofReal_tsum_of_nonneg (fun k=>integral_nonneg (nn k)) sum]
    exact ENNReal.ofReal_ne_top
  refine ⟨fun s=>(P s).toReal,integrable_toReal_of_lintegral_ne_top m none,?_⟩
  filter_upwards [ae_lt_top' m none] with s hs T
  have cmp:=ENNReal.toReal_mono hs.ne (ENNReal.sum_le_tsum (f:=fun k=>ENNReal.ofReal (p k s)) T)
  simpa only [ENNReal.toReal_sum (fun _ _=>ENNReal.ofReal_ne_top),ENNReal.toReal_ofReal (nn _ _)] using cmp
/-- Finite total real Poisson response on a bounded-width, coarsely increasing sampling column forces a genuine first absolute moment everywhere and full second moment on the upper boundary ray. -/
theorem summable_integrals_of_true_normalized_right_poisson_samples_force_integrable_first_moment_and_finite_upper_quadratic_boundary_mass
    (ν:Measure ℝ)[IsFiniteMeasure ν](x y:ℕ→ℝ){e M B:ℝ}(ep:0<e)(bp:0<B)(wall:∀k,e≤x k ∧ x k≤M)
    (step:∀k,y (k+1)≤y k+B)(unbounded:Tendsto y atTop atTop)(reach:∀k,|y k|≤B*(k+1))
    (fi:∀k,Integrable (columnNormalizedPoisson (x k) (y k)) ν)
    (sum:Summable fun k=>∫s,columnNormalizedPoisson (x k) (y k) s ∂ν):
    Integrable (fun s:ℝ=>|s|) ν ∧ IntegrableOn (fun s:ℝ=>1+s^2) (Ici (y 0)) ν:=by
  obtain ⟨g,gi,major⟩:=positive_summable_integrals_supply_one_actual_integrable_majorant_of_all_finite_sums ν _ (fun k s=>columnNormalizedPoisson_nonneg (ep.trans_le (wall k).1) _ _) fi sum
  have Mpos:=ep.trans_le ((wall 0).1.trans (wall 0).2)
  let C:=2*(M^2+(B+1)^2)/e
  have cp:0<C:=by unfold C;positivity
  refine ⟨((integrable_const (μ:=ν) (1:ℝ)).add (gi.const_mul C)).mono' (by fun_prop) ?_,?_⟩
  · filter_upwards [major] with s bound
    obtain ⟨n,q⟩:=a_linearly_growing_column_controls_the_first_absolute_boundary_moment_pointwise_by_a_finite_partial_sum_of_its_normalized_poisson_kernels x y ep bp wall reach s
    change |s|-1≤C*_ at q
    rw [Real.norm_eq_abs,abs_abs]
    change |s|≤1+C*g s
    linarith [mul_le_mul_of_nonneg_left (bound (Finset.range n)) cp.le]
  · let D:=(M^2+B^2)/e
    have dp:0<D:=by unfold D;positivity
    refine (gi.restrict.const_mul D).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_of_ae major,ae_restrict_mem measurableSet_Ici] with s bound hs
    obtain ⟨k,pk⟩:=a_column_with_bounded_vertical_steps_controls_the_full_quadratic_boundary_weight_on_the_upper_ray x y ep bp wall step unbounded hs
    have gk:columnNormalizedPoisson (x k) (y k) s≤g s:=by simpa using bound {k}
    have suff:=mul_le_mul_of_nonneg_left (pk.trans gk) dp.le
    have id:D*((1+s^2)*e/(M^2+B^2))=1+s^2:=by dsimp only [D];field_simp
    rw [id] at suff
    simpa only [Real.norm_eq_abs,abs_of_nonneg (by positivity : (0:ℝ)≤1+s^2)] using suff
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.positive_summable_integrals_supply_one_actual_integrable_majorant_of_all_finite_sums
#print axioms TwoAxisHelicoid.Paper.summable_integrals_of_true_normalized_right_poisson_samples_force_integrable_first_moment_and_finite_upper_quadratic_boundary_mass
