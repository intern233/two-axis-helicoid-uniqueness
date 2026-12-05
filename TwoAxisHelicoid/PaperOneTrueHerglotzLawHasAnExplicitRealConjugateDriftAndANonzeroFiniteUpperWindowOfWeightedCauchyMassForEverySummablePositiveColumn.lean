import TwoAxisHelicoid.PaperTheUncompensatedOddCauchyResponseOfTheTrueHerglotzBoundaryLawTendsToZeroAlongEachAscendingColumnWithItsActualSamplingMoments
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex MeasureTheory InnerProductSpace
open MeasureTheory.Measure
open scoped Topology ENNReal BigOperators
/-- Any nonzero Borel measure has positive mass on an upper ray with endpoint below an arbitrarily prescribed finite threshold. -/
theorem a_nonzero_real_measure_has_nonzero_mass_on_some_upper_ray_below_every_finite_threshold
    (μ:Measure ℝ)(nz:μ≠0)(a:ℝ):∃l≤a,μ (Ici l)≠0:=by
  by_contra! empty
  have cover:(⋃n:ℕ,Ici (a-n))=univ:=by
    apply eq_univ_of_forall
    intro s
    obtain ⟨n,h⟩:=exists_nat_gt (a-s)
    exact mem_iUnion.mpr ⟨n,show a-n≤s by linarith⟩
  apply nz
  apply measure_univ_eq_zero.mp
  rw [←cover]
  exact measure_iUnion_null (fun n=>empty _ (by linarith [Nat.cast_nonneg n (α:=ℝ)]))
/-- After removing the uniquely determined real drift, the imaginary data are precisely the negative odd Cauchy responses of one nonzero measure with finite mass on every upper ray. -/
theorem the_true_right_herglotz_conjugate_on_a_summable_positive_column_equals_one_fixed_real_drift_minus_the_uncompensated_odd_response_of_one_nonzero_boundary_measure
    (G:ℂ→ℂ)(an:AnalyticOnNhd ℂ G {w|0<w.re})(pos:∀w,0<w.re→0<(G w).re)
    (w:ℕ→ℂ){e M B:ℝ}(ep:0<e)(bp:0<B)(wall:∀k,e≤(w k).re ∧ (w k).re≤M)
    (step:∀k,(w (k+1)).im≤(w k).im+B)(rise:Tendsto (fun k=>(w k).im) atTop atTop)
    (reach:∀k,|(w k).im|≤B*(k+1))(sum:Summable fun k=>(G (w k)).re):
    ∃(d:ℝ)(μ:Measure ℝ),μ≠0 ∧ (∀l:ℝ,μ (Ici l)≠⊤) ∧
      (∀k,Integrable (fun s=>rightPlaneOddCauchyKernel (w k).re ((w k).im-s)) μ) ∧
      (∀k,(G (w k)).im=d-(G 1).re*∫s,rightPlaneOddCauchyKernel (w k).re ((w k).im-s) ∂μ) ∧
      Tendsto (fun k=>∫s,rightPlaneOddCauchyKernel (w k).re ((w k).im-s) ∂μ) atTop (𝓝 0):=by
  obtain ⟨ν,mf,nv,first,quadratic,rep⟩:=a_positive_holomorphic_right_halfplane_function_with_summable_real_column_values_has_zero_affine_atom_and_one_nonzero_real_herglotz_law_with_all_the_required_moments G an pos w ep bp wall step rise reach sum
  let _:=mf
  let ρ(s:ℝ):ℝ≥0∞:=ENNReal.ofReal (1+s^2)
  let μ:=ν.withDensity ρ
  have rm:Measurable ρ:=by unfold ρ;fun_prop
  have rt(s:ℝ):ρ s<⊤:=ENNReal.ofReal_lt_top
  have rr(s:ℝ):(ρ s).toReal=1+s^2:=ENNReal.toReal_ofReal (by positivity)
  have idint:Integrable id ν:=first.mono' continuous_id.aestronglyMeasurable (Eventually.of_forall fun _=>le_rfl)
  let K(k:ℕ)(s:ℝ):ℝ:=rightPlaneOddCauchyKernel (w k).re ((w k).im-s)
  have e(k:ℕ)(s:ℝ):(1+s^2)*K k s= -(normalizedRightCauchy (w k) s).im-s:=by
    rw [normalizedRightCauchy_im]
    dsimp only [K,rightPlaneOddCauchyKernel]
    ring
  have wi(k:ℕ):Integrable (fun s=>(1+s^2)*K k s) ν:=by
    rw [show (fun s=>(1+s^2)*K k s)=(fun s=> -(normalizedRightCauchy (w k) s).im-s) from funext (e k)]
    exact (rep _ (ep.trans_le (wall k).1)).1.im.neg.sub idint
  have mi(k:ℕ):Integrable (K k) μ:=by
    apply (integrable_withDensity_iff_integrable_smul' rm (Eventually.of_forall rt)).2
    simpa only [rr,smul_eq_mul] using wi k
  have integraleq(k:ℕ):(∫s,K k s ∂μ)=∫s,(1+s^2)*K k s ∂ν:=by
    rw [show μ=ν.withDensity ρ from rfl,integral_withDensity_eq_integral_toReal_smul rm (Eventually.of_forall rt)]
    simp only [rr,smul_eq_mul]
  have minor:ν≤μ:=by
    have cmp:(1:ℝ→ℝ≥0∞)≤ᵐ[ν]ρ:=Eventually.of_forall (fun s=>by
      change 1≤ENNReal.ofReal (1+s^2)
      exact_mod_cast (ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg s] : (1:ℝ)≤1+s^2)))
    simpa only [withDensity_one] using withDensity_mono cmp
  have nz:μ≠0:=fun h=>nv (le_antisymm (h▸minor) (by exact bot_le))
  let d:ℝ:=(G 1).im-(G 1).re*∫s,s ∂ν
  refine ⟨d,μ,nz,?_,mi,?_,?_⟩
  · intro l
    rw [show μ=ν.withDensity ρ from rfl,withDensity_apply _ measurableSet_Ici]
    dsimp only [ρ]
    rw [←ofReal_integral_eq_lintegral_ofReal (quadratic l) (Eventually.of_forall fun s=>by positivity)]
    exact ENNReal.ofReal_ne_top
  · intro k
    have vi:Integrable (fun s=>(normalizedRightCauchy (w k) s).im) ν:=(rep _ (ep.trans_le (wall k).1)).1.im
    have ie: (∫s,K k s ∂μ)= -(∫s,normalizedRightCauchy (w k) s ∂ν).im-∫s,s ∂ν:=by
      rw [integraleq,show (fun s=>(1+s^2)*K k s)=(fun s=> -(normalizedRightCauchy (w k) s).im-s) from funext (e k)]
      have tt:(∫s, -(normalizedRightCauchy (w k) s).im-s ∂ν)=(∫s,-(normalizedRightCauchy (w k) s).im ∂ν)-∫s,s ∂ν:=integral_sub vi.neg idint
      rw [tt,integral_neg]
      have h:(∫s,(normalizedRightCauchy (w k) s).im ∂ν)=(∫s,normalizedRightCauchy (w k) s ∂ν).im:=integral_im (rep _ (ep.trans_le (wall k).1)).1
      rw [h]
    have im:=congrArg Complex.im (rep _ (ep.trans_le (wall k).1)).2
    simp [Complex.mul_im] at im
    change (G (w k)).im=d-(G 1).re*∫s,K k s ∂μ
    rw [ie,im]
    dsimp only [d]
    ring
  · have lim:=along_a_true_ascending_bounded_width_sampling_column_the_integrated_uncompensated_odd_cauchy_response_of_its_boundary_law_tends_to_zero ν _ _ ep (fun k=>(wall k).1) rise first (quadratic 0)
    exact lim.congr (fun k=>(integraleq k).symm)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_true_right_herglotz_conjugate_on_a_summable_positive_column_equals_one_fixed_real_drift_minus_the_uncompensated_odd_response_of_one_nonzero_boundary_measure
