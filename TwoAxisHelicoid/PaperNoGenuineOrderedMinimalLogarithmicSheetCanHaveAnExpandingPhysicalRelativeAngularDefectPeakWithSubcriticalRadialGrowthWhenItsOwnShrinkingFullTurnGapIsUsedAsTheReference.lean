import TwoAxisHelicoid.PaperTheRealAngularVelocityOfAnySequenceOfActualOrderedPhysicalMinimalLogarithmicGraphsAsymptoticallyEqualsItsOwnFullTurnMeanAfterAnyLocallyBoundedNormalizationWithSubcriticalRadialGrowth
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex MeasureTheory InnerProductSpace
open scoped Topology ContDiff
theorem no_sequence_of_true_ordered_minimal_sheets_with_vanishing_physical_slopes_can_have_a_genuine_relative_angular_defect_peak_after_paying_a_strictly_subcritical_surrounding_growth_envelope_against_its_actual_gap
    (l:Ultrafilter ℕ)(h:ℕ→ℂ→ℝ)(w:ℕ→ℂ){C k:ℝ}(cp:0<C)(k0:0≤k)(k1:k<1):
    let T:=2*Real.pi
    let A(i:ℕ)(z:ℂ):=fderiv ℝ (h i) (w i+z) I
    let D(i:ℕ)(z:ℂ):=h i (w i+z+T • I)-h i (w i+z)
    let a(i:ℕ):=|A i 0-D i 0/T|
    (∀i,0<D i 0 ∧ 0<a i) →
    (∀R:ℝ,∀ᶠ i in (l:Filter ℕ),∀z∈ball (0:ℂ) R,
       ContDiffAt ℝ ∞ (h i) (w i+z) ∧ coordinateMeanCurvature (logarithmicGraph (h i)) (w i+z)=0 ∧
       sublinearSepGradSq (h i) (w i+z)≤Real.exp (2*(w i+z).re)/4 ∧ 0<D i z ∧
       |A i z|≤C*Real.exp (k*‖z‖)*(a i / D i 0)*D i z) →
    (∀R:ℝ,∃B:ℝ,0≤B ∧ ∀s>0,∀ᶠ t in (l:Filter ℕ),∀z∈ball (0:ℂ) R,
      (∀j,|parabolicD j (h t) (w t+z)|≤ s *Real.exp (w t+z).re) ∧
         ∀i j,|parabolicD i (parabolicD j (h t)) (w t+z)|≤ B *Real.exp (w t+z).re) →
    False:=by
  intro T A D a pos envelope jets
  let F:=fun i=>normalizedMaterialAngularVelocity (h i) (w i) (a i)
  have rel:∀R>0,TendstoUniformlyOn (fun i z=>D i z/D i 0) (fun _=>1) (l:Filter ℕ) (closedBall (0:ℂ) R):=the_actual_relative_turn_increment_on_any_ordered_genuine_shallow_minimal_sheet_converges_to_one_uniformly_on_each_fixed_closed_logarithmic_disk l h w T (fun R=>(envelope R).mono (fun _ f z hz=>⟨(f _ hz).1.of_le (by norm_num),(f _ hz).2.1,(f _ hz).2.2.1,sub_pos.mp (f _ hz).2.2.2.1⟩))
  have control(R:ℝ):∀ᶠ i in (l:Filter ℕ),∀z∈ball (0:ℂ) R,|F i z|≤(2*C)*Real.exp (k*‖z‖):=by
    let S:=|R|+1
    have sp:0<S:=by dsimp only [S];positivity
    have larger:R≤S:=by dsimp only [S];linarith only [le_abs_self R]
    filter_upwards [envelope R,Metric.tendstoUniformlyOn_iff.mp (rel S sp) 1 zero_lt_one] with i field ratio z hz
    have frac:=ratio z (ball_subset_closedBall (ball_subset_ball larger hz))
    change |1-D i z/D i 0|<1 at frac
    have close:D i z/D i 0≤2:=by linarith only [(abs_lt.mp frac).1]
    have price:C*Real.exp (k*‖z‖)*(D i z/D i 0)≤C*Real.exp (k*‖z‖)*2:=mul_le_mul_of_nonneg_left close (mul_nonneg cp.le (Real.exp_pos _).le)
    have bd:|A i z|≤C*Real.exp (k*‖z‖)*(a i/D i 0)*D i z:=(field _ hz).2.2.2.2
    change |A i z/a i|≤_
    rw [abs_div,abs_of_pos (pos i).2]
    apply (div_le_iff₀ (pos i).2).mpr (bd.trans ?_)
    calc _=(C*Real.exp (k*‖z‖)*(D i z/D i 0))*a i:=by ring
         _≤(C*Real.exp (k*‖z‖)*2)*a i:=mul_le_mul_of_nonneg_right price (pos i).2.le
         _=_:=by ring
  let B:=2*C*Real.exp (k*T)
  have bp:0<B:=by dsimp only [B];positivity
  have rate(z:ℂ)(lo:0≤z.im)(hi:z.im≤T):∀ᶠ i in (l:Filter ℕ),|F i z|≤ B *Real.exp (k*|z.re|):=by
    have sum:‖z‖≤|z.re|+T:=by
      calc ‖z‖=‖(z.re:ℂ)+(z.im:ℂ)*I‖:=by rw [Complex.re_add_im]
           _≤‖(z.re:ℂ)‖+‖(z.im:ℂ)*I‖:=norm_add_le _ _
           _≤|z.re|+T:=by simpa [Real.norm_eq_abs,abs_of_nonneg lo] using add_le_add_left hi |z.re|
    filter_upwards [control (‖z‖+1)] with i bd
    apply (bd z (mem_ball_zero_iff.mpr (lt_add_one _))).trans
    calc 2*C*Real.exp (k*‖z‖)≤ 2*C*Real.exp (k*(|z.re|+T)):=by gcongr
         _=_:=by dsimp only [B];rw [mul_add,Real.exp_add];ring
  have tend:=for_true_physically_ordered_minimal_graphs_with_vanishing_normalized_slope_the_normalized_material_angular_derivative_agrees_with_the_true_full_turn_mean_at_every_fixed_offset_if_the_first_radial_mode_is_excluded l h w a (fun i=>(pos i).2) bp k0 k1 (fun R=>by
    refine ⟨2*C*Real.exp (k*R),?_⟩
    filter_upwards [envelope R,control R] with i fi con z hz
    obtain ⟨sm,cr,sh,ord,_⟩:=fi z hz
    exact ⟨sm,cr,sh,ord,(con z hz).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hz).le k0)) (by positivity))⟩) jets rate 0
  have one(i:ℕ):|F i 0-D i 0/a i/T|=1:=by
    change |A i 0/a i-D i 0/a i/T|=1
    rw [show A i 0/a i-D i 0/a i/T=(A i 0-D i 0/T)/a i by ring,abs_div,abs_of_pos (pos i).2]
    change a i/a i=1
    exact div_self (pos i).2.ne'
  have small:Tendsto (fun i=>|F i 0-D i 0/a i/T|) (l:Filter ℕ) (𝓝 0):=by simpa only [abs_zero] using tend.abs
  exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds.congr' (.of_forall (fun i=>(one i).symm))) small)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.no_sequence_of_true_ordered_minimal_sheets_with_vanishing_physical_slopes_can_have_a_genuine_relative_angular_defect_peak_after_paying_a_strictly_subcritical_surrounding_growth_envelope_against_its_actual_gap
