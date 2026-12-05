import TwoAxisHelicoid.PaperNoSequenceOfFinishedRelativeAngularDeficitPeaksCanEscapeToInfinityInAnOrderedTrueHolomorphicHeightWhenTheSurroundingPeakEnvelopeIsBelowTheFirstAngularMode
import TwoAxisHelicoid.PaperAQuadraticAngularLossAndAnyStrictlySubunitExponentialRadialBoundDoNotObstructDeepRelativePeakSelectionForSeedsWhoseHorizontalDepthDominatesTheirLogAngularSize
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Metric Topology
open scoped Topology
/-- The real angular derivative is compared with the actual inter-sheet increment, allowing that increment to shrink at infinity. The window expands exponentially in the true logarithmic radius. -/
theorem for_any_ordered_holomorphic_height_with_subcritical_radial_angular_derivative_growth_the_actual_angular_derivative_uniformly_approaches_its_one_turn_average_relative_to_its_own_gap_on_exponentially_wide_angular_windows
    (F:ℂ→ℂ)(af:AnalyticOnNhd ℂ F {z|0<z.re})(order:∀z:ℂ,0<z.re → 0<(actualComplexFullTurnGap F z).re)
    {B α:ℝ}(bp:0<B)(a0:0≤α)(a1:α<1)(angular:∀z:ℂ,1≤z.re → |actualAngularHeightDerivative F z|≤B*Real.exp (α*z.re)):
    ∃δ>0,∀ε>0,∃X:ℝ,∀z:ℂ,X<z.re → 1+‖z‖≤Real.exp (δ*z.re) →
       |actualAngularHeightDerivative F z-(actualComplexFullTurnGap F z).re/(2*Real.pi)|<ε*(actualComplexFullTurnGap F z).re:=by
  let θ:ℝ:=(α+1)/2
  have θp:0<θ:=by dsimp only [θ];linarith
  have gap:α<θ:=by dsimp only [θ];linarith
  have θ1:θ<1:=by dsimp only [θ];linarith
  refine ⟨θ/8,div_pos θp (by norm_num),?_⟩
  intro ε ep
  by_contra! bad
  have chooseBad(i:ℕ):∃z:ℂ,(i:ℝ)+2<z.re ∧ 1+‖z‖≤Real.exp (θ/8*z.re) ∧ ε ≤ relativeActualAngularHeightDeficit F z:=by
    obtain ⟨z,hz,s,fail⟩:=bad ((i:ℝ)+2)
    have dp:=order z (by linarith only [hz,Nat.cast_nonneg (α:=ℝ) i])
    exact ⟨z,hz,s,(le_div_iff₀ dp).mpr fail⟩
  choose s far window hit using chooseBad
  let l:Ultrafilter ℕ:=Ultrafilter.of atTop
  have lim:Tendsto (fun i=>(s i).re) (l:Filter ℕ) atTop:=by
    apply Tendsto.mono_left _ (Ultrafilter.of_le _)
    apply tendsto_atTop_mono (f:=fun i:ℕ=>(i:ℝ)) (fun i=>(by linarith only [far i]))
    exact tendsto_natCast_atTop_atTop
  have control:Tendsto (fun i=>(1+‖s i‖)^2*Real.exp (-(θ/2)*(s i).re)) (l:Filter ℕ) (𝓝 0):=by
    have major:Tendsto (fun i=>Real.exp ((-θ/4)*(s i).re)) (l:Filter ℕ) (𝓝 0):=Real.tendsto_exp_atBot.comp (lim.const_mul_atTop_of_neg (by linarith))
    apply squeeze_zero' (.of_forall (fun i=>mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)) _ major
    apply Eventually.of_forall
    intro i
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity:0≤1+‖s i‖) (window i) 2) (Real.exp_pos _).le).trans_eq
    rw [←Real.exp_nat_mul,←Real.exp_add];congr 1;push_cast;ring
  obtain ⟨C,cp,grow⟩:=the_true_angular_height_derivative_bound_and_strict_physical_turn_order_on_the_whole_exterior_log_halfplane_bound_the_relative_angular_deficit_by_only_a_quadratic_angular_factor F af order bp angular
  obtain ⟨w,pos,depth,near⟩:=a_quadratic_angular_loss_and_subcritical_radial_exponential_growth_still_allow_deep_exponential_peak_selection_at_logarithmic_seeds_whose_depth_dominates_their_log_size (relativeActualAngularHeightDeficit F) s a0 gap ep cp.le (fun i=>by linarith only [far i,Nat.cast_nonneg (α:=ℝ) i]) hit grow control
  exact an_ordered_holomorphic_height_on_the_whole_right_logarithmic_halfplane_has_no_deep_nonvanishing_relative_angular_deficit_peaks_with_subcritical_exponential_surrounding_growth l F af order w depth θp.le θ1 (half_pos ep) (fun i=>⟨(pos i).2.le,near i⟩)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.for_any_ordered_holomorphic_height_with_subcritical_radial_angular_derivative_growth_the_actual_angular_derivative_uniformly_approaches_its_one_turn_average_relative_to_its_own_gap_on_exponentially_wide_angular_windows
