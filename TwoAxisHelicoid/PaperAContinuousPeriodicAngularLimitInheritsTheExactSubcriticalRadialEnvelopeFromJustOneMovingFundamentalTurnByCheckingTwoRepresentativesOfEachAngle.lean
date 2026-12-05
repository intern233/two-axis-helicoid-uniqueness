import TwoAxisHelicoid.PaperAUniformBudgetOnAnySingleFundamentalAngularTurnContainingTheMarkedSeedControlsAllBoundedAnglesOfTheSameMaterialLogarithmicSheetsEvenWhenItsStartingPhaseChangesWithEachSheet
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped Topology
theorem a_periodic_limit_of_real_angular_observables_inherits_its_radial_bound_from_one_arbitrarily_moving_fundamental_turn_containing_the_mark_even_if_the_selected_phases_never_converge
    {l:Filter ℕ}[NeBot l](F:ℕ→ℂ→ℝ)(v:ℂ→ℝ){T:ℝ}(tp:0<T)(b:ℕ→ℝ)(phase:∀i,b i∈Icc (-T) 0)
    (limit:∀z:ℂ,Tendsto (fun i=>F i z) l (𝓝 (v z)))(per:Periodic v (T • I))(B:ℝ→ℝ)
    (budget:∀R:ℝ,∀ᶠ i in l,∀z∈ball (0:ℂ) R,b i≤z.im → z.im≤b i+T → |F i z|≤ B z.re):
    ∀z:ℂ,0≤z.im → z.im≤T → |v z|≤B z.re:=by
  intro z lo hi
  let p:=T • I
  let y:=z-p
  let R:=‖z‖+T+1
  have np:‖p‖=T:=by simp only [p,norm_smul,Real.norm_eq_abs,Complex.norm_I,abs_of_pos tp,mul_one]
  have yi:y.im=z.im-T:=by simp [y,p]
  have yr:y.re=z.re:=by simp [y,p]
  have zy:v y=v z:=by simpa only [y,p,sub_add_cancel] using (per y).symm
  have yz:y∈ball (0:ℂ) R:=mem_ball_zero_iff.mpr ((norm_sub_le z p).trans_lt (by rw [np];exact lt_add_one _))
  have zz:z∈ball (0:ℂ) R:=mem_ball_zero_iff.mpr (by dsimp [R];linarith)
  have ev:∀ᶠ i in l,min |F i z| |F i y|≤ B z.re:=by
    filter_upwards [budget R] with i bd
    by_cases yes:z.im≤b i+T
    · exact (min_le_left _ _).trans (bd z zz ((phase i).2.trans lo) yes)
    · apply (min_le_right _ _).trans
      rw [←yr]
      exact bd y yz (by rw [yi];linarith only [lt_of_not_ge yes]) (by rw [yi];linarith only [(phase i).1,hi])
  have con:=((limit z).abs.min (limit y).abs)
  rw [zy,min_self] at con
  exact le_of_tendsto con ev
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_periodic_limit_of_real_angular_observables_inherits_its_radial_bound_from_one_arbitrarily_moving_fundamental_turn_containing_the_mark_even_if_the_selected_phases_never_converge
