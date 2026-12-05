import TwoAxisHelicoid.PaperHerglotzEscapeHoldsOnTheActualVerticalReturnColumnOfEveryPositiveHolomorphicFunctionOnTheEntireOneSidedQuadraticExteriorHorn
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped Topology BigOperators
/-- If the normalized holomorphic height is positive and strictly drops after one actual full turn on the one-sided quadratic region, the conjugate on every sufficiently high exact return column escapes to a fixed infinity. Both finite sums telescope in the physical turn index. -/
theorem a_positive_normalized_holomorphic_height_strictly_ordered_after_each_full_turn_on_the_exterior_horn_has_its_conjugate_escape_to_one_infinity_along_the_exact_turn_orbit
    (F:ℂ→ℂ)(B A L y T:ℝ)(ap:0<A)(lp:0<L)(tp:0<T)(high:4*A^2≤y)
    (an:AnalyticOnNhd ℂ F (genuinePositiveExteriorHorn B A))
    (pos:∀z∈genuinePositiveExteriorHorn B A,0<(F z).re)
    (drop:∀z∈genuinePositiveExteriorHorn B A,(F (z+(T:ℂ)*I)).re<(F z).re):
    Tendsto (fun k=>(F (actualQuadraticHornReturnColumn B L y T k)).im) atTop atTop ∨
      Tendsto (fun k=>(F (actualQuadraticHornReturnColumn B L y T k)).im) atTop atBot:=by
  let z:=actualQuadraticHornReturnColumn B L y T
  let D(w:ℂ):=F w-F (w+(T:ℂ)*I)
  have hk(k:ℕ):z k∈genuinePositiveExteriorHorn B A:=by
    change B<(z k).re ∧ -((z k).re-B)^2/A^2<(z k).im
    simp only [z,actualQuadraticHornReturnColumn,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,mul_zero,mul_one,sub_zero,add_zero,zero_add,add_sub_cancel_left]
    refine ⟨by linarith,?_⟩
    have down:0<L^2/A^2:=by positivity
    have yp:0<y:=by nlinarith [sq_pos_of_pos ap]
    rw [neg_div]
    linarith [mul_nonneg tp.le (Nat.cast_nonneg k (α:=ℝ))]
  have kept(w:ℂ)(hw:w∈genuinePositiveExteriorHorn B A):w+(T:ℂ)*I∈genuinePositiveExteriorHorn B A:=by
    obtain ⟨r,h⟩:=hw
    dsimp only [genuinePositiveExteriorHorn] at *
    simp [Complex.mul_re,Complex.mul_im]
    exact ⟨r,by linarith⟩
  have shift(k:ℕ):z k+(T:ℂ)*I=z (k+1):=by dsimp only [z,actualQuadraticHornReturnColumn];push_cast;ring
  have tel(v:ℕ→ℝ)(N:ℕ):(∑k∈Finset.range N,(v k-v (k+1)))=v 0-v N:=by
    induction N with
    | zero=>simp
    | succ N ih=>rw [Finset.sum_range_succ,ih];ring
  have rp(k:ℕ):0≤(D (z k)).re:=sub_nonneg.mpr (drop _ (hk k)).le
  have rr(k:ℕ):(D (z k)).re=(F (z k)).re-(F (z (k+1))).re:=by simp only [D,Complex.sub_re,shift]
  have ri(k:ℕ):(D (z k)).im=(F (z k)).im-(F (z (k+1))).im:=by simp only [D,Complex.sub_im,shift]
  have sum:Summable fun k=>(D (z k)).re:=by
    apply summable_of_sum_range_le rp (c:=(F (z 0)).re)
    intro N
    simp only [rr,tel]
    linarith [pos _ (hk N)]
  have ad:AnalyticOnNhd ℂ D (genuinePositiveExteriorHorn B A):=by
    intro u hu
    have tr:AnalyticAt ℂ (fun v:ℂ=>v+(T:ℂ)*I) u:=analyticAt_id.add analyticAt_const
    let shift(w:ℂ):ℂ:=w+(T:ℂ)*I
    have hf:AnalyticAt ℂ F (shift u):=an _ (kept u hu)
    have hs:AnalyticAt ℂ shift u:=tr
    exact (an _ hu).sub (hf.comp hs)
  have lim:=one_fixed_infinite_imaginary_drift_for_a_positive_holomorphic_function_on_a_one_sided_quadratic_exterior_horn_with_finite_real_budget_at_the_exact_vertical_return_column D B A L y T ap lp tp high ad (fun u hu=>sub_pos.mpr (drop u hu)) sum
  change Tendsto (fun N=>∑k∈Finset.range N,(D (z k)).im) atTop atTop ∨ Tendsto (fun N=>∑k∈Finset.range N,(D (z k)).im) atTop atBot at lim
  simp only [ri,tel] at lim
  obtain up|down:=lim
  · right
    have d:=tendsto_neg_atTop_atBot.comp up
    have r:=(tendsto_const_nhds (x:=(F (z 0)).im)).add_atBot d
    exact r.congr (fun k=>by change (F (z 0)).im+ -((F (z 0)).im-(F (z k)).im)=(F (z k)).im;ring)
  · left
    have d:=tendsto_neg_atBot_atTop.comp down
    have r:=(tendsto_const_nhds (x:=(F (z 0)).im)).add_atTop d
    exact r.congr (fun k=>by change (F (z 0)).im+ -((F (z 0)).im-(F (z k)).im)=(F (z k)).im;ring)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_positive_normalized_holomorphic_height_strictly_ordered_after_each_full_turn_on_the_exterior_horn_has_its_conjugate_escape_to_one_infinity_along_the_exact_turn_orbit
