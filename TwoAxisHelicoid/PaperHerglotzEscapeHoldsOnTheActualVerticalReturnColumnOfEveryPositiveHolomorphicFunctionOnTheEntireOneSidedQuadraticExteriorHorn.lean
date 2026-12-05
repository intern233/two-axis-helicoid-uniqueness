import TwoAxisHelicoid.PaperTheExactHolomorphicQuadraticHornColumnPreimagesOfTheEquallySpacedTrueReturnSamplesHaveUniformlyPositiveAndBoundedVerticalGaps
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped Topology BigOperators
def genuinePositiveExteriorHorn (B A:ℝ):Set ℂ:={z|B<z.re ∧ -(z.re-B)^2/A^2<z.im}
def actualQuadraticHornReturnColumn (B L y T:ℝ)(k:ℕ):ℂ:=((B+L:ℝ):ℂ)+((y+T*k:ℝ):ℂ)*I
/-- The full Herglotz escape theorem applies on the true vertical deck-turn column of the one-sided parabolic horn. No replacement points, asymptotic angle matching or quasiconformal change of coordinates are assumed. -/
theorem one_fixed_infinite_imaginary_drift_for_a_positive_holomorphic_function_on_a_one_sided_quadratic_exterior_horn_with_finite_real_budget_at_the_exact_vertical_return_column
    (G:ℂ→ℂ)(B A L y T:ℝ)(ap:0<A)(lp:0<L)(tp:0<T)(high:4*A^2≤y)
    (an:AnalyticOnNhd ℂ G (genuinePositiveExteriorHorn B A))(pos:∀z∈genuinePositiveExteriorHorn B A,0<(G z).re)
    (sum:Summable fun k=>(G (actualQuadraticHornReturnColumn B L y T k)).re):
    Tendsto (fun N:ℕ=>∑k∈Finset.range N,(G (actualQuadraticHornReturnColumn B L y T k)).im) atTop atTop ∨
    Tendsto (fun N:ℕ=>∑k∈Finset.range N,(G (actualQuadraticHornReturnColumn B L y T k)).im) atTop atBot:=by
  let v(k:ℕ):ℝ:=y+T*k
  let w(k:ℕ):ℂ:=genuineQuadraticHornColumnPreimage A L (v k)
  let H:=genuineQuadraticHornMap B A
  have h(k:ℕ):4*A^2≤v k:=by dsimp only [v];nlinarith [mul_nonneg tp.le (Nat.cast_nonneg k (α:=ℝ))]
  have data(k:ℕ):L/2≤(w k).re ∧ (w k).re≤L ∧ H (w k)=actualQuadraticHornReturnColumn B L y T k:=
    every_sufficiently_high_target_on_a_vertical_quadratic_horn_column_has_an_exact_right_halfplane_preimage_of_uniform_horizontal_width B A L _ ap lp (h k)
  have dif(i j:ℕ)(ij:i≤j):3*T/4*((j-i:ℕ):ℝ)≤(w j).im-(w i).im ∧ (w j).im-(w i).im≤5*T/4*((j-i:ℕ):ℝ):=by
    have ge:v i≤v j:=by dsimp only [v];gcongr
    have b:=the_exact_high_cylinder_column_preimages_in_the_full_holomorphic_halfplane_have_vertical_gaps_between_three_quarters_and_five_quarters_of_the_true_angular_gaps A L _ _ ap lp (h i) ge
    change 3*(v j-v i)/4≤(w j).im-(w i).im ∧ (w j).im-(w i).im≤5*(v j-v i)/4 at b
    dsimp only [v] at b
    rw [Nat.cast_sub ij]
    constructor <;>linarith [b.1,b.2]
  let D:=|(w 0).im|+5*T/4+1
  have dp:0<D:=by dsimp only [D];nlinarith [abs_nonneg (w 0).im]
  have dB:5*T/4≤D:=by dsimp only [D];linarith [abs_nonneg (w 0).im]
  have step(k:ℕ):(w (k+1)).im≤(w k).im+D:=by
    have bd:=(dif k (k+1) (Nat.le_succ k)).2
    simp only [Nat.add_sub_cancel_left,Nat.cast_one,mul_one] at bd
    linarith
  have reach(k:ℕ):|(w k).im|≤D*(k+1):=by
    obtain ⟨lo,hi⟩:=dif 0 k (Nat.zero_le _)
    simp only [Nat.sub_zero] at lo hi
    have nk:=Nat.cast_nonneg k (α:=ℝ)
    have neg:=neg_abs_le (w 0).im
    have pos:=le_abs_self (w 0).im
    have m:=mul_le_mul_of_nonneg_right dB nk
    have m':=mul_nonneg (show 0≤3*T/4 by positivity) nk
    dsimp only [D] at *
    apply abs_le.mpr
    constructor <;>nlinarith
  obtain ⟨ha,map⟩:=the_explicit_holomorphic_quadratic_horn_map_sends_the_entire_right_halfplane_to_the_actual_parabolic_region B A ap
  have all:=a_positive_holomorphic_full_right_halfplane_function_with_a_finite_real_column_budget_has_imaginary_partial_sums_escaping_to_one_fixed_infinity (G∘H) (fun z hz=>(an _ (map z hz)).comp (ha _ hz)) (fun z hz=>pos _ (map z hz)) w (e:=L/2) (M:=L) (B:=D) (δ:=3*T/4) (half_pos lp) dp (by positivity) (fun k=>⟨(data k).1,(data k).2.1⟩) step (fun i j ij=>(dif i j ij).1) reach (by simpa only [Function.comp_apply,fun k=>(data k).2.2] using sum)
  simpa only [Function.comp_apply,fun k=>(data k).2.2] using all
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_fixed_infinite_imaginary_drift_for_a_positive_holomorphic_function_on_a_one_sided_quadratic_exterior_horn_with_finite_real_budget_at_the_exact_vertical_return_column
