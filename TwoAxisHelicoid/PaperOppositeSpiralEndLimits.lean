import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology
open scoped Topology

/-- A continuous proper real coordinate that strictly increases at
every full angular turn tends to positive infinity at the positive end. -/
theorem proper_real_coordinate_tends_high_of_positive_step {f:ℝ→ℝ}(cf:Continuous f){p:ℝ}(pp:0<p)
    (step:∀t,f t<f (t+p))(proper:∀a b:ℝ,∃K:ℝ,∀t:ℝ,a≤f t→f t≤b→|t|≤K):
    Tendsto f atTop atTop:=by
  have nth(n:ℕ):f 0≤f ((n:ℝ)*p):=by
    induction n with
    | zero=>simp
    | succ n ih=>simpa only [Nat.cast_succ,add_mul,one_mul] using ih.trans (step ((n:ℝ)*p)).le
  apply tendsto_atTop.mpr
  intro B
  obtain ⟨K,kb⟩:=proper (min (f 0) B) (max (f 0) B)
  filter_upwards [eventually_ge_atTop (K+1)] with t ht
  obtain ⟨n,hn⟩:=exists_nat_gt (max K t/p)
  have beyond:max K t<(n:ℝ)*p:=(div_lt_iff₀ pp).mp hn
  have tt:t<(n:ℝ)*p:=(le_max_right _ _).trans_lt beyond
  have kt:K<(n:ℝ)*p:=(le_max_left _ _).trans_lt beyond
  have high:B<f ((n:ℝ)*p):=by
    by_contra! bad
    have b:=kb ((n:ℝ)*p) ((min_le_left _ _).trans (nth n)) (bad.trans (le_max_right _ _))
    rw [abs_of_nonneg (mul_nonneg n.cast_nonneg pp.le)] at b;linarith
  by_contra! neg
  obtain ⟨z,hz,e⟩:=intermediate_value_Icc tt.le cf.continuousOn (show B∈Icc (f t) (f ((n:ℝ)*p)) from ⟨neg.le,high.le⟩)
  have bound:=kb z (e ▸ min_le_right _ _) (e ▸ le_max_right _ _)
  linarith [le_abs_self z,hz.1]

/-- A full cone spiral whose radial return has no fixed value and whose
finite log-annuli have bounded angular parameter runs between the two
opposite ends of the radial axis. -/
theorem proper_no_return_coordinate_escapes_opposite_ends {f:ℝ→ℝ}(cf:Continuous f){p:ℝ}(pp:0<p)
    (neq:∀t,f (t+p)≠f t)(proper:∀a b:ℝ,∃K:ℝ,∀t:ℝ,a≤f t→f t≤b→|t|≤K):
    (Tendsto f atTop atTop ∧ Tendsto f atBot atBot) ∨ (Tendsto f atTop atBot ∧ Tendsto f atBot atTop):=by
  have both(g:ℝ→ℝ)(cg:Continuous g)(grow:∀t,g t<g (t+p))
      (compact:∀a b:ℝ,∃K:ℝ,∀t:ℝ,a≤g t→g t≤b→|t|≤K):
      Tendsto g atTop atTop ∧ Tendsto g atBot atBot:=by
    have top:=proper_real_coordinate_tends_high_of_positive_step cg pp grow compact
    let h(t:ℝ):= -g (-t)
    have ch:Continuous h:=(cg.comp continuous_neg).neg
    have rise(t:ℝ):h t<h (t+p):=by
      change -g (-t)< -g (-(t+p))
      simpa only [neg_lt_neg_iff,show -(t+p)+p= -t by ring] using grow (-(t+p))
    have hproper(a b:ℝ):∃K:ℝ,∀t:ℝ,a≤h t→h t≤b→|t|≤K:=by
      obtain ⟨K,hk⟩:=compact (-b) (-a)
      refine ⟨K,fun t lo hi=>?_⟩
      change a≤ -g (-t) at lo;change -g (-t)≤b at hi
      simpa only [abs_neg] using hk (-t) (by linarith) (by linarith)
    have endh:=proper_real_coordinate_tends_high_of_positive_step ch pp rise hproper
    have endg:=tendsto_neg_atTop_atBot.comp (endh.comp (tendsto_neg_atBot_atTop (G:=ℝ)))
    exact ⟨top,by simpa only [h,comp_def,neg_neg] using endg⟩
  let D(t:ℝ):=f (t+p)-f t
  have cd:Continuous D:=(cf.comp (continuous_id.add continuous_const)).sub cf
  have nz(t:ℝ):D t≠0:=sub_ne_zero.mpr (neq t)
  have oneSign:(∀t,0<D t) ∨ (∀t,D t<0):=by
    by_cases ex:∃t,0<D t
    · obtain ⟨t,high⟩:=ex
      left;intro s;by_contra! low
      obtain ⟨z,e⟩:=(isPreconnected_range cd).ordConnected.out (mem_range_self s) (mem_range_self t)
        (show (0:ℝ)∈Icc (D s) (D t) from ⟨low,high.le⟩)
      exact nz z e
    · right;intro t;exact lt_of_le_of_ne (le_of_not_gt (fun h=>ex ⟨t,h⟩)) (nz t)
  rcases oneSign with inc|dec
  · exact Or.inl (both f cf (fun t=>sub_pos.mp (inc t)) proper)
  · have pr(a b:ℝ):∃K:ℝ,∀t:ℝ,a≤-f t→-f t≤b→|t|≤K:=by
      obtain ⟨K,hk⟩:=proper (-b) (-a)
      exact ⟨K,fun t lo hi=>hk t (by linarith) (by linarith)⟩
    obtain ⟨left,right⟩:=both (fun t=>-f t) cf.neg (fun t=>neg_lt_neg (sub_neg.mp (dec t))) pr
    exact Or.inr ⟨by simpa only [comp_def,neg_neg] using tendsto_neg_atTop_atBot.comp left,
      by simpa only [comp_def,neg_neg] using tendsto_neg_atBot_atTop.comp right⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.proper_real_coordinate_tends_high_of_positive_step
#print axioms TwoAxisHelicoid.Paper.proper_no_return_coordinate_escapes_opposite_ends
