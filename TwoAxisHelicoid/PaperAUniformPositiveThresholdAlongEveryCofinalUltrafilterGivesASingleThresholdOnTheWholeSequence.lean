import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology
/-- For a condition monotone in the test radius, a positive radius on each cofinal ultrafilter
gives a single positive radius along the entire ordinary sequence. -/
theorem a_decreasing_family_of_radius_tests_valid_at_positive_scale_along_each_cofinal_ultrafilter_is_eventually_valid_at_a_single_positive_scale
    (P : ℕ → ℝ → Prop) (down : ∀ i r t, 0 < r → r ≤ t → P i t → P i r)
    (all:∀l:Ultrafilter ℕ,(l:Filter ℕ)≤atTop→∃r>0,∀ᶠ i in (l:Filter ℕ),P i r):
    ∃r>0,∀ᶠ i in atTop,P i r:=by
  classical
  by_contra no
  let e:=fun n:ℕ=>1/((n:ℝ)+1)
  have ep(n:ℕ):0<e n:=by dsimp only [e];positivity
  have ez:Tendsto e atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  have bad(n:ℕ):∃ᶠ i in atTop,¬P i (e n):=by
    change ¬∀ᶠ i in atTop,¬¬P i (e n)
    simpa only [not_not] using (show ¬∀ᶠ i in atTop,P i (e n) from fun h=>no ⟨_,ep n,h⟩)
  choose k late fail using fun n=>(frequently_atTop.mp (bad n)) n
  have kt:Tendsto k atTop atTop:=tendsto_atTop_mono late tendsto_id
  let u:=Ultrafilter.of (atTop:Filter ℕ)
  let l:=u.map k
  have fine:(l:Filter ℕ)≤atTop:=by
    rw [show (l:Filter ℕ)=Filter.map k (u:Filter ℕ) from rfl]
    exact kt.mono_left (Ultrafilter.of_le _)
  obtain ⟨r,rp,ok⟩:=all l fine
  have small:∀ᶠ n in (u:Filter ℕ),e n<r:=(ez.eventually_lt_const rp).filter_mono (Ultrafilter.of_le _)
  have good:∀ᶠ n in (u:Filter ℕ),P (k n) r:=ok
  obtain ⟨n,small,good⟩:=(small.and good).exists
  exact fail n (down (k n) (e n) r (ep n) small.le good)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_decreasing_family_of_radius_tests_valid_at_positive_scale_along_each_cofinal_ultrafilter_is_eventually_valid_at_a_single_positive_scale
