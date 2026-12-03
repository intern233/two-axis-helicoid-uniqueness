import Mathlib.Topology.Compactness.Compact
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Tactic

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology
open scoped Topology

/-- For an ultrafilter tending to infinity, a statement valid eventually
for every physical seed sequence approaching a compact target set holds
uniformly for all seeds in one neighborhood of that set. The threshold
in space is obtained together with the eventual index range. -/
theorem uniform_neighborhood_of_converging_seeds {X P:Type*} [PseudoMetricSpace X] [Nonempty P]
    (l:Ultrafilter ℕ) (finer:(l:Filter ℕ)≤atTop) (Y:ℕ→P→X) (property:ℕ→P→Prop)
    {K:Set X} (compact:IsCompact K)
    (seeds:∀ z∈K,∀ p:ℕ→P,Tendsto (fun n=>Y n (p n)) (l:Filter ℕ) (𝓝 z) →
       ∀ᶠ n in (l:Filter ℕ),property n (p n)) :
    ∃ δ:ℝ,0<δ ∧ ∀ᶠ n in (l:Filter ℕ),∀ z∈K,∀ p,dist (Y n p) z<δ → property n p := by
  classical
  by_contra absent
  let d:=fun k:ℕ=>1/((k:ℝ)+1)
  have dp (k:ℕ):0<d k:=by dsimp [d];positivity
  let bad:=fun n k:ℕ=>∃ z∈K,∃ p:P,dist (Y n p) z<d k ∧ ¬property n p
  have fails (k:ℕ):∀ᶠ n in (l:Filter ℕ),bad n k:=by
    apply Ultrafilter.frequently_iff_eventually.mp
    intro good
    apply absent
    refine ⟨d k,dp k,good.mono (fun n h z hz p near=>?_ )⟩
    by_contra no
    exact h ⟨z,hz,p,near,no⟩
  let reach:=fun n:ℕ=>Nat.findGreatest (bad n) n
  have grow:Tendsto reach (l:Filter ℕ) atTop:=by
    apply Filter.tendsto_atTop.mpr
    intro k
    filter_upwards [finer (eventually_ge_atTop k),fails k] with n nk badk
    exact Nat.le_findGreatest nk badk
  have atReach:∀ᶠ n in (l:Filter ℕ),bad n (reach n):=
    (fails 0).mono (fun n hn=>Nat.findGreatest_spec (Nat.zero_le n) hn)
  let pp:P:=Classical.choice inferInstance
  let select:=fun n=>if H:bad n (reach n) then (H.choose,H.choose_spec.2.choose) else (Y n pp,pp)
  let z:=fun n=>(select n).1
  let p:=fun n=>(select n).2
  have chosen:∀ᶠ n in (l:Filter ℕ),z n∈K ∧ dist (Y n (p n)) (z n)<d (reach n) ∧ ¬property n (p n):=by
    filter_upwards [atReach] with n h
    simpa only [z,p,select,h,↓reduceDIte] using And.intro h.choose_spec.1 h.choose_spec.2.choose_spec
  obtain ⟨x,xK,hlim⟩:=compact.ultrafilter_le_nhds' (l.map z) (chosen.mono (fun _ h=>h.1))
  have zlim:Tendsto z (l:Filter ℕ) (𝓝 x):=hlim
  have shrink:Tendsto (fun n=>d (reach n)) (l:Filter ℕ) (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat.comp grow
  have close:Tendsto (fun n=>Y n (p n)) (l:Filter ℕ) (𝓝 x):=by
    apply Metric.tendsto_nhds.mpr
    intro ε ep
    filter_upwards [chosen,Metric.tendsto_nhds.mp zlim (ε/2) (half_pos ep),
      shrink (Iio_mem_nhds (half_pos ep))] with n h zn e
    apply (dist_triangle _ (z n) x).trans_lt
    change d (reach n)<ε/2 at e
    linarith [h.2.1]
  exact (chosen.and (seeds x xK p close)).exists.elim (fun _ h=>h.1.2.2 h.2)

end TwoAxisHelicoid.Paper
