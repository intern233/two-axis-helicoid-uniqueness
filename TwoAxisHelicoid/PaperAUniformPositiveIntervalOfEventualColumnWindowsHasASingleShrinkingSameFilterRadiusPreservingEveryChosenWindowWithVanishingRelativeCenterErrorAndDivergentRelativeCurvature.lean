import TwoAxisHelicoid.PaperSameFilterDivergingDiagonal
import TwoAxisHelicoid.PaperPhysicalPlanarDiskFamily
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Function Metric
open scoped Topology
theorem a_family_of_eventual_windows_at_every_fixed_small_radius_has_a_same_filter_diagonal_of_shrinking_radii_with_vanishing_relative_errors_divergent_relative_curvature_and_genuine_eventual_window_control
    {l:Filter ℕ}(finer:l≤atTop){d:ℝ}(dp:0<d)(P:ℝ→ℕ→Prop)
    (each:∀r∈Ioc (0:ℝ) d,∀ᶠ i in l,P r i){err curv:ℕ→ℝ}(nn:∀ᶠ i in l,0≤err i)
    (small:Tendsto err l (𝓝 0))(big:Tendsto curv l atTop):
    ∃r:ℕ→ℝ,(∀i,r i∈Ioc (0:ℝ) d) ∧ Tendsto r l (𝓝 0) ∧
      Tendsto (fun i=>err i/r i) l (𝓝 0) ∧ Tendsto (fun i=>curv i*r i) l atTop ∧ ∀ᶠ i in l,P (r i) i:=by
  let K:=fun n:ℕ=>(n:ℝ)+1
  let a:=fun n:ℕ=>d/K n
  have kp(n:ℕ):0<K n:=by dsimp only [K];positivity
  have ap(n:ℕ):a n∈Ioc (0:ℝ) d:=⟨div_pos dp (kp n),(div_le_iff₀ (kp n)).mpr (by dsimp only [K];nlinarith only [mul_nonneg dp.le (Nat.cast_nonneg (α:=ℝ) n)])⟩
  let Q:=fun n i=>P (a n) i ∧ err i/a n<(K n)⁻¹ ∧ K n<curv i*a n
  have rows(n:ℕ):∀ᶠ i in l,Q n i:=by
    filter_upwards [each _ (ap n),small.eventually_lt_const (mul_pos (inv_pos.mpr (kp n)) (ap n).1),big.eventually_gt_atTop (K n/a n)] with i present er k
    exact ⟨present,(div_lt_iff₀ (ap n).1).mpr er,(div_lt_iff₀ (ap n).1).mp k⟩
  obtain ⟨idx,grow,ok⟩:=diverging_diagonal_of_eventually_each finer Q rows
  have g:Tendsto (fun i=>K (idx i)) l atTop:=tendsto_atTop_mono' _ (Eventually.of_forall (fun i=>show (idx i:ℝ)≤K (idx i) from le_add_of_nonneg_right zero_le_one)) (tendsto_natCast_atTop_atTop.comp grow)
  have inv:Tendsto (fun i=>(K (idx i))⁻¹) l (𝓝 0):=tendsto_inv_atTop_zero.comp g
  have smallR:Tendsto (fun i=>a (idx i)) l (𝓝 0):=by simpa only [a,div_eq_mul_inv,mul_zero] using inv.const_mul d
  refine ⟨fun i=>a (idx i),fun i=>ap _,smallR,?_,tendsto_atTop_mono' _ (ok.mono fun _ h=>h.2.2.le) g,ok.mono (fun _ h=>h.1)⟩
  exact squeeze_zero' (nn.mono (fun i h=>div_nonneg h (ap (idx i)).1.le)) (ok.mono (fun _ h=>h.2.1.le)) inv
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_family_of_eventual_windows_at_every_fixed_small_radius_has_a_same_filter_diagonal_of_shrinking_radii_with_vanishing_relative_errors_divergent_relative_curvature_and_genuine_eventual_window_control
