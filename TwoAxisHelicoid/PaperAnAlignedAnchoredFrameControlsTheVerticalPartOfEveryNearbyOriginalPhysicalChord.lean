import TwoAxisHelicoid.PaperCrossingOrOneSidednessControlsEveryAnchoredMacroscopicGraphFrame
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Complex Metric InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- A small vertical component on the level plane gives a stable control
on all nearby physical chords, with explicit endpoint displacement errors. -/
theorem the_vertical_component_of_a_chord_in_an_aligned_graph_frame_is_stable_under_endpoint_errors
    (T:(Fin 3→ℝ)≃L[ℝ](Fin 3→ℝ))(orth:∀u v,T u ⬝ᵥ T v=u ⬝ᵥ v)
    {m:E3}(unit:‖m‖=1){k:ℝ}(kp:0≤k)
    (cap:∀v:E3,inner ℝ v m=0 → |T (surfaceCartesianEquiv v) 2|≤k*‖v‖)
    (x y u z:E3):|T (surfaceCartesianEquiv (x-u)) 2|≤
      2*k*dist y z+|inner ℝ (y-z) m|+dist x y+dist u z:=by
  let W:E3→L[ℝ]ℝ:=(ContinuousLinearMap.proj 2).comp (T.toContinuousLinearMap.comp surfaceCartesianEquiv.toContinuousLinearMap)
  have norm(v:E3):|W v|≤‖v‖:=by
    apply abs_le_of_sq_le_sq _ (norm_nonneg _)
    change (T (surfaceCartesianEquiv v) 2)^2≤‖v‖^2
    nlinarith only [graphFrameHorizontal_norm_identity T orth v,sq_nonneg ‖graphFrameHorizontal T v‖]
  let v:=y-z
  let h:=inner ℝ v m
  let w:=v-h • m
  have mm:inner ℝ m m=1:=by rw [real_inner_self_eq_norm_sq,unit,one_pow]
  have wm:inner ℝ w m=0:=by change inner ℝ (v-h • m) m=0;rw [inner_sub_left,real_inner_smul_left,mm,mul_one,sub_self]
  have hn:|h|≤‖v‖:=by simpa only [unit,mul_one] using abs_real_inner_le_norm v m
  have hs:‖h • m‖=|h|:=by rw [norm_smul,unit,mul_one,Real.norm_eq_abs]
  have wn:‖w‖≤2*‖v‖:=by have d:=norm_sub_le v (h • m);rw [hs] at d;linarith only [d,hn]
  have vv:v=w+h • m:=by dsimp only [w];abel
  have wv:|W v|≤2*k*‖v‖+|h|:=by
    conv_lhs => rw [vv,map_add]
    have c:|W w|≤k*‖w‖:=cap w wm
    have top:=norm (h • m)
    rw [hs] at top
    nlinarith only [abs_add_le (W w) (W (h • m)),c,top,mul_le_mul_of_nonneg_left wn kp]
  have id:x-u=(x-y)+v+(z-u):=by dsimp only [v];abel
  change |W (x-u)|≤_
  rw [id,map_add,map_add]
  have left:=norm (x-y)
  have right:=norm (z-u)
  rw [←dist_eq_norm,dist_comm z u] at right
  rw [←dist_eq_norm] at left
  change |W v|≤2*k*dist y z+|inner ℝ (y-z) m| at wv
  linarith only [left,right,wv,abs_add_le (W (x-y)) (W v),abs_add_le (W (x-y)+W v) (W (z-u))]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_vertical_component_of_a_chord_in_an_aligned_graph_frame_is_stable_under_endpoint_errors
