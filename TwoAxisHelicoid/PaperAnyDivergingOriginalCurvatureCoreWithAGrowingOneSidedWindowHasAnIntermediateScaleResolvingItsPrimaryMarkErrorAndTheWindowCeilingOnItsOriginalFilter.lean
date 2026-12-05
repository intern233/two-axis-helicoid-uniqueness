import TwoAxisHelicoid.PaperAUniformPositiveIntervalOfEventualColumnWindowsHasASingleShrinkingSameFilterRadiusPreservingEveryChosenWindowWithVanishingRelativeCenterErrorAndDivergentRelativeCurvature
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology
theorem each_diverging_material_core_with_an_expanding_intrinsic_window_has_a_shrinking_intermediate_scale_resolving_its_mark_error_its_physical_dilation_and_its_reciprocal_window_ceiling
    {l:Filter ℕ}(finer:l≤atTop){a S k:ℕ→ℝ}(ap:∀i,0<a i)(shr:Tendsto a l (𝓝 0))
    {o:ℕ→E3}{w:E3}(atw:Tendsto o l (𝓝 w))(grow:Tendsto S l atTop)(curv:Tendsto k l atTop):
    ∃r:ℕ→ℝ,(∀i,0<r i) ∧ Tendsto r l (𝓝 0) ∧ Tendsto (fun i=>a i/r i) l (𝓝 0) ∧
      Tendsto (fun i=>r i*k i) l atTop ∧ Tendsto (fun i=>dist (o i) w/r i) l (𝓝 0) ∧ Tendsto (fun i=>(S i)⁻¹/r i) l (𝓝 0):=by
  let E:=fun i=>a i+dist (o i) w+(S i)⁻¹
  have Dzero:Tendsto (fun i=>dist (o i) w) l (𝓝 0):=by simpa only [dist_self] using atw.dist (tendsto_const_nhds (x:=w))
  have Izero:Tendsto (fun i=>(S i)⁻¹) l (𝓝 0):=tendsto_inv_atTop_zero.comp grow
  have small:Tendsto E l (𝓝 0):=by simpa only [E,zero_add] using (shr.add Dzero).add Izero
  have pos:∀ᶠ i in l,0<S i:=grow.eventually_gt_atTop 0
  have nn:∀ᶠ i in l,0≤E i:=pos.mono (fun i h=>add_nonneg (add_nonneg (ap i).le dist_nonneg) (inv_pos.mpr h).le)
  obtain ⟨r,rp,rz,err,kbig,_⟩:=a_family_of_eventual_windows_at_every_fixed_small_radius_has_a_same_filter_diagonal_of_shrinking_radii_with_vanishing_relative_errors_divergent_relative_curvature_and_genuine_eventual_window_control finer zero_lt_one (fun _ _=>True) (fun _ _=>Eventually.of_forall fun _=>True.intro) nn small curv
  have ma:∀ᶠ i in l,a i≤E i ∧ dist (o i) w≤E i ∧ (S i)⁻¹≤E i:=by
    filter_upwards [pos] with i h
    have v:=inv_pos.mpr h
    dsimp only [E]
    have dx:0≤dist (o i) w:=dist_nonneg
    exact ⟨by linarith only [v,dx],by linarith only [v,ap i],by linarith only [ap i,dx]⟩
  have squeeze(f:ℕ→ℝ)(fn:∀ᶠ i in l,0≤f i)(le:∀ᶠ i in l,f i≤E i):Tendsto (fun i=>f i/r i) l (𝓝 0):=
    squeeze_zero' (fn.mono (fun i h=>div_nonneg h (rp i).1.le)) (le.mono (fun i h=>div_le_div_of_nonneg_right h (rp i).1.le)) err
  exact ⟨r,fun i=>(rp i).1,rz,squeeze _ (Eventually.of_forall fun i=>(ap i).le) (ma.mono fun _ h=>h.1),by simpa only [mul_comm] using kbig,squeeze _ (Eventually.of_forall fun _=>dist_nonneg) (ma.mono fun _ h=>h.2.1),squeeze _ (pos.mono fun _ h=>(inv_pos.mpr h).le) (ma.mono fun _ h=>h.2.2)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.each_diverging_material_core_with_an_expanding_intrinsic_window_has_a_shrinking_intermediate_scale_resolving_its_mark_error_its_physical_dilation_and_its_reciprocal_window_ceiling
