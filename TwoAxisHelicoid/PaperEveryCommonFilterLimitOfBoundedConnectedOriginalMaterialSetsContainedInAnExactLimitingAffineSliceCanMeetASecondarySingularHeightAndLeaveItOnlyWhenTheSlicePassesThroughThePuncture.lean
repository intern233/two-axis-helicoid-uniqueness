import TwoAxisHelicoid.PaperInEveryBoundedThinAffineSliceAvoidingTheSecondaryPunctureAnyConnectedOriginalMaterialSetWithOneMarkNearItsSingularLevelStaysUniformlyAtThatHeightWithNoLengthOrEquicontinuityAssumption
import TwoAxisHelicoid.PaperTheSameOriginalClippedHeightComponentsThroughAnyRemoteSecondaryMaterialSequenceHaveACompactConnectedTraceJoiningItsMarkedPointToTheWindowFrontierAtItsExactLimitingAffineHeight
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff

/-- Uniformly thin slice constraints pass an exact height barrier to the full
spatial trace of any bounded connected original material sets. This works
even if the limiting continuum has no path parametrization. -/
theorem every_bounded_connected_original_material_trace_in_a_limiting_affine_slice_missing_a_secondary_puncture_is_wholly_in_its_singular_level_whenever_it_touches_that_level
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {w n:E3}(nz:w≠0)(wh:inner ℝ w n=0)(flat:IsFlatBlowdownPlane D.atlas n 0)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (p:ℕ→s.carrier){t:ℕ→ℝ}(tp:∀i,0<t i)(tz:Tendsto t (D.l:Filter ℕ) (𝓝 0)):
    let o:=fun i=>a i • coordinateToEuclidean (s.position (p i))
    let b:=fun i=>a i/t i
    let Z:=fun i q=>coordinateToEuclidean (centeredCurvatureDilation s.position (p i) (b i) q)
    let S:=ActualSecondaryCurvatureConcentrations s a t o (D.l:Filter ℕ)
    let H:=fun y:E3=>inner ℝ n y
    Tendsto o (D.l:Filter ℕ) (𝓝 w) → ∀(C:ℕ→Set s.carrier)(B:ℝ), (∀ᶠ i in (D.l:Filter ℕ),IsPreconnected (C i) ∧ ∀u∈C i,‖Z i u‖≤B) →
    ∀{m:E3},‖m‖=1 → ∀c:ℝ,(∀ε>0,∀ᶠ i in (D.l:Filter ℕ),∀u∈C i,|inner ℝ m (Z i u)-c|<ε) →
    let W:=materialSetTrace D.l (fun i=>(Z i) '' (C i))
    ∀z∈S,inner ℝ m z≠c → ∀x∈W,H x=H z → ∀y∈W,H y=H z := by
  intro o b Z S H here C B bound m mu c slice W z zs miss x xw touch y yw
  obtain ⟨δ,dp,trap⟩:=any_connected_original_material_set_in_a_bounded_thin_affine_slice_avoiding_a_secondary_puncture_that_meets_a_sufficiently_small_height_band_stays_uniformly_at_that_singular_height D nz wh flat normal p tp tz here z zs mu c B miss
  have cf:Continuous (fun u:E3=>|H u-H z|):=(continuous_const.inner continuous_id).sub continuous_const |>.abs
  have small(ε:ℝ)(ep:0<ε):∀ᶠ i in (D.l:Filter ℕ),∀u∈C i,|H (Z i u)-H z|<ε:=by
    obtain ⟨η,ηp,cap⟩:=trap ε ep
    have nb:{u:E3| |H u-H z|<η}∈𝓝 x:=(isOpen_lt cf continuous_const).mem_nhds (by simpa only [Set.mem_ofPred_eq,touch,sub_self,abs_zero] using ηp)
    filter_upwards [xw _ nb,bound,slice δ dp,cap] with i marks data thin capture
    obtain ⟨_,⟨v,vc,rfl⟩,height⟩:=marks
    exact capture _ data.1 (fun u uv=>⟨data.2 u uv,thin u uv⟩) ⟨v,vc,height⟩
  by_contra ne
  let ε:=|H y-H z|/2
  have gt:0 < |H y-H z|:=abs_pos.mpr (sub_ne_zero.mpr ne)
  have nb:{u:E3|ε < |H u-H z|}∈𝓝 y:=(isOpen_lt continuous_const cf).mem_nhds (half_lt_self gt)
  obtain ⟨i,all,_,⟨v,vc,rfl⟩,large⟩:=((small ε (half_pos gt)).and (yw _ nb)).exists
  exact (all _ vc).not_gt large

/-- In particular, the same bounded clipped exact material components through
the marked sequence have a limit which reaches the compact-window boundary
and lies wholly on one strict side of every nonincident singular level, or
wholly in that level. The clipped material components are taken at their actual moving heights. -/
theorem every_true_material_mark_in_a_remote_first_merger_zoom_has_in_each_compact_window_a_connected_boundary_reaching_exact_affine_section_wholly_on_one_side_of_each_nonincident_singular_height
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {w n:E3}(nz:w≠0)(wh:inner ℝ w n=0)(flat:IsFlatBlowdownPlane D.atlas n 0)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (p q:ℕ→s.carrier){t:ℕ→ℝ}(tp:∀i,0<t i)(tz:Tendsto t (D.l:Filter ℕ) (𝓝 0)):
    let o:=fun i=>a i • coordinateToEuclidean (s.position (p i))
    let b:=fun i=>a i/t i
    let Z:=fun i v=>coordinateToEuclidean (centeredCurvatureDilation s.position (p i) (b i) v)
    let L:=materialSetTrace D.l (fun i=>range (Z i))
    let S:=ActualSecondaryCurvatureConcentrations s a t o (D.l:Filter ℕ)
    let H:=fun y:E3=>inner ℝ n y
    Tendsto o (D.l:Filter ℕ) (𝓝 w) → ∀{x:E3},Tendsto (fun i=>Z i (q i)) (D.l:Filter ℕ) (𝓝 x) →
    ∀{m:E3},‖m‖=1 → ∀{V:Set E3},IsCompact V → V∈𝓝 x →
    let G:=fun y:E3=>inner ℝ m y
    let C:=fun i=>connectedComponentIn ({v:s.carrier|G (Z i v)=G (Z i (q i))} ∩ (Z i) ⁻¹' V) (q i)
    let W:=materialSetTrace D.l (fun i=>(Z i) '' (C i))
    IsCompact W ∧ IsConnected W ∧ x∈W ∧ (W∩frontier V).Nonempty ∧
      W⊆L∩V∩{y:E3|G y=G x} ∧
      ∀z∈S,G z≠G x → (∀y∈W,H y<H z) ∨ (∀y∈W,H y=H z) ∨ (∀y∈W,H z<H y) := by
  intro o b Z L S H here x lim m mu V vc near G C W
  obtain ⟨compact,conn,marked,bd,sub⟩:=the_same_exact_original_height_components_through_any_remote_secondary_material_sequence_have_a_compact_connected_trace_reaching_the_frontier_at_the_limiting_height s D.marks.positive tp (D.marks.shrinks.mono_left D.finer) tz nz here lim (tendsto_const_nhds (x:=m)) (Eventually.of_forall (fun _=>mu)) vc near
  refine ⟨compact,conn,marked,bd,sub,?_⟩
  obtain ⟨B,size⟩:=vc.isBounded.exists_norm_le
  have prop(i:ℕ){u:s.carrier}(mem:u∈C i):G (Z i u)=G (Z i (q i)) ∧ Z i u∈V:=
    connectedComponentIn_subset ({v:s.carrier|G (Z i v)=G (Z i (q i))}∩ (Z i) ⁻¹' V) (q i) mem
  have bounds:∀ᶠ i in (D.l:Filter ℕ),IsPreconnected (C i) ∧ ∀u∈C i,‖Z i u‖≤B:=
    Eventually.of_forall fun i=>⟨isPreconnected_connectedComponentIn,fun _ mem=>size _ (prop i mem).2⟩
  have gh:Tendsto (fun i=>G (Z i (q i))) (D.l:Filter ℕ) (𝓝 (G x)):=tendsto_const_nhds.inner (𝕜:=ℝ) lim
  have slice(ε:ℝ)(ep:0<ε):∀ᶠ i in (D.l:Filter ℕ),∀u∈C i,|G (Z i u)-G x|<ε:=by
    filter_upwards [Metric.tendsto_nhds.mp gh ε ep] with i close u ui
    rw [(prop i ui).1];simpa only [Real.dist_eq] using close
  intro z zs noton
  have same:=every_bounded_connected_original_material_trace_in_a_limiting_affine_slice_missing_a_secondary_puncture_is_wholly_in_its_singular_level_whenever_it_touches_that_level D nz wh flat normal p tp tz here C B bounds mu (G x) slice z zs noton
  by_cases meets:∃y∈W,H y=H z
  · obtain ⟨y,yw,hit⟩:=meets
    exact Or.inr (Or.inl (same y yw hit))
  have skip(y:E3)(yw:y∈W):H y≠H z:=fun e=>meets ⟨y,yw,e⟩
  have hc:ContinuousOn H W:=(continuous_const.inner continuous_id).continuousOn
  rcases lt_or_gt_of_ne (skip x marked) with low|high
  · left
    intro y yw
    by_contra! upper
    obtain ⟨v,vw,eq⟩:=conn.isPreconnected.intermediate_value marked yw hc (show H z∈Icc (H x) (H y) from ⟨low.le,upper⟩)
    exact skip v vw eq
  · right;right
    intro y yw
    by_contra! under
    obtain ⟨v,vw,eq⟩:=conn.isPreconnected.intermediate_value yw marked hc (show H z∈Icc (H y) (H x) from ⟨under,high.le⟩)
    exact skip v vw eq
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_bounded_connected_original_material_trace_in_a_limiting_affine_slice_missing_a_secondary_puncture_is_wholly_in_its_singular_level_whenever_it_touches_that_level
#print axioms TwoAxisHelicoid.Paper.every_true_material_mark_in_a_remote_first_merger_zoom_has_in_each_compact_window_a_connected_boundary_reaching_exact_affine_section_wholly_on_one_side_of_each_nonincident_singular_height
