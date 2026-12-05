import TwoAxisHelicoid.PaperInAnyActualRawBlowdownAllOriginalMaterialSamplesAtAnyTwoPositiveHeightsAboveAFixedFloorJoinInTheSameTrueOriginalSuperlevelComponentThroughTheEntireSingularColumnWithoutAStraightAxis
import TwoAxisHelicoid.PaperAPlanePhysicallySampledAtEveryFarOriginalScaleSuppliesGenuineEmbeddedOrderedMultiturnSpiralsInThatExactSameFixedPlaneAtEveryFarScale
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

/-- Uniform on every bounded rescaled window, any two marks above a
strictly raised floor join on the original surface above the lower floor. -/
theorem all_original_material_above_a_fixed_positive_margin_in_any_bounded_window_of_every_sufficiently_far_scale_of_an_unmarked_surface_joins_above_the_original_lower_floor
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){m:E3}(mu:‖m‖=1)
    (fixed:originalPlaneNormalLimitAtAllScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) m)
    (K b c:ℝ)(nonneg:0≤b)(gap:b<c):
    let X:=coordinateToEuclidean ∘ s.position
    ∃δ>0,∀a∈Ioo (0:ℝ) δ,∀p q:s.carrier,‖a • X p‖≤K → ‖a • X q‖≤K →
      c ≤ inner ℝ (a • X p) m → c ≤ inner ℝ (a • X q) m →
      q∈connectedComponentIn {w:s.carrier|b < inner ℝ (a • X w) m} p:=by
  intro X
  let choice:=a_fixed_unit_plane_physically_sampled_at_all_scales_is_itself_a_constant_choice_of_the_original_sampled_plane _ _ mu fixed
  by_contra! fail
  let e(i:ℕ):ℝ:=1/((i:ℝ)+1)
  have ep(i:ℕ):0<e i:=by dsimp [e];positivity
  choose a ap p q pb qb ph qh miss using fun i:ℕ=>fail (e i) (ep i)
  have sh:Tendsto a atTop (𝓝 0):=squeeze_zero (fun i=>(ap i).1.le) (fun i=>(ap i).2.le) tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨f,_,⟨D⟩⟩:=exists_raw_end_limit_on_subsequence s a (fun i=>(ap i).1) sh
  have flat:=D.every_cluster_of_the_moving_sampled_unit_normals_of_an_unmarked_original_surface_gives_its_actual_central_plane normal choice tendsto_const_nhds
  let P:=fun i=>a (f i) • X (p (f i))
  let Q:=fun i=>a (f i) • X (q (f i))
  have boundP:∀ᶠ i in (D.l:Filter ℕ),P i∈closedBall (0:E3) K:=.of_forall fun i=>mem_closedBall_zero_iff.mpr (pb (f i))
  have boundQ:∀ᶠ i in (D.l:Filter ℕ),Q i∈closedBall (0:E3) K:=.of_forall fun i=>mem_closedBall_zero_iff.mpr (qb (f i))
  obtain ⟨x,_,xc⟩:=(isCompact_closedBall (0:E3) K).ultrafilter_le_nhds' (D.l.map P) boundP
  obtain ⟨y,_,yc⟩:=(isCompact_closedBall (0:E3) K).ultrafilter_le_nhds' (D.l.map Q) boundQ
  have px:Tendsto P (D.l:Filter ℕ) (𝓝 x):=xc
  have qy:Tendsto Q (D.l:Filter ℕ) (𝓝 y):=yc
  have xx:c ≤ inner ℝ x m:=ge_of_tendsto (px.inner tendsto_const_nhds) (.of_forall fun i=>ph (f i))
  have yy:c ≤ inner ℝ y m:=ge_of_tendsto (qy.inner tendsto_const_nhds) (.of_forall fun i=>qh (f i))
  have yes:=D.all_original_marks_limiting_to_any_two_points_above_a_fixed_positive_or_zero_floor_on_a_true_flat_blowdown_join_in_the_same_original_superlevel_component flat nonneg (gap.trans_le xx) (gap.trans_le yy) (p ∘ f) (q ∘ f) px qy
  obtain ⟨i,good⟩:=yes.exists
  exact miss (f i) good
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.all_original_material_above_a_fixed_positive_margin_in_any_bounded_window_of_every_sufficiently_far_scale_of_an_unmarked_surface_joins_above_the_original_lower_floor
