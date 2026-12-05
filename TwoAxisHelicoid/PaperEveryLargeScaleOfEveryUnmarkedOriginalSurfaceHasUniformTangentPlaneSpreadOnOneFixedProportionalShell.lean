import TwoAxisHelicoid.PaperTheNormalLinesOfAnUnmarkedOriginalSurfaceCannotFlattenOnAllPuncturedCompactsAlongAnyShrinkingScaleFilter
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

/-- One proportional shell and one positive angular gap work simultaneously on every
sufficiently large scale and against every choice of reference plane, even one chosen
separately at each scale. -/
theorem all_sufficiently_large_scales_of_an_original_surface_have_uniform_normal_line_spread_against_every_moving_plane
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N):
    let X:=coordinateToEuclidean ∘ s.position
    ∃H:ℕ,let R:ℝ:=(H:ℝ)+1
      ∀a:ℝ,0<a→a<1/R→∀n:E3,‖n‖=1→∃q:s.carrier,
        1/R≤‖a • X q‖ ∧ ‖a • X q‖≤R ∧ 1/R≤coreNormalDistance (N (X q)) n:=by
  classical
  intro X
  let T:=fun j:ℕ=>(j:ℝ)+1
  let e:=fun j:ℕ=>1/T j
  have van:Tendsto e atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  have grow:Tendsto T atTop atTop:=tendsto_atTop_mono (f:=fun j:ℕ=>(j:ℝ))
    (fun j=>by dsimp [T];linarith) tendsto_natCast_atTop_atTop
  change ∃j:ℕ,∀a:ℝ,0<a→a<e j→∀n:E3,‖n‖=1→∃q:s.carrier,
    e j≤‖a • X q‖ ∧ ‖a • X q‖≤T j ∧ e j≤coreNormalDistance (N (X q)) n
  by_contra! bad
  choose a ap ab v unit fails using bad
  have small:Tendsto a atTop (𝓝 0):=squeeze_zero (fun i=>(ap i).le) (fun i=>(ab i).le) van
  obtain ⟨n,ns,k,inc,conv⟩:=(isCompact_sphere (0:E3) 1).tendsto_subseq
    (fun i=>mem_sphere_zero_iff_norm.mpr (unit i))
  have un:‖n‖=1:=mem_sphere_zero_iff_norm.mp ns
  apply no_shrinking_filter_of_any_original_surface_has_parallel_material_normal_lines_on_all_punctured_compacts
    (atTop:Filter ℕ) s normal (a ∘ k) (fun i=>ap _) (small.comp inc.tendsto_atTop) un
  intro K ck zero η ep
  by_cases ne:K.Nonempty
  · obtain ⟨z,zk,minimum⟩:=ck.exists_isMinOn ne continuous_norm.continuousOn
    obtain ⟨b,cap⟩:=ck.isBounded.exists_norm_le
    have pos:0<‖z‖:=norm_pos_iff.mpr (fun h=>zero (h ▸ zk))
    have tiny:=van.comp inc.tendsto_atTop
    have large:=grow.comp inc.tendsto_atTop
    filter_upwards [tiny.eventually_lt_const (lt_min pos (half_pos ep)),large.eventually (eventually_ge_atTop b),
      Metric.tendsto_nhds.mp conv (η/2) (half_pos ep)] with i ei big near q qin
    change e (k i)< min ‖z‖ (η/2) at ei
    change b≤T (k i) at big
    change dist (v (k i)) n<η/2 at near
    have low:e (k i)≤‖a (k i) • X q‖:=(ei.trans_le (min_le_left _ _)).le.trans (minimum qin)
    have high:‖a (k i) • X q‖≤T (k i):=(cap _ qin).trans big
    have lose:=fails (k i) q low high
    change coreNormalDistance (N (X q)) (v (k i))<e (k i) at lose
    have hh:=ei.trans_le (min_le_right _ _)
    rcases min_lt_iff.mp lose with h|h
    · left
      have tri:=dist_triangle (N (X q)) (v (k i)) n
      rw [dist_eq_norm] at tri
      have good:dist (N (X q)) (v (k i))<e (k i):=by simpa only [dist_eq_norm] using h
      linarith only [tri,good,near,hh]
    · right
      have tri:=dist_triangle (N (X q)) (-v (k i)) (-n)
      have good:dist (N (X q)) (-v (k i))<e (k i):=by simpa only [dist_eq_norm,sub_neg_eq_add] using h
      rw [dist_neg_neg] at tri
      rw [←sub_neg_eq_add,←dist_eq_norm]
      linarith only [tri,good,near,hh]
  · exact .of_forall fun i q hq=>(ne ⟨_,hq⟩).elim
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.all_sufficiently_large_scales_of_an_original_surface_have_uniform_normal_line_spread_against_every_moving_plane
