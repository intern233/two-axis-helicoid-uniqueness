import TwoAxisHelicoid.PaperAllActualAxialLabelsRespectTheirHeightSign
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric
open scoped Topology
/-- Excluding a joint position and material limit at each raw blowdown
gives simultaneous finite-scale neighborhoods on the original end. -/
theorem absent_material_direction_in_every_raw_blowdown_forces_original_separation
    (s:PaperSurface)(d:s.carrier→ℂ)(v:E3)(w:ℂ)
    (absent:∀(a:ℕ→ℝ),Tendsto a atTop (𝓝 0)→
      ∀{l:Ultrafilter ℕ},((l:Filter ℕ)≤atTop)→∀{P L:Set E3},(_A:BlowdownRegularAtlas s a l P L)→(0:E3)∈P→
      (∀z∈P,∀W∈𝓝 z,∀B:ℝ,∀ᶠ i in atTop,∃q:s.carrier,a i • coordinateToEuclidean (s.position q)∈W ∧ B<surfaceCurvatureScale (fun p=>a i • s.position p) q)→
      (∀z∉P,∃W∈𝓝 z,∃B:ℝ,∀ᶠ i in atTop,∀q:s.carrier,a i • coordinateToEuclidean (s.position q)∈W→surfaceCurvatureScale (fun p=>a i • s.position p) q≤B)→
      (∀z∈L,∀W∈𝓝 z,∀ᶠ i in atTop,∃q:s.carrier,a i • coordinateToEuclidean (s.position q)∈W)→
      (∀z∉L,∃W∈𝓝 z,∀ᶠ i in atTop,∀q:s.carrier,a i • coordinateToEuclidean (s.position q)∉W)→
      w∉materialLimitFiber l (fun i q=>a i • coordinateToEuclidean (s.position q)) d v):
    let X:=coordinateToEuclidean ∘ s.position
    ∃δ>0,∃R>0,∀q:s.carrier,R≤‖X q‖→dist (d q) w<δ→
      δ≤dist (‖X q‖⁻¹ • X q) v:=by
  intro X
  by_contra! fail
  let e(i:ℕ):ℝ:=1/((i:ℝ)+1)
  have ep(i:ℕ):0<e i:=by dsimp [e];positivity
  choose q far ang space using fun i:ℕ=>fail (e i) (ep i) ((i:ℝ)+1) (by positivity)
  let a:=fun i=>‖X (q i)‖⁻¹
  have ap(i:ℕ):0<a i:=inv_pos.mpr (lt_of_lt_of_le (by positivity:0<(i:ℝ)+1) (far i))
  have sh:Tendsto a atTop (𝓝 0):=tendsto_inv_atTop_zero.comp (tendsto_atTop_mono
    (fun i=>(by linarith:(i:ℝ)≤(i:ℝ)+1).trans (far i)) tendsto_natCast_atTop_atTop)
  have md:Tendsto (fun i=>d (q i)) atTop (𝓝 w):=tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _=>dist_nonneg) (fun i=>(ang i).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  have ph:Tendsto (fun i=>a i • X (q i)) atTop (𝓝 v):=tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _=>dist_nonneg) (fun i=>(space i).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  obtain ⟨k,P,L,l,inc,_,_,origin,_,finer,blow,reg,hits,outside,⟨A⟩,_⟩:=paper_raw_blowdown_regular_atlas s a ap sh
  apply absent (a ∘ k) (sh.comp inc.tendsto_atTop) finer A origin blow reg hits outside
  exact ⟨q ∘ k,(ph.comp inc.tendsto_atTop).mono_left finer,(md.comp inc.tendsto_atTop).mono_left finer⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.absent_material_direction_in_every_raw_blowdown_forces_original_separation
