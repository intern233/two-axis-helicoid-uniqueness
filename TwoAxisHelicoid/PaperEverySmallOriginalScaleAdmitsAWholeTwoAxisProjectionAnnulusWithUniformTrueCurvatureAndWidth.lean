import TwoAxisHelicoid.PaperFixedOpenAnnuliOfTrueTwoAxisProjectionsControlEveryOriginalSheetEvenFarFromTheCentralPlane
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Function Complex Metric InnerProductSpace Matrix
open scoped Topology Matrix
/-- Both the width of the good annulus and the curvature bound can be
chosen before the original scale. The annulus controls every material
sheet over the indicated projection radii, at every sufficiently small
positive scale. -/
theorem at_every_small_original_scale_some_whole_two_axis_projection_annulus_has_uniform_width_and_actual_curvature
    (s:PaperSurface)(horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    (every:∀{a:ℕ→ℝ}{l:Ultrafilter ℕ} (_finer:(l:Filter ℕ)≤atTop) (_sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (_blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ n in atTop,∃q:s.carrier,a n • coordinateToEuclidean (s.position q)∈V ∧
      B<surfaceCurvatureScale (fun w=>a n • s.position w) q)
    (_reg:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ n in atTop,∀q:s.carrier,a n • coordinateToEuclidean (s.position q)∈V →
      surfaceCurvatureScale (fun w=>a n • s.position w) q≤B)
    (_hits:∀x∈L,∀V∈𝓝 x,∀ᶠ n in atTop,∃q:s.carrier,a n • coordinateToEuclidean (s.position q)∈V)
    (_outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀q:s.carrier,a i • coordinateToEuclidean (s.position q)∉V), ∃c:ℝ,IsFlatBlowdownPlane A e2 c)
    {b B:ℝ}(bp:0<b)(window:b<B):
    ∃h>0,∃D>0,∃ε>0,∀a:ℝ,0<a→a<ε→∃r∈Ioo b B,∀q:s.carrier,
      |‖physicalTwoAxisAmbientProjection (a • coordinateToEuclidean (s.position q))‖-r|≤h →
      surfaceCurvatureScale (fun w=>a • s.position w) q≤D:=by
  obtain ⟨δ,dp,R,rp,cones⟩:=a_persistent_flat_third_axis_normal_excludes_two_fixed_outgoing_cones_from_the_original_surface s horizontal vertical every
  by_contra! bad
  let d:=fun n:ℕ=>1/((n:ℝ)+1)
  have dp'(n:ℕ):0<d n:=by dsimp [d];positivity
  choose a ap small fail using fun n:ℕ=>bad (d n) (dp' n) ((n:ℝ)+1) (by positivity) (d n) (dp' n)
  have sh:Tendsto a atTop (𝓝 0):=squeeze_zero (fun i=>(ap i).le) (fun i=>(small i).le) tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨k,S,L,l,inc,_,_,_,_,finer,blow,reg,hits,out,⟨A⟩,_⟩:=paper_raw_blowdown_regular_atlas s a ap sh
  have shrink:=sh.comp inc.tendsto_atTop
  obtain ⟨c,plane⟩:=every finer shrink A blow reg hits out
  obtain ⟨r,inwin,h,hp,D,_,good⟩:=a_persistent_third_axis_flat_normal_gives_complete_actual_curvature_control_on_some_solid_annulus_in_every_window
    s horizontal vertical shrink finer A blow reg hits out plane dp rp cones bp window
  have thin:∀ᶠ i in atTop,d (k i)<h:=(tendsto_one_div_add_atTop_nhds_zero_nat.comp inc.tendsto_atTop).eventually (Iio_mem_nhds hp)
  have large:∀ᶠ i in atTop,D≤(k i:ℝ)+1:=by
    obtain ⟨N,up⟩:=exists_nat_ge D
    filter_upwards [inc.tendsto_atTop.eventually_ge_atTop N] with i ni
    have ge:(N:ℝ)≤k i:=by exact_mod_cast ni
    linarith
  obtain ⟨i,ok,th,big⟩:=(good.and (thin.and large)).exists
  obtain ⟨q,near,high⟩:=fail (k i) r inwin
  exact (ok q (near.trans th.le)).not_gt (big.trans_lt high)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.at_every_small_original_scale_some_whole_two_axis_projection_annulus_has_uniform_width_and_actual_curvature
