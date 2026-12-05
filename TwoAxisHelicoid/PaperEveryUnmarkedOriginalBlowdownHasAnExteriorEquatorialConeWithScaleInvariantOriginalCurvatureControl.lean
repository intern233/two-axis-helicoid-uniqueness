import TwoAxisHelicoid.PaperAnyFlatCentralPlaneOfAnArbitraryPuncturedTorusBlowdownContainsAtMostTwoNonzeroSingularities
import TwoAxisHelicoid.PaperEveryBlowdownOfEveryUnmarkedOriginalSurfaceHasAGenuineCentralPlaneAndOneClosedSetOfParallelFlatHeights
import TwoAxisHelicoid.PaperSingleFlatDiskCurvature
import TwoAxisHelicoid.PaperLargePlanarDisksAtEquatorialRows
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- Arbitrary one-ended tori have an actual central flat plane with at
most two nonzero singularities. Its exterior bounds the curvature of all
original material in a cone, on a ball proportional to the radius of any
fixed equatorial point of this same blowdown. -/
theorem every_unmarked_blowdown_has_an_exterior_equatorial_cone_on_which_all_original_material_satisfies_a_scale_invariant_curvature_bound
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V):
    ∃(n:E3)(u v:E3)(B η:ℝ),IsFlatBlowdownPlane A n 0 ∧
      (∀w∈S,inner ℝ w n=0 → w=0 ∨ w=u ∨ w=v) ∧ 0<B ∧ 0<η ∧
      ∀x:E3,B<‖x‖ → |inner ℝ x n|<η*‖x‖ →
        x∉S ∧ ∀ᶠ i in (l:Filter ℕ),∀p:s.carrier,
          dist (a i • coordinateToEuclidean (s.position p)) x<η*‖x‖ →
          ‖x‖*surfaceCurvatureScale (fun q=>a i • s.position q) p≤48 := by
  obtain ⟨n,flat,_⟩:=every_actual_blowdown_of_an_unmarked_original_surface_has_a_central_plane_and_a_closed_parallel_flat_height_set
    s finer sh A blow regular hits outside
  obtain ⟨u,v,marks⟩:=every_flat_central_plane_in_an_arbitrary_original_blowdown_has_at_most_two_nonzero_genuine_singularities
    s finer sh A blow regular hits outside flat
  obtain ⟨ε,ep,es,estimate⟩:=raw_single_flat_disk_controls_all_rescaled_curvatures s A finer sh regular hits outside
  let M:=max ‖u‖ ‖v‖
  let B:=2*M+1
  let η:=ε/512
  have mp:0≤M:=(norm_nonneg u).trans (le_max_left _ _)
  have bp:0<B:=by dsimp [B];linarith
  have hp:0<η:=div_pos ep (by norm_num)
  have hs:η≤1/512:=div_le_div_of_nonneg_right es (by norm_num)
  refine ⟨n,u,v,B,η,flat,marks,bp,hp,?_⟩
  intro x xb narrow
  let y:=centralHeightPlaneBase n x
  let r:=‖x‖/48
  have xp:0<‖x‖:=bp.trans xb
  have rp:0<r:=div_pos xp (by norm_num)
  have distXY:dist x y=|inner ℝ x n|:=centralHeightPlaneBase_distance flat.1 x
  have rd:dist x y<‖x‖/4:=by
    rw [distXY]
    nlinarith only [narrow,mul_le_mul_of_nonneg_right hs xp.le,xp]
  have ybound:=dist_triangle x y 0
  rw [dist_zero_right,dist_zero_right] at ybound
  have minY:12*r<‖y‖:=by dsimp [r];linarith only [ybound,rd,xp]
  have avoid:∀z∈closedBall y (12*r),inner ℝ z n=0 → z∉S:=by
    intro z hz z0 sz
    have hi:‖z‖≤M:=by
      rcases marks z sz z0 with rfl|rfl|rfl
      · simpa only [norm_zero] using mp
      · exact le_max_left _ _
      · exact le_max_right _ _
    have zy:=dist_triangle y z 0
    rw [dist_zero_right,dist_zero_right,dist_comm y z] at zy
    have hz':dist z y≤12*(‖x‖/48):=mem_closedBall.mp hz
    change 2*M+1<‖x‖ at xb
    linarith only [ybound,rd,zy,hz',hi,xb]
  have est:=estimate n 0 flat y (centralHeightPlaneBase_zero_height flat.1 x) r rp minY avoid
  have result:∀ᶠ i in (l:Filter ℕ),∀p:s.carrier,dist (a i • coordinateToEuclidean (s.position p)) x<η*‖x‖ →
      ‖x‖*surfaceCurvatureScale (fun q=>a i • s.position q) p≤48:=by
    filter_upwards [est] with i bound
    intro p px
    have tr:=dist_triangle (a i • coordinateToEuclidean (s.position p)) x y
    rw [distXY] at tr
    have threshold:ε*r/4=ε*‖x‖/192:=by dsimp [r];ring
    have close:dist (a i • coordinateToEuclidean (s.position p)) y<ε*r/4:=by
      rw [threshold]
      change dist (a i • coordinateToEuclidean (s.position p)) x<(ε/512)*‖x‖ at px
      change |inner ℝ x n|<(ε/512)*‖x‖ at narrow
      nlinarith only [px,narrow,tr,mul_pos ep xp]
    have k:surfaceCurvatureScale (fun q=>a i • s.position q) p*r≤1:=(le_div_iff₀ rp).mp (bound p close)
    dsimp [r] at k
    nlinarith only [k]
  refine ⟨?_,result⟩
  intro sx
  obtain ⟨i,all,⟨p,close,large⟩⟩:=(result.and (finer (blow x sx (ball x (η*‖x‖)) (ball_mem_nhds _ (mul_pos hp xp)) (48/‖x‖)))).exists
  exact (not_lt_of_ge (all p close)) (by simpa only [mul_comm ‖x‖] using (div_lt_iff₀ xp).mp large)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_unmarked_blowdown_has_an_exterior_equatorial_cone_on_which_all_original_material_satisfies_a_scale_invariant_curvature_bound
