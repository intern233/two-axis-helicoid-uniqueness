import TwoAxisHelicoid.PaperEveryUnmarkedOriginalBlowdownHasAnExteriorEquatorialConeWithScaleInvariantOriginalCurvatureControl
import TwoAxisHelicoid.PaperEachNoncentralFlatLevelOfAnArbitraryOriginalBlowdownContainsAtMostOneGenuineCurvatureSingularity
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

theorem every_nonzero_singularity_of_a_specified_unmarked_blowdown_has_proportional_original_curvature_windows_on_its_entire_equatorial_cone_around_the_true_level_normal
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V):
    ∃η>0,∀{n:E3}{o:E3},o∈S  → o≠0→IsFlatBlowdownPlane A n (inner ℝ o n)→
      ∀x:E3,x≠o→dist x o<‖o‖/4→|inner ℝ (x-o) n|<η*dist x o →
        x∉S ∧ ∀ᶠ i in (l:Filter ℕ),∀p:s.carrier,
          dist (a i • coordinateToEuclidean (s.position p)) x<η*dist x o →
          dist x o*surfaceCurvatureScale (fun q=>a i • s.position q) p≤48:=by
  obtain ⟨ε,ep,es,estimate⟩:=raw_single_flat_disk_controls_all_rescaled_curvatures s A finer sh regular hits outside
  let η:=ε/512
  have hp:0<η:=div_pos ep (by norm_num)
  have hs:η≤1/4:=by dsimp only [η];linarith
  refine ⟨η,hp,?_⟩
  intro n o so no flat x ne near narrow
  let d:=dist x o
  let y:=o+centralHeightPlaneBase n (x-o)
  let r:=d/48
  have dp:0<d:=dist_pos.mpr ne
  have rp:0<r:=div_pos dp (by norm_num)
  have height:inner ℝ y n=inner ℝ o n:=by dsimp only [y];rw [inner_add_left,centralHeightPlaneBase_zero_height flat.1,add_zero]
  have xy:dist x y=|inner ℝ (x-o) n|:=by
    change dist x (o+centralHeightPlaneBase n (x-o))=_
    rw [show x=o+(x-o) by abel,dist_add_left]
    simpa only [add_sub_cancel_left,add_sub_cancel_right] using centralHeightPlaneBase_distance flat.1 (x-o)
  have tiny:dist x y<η*d:=xy.trans_lt narrow
  have off:dist x y<d/4:=tiny.trans_le (by nlinarith only [mul_le_mul_of_nonneg_right hs dp.le])
  have yo:dist y o≤dist x y+d:=by simpa only [dist_comm y x] using dist_triangle y x o
  have yd:12*r<‖y‖:=by
    have tri:=dist_triangle o y 0
    rw [dist_zero_right,dist_zero_right,dist_comm o y] at tri
    change d<‖o‖/4 at near
    dsimp only [r];linarith only [yo,off,near,tri,dp]
  have clear:∀z∈closedBall y (12*r),inner ℝ z n=inner ℝ o n→z∉S:=by
    intro z close h sz
    have zy:=mem_closedBall.mp close
    have tr:=dist_triangle z y o
    change d<‖o‖/4 at near
    by_cases same:z=o
    · subst z
      have dx:=dist_triangle x y o
      rw [dist_comm o y] at zy
      change d≤_ at dx
      dsimp only [r] at zy;linarith only [dx,zy,off,dp]
    have seg:=distinct_singularities_in_one_genuine_flat_level_of_any_original_surface_have_the_origin_on_the_segment_between_them s finer sh A blow regular hits outside flat so sz rfl h (Ne.symm same)
    have incl:segment ℝ o z⊆closedBall o (dist z o):=(convex_closedBall o _).segment_subset (mem_closedBall_self dist_nonneg) (mem_closedBall.mpr le_rfl)
    have db:=mem_closedBall.mp (incl seg)
    rw [dist_zero_left] at db
    dsimp only [r] at zy;linarith only [tr,zy,yo,off,near,db,dp]
  have est:=estimate n (inner ℝ o n) flat y height r rp yd clear
  have result:∀ᶠ i in (l:Filter ℕ),∀p:s.carrier,dist (a i • coordinateToEuclidean (s.position p)) x<η*d →
      d*surfaceCurvatureScale (fun q=>a i • s.position q) p≤48:=by
    filter_upwards [est] with i bound
    intro p px
    have tr:=dist_triangle (a i • coordinateToEuclidean (s.position p)) x y
    have close:dist (a i • coordinateToEuclidean (s.position p)) y<ε*r/4:=by
      dsimp only [η,r] at px tiny ⊢
      nlinarith only [px,tiny,tr,mul_pos ep dp]
    have k:surfaceCurvatureScale (fun q=>a i • s.position q) p*r≤1:=(le_div_iff₀ rp).mp (bound p close)
    dsimp only [r] at k;nlinarith only [k]
  refine ⟨?_,result⟩
  intro sx
  obtain ⟨i,all,⟨p,close,large⟩⟩:=(result.and (finer (blow x sx (ball x (η*d)) (ball_mem_nhds _ (mul_pos hp dp)) (48/d)))).exists
  exact (not_lt_of_ge (all p close)) (by simpa only [mul_comm d] using (div_lt_iff₀ dp).mp large)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_nonzero_singularity_of_a_specified_unmarked_blowdown_has_proportional_original_curvature_windows_on_its_entire_equatorial_cone_around_the_true_level_normal
