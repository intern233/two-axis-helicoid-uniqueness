import TwoAxisHelicoid.PaperTrueThirdAxisConeExclusionBoundsTheEntireScaledOriginalMaterialAboveEveryBoundedTwoAxisProjectionDisk
import TwoAxisHelicoid.PaperEveryPositiveRangeOfRawProjectionRadiiContainsAnEntireSingularityFreeCylinderAnnulus
import TwoAxisHelicoid.PaperACompactRawRegionDisjointFromAllTrueSingularitiesHasAUniformOriginalCurvatureBound
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Function Complex Metric InnerProductSpace Matrix
open scoped Topology Matrix
/-- Fix an actual raw extraction in the third-axis-normal branch. In every
positive window there are complete solid projection annuli on which the
curvature of every original material sheet is eventually bounded, including
sheets far from the central affine plane. -/
theorem a_persistent_third_axis_flat_normal_gives_complete_actual_curvature_control_on_some_solid_annulus_in_every_window
    (s:PaperSurface)(horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    {a:ℕ→ℝ}(sh:Tendsto a atTop (𝓝 0)){l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ n in atTop,∃q:s.carrier,a n • coordinateToEuclidean (s.position q)∈V ∧
      B<surfaceCurvatureScale (fun w=>a n • s.position w) q)
    (reg:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ n in atTop,∀q:s.carrier,a n • coordinateToEuclidean (s.position q)∈V →
      surfaceCurvatureScale (fun w=>a n • s.position w) q≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ n in atTop,∃q:s.carrier,a n • coordinateToEuclidean (s.position q)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀q:s.carrier,a i • coordinateToEuclidean (s.position q)∉V)
    {c:ℝ}(plane:IsFlatBlowdownPlane A e2 c)
    {δ R:ℝ}(dp:0<δ)(rp:0<R)
    (cones:∀t:ℝ,R≤|t|→∀p:s.carrier,δ*|t|≤dist (coordinateToEuclidean (s.position p)) (coordinateToEuclidean ![0,t,0]))
    {b B:ℝ}(bp:0<b)(window:b<B):
    ∃r∈Ioo b B,∃h>0,∃D>0,∀ᶠ i in atTop,∀q:s.carrier,
      |‖physicalTwoAxisAmbientProjection (a i • coordinateToEuclidean (s.position q))‖-r|≤h →
        surfaceCurvatureScale (fun w=>a i • s.position w) q≤D:=by
  obtain ⟨r,rb,η,ep,empty⟩:=a_third_axis_flat_normal_gives_whole_regular_circular_cylinders_in_every_radial_window
    s horizontal vertical sh finer A blow reg hits outside plane bp window
  obtain ⟨C,_,cap⟩:=true_third_axis_cone_exclusion_controls_every_physical_height_above_each_bounded_scaled_projection s dp rp cones (r+η)
  let Q:=physicalTwoAxisAmbientProjection
  let K:Set E3:=closedBall 0 C ∩ {x| |‖Q x‖-r|≤η/2}
  have compact:IsCompact K:=(isCompact_closedBall (0:E3) C).inter_right (isClosed_le (Q.continuous.norm.sub (continuous_const (y:=r))).abs continuous_const)
  have away:Disjoint K S:=by
    apply Set.disjoint_left.mpr
    intro x kx sx
    have eq:Q x=(⟨x 0,x 2⟩:ℂ):=rfl
    have e:=empty x sx
    rw [←eq] at e
    have near:|‖Q x‖-r|≤η/2:=kx.2
    linarith only [e,near,ep]
  obtain ⟨D,pos,all⟩:=a_compact_region_missing_all_raw_singularities_has_uniform_actual_curvature_on_every_original_sheet s reg compact away
  refine ⟨r,rb,η/2,by positivity,D,pos,?_⟩
  filter_upwards [all,sh.eventually (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))] with i fit small q close
  apply fit q
  refine ⟨mem_closedBall_zero_iff.mpr (cap _ (A.positive i) small.le q ?_),close⟩
  have lo:=le_abs_self (‖Q (a i • coordinateToEuclidean (s.position q))‖-r)
  change |‖Q (a i • coordinateToEuclidean (s.position q))‖-r|≤η/2 at close
  change ‖Q (a i • coordinateToEuclidean (s.position q))‖≤_
  linarith
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_persistent_third_axis_flat_normal_gives_complete_actual_curvature_control_on_some_solid_annulus_in_every_window
