import TwoAxisHelicoid.PaperFlatRegularPointsControlAllNearbyBlowdownLeaves
import TwoAxisHelicoid.PaperRawRegularUniformLeafDisks
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric InnerProductSpace
open scoped Topology RealInnerProductSpace
theorem all_regular_blowdown_plaques_near_an_arbitrary_regular_point_have_arbitrarily_small_tangent_slope_over_its_true_tangent_plane
    {s:PaperSurface}{a:ℕ→ℝ}{l:Ultrafilter ℕ}{S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    {N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)(finer:(l:Filter ℕ)≤atTop)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V→
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {x:E3}(xr:x∈L\S){ε:ℝ}(ep:0<ε):
    let n:=euclideanUnitChartNormal (A.patches x xr).position 0
    ∃r>0,∀y∈L\S,dist y x<r→∀v∈A.tangentPlane y,|inner ℝ (coordinateToEuclidean v) n|≤ε*‖coordinateToEuclidean v‖:=by
  intro n
  obtain ⟨_,unit,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  obtain ⟨r,rp,control⟩:=raw_uniform_nearby_unoriented_normals finer A xr regular hits outside (fun p=>N (coordinateToEuclidean (s.position p))) unit orth (half_pos ep)
  refine ⟨r,rp,?_⟩
  intro y yr near v vt
  obtain ⟨p,b,_,loc,lim,plane⟩:=actual_blowdown_regular_normal_witness A yr normal
  have close:=loc.eventually (isOpen_ball.mem_nhds (mem_ball.mpr near))
  let f:=fun i=>N (coordinateToEuclidean (s.position (p i)))
  have bounds:∀ᶠ i in (l:Filter ℕ), min ‖f i-n‖ ‖f i+n‖≤ε/2:=by
    filter_upwards [control,close] with i ctrl ct
    exact min_le_iff.mpr ((ctrl (p i) (mem_ball.mp ct)).imp le_of_lt le_of_lt)
  have nl:Tendsto (fun i=>min ‖f i-n‖ ‖f i+n‖) (l:Filter ℕ) (𝓝 (min ‖b-n‖ ‖b+n‖)):=(lim.sub_const n).norm.min (lim.add_const n).norm
  have small:=lt_of_le_of_lt (le_of_tendsto nl bounds) (half_lt_self ep)
  let V:=coordinateToEuclidean v
  have van:inner ℝ V b=0:=(plane v).mp vt
  rcases min_lt_iff.mp small with sm|sm
  · have est:=abs_real_inner_le_norm V (b-n)
    rw [inner_sub_right,van,zero_sub,abs_neg] at est
    exact est.trans ((mul_le_mul_of_nonneg_left sm.le (norm_nonneg _)).trans_eq (mul_comm _ _))
  · have est:=abs_real_inner_le_norm V (b+n)
    rw [inner_add_right,van,zero_add] at est
    exact est.trans ((mul_le_mul_of_nonneg_left sm.le (norm_nonneg _)).trans_eq (mul_comm _ _))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.all_regular_blowdown_plaques_near_an_arbitrary_regular_point_have_arbitrarily_small_tangent_slope_over_its_true_tangent_plane
