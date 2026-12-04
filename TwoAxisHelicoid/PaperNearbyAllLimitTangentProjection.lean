import TwoAxisHelicoid.PaperConcentrationEqualsInfiniteSheets
import TwoAxisHelicoid.PaperRegularBlowdownNormalWitness
import TwoAxisHelicoid.PaperNormalPlaneProjectionEstimates
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Complex
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- Every tangent vector of every limiting leaf near a regular center makes
a uniformly small angle with the central plane, even on other leaves. -/
theorem BlowdownRegularAtlas.all_nearby_limit_tangents_are_transverse
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    {P L:Set E3} (A:BlowdownRegularAtlas s a l P L)
    (regular:∀x∉P,∃V∈𝓝 x,∃B:ℝ,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V→
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ j in atTop,∃p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    {x:E3} (hx:x∈L \ P):
    let n:=euclideanUnitChartNormal (A.patches x hx).position 0
    ∃r:ℝ,0<r ∧ ∀y∈L \ P,dist y x<r→∀w∈A.tangentPlane y,
         |inner ℝ (coordinateToEuclidean w) n|≤‖coordinateToEuclidean w‖/4:=by
  intro n
  obtain ⟨N,normal⟩:=raw_punctured_torus_has_geometric_unit_normal (show IsEmbeddedMinimalPuncturedTorus s.image from ⟨s,rfl⟩)
  obtain ⟨_,unit,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  obtain ⟨r,rp,close⟩:=raw_uniform_nearby_unoriented_normals finer A hx regular hits outside _ unit orth (by norm_num:(0:ℝ)<1/4)
  refine ⟨r,rp,?_⟩
  intro y yr dy w wt
  obtain ⟨p,b,_,atY,nb,perp⟩:=actual_blowdown_regular_normal_witness A yr normal
  have ball:∀ᶠ i in (l:Filter ℕ),dist (a i • coordinateToEuclidean (s.position (p i))) x<r:=atY (isOpen_ball.mem_nhds (mem_ball.mpr dy))
  let V:=closedBall n (1/4) ∪ closedBall (-n) (1/4)
  have near:∀ᶠ i in (l:Filter ℕ),N (coordinateToEuclidean (s.position (p i)))∈V:=by
    filter_upwards [ball,close] with i hi tilt
    rcases tilt (p i) hi with h|h
    · exact Or.inl (mem_closedBall.mpr h.le)
    · apply Or.inr
      apply mem_closedBall.mpr
      rw [dist_eq_norm,sub_neg_eq_add]
      exact h.le
  have bb:b∈V:=(isClosed_closedBall.union isClosed_closedBall).mem_of_tendsto nb near
  let v:=coordinateToEuclidean w
  have ort:inner ℝ v b=0:=(perp w).mp wt
  rcases bb with plus|minus
  · have c:=abs_real_inner_le_norm v (n-b)
    rw [inner_sub_right,ort,sub_zero] at c
    have bd:‖n-b‖≤1/4:=by rw [norm_sub_rev];exact mem_closedBall.mp plus
    nlinarith only [c,mul_le_mul_of_nonneg_left bd (norm_nonneg v)]
  · have c:=abs_real_inner_le_norm v (n+b)
    rw [inner_add_right,ort,add_zero] at c
    have bd:‖n+b‖≤1/4:=by simpa only [dist_eq_norm,sub_neg_eq_add,add_comm b n] using mem_closedBall.mp minus
    nlinarith only [c,mul_le_mul_of_nonneg_left bd (norm_nonneg v)]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.all_nearby_limit_tangents_are_transverse
