import TwoAxisHelicoid.PaperFiniteRadialTiltConformalEnd
import TwoAxisHelicoid.PaperActualOuterSlabNormalsPassToEveryRawBlowdown
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold
/-- At each regular point of a known planar leaf, the normal lines of
all neighboring leaves in the same actual lamination approach that of
the plane. This compares distinct atlas patches through their original
surface samples on one common ultrafilter. -/
theorem regular_flat_point_controls_all_neighboring_leaf_normals
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ x∈L,∀ V∈𝓝 x,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ x∉L,∃ V∈𝓝 x,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    {m x:E3}{c:ℝ}(flat:IsFlatBlowdownPlane A m c)(regularX:x∉S)(level:inner ℝ x m=c):
    ∀ε:ℝ,0<ε →∃r>0,∀y:E3,∀hy:y∈L\S,dist y x<r →
      let n:=euclideanUnitChartNormal (A.patches y hy).position 0
      ‖n-m‖<ε ∨ ‖n+m‖<ε:=by
  intro ε ep
  have hx:x∈L\S:=⟨flat.2.1 level,regularX⟩
  obtain ⟨_,unit,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  let n₀:=euclideanUnitChartNormal (A.patches x hx).position 0
  have sg:m=n₀ ∨ m= -n₀:=A.given_normal_eq_chart_sign hx flat.1 (flat.2.2.2 x hx level x (A.mem_leaf_self x))
  obtain ⟨r,rp,control⟩:=raw_uniform_nearby_unoriented_normals finer A hx regular hits outside (fun p=>N (coordinateToEuclidean (s.position p))) unit orth (half_pos ep)
  refine ⟨r,rp,?_⟩
  intro y hy close n
  obtain ⟨p,b,bu,location,normalLim,plane⟩:=actual_blowdown_regular_normal_witness A hy normal
  have near:=location.eventually (isOpen_ball.mem_nhds (mem_ball.mpr close))
  have bounds:∀ᶠ j in (l:Filter ℕ),min ‖N (coordinateToEuclidean (s.position (p j)))-m‖ ‖N (coordinateToEuclidean (s.position (p j)))+m‖≤ε/2:=by
    filter_upwards [control,near] with j con loc
    let v:=N (coordinateToEuclidean (s.position (p j)))
    have good:‖v-n₀‖<ε/2 ∨ ‖v+n₀‖<ε/2:=con (p j) (mem_ball.mp loc)
    apply min_le_iff.mpr
    rcases sg with eq|eq
    · rw [eq];exact good.imp le_of_lt le_of_lt
    · rw [eq,sub_neg_eq_add,←sub_eq_add_neg];exact good.symm.imp le_of_lt le_of_lt
  have nb: Tendsto (fun j=>min ‖N (coordinateToEuclidean (s.position (p j)))-m‖ ‖N (coordinateToEuclidean (s.position (p j)))+m‖)
      (l:Filter ℕ) (𝓝 (min ‖b-m‖ ‖b+m‖)):=(normalLim.sub_const m).norm.min (normalLim.add_const m).norm
  have small:=lt_of_le_of_lt (le_of_tendsto nb bounds) (half_lt_self ep)
  rcases A.given_normal_eq_chart_sign hy bu (fun v hv=>(plane v).mp hv) with eq|eq
  · change b=n at eq
    exact eq ▸ min_lt_iff.mp small
  · change b= -n at eq
    rw [eq,show -n-m= -(n+m) by abel,show -n+m= -(n-m) by abel,norm_neg,norm_neg] at small
    exact (min_lt_iff.mp small).symm
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.regular_flat_point_controls_all_neighboring_leaf_normals
