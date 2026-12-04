import TwoAxisHelicoid.PaperRegularAtlasGivenNormalPlane
import TwoAxisHelicoid.PaperRawUniformNearbyUnorientedNormals
import TwoAxisHelicoid.TwoAxisSlabFoliationOfFlatPlane

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- The physical patch normal in the regular atlas equals either sign
of every supplied unit normal to its actual tangent plane. -/
theorem BlowdownRegularAtlas.given_normal_eq_chart_sign
    {s:PaperSurface}{a:ℕ→ℝ}{l:Ultrafilter ℕ}{S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    {x m:E3}(hx:x∈L\S)(unit:‖m‖=1)
    (orth:∀v∈A.tangentPlane x,inner ℝ (coordinateToEuclidean v) m=0):
    let n:=euclideanUnitChartNormal (A.patches x hx).position 0
    m=n ∨ m= -n:=by
  let Q:=A.patches x hx
  let z0:(0:ℂ)∈ball 0 (1/4096):=mem_ball_self (by norm_num)
  let D:=fderiv ℝ Q.position 0
  let E:=coordinateToEuclidean.comp D
  let n:=euclideanUnitChartNormal Q.position 0
  have range₀:=A.tangentPlane_eq_of_patch hx Q z0 Q.center
  have nj:Injective E:=surfaceCartesianEquiv.symm.injective.comp (Q.regular 0 z0)
  have pm(v:ℂ):inner ℝ (E v) m=0:=orth _ (range₀ ▸ (show D v∈D.range from ⟨v,rfl⟩))
  let e:OpenPartialHomeomorph ℂ ℂ:=(Homeomorph.refl ℂ).toOpenPartialHomeomorph
  have pn(v:ℂ):inner ℝ (E v) n=0:=(chartEuclideanTangent_iff_unitNormal (F:=Q.position) (e:=e) (Q.regular 0 z0) (E v)).mp ⟨v,rfl⟩
  exact regular_plane_unit_normal_choices nj (euclideanUnitChartNormal_unit (Q.regular 0 z0)) unit pn pm

/-- Every regular point of a flat plane has original-surface
representatives converging to that point and with unit normals
arbitrarily close to either sign of the plane normal, on the same
ultrafilter. Distances and normal tolerances are independent. -/
theorem BlowdownRegularAtlas.flat_plane_eventually_realized_with_normals
    {s:PaperSurface}{a:ℕ→ℝ}{l:Ultrafilter ℕ}(A:BlowdownRegularAtlas s a l S L)
    (finer:(l:Filter ℕ)≤atTop)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ j in atTop,∃p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    (N:s.carrier→E3)(unit:∀q,‖N q‖=1)
    (orth:∀ q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    {m x:E3}{c ρ ε:ℝ}(flat:IsFlatBlowdownPlane A m c)(reg:x∉S)(plane:inner ℝ x m=c)(rp:0<ρ)(ep:0<ε):
    ∀ᶠ j in (l:Filter ℕ),∃p:s.carrier,dist (a j • coordinateToEuclidean (s.position p)) x<ρ ∧
      (‖N p-m‖<ε ∨ ‖N p+m‖<ε):=by
  have hx:x∈L\S:=⟨flat.2.1 plane,reg⟩
  let n:=euclideanUnitChartNormal (A.patches x hx).position 0
  have sign:m=n ∨ m= -n:=A.given_normal_eq_chart_sign hx flat.1 (flat.2.2.2 x hx plane x (A.mem_leaf_self x))
  obtain ⟨r,pr,data⟩:=raw_uniform_nearby_unoriented_normals finer A hx regular hits outside N unit orth ep
  have pos:=lt_min rp pr
  have near:=finer (hits x hx.1 (ball x (min ρ r)) (ball_mem_nhds x pos))
  filter_upwards [near,data] with j hit ok
  obtain ⟨p,hp⟩:=hit
  have low:=mem_ball.mp hp
  have nn:=ok p (low.trans_le (min_le_right _ _))
  change ‖N p-n‖<ε ∨ ‖N p+n‖<ε at nn
  refine ⟨p,low.trans_le (min_le_left _ _),?_⟩
  rcases sign with h|h
  · rw [h];exact nn
  · rw [h,sub_neg_eq_add,←sub_eq_add_neg];exact nn.symm
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.given_normal_eq_chart_sign
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.flat_plane_eventually_realized_with_normals
