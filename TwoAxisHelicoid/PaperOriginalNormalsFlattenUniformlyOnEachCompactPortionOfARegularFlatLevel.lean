import TwoAxisHelicoid.PaperFlatRegularPointsControlAllNearbyBlowdownLeaves
import TwoAxisHelicoid.PaperCompactSurfaceSingleSheetNeighborhoods
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Complex Function InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace
/-- The normals of all *original* samples over a compact portion of a regular plane
converge uniformly as unoriented lines. Compactness gives a common physical neighborhood. -/
theorem compact_regular_flat_level_controls_every_original_normal
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (miss:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {m:E3}{c:ℝ}(flat:IsFlatBlowdownPlane A m c){K:Set E3}(compact:IsCompact K)
    (plane:∀x∈K,inner ℝ x m=c ∧ x∉S){ε:ℝ}(ep:0<ε):
    ∃U:Set E3,IsOpen U ∧ K⊆U ∧ ∀ᶠ i in (l:Filter ℕ),∀p:s.carrier,
      a i • coordinateToEuclidean (s.position p)∈U →
        ‖N (coordinateToEuclidean (s.position p))-m‖<ε ∨ ‖N (coordinateToEuclidean (s.position p))+m‖<ε:=by
  let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
  let n:=fun p:s.carrier=>N (coordinateToEuclidean (s.position p))
  let H:=fun i (y:E3)=>∀p:s.carrier,X i p=y → ‖n p-m‖<ε ∨ ‖n p+m‖<ε
  obtain ⟨_,unit,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  obtain ⟨U,op,sub,ev⟩:=compact_eventual_physical_neighborhood compact H (by
    intro x hx
    obtain ⟨level,rx⟩:=plane x hx
    have xl:x∈L\S:=⟨flat.2.1 level,rx⟩
    let nx:=euclideanUnitChartNormal (A.patches x xl).position 0
    have sg:m=nx ∨ m= -nx:=A.given_normal_eq_chart_sign xl flat.1 (flat.2.2.2 x xl level x (A.mem_leaf_self x))
    obtain ⟨r,rp,ctl⟩:=raw_uniform_nearby_unoriented_normals finer A xl regular hits miss n unit orth ep
    refine ⟨r,rp,ctl.mono ?_⟩
    intro i ci y hy p eq
    have hp:=ci p (show dist (X i p) x<r from eq ▸ mem_ball.mp hy)
    rcases sg with sg|sg
    · simpa only [sg] using hp
    · rw [sg,sub_neg_eq_add,←sub_eq_add_neg];exact hp.symm)
  exact ⟨U,op,sub,ev.mono fun i h p hp=>h (X i p) hp p rfl⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.compact_regular_flat_level_controls_every_original_normal
