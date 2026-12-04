import TwoAxisHelicoid.PaperDoublePlaneFromAllRadii
import TwoAxisHelicoid.PaperAffineFlatLeafDoubleBarrier
import TwoAxisHelicoid.PaperCoordinatePlaneHalfturnClassification

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology Manifold

/-- A fixed original blowdown with a real moving-normal double point at every positive radius has either a genuinely nonplanar double leaf, or a flat coordinate plane through zero. The latter conclusion is the exact flat-plane predicate of the main branch synthesis. -/
theorem isolated_origin_coordinate_plane_or_nonplanar_double_leaf_of_spheres
    (s:PaperSurface) (horizontal:∀ t:ℝ, (![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀ t:ℝ, (![0,0,t]:Fin 3→ℝ)∈range s.position)
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    {S L:Set E3} (A:BlowdownRegularAtlas s a l S L) (iso:S⊆{0})
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ x∈L,∀ V∈𝓝 x,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ x∉L,∃ V∈𝓝 x,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    (N:s.carrier→E3) (nc:Continuous N) (unit:∀ q,‖N q‖=1)
    (orth:∀ q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    (spheres:∀ r>0,∃ x:E3,‖x‖=r ∧ HasDoubleNormalSheets s N a l S L x):
    (∃ x:E3,HasDoubleNormalSheets s N a l S L x ∧
      ¬∃ n:E3,‖n‖=1 ∧ ∀ z∈A.leaf x,∀ v∈A.tangentPlane z,inner ℝ (coordinateToEuclidean v) n=0) ∨
    (IsFlatBlowdownPlane A e1 0 ∨ IsFlatBlowdownPlane A (coordinateToEuclidean ![0,1,0]) 0 ∨ IsFlatBlowdownPlane A e3 0) := by
  classical
  by_cases nonflat:∃ x:E3,HasDoubleNormalSheets s N a l S L x ∧ ¬∃ n:E3,‖n‖=1 ∧
      ∀ z∈A.leaf x,∀ v∈A.tangentPlane z,inner ℝ (coordinateToEuclidean v) n=0
  · exact Or.inl nonflat
  right
  push Not at nonflat
  obtain ⟨m,mu,planes,doublePlane⟩:=regular_double_points_at_all_radii_give_full_plane_under_flatness finer A iso regular hits outside N nc unit orth spheres nonflat
  have origin:(0:E3)∈L:=by
    rw [←A.closedL.closure_eq]
    apply Metric.mem_closure_iff.mpr
    intro ε ep
    obtain ⟨w,wn,d⟩:=spheres (ε/2) (half_pos ep)
    exact ⟨w,d.1.1,by rw [dist_zero_left,wn];exact half_lt_self ep⟩
  have flat:IsFlatBlowdownPlane A m 0:=by
    refine ⟨mu,?_,?_,?_⟩
    · intro w hw
      by_cases ws:w∈S
      · exact (show w=0 from iso ws).symm ▸ origin
      · exact (doublePlane w hw ws).1.1
    · obtain ⟨w,ws,perp,_⟩:=origin_planes_intersect_outside_countable_slice m m mu (S:=S) ((countable_singleton (0:E3)).mono (inter_subset_left.trans iso))
      exact ⟨w,(doublePlane w perp ws).1,perp⟩
    · intro y hy ym
      let T:=innerSL ℝ m
      have affine:A.leaf y⊆{w:E3|T w=0}:=by
        intro w hw
        rw [planes y (doublePlane y ym hy.2)] at hw
        exact (real_inner_comm _ _).trans (hw.1.trans ym)
      have tangent:=A.leaf_tangent_of_constant_height hy T affine
      intro z hz v hv
      exact (real_inner_comm _ _).trans (tangent z hz v hv)
  exact CoordinateClassification.isolated_origin_flat_plane_is_coordinate_plane s horizontal vertical A iso blowup regular hits outside flat

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.isolated_origin_coordinate_plane_or_nonplanar_double_leaf_of_spheres
