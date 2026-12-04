import TwoAxisHelicoid.PaperActualIsolatedDoublePlane
import TwoAxisHelicoid.PaperCoordinateOffPlaneSingleGeometry
import TwoAxisHelicoid.TwoAxisUnconditionalCM4
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology Metric MeasureTheory Manifold Bundle InnerProductSpace Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace
/-- The isolated-origin case has a canonical coordinate plane, only single sheets off that plane, and a genuinely nonplanar single leaf there. -/
theorem isolated_origin_forces_nonflat_single_leaf_off_coordinate_plane
    (s:PaperSurface) (horizontal:∀ t:ℝ, (![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀ t:ℝ, (![0,0,t]:Fin 3→ℝ)∈range s.position)
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    (shrinks:Tendsto a atTop (𝓝 0)) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L) (iso:S⊆{0})
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ x∈L,∀ V∈𝓝 x,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ x∉L,∃ V∈𝓝 x,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    (N:s.carrier→E3) (nc:Continuous N) (unit:∀ q,‖N q‖=1)
    (orth:∀ q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0) :
    ∃ n₀:E3,(n₀=e1 ∨ n₀=coordinateToEuclidean ![0,1,0] ∨ n₀=e3) ∧ IsFlatBlowdownPlane A n₀ 0 ∧
    (∀ y ∈ L, ⟪y, n₀⟫ ≠ 0 → ¬HasDoubleNormalSheets s N a l S L y) ∧
    (∀ x ∈ L, 0 < ⟪x, n₀⟫ →
      closure (A.leaf x) ∩ {z : E3 | 0 < ⟪z, n₀⟫} = A.leaf x ∩ {z : E3 | 0 < ⟪z, n₀⟫}) ∧
    (∀ x ∈ L, ⟪x, n₀⟫ < 0 →
      closure (A.leaf x) ∩ {z : E3 | ⟪z, n₀⟫ < 0} = A.leaf x ∩ {z : E3 | ⟪z, n₀⟫ < 0}) ∧
    (∃ x ∈ L \ S, ⟪x, n₀⟫ ≠ 0 ∧ ¬HasDoubleNormalSheets s N a l S L x ∧
      ¬∃ m : E3, ‖m‖ = 1 ∧ ∀ z ∈ A.leaf x, ∀ v ∈ A.tangentPlane z, ⟪coordinateToEuclidean v, m⟫ = 0) := by
  have axis:∀ t:ℝ,t≠0 → coordinateToEuclidean ![0,t,0]∉S:=by
    intro t tn ts
    have z:coordinateToEuclidean ![0,t,0]=0:=iso ts
    exact tn (by simpa [coordinateToEuclidean] using congrArg (fun v:E3=>v 1) z)
  obtain ⟨n,coord,flat⟩:∃ n:E3,(n=e1 ∨ n=coordinateToEuclidean ![0,1,0] ∨ n=e3) ∧ IsFlatBlowdownPlane A n 0:=by
    rcases isolated_origin_coordinate_plane s horizontal vertical finer shrinks A iso blowup regular hits outside N nc unit orth with q|q|q
    · exact ⟨_,Or.inl rfl,q⟩
    · exact ⟨_,Or.inr (Or.inl rfl),q⟩
    · exact ⟨_,Or.inr (Or.inr rfl),q⟩
  exact ⟨n,coord,flat,OffPlaneGeometry.isolated_origin_flat_plane_excludes_off_plane_double_points paper_unconditional_one_sided_disk_estimate
    paper_unconditional_two_near_sheets_estimate s horizontal vertical nc unit orth a shrinks finer A iso axis blowup regular hits outside flat⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.isolated_origin_forces_nonflat_single_leaf_off_coordinate_plane
