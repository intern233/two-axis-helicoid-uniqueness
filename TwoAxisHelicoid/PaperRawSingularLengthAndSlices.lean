import TwoAxisHelicoid.PaperSingularSliceExhaustion
import TwoAxisHelicoid.PaperRawSingularAmbientStraightening
noncomputable section
namespace TwoAxisHelicoid.Paper
open Filter Set Metric Topology Function MeasureTheory
open scoped Topology NNReal ENNReal MeasureTheory ContDiff

/-- Compact subsets away from the origin see finite singular length.
For every fixed plane direction and almost every height, every compact
spatial set meets the singular slice in only finitely many points. -/
theorem raw_singular_length_and_generic_finite_plane_slices
    (s : PaperSurface) (a : ℕ→ℝ) (shrinks : Tendsto a atTop (𝓝 0))
    {l:Ultrafilter ℕ} (finer : (l:Filter ℕ)≤atTop) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x∈S,∀ V∈𝓝 x,∀ K:ℝ,∀ᶠ n in atTop,∃ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V ∧ K<surfaceCurvatureScale (fun q=>a n • s.position q) p)
    (regular : ∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ n in atTop,∀ q:s.carrier,
      a n • coordinateToEuclidean (s.position q)∈V → surfaceCurvatureScale (fun w=>a n • s.position w) q≤B)
    (hits : ∀ x∈L,∀ V∈𝓝 x,∀ᶠ n in atTop,∃ q:s.carrier,a n • coordinateToEuclidean (s.position q)∈V)
    (outside : ∀ x∉L,∃ V∈𝓝 x,∀ᶠ n in atTop,∀ q:s.carrier,a n • coordinateToEuclidean (s.position q)∉V) :
    (∀ K:Set E3,IsCompact K → (0:E3)∉K → μH[1] (K∩S)<⊤) ∧
    ∀ h:E3→L[ℝ]ℝ,∀ᵐ t:ℝ,∀ K:Set E3,IsCompact K → (K∩S∩h ⁻¹' {t}).Finite := by
  have patch:=fun x (hx:x∈S) (nz:x≠0)=>raw_nonzero_singular_points_have_finite_length_graph_neighborhoods
    s a shrinks finer A blowup regular hits outside hx nz
  refine ⟨fun _ kc nz=>(local_graphs_give_finite_compact_slices A.closedS patch kc nz).1,?_⟩
  intro h
  exact ae_all_compact_finite_slices_of_punctured_estimates h
    (fun _ kc nz=>(local_graphs_give_finite_compact_slices A.closedS patch kc nz).2 h)

/-- Ambient bi-Lipschitz straightening of all the singular points in one physical neighborhood. -/
theorem raw_singular_set_ambient_straightening
    (s : PaperSurface) (a : ℕ→ℝ) (shrinks : Tendsto a atTop (𝓝 0))
    {l:Ultrafilter ℕ} (finer : (l:Filter ℕ)≤atTop) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x∈S,∀ V∈𝓝 x,∀ K:ℝ,∀ᶠ n in atTop,∃ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V ∧ K<surfaceCurvatureScale (fun q=>a n • s.position q) p)
    (regular : ∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ n in atTop,∀ q:s.carrier,
      a n • coordinateToEuclidean (s.position q)∈V → surfaceCurvatureScale (fun w=>a n • s.position w) q≤B)
    (hits : ∀ x∈L,∀ V∈𝓝 x,∀ᶠ n in atTop,∃ q:s.carrier,a n • coordinateToEuclidean (s.position q)∈V)
    (outside : ∀ x∉L,∃ V∈𝓝 x,∀ᶠ n in atTop,∀ q:s.carrier,a n • coordinateToEuclidean (s.position q)∉V)
    {o:E3} (so:o∈S) (oz:o≠0) :
    ∃ (ρ:ℝ) (H:E3≃ₜE3) (v:E3) (f:E3→L[ℝ]ℝ) (K₁ K₂:ℝ≥0),
      0<ρ ∧ f v=1 ∧ LipschitzWith K₁ H ∧ LipschitzWith K₂ H.symm ∧
      (∀ x,f (H x)=f x) ∧ ∀ x∈S∩ball o ρ,H x=f x • v := by
  obtain ⟨ρ,f,γ,K,rp,lip,left,eq,_⟩ :=
    raw_nonzero_singular_points_have_finite_length_graph_neighborhoods s a shrinks finer A blowup regular hits outside so oz
  obtain ⟨H,v,K₁,K₂,one,l1,l2,preserve,straight⟩ := lipschitz_graph_ambient_straightening f γ lip left
  refine ⟨ρ,H,v,f,K₁,K₂,rp,one,l1,l2,preserve,?_⟩
  intro x hx
  rw [eq] at hx
  obtain ⟨t,_,rfl⟩:=hx
  rw [left t,straight]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_singular_length_and_generic_finite_plane_slices
#print axioms TwoAxisHelicoid.Paper.raw_singular_set_ambient_straightening
