import TwoAxisHelicoid.PaperArbitrarySingularSetPhysicalGapLeafBoundary
import TwoAxisHelicoid.PaperPrescribedNoFillRoundCollar
import TwoAxisHelicoid.PaperPrescribedCollarEveryIdealSphere

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- Failure of conformal filling of the actual prescribed surface forces
every raw leaf either to fill its whole regular horizontal plane or to
have an entire adjacent infinite-area plane in its spatial boundary.
No straight line, isolated singularity, prior area classification or
one-sided contact hypothesis is assumed. -/
theorem raw_nonfillable_ends_force_full_concentration_plane_boundary_for_every_nonhorizontal_leaf
    (s:PaperSurface) (a:ℕ→ℝ) (shrinks:Tendsto a atTop (𝓝 0))
    {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (blowup:∀ z∈S,∀ V∈𝓝 z,∀ B:ℝ,∀ᶠ n in atTop,∃ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>a n • s.position q) p)
    (regular:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ n in atTop,∀ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a n • s.position q) p≤B)
    (hits:∀ z∈L,∀ V∈𝓝 z,∀ᶠ n in atTop,∃ p:s.carrier,a n • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ z∉L,∃ V∈𝓝 z,∀ᶠ n in atTop,∀ p:s.carrier,a n • coordinateToEuclidean (s.position p)∉V) 

    {M : Set E3} (hs : s.image = M) {N : E3 → E3} (normal : IsGeometricUnitNormalField M N)
    {T : ChartedSpace ℂ M} (induced : IsComplexStructureOf M N T)
    (noFill : letI := T
      ¬∃ U : ChartedSpace ℂ (OnePoint M), letI := U
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some : M → OnePoint M)) :
    ∃ (n : E3) (J : Set ℝ), ‖n‖ = 1 ∧ IsClosed J ∧ 0 ∈ J ∧
      areaConcentrationSet (s.rescaledPhysicalArea a) (l : Filter ℕ) = {y : E3 | inner ℝ n y ∈ J} ∧
      ∀ x ∈ L \ S, A.leaf x = {z : E3 | inner ℝ n z = inner ℝ n x} \ S ∨
        (∀ y ∈ A.leaf x, inner ℝ n y ∉ J) ∧ ∃ t ∈ J,
          {z : E3 | inner ℝ n z = t} ⊆ closure (A.leaf x) ∧
          ((∀ y ∈ A.leaf x, t < inner ℝ n y) ∨ (∀ y ∈ A.leaf x, inner ℝ n y < t)) ∧
          ∀ b ∈ Ioo (min (inner ℝ n x) t) (max (inner ℝ n x) t),
            b ∉ J ∧ ∃ y ∈ A.leaf x, inner ℝ n y = b := by
  let _ := T
  let _ := induced.1
  have hm : IsEmbeddedMinimalPuncturedTorus M := ⟨s,hs⟩
  have ei : IsClosedEmbedding (coordinateToEuclidean ∘ s.position) :=
    surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  let j : s.carrier ≃ₜ M := ei.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hs)
  have jp(q:s.carrier) : (j q).val = coordinateToEuclidean (s.position q) := rfl
  obtain ⟨d,r,R,rp,rr,atlas,_,target,_,cofinal⟩ := raw_nonfillable_surface_has_finite_modulus_collar hm induced noFill
  apply raw_nonhorizontal_leaves_reach_entire_adjacent_physical_concentration_planes s a shrinks finer A blowup regular hits outside
  intro ρ pos
  have ru : ‖(r:ℂ)‖ = r := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp]
  obtain ⟨y,yn,each⟩ := prescribed_collar_every_ideal_point_has_spatial_concentration_on_every_sphere
    s hs normal induced j jp d rp rr atlas target cofinal (r:ℂ) ru A.positive l (shrinks.mono_left finer) ρ pos
  refine ⟨y,?_,yn⟩
  have m : y∈areaConcentrationSet (s.rescaledAreaFrom univ a) (l:Filter ℕ) :=
    s.concentrationFrom_mono a l (subset_univ _) (each univ univ_mem)
  have eq : s.rescaledAreaFrom univ a = s.rescaledPhysicalArea a := by
    funext i V
    simp [PaperSurface.rescaledAreaFrom,PaperSurface.rescaledPhysicalArea]
  rwa [eq] at m

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_nonfillable_ends_force_full_concentration_plane_boundary_for_every_nonhorizontal_leaf
