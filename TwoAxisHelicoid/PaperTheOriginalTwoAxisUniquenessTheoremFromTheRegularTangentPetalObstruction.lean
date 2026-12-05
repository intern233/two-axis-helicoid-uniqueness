import TwoAxisHelicoid.PaperARegularTangentPetalAroundAnActualNonzeroCentralSingularityMustFailToCloseInSomeThinSlab
import TwoAxisHelicoid.PaperEveryRegularBasedPetalInOneHalfplaneHasAnActualClosedLiftInArbitrarilyThinMiddleHeightSlabs
import TwoAxisHelicoid.PaperTheExactOriginalUniquenessTheoremReducesToExcludingOneNonzeroSingularityOfThePerpendicularBlowdown
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Metric Topology InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace unitInterval

/-- On the plane spanned by two actual axes, a nonzero isolated blowup
cannot occur: on the same extraction, the exact same petal would admit
and forbid a closed, sufficiently thin material lift. -/
theorem a_genuine_perpendicular_central_plane_with_relatively_separated_coplanar_singularities_has_no_nonzero_singularity
    (s : PaperSurface)
    (hx : ∀ u : ℝ, (![u,0,0] : Fin 3 → ℝ) ∈ range s.position)
    (hz : ∀ u : ℝ, (![0,0,u] : Fin 3 → ℝ) ∈ range s.position)
    {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (finer : (l : Filter ℕ) ≤ atTop) (sh : Tendsto a atTop (𝓝 0))
    (blow : ∀ o ∈ S, ∀ V ∈ 𝓝 o, ∀ B : ℝ, ∀ᶠ i in atTop, ∃ q : s.carrier,
      a i • coordinateToEuclidean (s.position q) ∈ V ∧ B < surfaceCurvatureScale (fun p => a i • s.position p) q)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ i in atTop, ∀ p : s.carrier,
      a i • coordinateToEuclidean (s.position p) ∈ V → surfaceCurvatureScale (fun q => a i • s.position q) p ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ i in atTop, ∃ p : s.carrier, a i • coordinateToEuclidean (s.position p) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ i in atTop, ∀ p : s.carrier, a i • coordinateToEuclidean (s.position p) ∉ V)
    (flat : IsFlatBlowdownPlane A e2 0) (central : ∀ z ∈ S, inner ℝ z e2 = 0)
    (gap : ∃ δ > 0, ∀ z ∈ S, z ≠ 0 → ∀ w ∈ S, w ≠ z → δ * ‖z‖ ≤ dist w z) :
    ∀ z ∈ S, z = 0 := by
  obtain ⟨δ,dp,separated⟩ := gap
  have count := a_relatively_radially_separated_raw_singular_set_is_countable dp separated
  obtain ⟨N,normal⟩ := raw_punctured_torus_has_geometric_unit_normal (show IsEmbeddedMinimalPuncturedTorus s.image from ⟨s,rfl⟩)
  obtain ⟨T,hT⟩ := geometric_unit_normal_has_induced_atlas (show IsEmbeddedMinimalPuncturedTorus s.image from ⟨s,rfl⟩) normal
  intro z sz
  by_contra nz
  have oh : z 1 = 0 := by simpa [e2,PiLp.inner_apply,Fin.sum_univ_three] using central z sz
  obtain ⟨k,b,γ,d,h,axis,bn,dd,hp,loop,base,plane,away,side,reject⟩ :=
    an_isolated_nonzero_central_blowup_has_a_regular_based_petal_with_no_closed_original_lift_in_one_thin_slab
      s A.positive sh count z oh nz (blow z sz)
  have closed := every_regular_one_sided_petal_based_on_a_true_axis_has_an_original_closed_lift_in_each_positive_height_slab
    s normal hT hx hz finer sh A regular hits outside flat k axis b bn γ loop base plane dd away side hp
  obtain ⟨i,⟨⟨G,ends,trace⟩,impossible⟩⟩ := (closed.and (finer reject)).exists
  exact impossible G trace ends

/-- The two unmarked properly embedded minimal punctured tori of Theorem
1.2 satisfy the similarity conclusion under the original two-line conditions. -/
theorem theorem_1_2 : Theorem12 := by
  apply exact_theorem12_of_excluding_a_unit_singularity_on_a_genuine_perpendicular_flat_plane
  intro s hx hz a l S L A finer sh _ blow reg hits outside flat central gap z sz
  have eq := a_genuine_perpendicular_central_plane_with_relatively_separated_coplanar_singularities_has_no_nonzero_singularity
    s hx hz A finer sh blow reg hits outside flat central gap z sz
  rw [eq,norm_zero]
  exact zero_ne_one
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_genuine_perpendicular_central_plane_with_relatively_separated_coplanar_singularities_has_no_nonzero_singularity
#print axioms TwoAxisHelicoid.Paper.theorem_1_2
