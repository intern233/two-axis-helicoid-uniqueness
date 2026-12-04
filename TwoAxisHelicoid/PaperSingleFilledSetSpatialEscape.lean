import TwoAxisHelicoid.PaperCompactnessFromRegularSpatialClosure
import TwoAxisHelicoid.PaperSingleLeafPuncturedProperness
import TwoAxisHelicoid.PaperFilledLeafCauchyAlternatives
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Bornology
open scoped Topology ContDiff

/-- A closed noncompact subset of a filled true single leaf escapes in
space or accumulates at a singular point or at a different true double
leaf. Bounded self-accumulation at a regular point is ruled out. -/
theorem BlowdownRegularAtlas.closed_single_filled_set_spatial_escape
    {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} (finer : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (regular : ∀ y ∉ S, ∃ V ∈ 𝓝 y, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ y∈L, ∀ V∈𝓝 y, ∀ᶠ j in atTop, ∃ p : s.carrier, a j • coordinateToEuclidean (s.position p) ∈ V)
    {x : E3} (xr : x∈L \ S) (N : s.carrier → E3) (nc : Continuous N) (unit : ∀ p, ‖N p‖=1)
    (orth : ∀ q w, inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) w)) (N q)=0)
    (single : ∀ y∈A.leaf x, ¬ HasDoubleNormalSheets s N a l S L y) :
    letI := (A.removableLeafChartCore finer regular xr).toTopologicalSpace
    ∀ K : Set (RemovableLeafPoint (A.leaf x) S), IsClosed K → ¬ IsCompact K →
      let V := RemovableLeafPoint.position '' K
      ¬ IsBounded V ∨ ∃ y∈closure V, y∈S ∨ (y∈L \ S ∧ y∉A.leaf x ∧ HasDoubleNormalSheets s N a l S L y) := by
  let _ := (A.removableLeafChartCore finer regular xr).toTopologicalSpace
  let _ := A.intrinsicLeafTopology xr
  intro K closed noncompact V
  by_cases bound : IsBounded V
  · right
    let X := @RemovableLeafPoint.position (A.leaf x) S
    let e := @IntrinsicBlowdownLeaf.position s a l S L A x
    let j := @IntrinsicBlowdownLeaf.toRemovable s a l S L A x
    have emb := A.single_leaf_position_isEmbedding finer xr (fun y hy => regular y hy.2) hits N nc unit orth single
    have cj := (A.regularLeaf_openEmbedding_in_removableLeaf finer regular xr).continuous
    obtain ⟨y,near,absent⟩ : ∃ y∈closure V, y∉A.leaf x := by
      by_contra! all
      apply noncompact
      exact compact_of_bounded_image_with_regular_limit X (fun _ _ eq => RemovableLeafPoint.ext eq)
        e emb j cj (fun _ => rfl) closed bound (fun z hz => ⟨⟨z,all z hz⟩,rfl⟩)
    refine ⟨y,near,?_⟩
    by_cases singular : y∈S
    · exact Or.inl singular
    right
    have subset : V ⊆ closure (A.leaf x) := by
      rintro _ ⟨p,_,rfl⟩
      exact A.filled_leaf_position_mem_regular_closure p
    have lim : y∈closure (A.leaf x) := closure_minimal subset isClosed_closure near
    have yl : y∈L := closure_minimal (fun p hp => (A.leaf_subset_regular xr hp).1) A.closedL lim
    have dis : Disjoint (A.leaf x) (A.leaf y) := (A.leaf_eq_or_disjoint x y).resolve_left
      (fun eq => absent (eq.symm ▸ A.mem_leaf_self y))
    refine ⟨⟨yl,singular⟩,absent,accumulating_leaves_force_actual_double_normal_sheets finer A ⟨yl,singular⟩
      (regular y singular) hits N nc unit orth ?_⟩
    apply closure_mono _ lim
    exact fun p hp => ⟨(A.leaf_subset_regular xr hp).1,disjoint_left.mp dis hp⟩
  · exact Or.inl bound
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.closed_single_filled_set_spatial_escape
