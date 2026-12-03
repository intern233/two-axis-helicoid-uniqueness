import TwoAxisHelicoid.PaperRawSingleSheetUniqueNearest
import TwoAxisHelicoid.PaperCompactSurfaceSingleSheetNeighborhoods
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology InnerProductSpace
open scoped Topology Manifold ContDiff RealInnerProductSpace
noncomputable section

/-- Canonical continuous nearest-point lifts to the original surfaces:
on any compact subset of a multiplicity-one regular leaf, there is a
fixed open neighborhood with eventually continuous lifts, and their
actual rescaled positions converge uniformly to the identity on the
compact set. In particular the same lift takes a closed loop to a
closed loop in the original abstract surface. -/
theorem raw_single_sheet_compact_sets_have_continuous_uniform_lifts
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) {K:Set E3} (compact:IsCompact K) (kn:K.Nonempty) (regK:K⊆L \ S)
    (regular:∀ x∈K,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ x∈K,∀ V∈𝓝 x,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (N:s.carrier→E3) (continuous:Continuous N) (unit:∀ q,‖N q‖=1)
    (orth:∀ q v,⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v),N q⟫_ℝ=0)
    (single:∀ x∈K,¬HasDoubleNormalSheets s N a l S L x) :
    ∃ (U:Set E3) (π:ℕ→E3→s.carrier),IsOpen U ∧ K⊆U ∧
      (∀ᶠ j in (l:Filter ℕ),ContinuousOn (π j) U) ∧
      (∀ j y q,dist y (a j • coordinateToEuclidean (s.position (π j y)))≤dist y (a j • coordinateToEuclidean (s.position q))) ∧
      TendstoUniformlyOn (fun j y=>a j • coordinateToEuclidean (s.position (π j y))) id (l:Filter ℕ) K := by
  classical
  let Y (j:ℕ)(q:s.carrier):=a j • s.position q
  let X (j:ℕ):=coordinateToEuclidean ∘ Y j
  have changeX (j:ℕ)(q:s.carrier):X j q=a j • coordinateToEuclidean (s.position q):=map_smul _ _ _
  obtain ⟨x,hx⟩:=kn
  obtain ⟨_,p₀,_⟩:=(hits x hx univ univ_mem).exists
  have emb (j:ℕ):IsClosedEmbedding (Y j):=(Homeomorph.smulOfNeZero (a j) (A.positive j).ne').isClosedEmbedding.comp s.closedEmbedding
  have existsNearest (j:ℕ)(y:E3):∃ p:s.carrier,∀ q,dist y (X j p)≤dist y (X j q):=by
    obtain ⟨p,_,h⟩:=tube_exists_nearest (emb j) ⟨p₀⟩ y
    exact ⟨p,h⟩
  choose π nearest using existsNearest
  let H (j:ℕ)(y:E3):=∃! p:s.carrier,∀ q,dist y (X j p)≤dist y (X j q)
  obtain ⟨U,op,contU,tail⟩:=compact_eventual_physical_neighborhood compact H (by
    intro y hy
    simpa only [H,changeX] using raw_no_double_sheets_uniform_nearest_point_ball finer A (regK hy) (regular y hy) (hits y hy) N continuous unit orth (single y hy))
  refine ⟨U,π,op,contU,tail.mono ?_,by simpa only [←changeX] using nearest,?_⟩
  · intro j singleAt
    have ex:IsEmbedding (X j):=surfaceCartesianEquiv.symm.toHomeomorph.isEmbedding.comp (emb j).isEmbedding
    apply ex.isInducing.continuousOn_iff.mpr
    apply continuous_on_unique_nearest_projection (C:=range (X j)) (tube_surface_isClosed (emb j))
    · exact fun y _=>⟨π j y,rfl⟩
    · rintro y _ _ ⟨q,rfl⟩;exact nearest j y q
    · rintro y hy _ ⟨q,rfl⟩ eq
      have u:=singleAt y hy
      have other:∀ z,dist y (X j q)≤dist y (X j z):=fun z=>eq.trans_le (nearest j y z)
      exact congrArg (X j) (u.unique other (nearest j y))
  · apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε ep
    have approx:=compact_physical_hits_uniform compact (fun j q=>a j • coordinateToEuclidean (s.position q)) (fun x hx V hV=>finer (hits x hx V hV)) ep
    filter_upwards [approx] with j good
    intro y hy
    obtain ⟨q,hq⟩:=good y hy
    rw [dist_comm] at hq
    change dist y (a j • coordinateToEuclidean (s.position (π j y)))<ε
    rw [←changeX]
    exact (nearest j y q).trans_lt (by rwa [changeX])
end
end TwoAxisHelicoid.Paper
