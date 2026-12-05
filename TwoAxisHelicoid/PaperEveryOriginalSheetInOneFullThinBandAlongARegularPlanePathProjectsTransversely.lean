import TwoAxisHelicoid.PaperOriginalNormalsFlattenUniformlyOnEachCompactPortionOfARegularFlatLevel
import Mathlib.Topology.MetricSpace.Thickening

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Metric Topology InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace unitInterval

/-- The compact set can cross multiple atlas patches and need not be a disk.
All intervening material sheets have transverse normal projection. -/
theorem the_original_normal_is_transverse_throughout_a_uniform_band_over_any_compact_regular_flat_set
    (s : PaperSurface) {N : E3 → E3} (normal : IsGeometricUnitNormalField s.image N)
    {a : ℕ → ℝ} {l : Ultrafilter ℕ} (finer : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ i in atTop, ∀ p : s.carrier,
      a i • coordinateToEuclidean (s.position p) ∈ V →
      surfaceCurvatureScale (fun q => a i • s.position q) p ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ i in atTop, ∃ p : s.carrier,
      a i • coordinateToEuclidean (s.position p) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ i in atTop, ∀ p : s.carrier,
      a i • coordinateToEuclidean (s.position p) ∉ V)
    {m : E3} {c : ℝ} (flat : IsFlatBlowdownPlane A m c)
    {K : Set E3} (compact : IsCompact K) (plane : ∀ x ∈ K, inner ℝ x m = c ∧ x ∉ S) :
    ∃ δ > 0, ∀ᶠ i in (l : Filter ℕ), ∀ x ∈ K, ∀ b : ℝ, |b| < δ →
      ∀ p : s.carrier, x + b • m = a i • coordinateToEuclidean (s.position p) →
        inner ℝ m (N (coordinateToEuclidean (s.position p))) ≠ 0 := by
  obtain ⟨U, op, sub, control⟩ := compact_regular_flat_level_controls_every_original_normal
    s normal finer A regular hits outside flat compact plane (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨δ, pos, tube⟩ := compact.exists_thickening_subset_open op sub
  refine ⟨δ, pos, control.mono ?_⟩
  intro i hi x hx b small p eq
  have distlt : dist (x + b • m) x < δ := by
    simpa [dist_eq_norm, norm_smul, Real.norm_eq_abs,flat.1] using small
  have ht : a i • coordinateToEuclidean (s.position p) ∈ U := by
    rw [←eq]
    exact tube (Metric.mem_thickening_iff.mpr ⟨x,hx,distlt⟩)
  let ν := N (coordinateToEuclidean (s.position p))
  intro zero
  have z : inner ℝ ν m = 0 := (real_inner_comm _ _).trans zero
  have one : inner ℝ m m = 1 := by rw [real_inner_self_eq_norm_sq,flat.1]; norm_num
  rcases hi p ht with upper | lower
  · have h := abs_real_inner_le_norm (ν-m) m
    rw [inner_sub_left,z,one,flat.1,mul_one] at h
    norm_num at h
    exact upper.not_ge h
  · have h := abs_real_inner_le_norm (ν+m) m
    rw [inner_add_left,z,one,flat.1,mul_one] at h
    norm_num at h
    exact lower.not_ge h
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_original_normal_is_transverse_throughout_a_uniform_band_over_any_compact_regular_flat_set
