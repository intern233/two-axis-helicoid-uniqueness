import TwoAxisHelicoid.PaperRawRemovableMinimalGerm
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology
open scoped Topology ContDiff

/-- A smooth minimal disk at a nonzero singular point determines one
regular leaf, one tangent plane, and one spatial image germ. All three
exist on the raw blowdown and are independent of all choices. -/
theorem raw_blowdown_nonzero_singular_has_unique_physical_germ
    (s : PaperSurface) (a : ℕ → ℝ) (shrinks : Tendsto a atTop (𝓝 0))
    {l : Ultrafilter ℕ} (finer : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {o : E3} (so : o ∈ S) (nz : o ≠ 0) :
    ∃! g : Set E3 × Submodule ℝ (Fin 3 → ℝ) × Filter (Fin 3 → ℝ),
      ∃ x ∈ L \ S, ∃ X : ℂ → Fin 3 → ℝ,
        coordinateToEuclidean (X 0)=o ∧ ContDiffAt ℝ 2 X 0 ∧ Injective (fderiv ℝ X 0) ∧
        (∀ᶠ z in 𝓝 (0:ℂ),coordinateMeanCurvature X z=0) ∧
        (∀ᶠ z in 𝓝 (0:ℂ),z≠0 → coordinateToEuclidean (X z)∈A.leaf x) ∧
        g=(A.leaf x,(fderiv ℝ X 0).range,Filter.map X (𝓝 0)) := by
  obtain ⟨D,⟨⟨x,xr,rfl⟩,disk⟩,only⟩ := raw_blowdown_nonzero_singular_has_unique_smoothly_extending_leaf
    s a shrinks finer A blowup regular hits outside so nz
  obtain ⟨X,xc,sx,ix,mx,px⟩ := disk
  refine ⟨_,⟨x,xr,X,xc,sx,ix,mx,px,rfl⟩,?_⟩
  rintro _ ⟨y,yr,Y,yc,sy,iy,my,py,rfl⟩
  have one := only (A.leaf y) ⟨⟨y,yr,rfl⟩,Y,yc,sy,iy,my,py⟩
  obtain ⟨tan,germ⟩ := raw_punctured_regular_minimal_disks_have_unique_physical_germ finer A regular
    yr xr Y X yc xc sy sx iy ix my mx py px
  exact Prod.ext one (Prod.ext tan germ)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_blowdown_nonzero_singular_has_unique_physical_germ
