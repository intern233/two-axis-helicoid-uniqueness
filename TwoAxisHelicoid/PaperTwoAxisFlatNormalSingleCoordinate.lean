import TwoAxisHelicoid.PaperCoordinatePlaneHalfturnClassification
import TwoAxisHelicoid.PaperRawPolarSingularSetOnCoordinateAxis
noncomputable section
namespace TwoAxisHelicoid.Paper
open TwoAxisHelicoid Set Filter Topology Metric Matrix
open scoped Topology Manifold ContDiff RealInnerProductSpace
/-- Both original axial half-turns fix the unoriented normal to any genuine
flat plane in the limiting atlas. Thus its normal has exactly one nonzero
coordinate, even when the curvature singular set is arbitrary. -/
theorem two_axis_raw_flat_plane_normal_has_one_nonzero_coordinate
    (s:PaperSurface)
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    (a : ℕ → ℝ) (shrinks : Tendsto a atTop (𝓝 0))
    {l : Ultrafilter ℕ} (hfiner : (l : Filter ℕ) ≤ atTop)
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
    {n₀:E3}{c:ℝ}(fp:IsFlatBlowdownPlane A n₀ c):
    ∃k:Fin 3,n₀ k≠0 ∧ (∀j:Fin 3,j≠k→n₀ j=0) ∧ ∀x:E3,inner ℝ n₀ x=0 ↔ x k=0:=by
  have hX:=CoordinateClassification.flat_plane_halfTurnX_transport s horizontal vertical A blowup regular hits outside fp
  have hZ:=CoordinateClassification.flat_plane_halfTurnZ_transport s horizontal vertical A blowup regular hits outside fp
  have hcolX:=flat_blowdown_planes_parallel paper_unconditional_one_sided_disk_estimate s a shrinks hfiner A blowup regular hits outside hX fp
  have hcolZ:=flat_blowdown_planes_parallel paper_unconditional_one_sided_disk_estimate s a shrinks hfiner A blowup regular hits outside hZ fp
  have hX_coords : (n₀ 1 = 0 ∧ n₀ 2 = 0) ∨ n₀ 0 = 0 := by
    rcases hcolX with hpos | hneg
    · left
      have h1 := congrArg (fun v : E3 => v 1) hpos
      have h2 := congrArg (fun v : E3 => v 2) hpos
      change -n₀ 1 = n₀ 1 at h1; change -n₀ 2 = n₀ 2 at h2
      exact ⟨by linarith, by linarith⟩
    · right
      have h0 := congrArg (fun v : E3 => v 0) hneg
      change n₀ 0 = -n₀ 0 at h0; linarith
  have hZ_coords : (n₀ 0 = 0 ∧ n₀ 1 = 0) ∨ n₀ 2 = 0 := by
    rcases hcolZ with hpos | hneg
    · left
      have h0 := congrArg (fun v : E3 => v 0) hpos
      have h1 := congrArg (fun v : E3 => v 1) hpos
      change -n₀ 0 = n₀ 0 at h0; change -n₀ 1 = n₀ 1 at h1
      exact ⟨by linarith, by linarith⟩
    · right
      have h2 := congrArg (fun v : E3 => v 2) hneg
      change n₀ 2 = -n₀ 2 at h2; linarith
  have ex:∃k:Fin 3,∀j:Fin 3,j≠k→n₀ j=0:=by
    rcases hX_coords with ⟨h1,h2⟩|h0
    · exact ⟨0,by intro j h;fin_cases j <;> simp_all⟩
    · rcases hZ_coords with ⟨_,h1⟩|h2
      · exact ⟨2,by intro j h;fin_cases j <;> simp_all⟩
      · exact ⟨1,by intro j h;fin_cases j <;> simp_all⟩
  obtain ⟨k,off⟩:=ex
  have nz:n₀ k≠0:=by
    intro z
    have all:n₀=0:=by
      apply PiLp.ext
      intro j
      by_cases eq:j=k
      · simpa [eq] using z
      · exact off j eq
    have norm:=fp.1
    simp [all] at norm
  refine ⟨k,nz,off,?_⟩
  intro x
  have dot:inner ℝ n₀ x=n₀ k*x k:=by
    rw [inner_eq_dot,dotProduct,Finset.sum_eq_single k]
    · intro j _ h
      simp [off j h]
    · simp
  rw [dot,mul_eq_zero]
  simp [nz]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.two_axis_raw_flat_plane_normal_has_one_nonzero_coordinate
