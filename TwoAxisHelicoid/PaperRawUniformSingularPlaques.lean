import TwoAxisHelicoid.TwoAxisSingularSmoothLeaf
import TwoAxisHelicoid.OneSidedDiskCurvatureUnconditional
import TwoAxisHelicoid.PaperFilledGraphInteriorControl

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Matrix Set Filter Metric Topology
open scoped Topology ContDiff

/-- All nonzero singular points of the same raw blowdown admit actual minimal leaf disks on a single relative length scale. The disks have uniform interior curvature and tilt estimates, including their centers. -/
theorem raw_blowdown_uniform_singular_plaques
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
    : ∃ c : ℝ, 0<c ∧ ∀ o∈S, o≠0 →
        ∃ (r : ℝ) (T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (u : ℂ → ℝ) (y : E3),
          0<r ∧ c*‖o‖≤r ∧ r≤‖o‖/32 ∧
          (∀ v w,T v ⬝ᵥ T w=v ⬝ᵥ w) ∧ u 0=0 ∧ y∈L \ S ∧
          (∀ z∈ball (0:ℂ) r,ContDiffAt ℝ ∞ u z ∧ MinimalGraphEquation u z) ∧
          (∀ z∈ball (0:ℂ) r \ {0},‖fderiv ℝ u z‖≤1/100 ∧
            o + coordinateToEuclidean (T.symm ![z.re,z.im,u z])∈A.leaf y) ∧
          (∀ z∈ball (0:ℂ) (3*r/4),chartCurvatureScale (euclideanGraph u) z≤12288/r) ∧
          (∀ w∈ball (0:ℂ) (r/4),∀ z∈ball (0:ℂ) (r/4),
            ‖utsMgGrad u z-utsMgGrad u w‖≤(172032/r)*dist z w) := by
  obtain ⟨c,cp,all⟩ := paper_uniform_singular_smooth_extended_disks paper_unconditional_one_sided_disk_estimate
    s a shrinks finer A blowup regular hits outside
  refine ⟨c,cp,?_⟩
  intro o so nz
  obtain ⟨r,T,u,y,_,_,rp,lo,hi,orth,_,_,_,u0,sm,small,yr,maps,_⟩ := all so nz
  exact ⟨r,T,u,y,rp,lo,hi,orth,u0,yr,sm,fun z hz => ⟨(small z hz).2,maps z hz⟩,
    filled_minimal_graph_uniform_curvature_and_tilt rp sm (fun z hz => (small z hz).2)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_blowdown_uniform_singular_plaques
