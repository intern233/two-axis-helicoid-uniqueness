import TwoAxisHelicoid.TwoAxisLeafDoubleSheet
import TwoAxisHelicoid.PaperUniformSeedNeighborhood

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- The physical normal of every original seed in a sufficiently small spatial ball is close, up to sign, to the actual limiting tangent plane. The neighborhood and eventual set of indices are common to all seeds. -/
theorem BlowdownRegularAtlas.all_physical_normals_near_regular_point
    {s : PaperSurface} {N : s.carrier → E3}
    (hN_unit : ∀ q, ‖N q‖ = 1)
    (hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) (hfiner : (l : Filter ℕ) ≤ atTop)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {y:E3} (hy:y∈L \ S) {ε:ℝ} (ep:0<ε) :
    let v:=euclideanUnitChartNormal (A.patches y hy).position 0
    ∃ δ:ℝ,0<δ ∧ ∀ᶠ n in (l:Filter ℕ),∀ p:s.carrier,
      dist (a n • coordinateToEuclidean (s.position p)) y<δ → coreNormalDistance (N p) v<ε := by
  classical
  intro v
  let Y:=fun (n:ℕ) (p:s.carrier)=>a n • coordinateToEuclidean (s.position p)
  have inhabited:Nonempty s.carrier:=by
    obtain ⟨_,q,_⟩:=(hits y hy.1 univ univ_mem).exists
    exact ⟨q⟩
  let : Nonempty s.carrier:=inhabited
  let property:=fun (_:ℕ) (p:s.carrier)=>coreNormalDistance (N p) v<ε
  have seq (z:E3) (hz:z∈({y}:Set E3)) (p:ℕ→s.carrier) (lim:Tendsto (fun n=>Y n (p n)) (l:Filter ℕ) (𝓝 z)):
      ∀ᶠ n in (l:Filter ℕ),property n (p n):=by
    obtain rfl:=mem_singleton_iff.mp hz
    obtain ⟨σ,sign,conv⟩:=regular_seq_unit_normal_tendsto hN_unit hN_perp A hfiner regular hits outside hy lim
    change Tendsto (fun n=>N (p n)) (l:Filter ℕ) (𝓝 (σ • v)) at conv
    rcases sign with rfl|rfl
    · rw [one_smul] at conv
      filter_upwards [conv (ball_mem_nhds v ep)] with n hn
      exact (min_le_left _ _).trans_lt (show ‖N (p n)-v‖<ε from by rw [←dist_eq_norm];exact hn)
    · rw [neg_one_smul] at conv
      filter_upwards [conv (ball_mem_nhds (-v) ep)] with n hn
      change dist (N (p n)) (-v)<ε at hn
      exact (min_le_right _ _).trans_lt (show ‖N (p n)+v‖<ε from by simpa only [dist_eq_norm,sub_neg_eq_add] using hn)
  obtain ⟨δ,dp,ev⟩:=uniform_neighborhood_of_converging_seeds l hfiner Y property (isCompact_singleton (x:=y)) seq
  exact ⟨δ,dp,ev.mono (fun n h p d=>h y (mem_singleton _) p d)⟩

end TwoAxisHelicoid.Paper
