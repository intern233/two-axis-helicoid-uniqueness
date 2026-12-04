import TwoAxisHelicoid.PaperSingleValuedCompanionLimit
import TwoAxisHelicoid.PaperRegularLeafAwayFromOriginConnected
import TwoAxisHelicoid.PaperSingleLeafPhysicalConjugateLipschitz
noncomputable section
namespace TwoAxisHelicoid.Paper
open Matrix Set Filter Function Topology Metric InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

variable {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} (finer : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (regular : ∀ y ∉ S, ∃ V ∈ 𝓝 y, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ y ∈ L, ∀ V ∈ 𝓝 y, ∀ᶠ j in atTop, ∃ p : s.carrier, a j • coordinateToEuclidean (s.position p) ∈ V)
    (outside : ∀ y ∉ L, ∃ V ∈ 𝓝 y, ∀ᶠ j in atTop, ∀ p : s.carrier, a j • coordinateToEuclidean (s.position p) ∉ V)
    {x : E3} (xr : x ∈ L \ S)


variable (N : s.carrier → E3) (nc : Continuous N) (unit : ∀ p, ‖N p‖ = 1)
    (orth : ∀ q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q) = 0)

include finer regular xr hits nc unit orth in
/-- On the connected regular leaf away from the origin, the globally
defined conjugates of the original annular end have a single-valued
locally Lipschitz limit. It is independent of all physical seed choices. -/
theorem BlowdownRegularAtlas.single_leaf_global_companion_limit
    (single : ∀ y ∈ A.leaf x, ¬ HasDoubleNormalSheets s N a l S L y) (small : Tendsto a atTop (𝓝 0))
    (K : Set s.carrier) (ck : IsCompact K) (Y R : s.carrier → Fin 3 → ℝ)
    (companion : ∀ (p : ℂ → s.carrier) (z : ℂ), p z ∉ K → DifferentiableAt ℝ (s.position ∘ p) z →
      DifferentiableAt ℝ (Y ∘ p) z ∧ ∀ v : ℂ,
        fderiv ℝ (Y ∘ p) z v = -(R (p z) ⨯₃ fderiv ℝ (s.position ∘ p) z v) ∧
        ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) z v)‖ = ‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) z v)‖) :
    let U := A.leaf x \ {0}
    let X := fun j (q : s.carrier) => a j • coordinateToEuclidean (s.position q)
    let W := fun j (q : s.carrier) => a j • coordinateToEuclidean (Y q)
    ∀ p : U, ∃ (b : ℕ → s.carrier) (F : U → E3), Tendsto (fun j => X j (b j)) (l:Filter ℕ) (𝓝 (p:E3)) ∧ F p = 0 ∧
      (∀ y : U, ∀ γ : ℕ → s.carrier, Tendsto (fun j => X j (γ j)) (l : Filter ℕ) (𝓝 (y:E3)) →
        Tendsto (fun j => W j (γ j) - W j (b j)) (l : Filter ℕ) (𝓝 (F y))) ∧
      (∀ y : U, ∃ r > 0, ∀ a b : U, dist (a:E3) y < r → dist (b:E3) y < r →
        dist (F a) (F b) ≤ 2 * dist (a:E3) b) ∧ Continuous F := by
  intro U X W p
  apply single_valued_companion_on_connected_limit l X W U p (A.leaf_away_from_origin_preconnected xr)
  · intro y
    obtain ⟨γ,conv⟩ := local_set_hits_have_full_converging_selection X (hits y (A.leaf_subset_regular xr y.2.1).1)
    exact ⟨γ,conv.mono_left finer⟩
  · intro y
    have yr := A.leaf_subset_regular xr y.2.1
    exact actual_single_leaf_local_companion_lipschitz finer A yr y.2.2 (regular y yr.2) (hits y yr.1)
      N nc unit orth (single y y.2.1) small K ck Y R companion
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.single_leaf_global_companion_limit
