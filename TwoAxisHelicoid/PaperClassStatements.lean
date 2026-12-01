import TwoAxisHelicoid.PaperStatements
import TwoAxisHelicoid.CertifiedGlobalImmersion

/-!
# The class `𝓒` of the final paper (Definitions `defn:graph-end`, `defn:class`)

No proofs; transcribed from `reference/main_sysv2.tex`.
-/

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section

namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Metric Topology Bornology
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-! ### Class `𝓒` (Definitions `defn:graph-end`, `defn:class`) -/

/-- `N_p(r,θ) = (p sin θ, -p cos θ, r)/(r² + p²)^{1/2}` (Definition-Lemma `deflem:helicoid`(2)). -/
def helicoidNormal (p : ℝ) (b : ℝ × ℝ) : E3 :=
  (Real.sqrt (b.1 ^ 2 + p ^ 2))⁻¹ • coordinateToEuclidean ![p * Real.sin b.2, -(p * Real.cos b.2), b.1]

/-- `|∇u| = (u_r² + u_θ²/(r² + p²))^{1/2}` (Definition-Lemma `deflem:helicoid`(2)). -/
def helicoidGradNorm (p : ℝ) (u : ℝ × ℝ → ℝ) (b : ℝ × ℝ) : ℝ :=
  Real.sqrt (fderiv ℝ u b (1, 0) ^ 2 + fderiv ℝ u b (0, 1) ^ 2 / (b.1 ^ 2 + p ^ 2))

/-- Definition `defn:graph-end` over `H_p`: a compact `K ⊂ M`, an open `W ⊂ ℝ²` with
compact complement and `u ∈ C¹(W)` such that `Ξ(b) = H_p(b) + u(b)N_p(b)` is a
homeomorphism of `W` onto `M \ K`, and `|u| + |∇u| → 0` as `|b| → +∞`, `b ∈ W`. -/
def HasC1GraphEndOverStandard (M : Set E3) (p : ℝ) : Prop :=
  ∃ (K : Set E3) (W : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℝ), IsCompact K ∧ K ⊆ M ∧ IsOpen W ∧
    IsCompact Wᶜ ∧ ContDiffOn ℝ 1 u W ∧
    (∃ e : W ≃ₜ (M \ K : Set E3), ∀ b : W, (e b : E3) = helicoidMap p b + u b • helicoidNormal p b) ∧
    Tendsto (fun b => |u b| + helicoidGradNorm p u b) (cobounded (ℝ × ℝ) ⊓ 𝓟 W) (𝓝 0)

/-- Definition `defn:graph-end` over a helicoid `H`. -/
def HasC1GraphEnd (M H : Set E3) : Prop :=
  ∃ (U : E3 ≃ᵢ E3) (p : ℝ), p ≠ 0 ∧ H = U '' helicoidSurface p ∧
    HasC1GraphEndOverStandard (U.symm '' M) p

/-- Definition `defn:class`: the class `𝓒`. -/
def InClassC (M : Set E3) : Prop :=
  IsEmbeddedMinimalPuncturedTorus M ∧
    ∃ (H Z ℓ : Set E3) (w v : E3), IsHelicoidWithAxis H Z ∧ HasC1GraphEnd M H ∧ Z ⊆ M ∧
      IsLineWithDirection Z w ∧ IsLineWithDirection ℓ v ∧ ℓ ⊆ M ∧ ⟪v, w⟫ = 0

/-- The model surface of the Lean development (the translate `X₀ - X₀(-1/2 + i t₀/2)` of
the paper's `X₀`, see the paper's introduction), as a subset of `ℝ³`. -/
def leanModelSurface : Set E3 := range certifiedTorusImmersion


/-- Theorem 1.5 (`thm:class`)(1), clause ``any `M ∈ 𝓒` is similar to `M₀`'', with the model
surface of Lean. -/
def Theorem15SimilarToModel : Prop := ∀ M : Set E3, InClassC M → IsSimilar M leanModelSurface

/-- Any two surfaces of the class `𝓒` are similar. -/
def Theorem15ClassSimilar : Prop := ∀ M M' : Set E3, InClassC M → InClassC M' → IsSimilar M M'

end TwoAxisHelicoid.Paper
