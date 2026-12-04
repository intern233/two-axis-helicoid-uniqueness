import TwoAxisHelicoid.GeometricHelicoidHypotheses
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Statements of the paper *Uniqueness of the two-axis genus-one helicoid* (final version)

Definitions and statements transcribed from `reference/main_sysv2.tex`:
Definition `defn:helicoid` (helicoids `U(H_p)`, similarity), Remark 1.4 (`rem:whw-scope`)
(``asymptotic to the helicoid'' read as `dist(x,H) → 0`), Conjecture 1.1 (`conj:whw`)
(embedded `𝓗e₁`), Theorem 1.2 (`thm:two-lines`), Corollary 1.3 (`cor:whw`), and the published
input Construction-Theorem `consthm:bb`(4) ([BB11a, Corollary 1.3]).
This module contains no proofs.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Metric Topology
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- A connected, properly embedded minimal surface of `ℝ³` homeomorphic to a
torus with one point removed (the standing hypothesis of Theorem 1.2 and
Definition 3.4(1)–(2) of the paper): a smooth surface, a proper (closed)
smooth embedding with injective differential, and vanishing mean curvature
computed from the actual first and second derivatives. -/
structure PaperSurface where
  carrier : Type
  [topology : TopologicalSpace carrier]
  [separation : T2Space carrier]
  [charts : ChartedSpace ℂ carrier]
  [manifold : IsManifold 𝓘(ℝ,ℂ) ∞ carrier]
  modelTorus : PeriodPair
  topologicalType : carrier ≃ₜ PuncturedPeriodTorus modelTorus
  position : carrier → Fin 3 → ℝ
  closedEmbedding : IsClosedEmbedding position
  smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ position
  immersion : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) position x)
  minimal : ∀ x : carrier, coordinateMeanCurvature (position ∘ (chartAt ℂ x).symm) ((chartAt ℂ x) x) = 0

attribute [instance] PaperSurface.topology PaperSurface.separation PaperSurface.charts PaperSurface.manifold

/-- Euclidean space `ℝ³` of the paper. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Definition `defn:helicoid`: `H_p(r,θ) = (r cos θ, r sin θ, pθ)`. -/
def helicoidMap (p : ℝ) (b : ℝ × ℝ) : E3 :=
  coordinateToEuclidean ![b.1 * Real.cos b.2, b.1 * Real.sin b.2, p * b.2]

/-- The helicoid `H_p = H_p(ℝ²)`. -/
def helicoidSurface (p : ℝ) : Set E3 := range (helicoidMap p)

/-- The `x₃`-axis. -/
def x3Axis : Set E3 := range fun s : ℝ => coordinateToEuclidean ![0, 0, s]

/-- Definition `defn:helicoid` and Definition-Lemma `deflem:axis`: `H = U(H_p)` for a
Euclidean isometry `U` of either orientation and `p ≠ 0`; its axis is `U(x₃-axis)`. -/
def IsHelicoidWithAxis (H Z : Set E3) : Prop :=
  ∃ (U : E3 ≃ᵢ E3) (p : ℝ), p ≠ 0 ∧ H = U '' helicoidSurface p ∧ Z = U '' x3Axis

/-- `H` is a helicoid (Definition `defn:helicoid`). -/
def IsHelicoid (H : Set E3) : Prop := ∃ Z, IsHelicoidWithAxis H Z

/-- `dist(x,H) → 0` as `|x| → +∞`, `x ∈ M` (Remark 1.4 (`rem:whw-scope`)). -/
def DistTendsToZero (M H : Set E3) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ x ∈ M, R ≤ ‖x‖ → infDist x H < ε

/-- `ℓ` is a straight line with direction `v`. -/
def IsLineWithDirection (ℓ : Set E3) (v : E3) : Prop :=
  v ≠ 0 ∧ ∃ a : E3, ℓ = range fun t : ℝ => a + t • v

/-- The vector `e₃`. -/
def e3 : E3 := coordinateToEuclidean ![0, 0, 1]

/-- A vertical straight line. -/
def IsVerticalLine (ℓ : Set E3) : Prop := IsLineWithDirection ℓ e3

/-- A horizontal straight line. -/
def IsHorizontalLine (ℓ : Set E3) : Prop := ∃ v, IsLineWithDirection ℓ v ∧ ⟪v, e3⟫ = 0

/-- The image `M ⊂ ℝ³` of a surface. -/
def PaperSurface.image (s : PaperSurface) : Set E3 := range (coordinateToEuclidean ∘ s.position)

/-- `M ⊂ ℝ³` is a connected, properly embedded minimal surface homeomorphic to a
torus with one point removed (hypotheses of Theorem 1.2 (`thm:two-lines`)). -/
def IsEmbeddedMinimalPuncturedTorus (M : Set E3) : Prop := ∃ s : PaperSurface, s.image = M

/-- Definition `defn:helicoid`: `S' = Θ(S)` for a similarity `Θ(x) = λU(x)`, `λ > 0`,
`U` a Euclidean isometry of either orientation. -/
def IsSimilar (S T : Set E3) : Prop := ∃ (c : ℝ) (U : E3 ≃ᵢ E3), 0 < c ∧ T = (fun x => c • U x) '' S

/-- An embedded `𝓗e₁` (Conjecture 1.1 (`conj:whw`)), with ``asymptotic to the helicoid'' in
the weakest reading of Remark 1.4 (`rem:whw-scope`): a properly embedded minimal surface
of genus `1` with one end (homeomorphic to a torus with one point removed,
Proposition `prop:examples`, [Ric63]), `dist(x,H) → 0` for some helicoid `H`, and
containing a single vertical line and a single horizontal line. -/
def IsEmbeddedHe1 (M : Set E3) : Prop :=
  IsEmbeddedMinimalPuncturedTorus M ∧ (∃ H, IsHelicoid H ∧ DistTendsToZero M H) ∧
    (∃! ℓ : Set E3, IsVerticalLine ℓ ∧ ℓ ⊆ M) ∧ (∃! ℓ : Set E3, IsHorizontalLine ℓ ∧ ℓ ⊆ M)

/-- The same, reading the words ``(the axis)'' as the requirement that the vertical
line be the axis of `H` (Remark 1.4 (`rem:whw-scope`)). -/
def IsEmbeddedHe1AxisReading (M : Set E3) : Prop :=
  IsEmbeddedMinimalPuncturedTorus M ∧
    (∃ H Z, IsHelicoidWithAxis H Z ∧ DistTendsToZero M H ∧ IsVerticalLine Z ∧ Z ⊆ M) ∧
    (∃! ℓ : Set E3, IsVerticalLine ℓ ∧ ℓ ⊆ M) ∧ (∃! ℓ : Set E3, IsHorizontalLine ℓ ∧ ℓ ⊆ M)

/-- Conjecture 1.1 (`conj:whw`) up to similarity: an embedded `𝓗e₁` exists, and any two are similar. -/
def UniqueUpToSimilarity (He : Set E3 → Prop) : Prop :=
  (∃ M, He M) ∧ ∀ M M', He M → He M' → IsSimilar M M'

/-- Corollary 1.3 (`cor:whw`) (first two sentences). -/
def Corollary13 : Prop := UniqueUpToSimilarity IsEmbeddedHe1

/-- Corollary 1.3 (`cor:whw`) with the axis reading of Remark 1.4 (`rem:whw-scope`). -/
def Corollary13AxisReading : Prop := UniqueUpToSimilarity IsEmbeddedHe1AxisReading

/-- `M` contains two straight lines with orthogonal directions. -/
def ContainsOrthogonalLines (M : Set E3) : Prop :=
  ∃ (ℓ₁ ℓ₂ : Set E3) (v₁ v₂ : E3), IsLineWithDirection ℓ₁ v₁ ∧ IsLineWithDirection ℓ₂ v₂ ∧
    ⟪v₁, v₂⟫ = 0 ∧ ℓ₁ ⊆ M ∧ ℓ₂ ⊆ M

/-- Theorem 1.2 (`thm:two-lines`). -/
def Theorem12 : Prop :=
  ∀ M₁ M₂ : Set E3, IsEmbeddedMinimalPuncturedTorus M₁ → ContainsOrthogonalLines M₁ →
    IsEmbeddedMinimalPuncturedTorus M₂ → ContainsOrthogonalLines M₂ →
      ∃ (c : ℝ) (U : E3 ≃ᵢ E3), 0 < c ∧ M₂ = (fun x => c • U x) '' M₁

/-- Construction-Theorem `consthm:bb`(4), from [BB11a, Corollary 1.3]: the published
input of the paper's proof of Theorem 1.2 (`thm:two-lines`) (not proved in Lean). -/
def BernsteinBreinerAsymptoticHelicoid : Prop :=
  ∀ M : Set E3, IsEmbeddedMinimalPuncturedTorus M → ∃ H, IsHelicoid H ∧ DistTendsToZero M H

/-- The `x₁`-axis. -/
def x1Axis : Set E3 := range fun s : ℝ => coordinateToEuclidean ![s, 0, 0]

/-- An embedded, symmetric, nonperiodic genus-`1` helicoid in the sense of
[HW08, pp. 767–768] (introduction of the paper), with the weakest reading of
``asymptotic to `H₁`''. The conformal type ``once-punctured torus'' is weakened to
the topological type (an auxiliary, larger class; the literal class of the paper is
`IsHW08SymmetricNonperiodic`). -/
def IsEmbeddedSymmetricNonperiodicHW (M : Set E3) : Prop :=
  IsEmbeddedMinimalPuncturedTorus M ∧ DistTendsToZero M (helicoidSurface 1) ∧ x1Axis ⊆ M ∧ x3Axis ⊆ M

/-- Corollary 1.3 (`cor:whw`), last sentence (for the surfaces of [HW08]). -/
def Corollary13WHWHW : Prop :=
  ∀ M M' : Set E3, IsEmbeddedHe1 M → IsEmbeddedSymmetricNonperiodicHW M' → IsSimilar M M'

/-- Theorem 1.2 (`thm:two-lines`) for surfaces known to approach some helicoid at infinity. -/
def Theorem12GivenAsymptoticHelicoids : Prop :=
  ∀ M₁ M₂ : Set E3, IsEmbeddedMinimalPuncturedTorus M₁ → ContainsOrthogonalLines M₁ →
    (∃ H, IsHelicoid H ∧ DistTendsToZero M₁ H) →
    IsEmbeddedMinimalPuncturedTorus M₂ → ContainsOrthogonalLines M₂ →
    (∃ H, IsHelicoid H ∧ DistTendsToZero M₂ H) → IsSimilar M₁ M₂

end TwoAxisHelicoid.Paper
