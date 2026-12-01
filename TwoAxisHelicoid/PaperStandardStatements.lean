import TwoAxisHelicoid.PaperModelStatements
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Topology.Compactification.OnePoint.Basic
import TwoAxisHelicoid.ActualTorusManifoldImmersion
import Mathlib.Analysis.Normed.Affine.MazurUlam

/-!
# Theorem 1.5 (`thm:class`)(2): standard position and the conformal marking (statements)

Definition `defn:standard`, Definition `defn:weierstrass` (unit normal, complex structure of
`(M,N)`, Gauss map), and the statement of Theorem 1.5 (`thm:class`)(2); no proofs.
-/

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section

namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Metric Topology Bornology Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- Definition `defn:standard`: `M ∈ 𝓒` is in standard position with pitch `p` if `M` has a
`C¹` graph end over `H_p` (Definition `defn:graph-end` with the helicoid `H_p` itself:
`Ξ(b) = H_p(b) + u(b) N_p(b)`) and contains the `x₃`-axis and the `x₁`-axis. -/
def InStandardPosition (M : Set E3) (p : ℝ) : Prop :=
  InClassC M ∧ p ≠ 0 ∧ HasC1GraphEndOverStandard M p ∧ x3Axis ⊆ M ∧ x1Axis ⊆ M

/-- `H`, its axis `Z`, and `ℓ` are a helicoid and a straight line for `M` as in Definition
`defn:class`(3). -/
def IsClassCData (M H Z ℓ : Set E3) : Prop :=
  ∃ w v : E3, IsHelicoidWithAxis H Z ∧ HasC1GraphEnd M H ∧ Z ⊆ M ∧ IsLineWithDirection Z w ∧
    IsLineWithDirection ℓ v ∧ ℓ ⊆ M ∧ ⟪v, w⟫ = 0

/-- The cross product `v × w` in `ℝ³`. -/
def cross3 (v w : E3) : E3 :=
  coordinateToEuclidean (crossProduct (WithLp.ofLp v) (WithLp.ofLp w))

/-- The Gauss map `g = (n₁ + i n₂)/(1 - n₃)` of a unit normal `N = (n₁,n₂,n₃)`
(Definition `defn:weierstrass`); `g = ∞` exactly where `N = e₃`. -/
def stereoGauss (n : E3) : ℂ :=
  ((WithLp.ofLp n 0 : ℂ) + I * (WithLp.ofLp n 1 : ℂ)) / (1 - (WithLp.ofLp n 2 : ℂ))

/-- The class of `z ∉ Λ_{t₀}` in `𝕋_{t₀} \ {0}`. -/
def torusPoint (z : ℂ) (hz : z ∉ certifiedPeriodPair.lattice) : PuncturedPeriodTorus certifiedPeriodPair :=
  ⟨periodTorusProjection certifiedPeriodPair z,
    fun h => hz ((periodTorusProjection_eq_zero certifiedPeriodPair z).mp h)⟩

/-- Auxiliary form of the conclusion of Theorem 1.5 (`thm:class`)(2), used in the proofs; the statement of
Theorem 1.5 (`thm:class`)(2) below uses `HasComplexMarking`, which writes the complex structures out.
For a surface `M` (after ``in standard position''):
there exist a unit normal field `N` of `M` and a biholomorphism `X : 𝕋_{t₀} \ {0} → M` for the
complex structure of `(M,N)` (Definition `defn:weierstrass`) that extends to a biholomorphism of
`𝕋_{t₀}` onto `M̄ = M ∪ {E}` with `0 ↦ E` and `[1] ↦ O`, and `g ∘ X = g₁`.

Encoding.
* `N : E3 → E3` is continuous on `M` with `|N| = 1` on `M`; it is normal to `M` by the
  orientation clause below.
* `X` is a homeomorphism onto `M` (`IsClosedEmbedding X` and `range X = M`); `Xg` is `X` in the
  coordinate `z` of `𝕋_{t₀}` (`X [z] = Xg z`), whose charts are the local inverses of
  `ℂ → 𝕋_{t₀}`.
* The complex structure of `(M,N)` is the conformal class of the induced metric with the
  orientation in which `(v₁,v₂)` is positive iff `v₁ × v₂ ∈ ℝ_{>0} N`. A homeomorphism from a
  Riemann surface is biholomorphic for it iff, in local coordinates, it is a conformal immersion
  (`∂_x X ≠ 0`, `∂_x X ⊥ ∂_y X`, `|∂_x X| = |∂_y X|`) with `∂_x X × ∂_y X ∈ ℝ_{>0} N`.
* `g ∘ X = g₁` as maps to the Riemann sphere: `g(X[z]) = g₁(z)` off the pole `-a₀` of `g₁`, and
  `N = e₃` (that is, `g = ∞`) at `-a₀`.
* `M̄ = M ∪ {E}` is the one-point compactification of `M` (Construction-Theorem `consthm:bb`(2)
  identifies `M` with `M̄ \ {E}` for a compact Riemann surface `M̄`; its complex structure near `E`
  is the unique extension of that of `M`). `X̄ : 𝕋_{t₀} ≃ M̄` extends `X` and maps `0` to `E`; it is
  then biholomorphic, since `X` is and a homeomorphism that is holomorphic off a point is
  holomorphic. -/
def HasModelMarking (M : Set E3) : Prop :=
  ∃ (N : E3 → E3) (Xg : ℂ → E3) (X : PuncturedPeriodTorus certifiedPeriodPair → E3),
    ContinuousOn N M ∧ (∀ x ∈ M, ‖N x‖ = 1) ∧
    IsClosedEmbedding X ∧ range X = M ∧
    (∀ z (hz : z ∉ certifiedPeriodPair.lattice), X (torusPoint z hz) = Xg z) ∧
    (∀ z ∉ certifiedPeriodPair.lattice, ∃ D : ℂ →L[ℝ] E3, HasFDerivAt Xg D z ∧ D 1 ≠ 0 ∧
      ⟪D 1, D I⟫ = 0 ∧ ‖D 1‖ = ‖D I‖ ∧ ∃ c : ℝ, 0 < c ∧ cross3 (D 1) (D I) = c • N (Xg z)) ∧
    X onePt = 0 ∧
    (∀ z ∉ certifiedPeriodPair.lattice,
      (z + a0 ∉ certifiedPeriodPair.lattice → stereoGauss (N (Xg z)) = g1 z) ∧
      (z + a0 ∈ certifiedPeriodPair.lattice → N (Xg z) = e3)) ∧
    ∃ Xbar : PeriodTorus certifiedPeriodPair ≃ₜ OnePoint M, Xbar 0 = OnePoint.infty ∧
      ∀ (q : PuncturedPeriodTorus certifiedPeriodPair) (h : X q ∈ M),
        Xbar q.1 = ((⟨X q, h⟩ : M) : OnePoint M)

/-- Definition `defn:weierstrass`: `S` is the complex structure of `(M,N)`. It is a Riemann
surface structure on `M` (holomorphic transition maps), and every chart is a coordinate of the
conformal class of the induced metric with the orientation fixed by `N`. That is, the inverse
`w ↦ φ⁻¹(w)` of a chart `φ` is a conformal immersion (`∂_x ≠ 0`, `∂_x ⊥ ∂_y`, `|∂_x| = |∂_y|`)
whose basis `(∂_x, ∂_y)` is positive: `∂_x × ∂_y ∈ ℝ_{>0} N`. -/
def IsComplexStructureOf (M : Set E3) (N : E3 → E3) (S : ChartedSpace ℂ M) : Prop :=
  letI := S
  IsManifold 𝓘(ℂ, ℂ) ω M ∧ ∀ φ ∈ atlas ℂ M, ∀ w ∈ φ.target, ∃ D : ℂ →L[ℝ] E3,
    HasFDerivAt (fun w => ((φ.symm w : M) : E3)) D w ∧ D 1 ≠ 0 ∧ ⟪D 1, D I⟫ = 0 ∧
      ‖D 1‖ = ‖D I‖ ∧ ∃ c : ℝ, 0 < c ∧ cross3 (D 1) (D I) = c • N (φ.symm w)

/-- The conclusion of Theorem 1.5 (`thm:class`)(2) after ``in standard position'', with the complex
structures written out. There exist a unit normal field `N` of `M`, the complex structure `S` of
`(M,N)` (Definition `defn:weierstrass`) and a biholomorphism `X : 𝕋_{t₀} \ {0} → M` with
`X([1]) = O` and `g ∘ X = g₁` (`g = (n₁ + i n₂)/(1 - n₃)`, and `g = ∞`, that is `N = e₃`, at the
pole `-a₀` of `g₁`). Moreover `M̄ = M ∪ {E}`, the one-point compactification of `M`, carries a
compact Riemann surface structure `T` for which the inclusion `M → M̄` is holomorphic, so that `M`
is identified with `M̄ \ {E}` (Construction-Theorem `consthm:bb`(2)), and `X` extends to a
biholomorphism `X̄ : 𝕋_{t₀} → M̄` with `X̄(0) = E`. -/
def HasComplexMarking (M : Set E3) : Prop :=
  ∃ (N : E3 → E3) (S : ChartedSpace ℂ M), ContinuousOn N M ∧ (∀ x ∈ M, ‖N x‖ = 1) ∧
    IsComplexStructureOf M N S ∧
    letI := S
    ∃ X : PuncturedPeriodTorus certifiedPeriodPair ≃ₜ M,
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω X ∧ ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω X.symm ∧
      ((X onePt : M) : E3) = 0 ∧
      (∀ z (hz : z ∉ certifiedPeriodPair.lattice),
        (z + a0 ∉ certifiedPeriodPair.lattice →
          stereoGauss (N ((X (torusPoint z hz) : M) : E3)) = g1 z) ∧
        (z + a0 ∈ certifiedPeriodPair.lattice → N ((X (torusPoint z hz) : M) : E3) = e3)) ∧
      ∃ T : ChartedSpace ℂ (OnePoint M),
        letI := T
        IsManifold 𝓘(ℂ, ℂ) ω (OnePoint M) ∧
        ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (OnePoint.some : M → OnePoint M) ∧
        ∃ Xbar : PeriodTorus certifiedPeriodPair ≃ₜ OnePoint M,
          ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω Xbar ∧ ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω Xbar.symm ∧
          Xbar 0 = OnePoint.infty ∧ ∀ q, Xbar q.1 = ((X q : M) : OnePoint M)

/-- `M` is conformally a once-punctured torus: for some unit normal field `N` of `M`, the complex
structure of `(M,N)` (Definition `defn:weierstrass`) is biholomorphic to `(ℂ/Λ) \ {0}` for a lattice
`Λ`. (Replacing `N` by `-N` conjugates the complex structure, so the choice of `N` is immaterial.) -/
def IsConformallyPuncturedTorus (M : Set E3) : Prop :=
  ∃ (N : E3 → E3) (S : ChartedSpace ℂ M) (L : PeriodPair), ContinuousOn N M ∧
    (∀ x ∈ M, ‖N x‖ = 1) ∧ IsComplexStructureOf M N S ∧
    letI := S
    ∃ X : PuncturedPeriodTorus L ≃ₜ M,
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω X ∧ ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω X.symm

/-- An embedded, symmetric, nonperiodic genus-`1` helicoid in the sense of [HW08, pp. 767–768], as
defined in the introduction of the paper: a properly embedded minimal surface that is conformally a
once-punctured torus, is asymptotic to `H₁` (read as `dist(x, H₁) → 0`, the reading of Remark
`rem:whw-scope`), and contains the `x₁`-axis and the `x₃`-axis. -/
def IsHW08SymmetricNonperiodic (M : Set E3) : Prop :=
  IsEmbeddedMinimalPuncturedTorus M ∧ IsConformallyPuncturedTorus M ∧
    DistTendsToZero M (helicoidSurface 1) ∧ x1Axis ⊆ M ∧ x3Axis ⊆ M

/-- Corollary 1.3 (`cor:whw`), last sentence: the surface of [WHW09, Theorem 1] (an embedded `𝓗e₁`) and
the surface of [HW08, Theorem 1.1] (an embedded, symmetric, nonperiodic genus-`1` helicoid) are
similar; stated for all surfaces of the two classes. -/
def Corollary13HW08 : Prop :=
  ∀ M M' : Set E3, IsEmbeddedHe1 M → IsHW08SymmetricNonperiodic M' → IsSimilar M M'

/-- The part of Construction-Theorem 2.9(4) (`consthm:bb`(4), [BB11a, Corollary 1.3]) that the proof
of Theorem 1.2 (`thm:two-lines`) uses: every connected, properly embedded minimal surface
homeomorphic to a torus with one point removed that contains two straight lines with orthogonal
directions has distance tending to `0` from some helicoid. It follows from
`BernsteinBreinerAsymptoticHelicoid` and is the only input of Theorem 1.2 not proved in Lean. -/
def TwoLinesAsymptoticHelicoid : Prop :=
  ∀ M : Set E3, IsEmbeddedMinimalPuncturedTorus M → ContainsOrthogonalLines M →
    ∃ H, IsHelicoid H ∧ DistTendsToZero M H

/-- Existence of an embedded, symmetric, nonperiodic genus-`1` helicoid in the sense of [HW08]
([HW08, Theorem 1.1]), presupposed by the last sentence of Corollary 1.3 (`cor:whw`). -/
def HW08ClassNonempty : Prop := ∃ M : Set E3, IsHW08SymmetricNonperiodic M

/-- Theorem 1.5 (`thm:class`)(2). Let `M ∈ 𝓒`, let `H` (with axis `Z`) and `ℓ` be a helicoid and a
straight line for `M` as in the definition of `𝓒`. Then a Euclidean isometry `U` with
`U(Z) = x₃`-axis and `U(ℓ) = x₁`-axis exists (Proposition `prop:standard`(3)), and for every such
`U`, of either orientation, `U(M)` is in standard position and there exist a unit normal field `N`
of `U(M)` and a biholomorphism `X : 𝕋_{t₀} \ {0} → U(M)` for the complex structure of `(U(M),N)`
that extends to a biholomorphism of `𝕋_{t₀}` onto `M̄ = U(M) ∪ {E}` with `0 ↦ E` and `[1] ↦ O`,
and `g ∘ X = g₁` (`HasComplexMarking`). -/
def Theorem15Part2 : Prop :=
  ∀ (M H Z ℓ : Set E3), InClassC M → IsClassCData M H Z ℓ →
    (∃ U : E3 ≃ᵢ E3, U '' Z = x3Axis ∧ U '' ℓ = x1Axis) ∧
    ∀ U : E3 ≃ᵢ E3, U '' Z = x3Axis → U '' ℓ = x1Axis →
      (∃ p : ℝ, InStandardPosition (U '' M) p) ∧ HasComplexMarking (U '' M)

/-- The linear part `A` of a Euclidean isometry `U(x) = Ax + b`. -/
abbrev linPart (U : E3 ≃ᵢ E3) : E3 ≃ₗᵢ[ℝ] E3 := U.toRealAffineIsometryEquiv.linearIsometryEquiv

/-- Remark 1.4 (`rem:whw-scope`). For an embedded `𝓗e₁` `M` and a similarity `Θ(x) = λU(x)`, `λ > 0`,
`U(x) = Ax + b` with `A` orthogonal and `Ae₃ = ±e₃`, `Θ(M)` is an embedded `𝓗e₁`, also when
``(the axis)'' requires the vertical line to be the axis of `H`. An embedded `𝓗e₁` is not a cone
with vertex `0`: `cM ≠ M` for some `c > 0`, and the set of embedded `𝓗e₁` has more than one
element (so ``unique'' in Conjecture 1.1 (`conj:whw`) is read as unique up to similarity). -/
def RemarkWHWScope : Prop :=
  (∀ (M : Set E3) (c : ℝ) (U : E3 ≃ᵢ E3), 0 < c → (linPart U e3 = e3 ∨ linPart U e3 = -e3) →
    (IsEmbeddedHe1 M → IsEmbeddedHe1 ((fun x => c • U x) '' M)) ∧
    (IsEmbeddedHe1AxisReading M → IsEmbeddedHe1AxisReading ((fun x => c • U x) '' M))) ∧
  (∀ M : Set E3, IsEmbeddedHe1 M → ∃ c : ℝ, 0 < c ∧ (fun x : E3 => c • x) '' M ≠ M) ∧
  ∃ M M' : Set E3, IsEmbeddedHe1 M ∧ IsEmbeddedHe1 M' ∧ M ≠ M'

end TwoAxisHelicoid.Paper
