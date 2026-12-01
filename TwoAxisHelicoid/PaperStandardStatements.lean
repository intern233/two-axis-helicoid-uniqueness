import TwoAxisHelicoid.PaperModelStatements
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Theorem `thm:class`(2): standard position and the conformal marking (statements)

Definition `defn:standard`, Definition `defn:weierstrass` (unit normal, complex structure of
`(M,N)`, Gauss map), and the statement of Theorem `thm:class`(2); no proofs.
-/

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section

namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Metric Topology Bornology Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- Definition `defn:standard`: `M ∈ 𝓒` is in standard position with pitch `p` if `M` has a
`C¹` graph end over `H_p` and contains the `x₃`-axis and the `x₁`-axis. -/
def InStandardPosition (M : Set E3) (p : ℝ) : Prop :=
  InClassC M ∧ p ≠ 0 ∧ HasC1GraphEnd M (helicoidSurface p) ∧ x3Axis ⊆ M ∧ x1Axis ⊆ M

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

/-- The conclusion of Theorem `thm:class`(2) for a surface `M` (after ``in standard position''):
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

/-- Theorem `thm:class`(2). Let `M ∈ 𝓒`, let `H` (with axis `Z`) and `ℓ` be a helicoid and a
straight line for `M` as in the definition of `𝓒`, and let `U` be a Euclidean isometry, of either
orientation, with `U(Z) = x₃`-axis and `U(ℓ) = x₁`-axis. Then `U(M)` is in standard position, and
`U(M)` carries the conformal marking `HasModelMarking`. -/
def Theorem13Part2 : Prop :=
  ∀ (M H Z ℓ : Set E3), InClassC M → IsClassCData M H Z ℓ →
    ∀ U : E3 ≃ᵢ E3, U '' Z = x3Axis → U '' ℓ = x1Axis →
      (∃ p : ℝ, InStandardPosition (U '' M) p) ∧ HasModelMarking (U '' M)

end TwoAxisHelicoid.Paper
