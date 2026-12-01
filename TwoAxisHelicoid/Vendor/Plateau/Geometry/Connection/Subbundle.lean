/- Local adaptation under Apache-2.0 from qinz1yang/differential-geometry
commit 13c41a632efb8fbf93101c8a20f2a9214ab33240. Imports relocated;
autoImplicit=false explicit. See SOURCE_MAP.json and MODIFICATIONS.md. -/
import TwoAxisHelicoid.Vendor.Plateau.Bundle.Section
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic

set_option autoImplicit false


set_option autoImplicit false

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]

def IsCovariantlyInvariantSubmoduleFamily
    (cov : CovariantDerivative I F V)
    (S : ∀ x, Submodule ℝ (V x)) : Prop :=
  ∀ (s : Cₛ^∞⟮I; F, V⟯) (U : Set M), IsOpen U →
    (∀ x ∈ U, s x ∈ S x) →
    ∀ x ∈ U, ∀ v : TangentSpace I x, cov s x v ∈ S x

namespace IsCovariantlyInvariantSubmoduleFamily

omit [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I] in
theorem covariantDerivative_mem
    {cov : CovariantDerivative I F V} {S : ∀ x, Submodule ℝ (V x)}
    (h : IsCovariantlyInvariantSubmoduleFamily cov S)
    (s : Cₛ^∞⟮I; F, V⟯) {U : Set M} (hU : IsOpen U)
    (hs : ∀ x ∈ U, s x ∈ S x) {x : M} (hx : x ∈ U)
    (v : TangentSpace I x) :
    cov s x v ∈ S x :=
  h s U hU hs x hx v

end IsCovariantlyInvariantSubmoduleFamily

end DifferentialGeometry.Geometry.Connection
