/- Local adaptation, 2026-11-27: copied under Apache-2.0 from
qinz1yang/differential-geometry at 13c41a632efb8fbf93101c8a20f2a9214ab33240.
Import paths are relocated and autoImplicit=false is made explicit,
matching the upstream lakefile; mathematical namespaces and theorem
statements are retained. See SOURCE_MAP.json and
MODIFICATIONS.md at TwoAxisHelicoid/Vendor/Plateau. -/
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Curvature.Riemann.RawFields
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Coordinates.Fields.Tensor
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Metric.TensorInner.Cotangent.InverseMetric
import TwoAxisHelicoid.Vendor.Plateau.Tensor.RSTensor.Algebra.Contraction
import TwoAxisHelicoid.Vendor.Plateau.Tensor.RSTensor.Defs
import TwoAxisHelicoid.Vendor.Plateau.Tensor.Multilinear.Bundle.Fiber
import TwoAxisHelicoid.Vendor.Plateau.Tensor.Multilinear.Bundle.Defs
import TwoAxisHelicoid.Vendor.Plateau.Tensor.Alternating.Composition
import TwoAxisHelicoid.Vendor.Plateau.Tensor.Multilinear.Composition
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
import TwoAxisHelicoid.Vendor.Plateau.Tensor.Multilinear.Smoothness.LinearIsometry
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Data.Bundle
import TwoAxisHelicoid.Vendor.Plateau.Tensor.Multilinear.Bundle.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TwoAxisHelicoid.Vendor.Plateau.Tensor.Multilinear.Curry.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import TwoAxisHelicoid.Vendor.Plateau.Tensor.Multilinear.Bundle.TensorProduct
import TwoAxisHelicoid.Vendor.Plateau.Tensor.Multilinear.Bundle.Section
import TwoAxisHelicoid.Vendor.Plateau.Tensor.Product.Basis
import TwoAxisHelicoid.Vendor.Plateau.Tensor.Product.Bundle
import TwoAxisHelicoid.Vendor.Plateau.Tensor.Product.Pretrivialization
import TwoAxisHelicoid.Vendor.Plateau.Tensor.Product.Defs
import TwoAxisHelicoid.Vendor.Plateau.Tensor.Product.HomEquiv
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Contraction
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.Algebra.Module.Equiv
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Idempotent
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.RestrictScalars
import TwoAxisHelicoid.Vendor.Plateau.Tensor.Alternating.Curry
import TwoAxisHelicoid.Vendor.Plateau.Tensor.Alternating.Flip
import TwoAxisHelicoid.Vendor.Plateau.Tensor.Multilinear.Flip
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Operator.Mul
import TwoAxisHelicoid.Vendor.Plateau.Tensor.Alternating.Reindexing.Domain
import Mathlib.LinearAlgebra.Alternating.Basic
import TwoAxisHelicoid.Vendor.Plateau.Tensor.Alternating.Shuffle.Decomposition
import TwoAxisHelicoid.Vendor.Plateau.Tensor.Alternating.Shuffle.Split
import Mathlib.GroupTheory.Perm.Option
import Mathlib.LinearAlgebra.Alternating.DomCoprod
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Group
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
import Mathlib.Tactic.Cases
import Mathlib.Topology.FiberBundle.Basic
import TwoAxisHelicoid.Vendor.Plateau.Tensor.Product.Fiber
import Mathlib.Topology.VectorBundle.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import TwoAxisHelicoid.Vendor.Plateau.Bundle.Section
import TwoAxisHelicoid.Vendor.Plateau.Tensor.RSTensor.Field
import TwoAxisHelicoid.Vendor.Plateau.Tensor.Multilinear.PredualBasis
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Trace

set_option autoImplicit false
open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

open Bundle DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]


abbrev Tensor13Section :=
  TensorRSField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) ∞ 1 3


abbrev Tensor04Section :=
  Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) ∞ 4


abbrev FourTensorField := Tensor04Section (I := I) (M := M)


abbrev Tensor02Section :=
  Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) ∞ 2


abbrev TwoTensorField := Tensor02Section (I := I) (M := M)


abbrev Tensor02At (x : M) :=
  Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x


abbrev Tensor04At (x : M) :=
  Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 4 x


abbrev Tensor13At (x : M) :=
  TensorRSSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 3 x

def scalarOne0S (x : M) : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) 0 x :=
  ContinuousMultilinearMap.constOfIsEmpty Real
    (fun _ : Fin 0 => TangentSpace I x) 1

def ricciFromRm13At {x : M} (Rm13 : Tensor13At (I := I) (M := M) x) :
    Tensor02At (I := I) (M := M) x :=
  (contractTrace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 0 2 x Rm13)
    (scalarOne0S (I := I) x)


def vec2 {x : M} (X Y : TangentSpace I x) : Fin 2 -> TangentSpace I x :=
  fun i => if i = 0 then X else Y


def vec3 {x : M} (X Y Z : TangentSpace I x) : Fin 3 -> TangentSpace I x :=
  fun i => if i = 0 then X else if i = 1 then Y else Z


def vec4 {x : M} (W X Y Z : TangentSpace I x) : Fin 4 -> TangentSpace I x :=
  fun i => if i = 0 then W else if i = 1 then X else if i = 2 then Y else Z


def tensor02ToField (Ric : Tensor02Section (I := I) (M := M)) :
    RawTwoTensorField (I := I) (M := M) :=
  fun x X Y => Ric x (vec2 X Y)


def tensor04ToField (Rm04 : Tensor04Section (I := I) (M := M)) :
    RawFourTensorField (I := I) (M := M) :=
  fun x X Y Z W => Rm04 x (vec4 X Y Z W)

def tensor04StandardAt {x : M} (Rm04 : Tensor04At (I := I) (M := M) x)
    (X Y Z W : TangentSpace I x) : Real :=
  Rm04 (vec4 X Y Z W)

def tensor04OutAt {x : M} (Rm04 : Tensor04At (I := I) (M := M) x)
    (W X Y Z : TangentSpace I x) : Real :=
  Rm04 (vec4 X Y Z W)

def tensor04StandardToOutPerm : Equiv.Perm (Fin 4) where
  toFun i := if i = 0 then 3 else if i = 1 then 0 else if i = 2 then 1 else 2
  invFun i := if i = 0 then 1 else if i = 1 then 2 else if i = 2 then 3 else 0
  left_inv i := by
    fin_cases i <;> simp
  right_inv i := by
    fin_cases i <;> simp

def tensor04StandardOfOutAt {x : M} (Rm04Out : Tensor04At (I := I) (M := M) x) :
    Tensor04At (I := I) (M := M) x :=
  Rm04Out.domDomCongr tensor04StandardToOutPerm

omit [FiniteDimensional ℝ E] in
@[simp]
theorem tensor04StandardAt_apply
    {x : M} (Rm04 : Tensor04At (I := I) (M := M) x)
    (X Y Z W : TangentSpace I x) :
    tensor04StandardAt (I := I) (M := M) Rm04 X Y Z W =
      Rm04 (vec4 X Y Z W) := rfl

omit [FiniteDimensional ℝ E] in
@[simp]
theorem tensor04OutAt_apply
    {x : M} (Rm04 : Tensor04At (I := I) (M := M) x)
    (W X Y Z : TangentSpace I x) :
    tensor04OutAt (I := I) (M := M) Rm04 W X Y Z =
      Rm04 (vec4 X Y Z W) := rfl

omit [FiniteDimensional ℝ E] in
@[simp]
theorem tensor04StandardOfOutAt_apply
    {x : M} (Rm04Out : Tensor04At (I := I) (M := M) x)
    (X Y Z W : TangentSpace I x) :
    tensor04StandardOfOutAt (I := I) (M := M) Rm04Out (vec4 X Y Z W) =
      Rm04Out (vec4 W X Y Z) := by
  change Rm04Out (fun i => (vec4 X Y Z W) (tensor04StandardToOutPerm i)) =
    Rm04Out (vec4 W X Y Z)
  congr 1
  funext i
  fin_cases i <;> simp [tensor04StandardToOutPerm, vec4]

def tensor04ToStandardField (Rm04 : Tensor04Section (I := I) (M := M)) :
    RawFourTensorField (I := I) (M := M) :=
  fun x X Y Z W => tensor04StandardAt (I := I) (Rm04 x) X Y Z W

def tensor04ToOutField (Rm04 : Tensor04Section (I := I) (M := M)) :
    RawFourTensorField (I := I) (M := M) :=
  fun x W X Y Z => tensor04OutAt (I := I) (Rm04 x) W X Y Z


def ricciComp
    {Idx : Type*}
    (Ric : Tensor02Section (I := I) (M := M))
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (x : M) (i j : Idx) : Real :=
  Ric x (vec2 (frame i x) (frame j x))


def rm04Comp
    {Idx : Type*}
    (Rm04 : Tensor04Section (I := I) (M := M))
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (x : M) (i j k l : Idx) : Real :=
  Rm04 x (vec4 (frame i x) (frame j x) (frame k x) (frame l x))

def rm13Comp
    {Idx : Type*} {u : Set M}
    (Rm13 : Tensor13Section (I := I) (M := M))
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E ∞ frame u)
    (x : M) (a b c d : Idx) : Real :=
  Rm13 x (dualToCotangent (hframe.coeff a x)) (vec3 (frame b x) (frame c x) (frame d x))

structure CurvatureSections where
  rm13 : Tensor13Section (I := I) (M := M)
  rm04 : Tensor04Section (I := I) (M := M)
  ricci : Tensor02Section (I := I) (M := M)
  scalar : M -> Real
  scalarSmooth : ContMDiff I 𝓘(Real) ∞ scalar

@[simp]
theorem rm04_comp_eq_eval
    {Idx : Type*}
    (Rm04 : Tensor04Section (I := I) (M := M))
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (x : M) (i j k l : Idx) :
    rm04Comp (I := I) Rm04 frame x i j k l =
      Rm04 x (vec4 (frame i x) (frame j x) (frame k x) (frame l x)) :=
  rfl

end DifferentialGeometry.Geometry.Curvature
