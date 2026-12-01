import TwoAxisHelicoid.FirstContactTangentPlanes
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

namespace TwoAxisHelicoid
open Set Filter Topology
open scoped Topology

/-- Two regular surface tangent planes annihilated by the same
nonzero ambient differential must agree. -/
theorem regular_planes_common_nonzero_annihilator
    {A B : ℂ →L[ℝ] (Fin 3 → ℝ)} {D : (Fin 3 → ℝ) →L[ℝ] ℝ}
    (ia : Function.Injective A) (ib : Function.Injective B) (nonzero : D≠0)
    (da : ∀ v, D (A v)=0) (db : ∀ v, D (B v)=0) : A.range=B.range := by
  by_contra different
  have spanning := difference_surjective_of_distinct_tangent_planes A B ia ib (by simp) different
  apply nonzero
  ext p
  obtain ⟨u,v,equal⟩ := spanning p
  change D p=0
  rw [←equal,map_sub,da,db,sub_self]

/-- At a critical point of an ambient level function restricted to a
regular surface, the surface is tangent to every regular level sheet
through the point, provided the ambient differential is nonzero. -/
theorem noncritical_level_surface_tangency {f : (Fin 3 → ℝ) → ℝ}
    {X Y : ℂ → Fin 3 → ℝ} {a b : ℂ}
    (df : DifferentiableAt ℝ f (X a)) (dx : DifferentiableAt ℝ X a) (dy : DifferentiableAt ℝ Y b)
    (ix : Function.Injective (fderiv ℝ X a)) (iy : Function.Injective (fderiv ℝ Y b))
    (meet : X a=Y b) (nonzero : fderiv ℝ f (X a)≠0)
    (critical : fderiv ℝ (f ∘ X) a=0) (level : fderiv ℝ (f ∘ Y) b=0) :
    (fderiv ℝ X a).range=(fderiv ℝ Y b).range := by
  have cx : (fderiv ℝ f (X a)).comp (fderiv ℝ X a)=0 :=
    (df.hasFDerivAt.comp a dx.hasFDerivAt).fderiv.symm.trans critical
  have dfy : HasFDerivAt f (fderiv ℝ f (X a)) (Y b) := meet ▸ df.hasFDerivAt
  have cy : (fderiv ℝ f (X a)).comp (fderiv ℝ Y b)=0 :=
    (dfy.comp b dy.hasFDerivAt).fderiv.symm.trans level
  exact regular_planes_common_nonzero_annihilator ix iy nonzero
    (fun v => congrArg (fun L : ℂ →L[ℝ] ℝ => L v) cx)
    (fun v => congrArg (fun L : ℂ →L[ℝ] ℝ => L v) cy)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.noncritical_level_surface_tangency
