import TwoAxisHelicoid.PaperFluxHeightLinearAlgebra
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Matrix Function Topology
open scoped ContDiff Topology

/-- On a regular closed curve in an affine plane, exactness of the conormal
forces the tangent plane of the surface to agree with that affine plane at
some point. This allows intrinsic continuous curves through filled points. -/
theorem exact_conormal_implies_closed_level_critical_point {M : Type} [TopologicalSpace M]
    (X : M → RawSpatialCoordinates) (N : M → E3) (F : M → RawSpatialCoordinates)
    (fc : Continuous F)
    (law : ∀ (γ : ℝ → M) t (D : ℝ →L[ℝ] RawSpatialCoordinates), ContinuousAt γ t →
      HasFDerivAt (X ∘ γ) D t → HasFDerivAt (fun w => F (γ w))
        ((-(rawCrossContinuous (surfaceCartesianEquiv (N (γ t))))).comp D) t)
    (γ : ℝ → M) {u v : ℝ} (ord : u < v) (cg : ContinuousOn γ (Icc u v))
    (dγ : ∀ t∈Ioo u v, DifferentiableAt ℝ (X ∘ γ) t) (closed : γ u = γ v)
    (regular : ∀ t∈Ioo u v, deriv (X ∘ γ) t ≠ 0)
    (orth : ∀ t∈Ioo u v, surfaceCartesianEquiv (N (γ t)) ⬝ᵥ deriv (X ∘ γ) t = 0)
    (m : RawSpatialCoordinates) (height : ℝ)
    (level : ∀ t∈Icc u v, m ⬝ᵥ X (γ t) = height) :
    ∃ t∈Ioo u v, surfaceCartesianEquiv (N (γ t)) ⨯₃ m = 0 := by
  let H := physicalHeightCovector m
  let f := fun t => H (F (γ t))
  let tangent := deriv (X ∘ γ)
  let n := fun t => surfaceCartesianEquiv (N (γ t))
  have df (t : ℝ) (interior : t ∈ Ioo u v) :
      HasDerivAt f (-(m ⬝ᵥ (n t ⨯₃ tangent t))) t := by
    have cg' := (cg t ⟨interior.1.le,interior.2.le⟩).continuousAt
      (mem_of_superset (isOpen_Ioo.mem_nhds interior) Ioo_subset_Icc_self)
    have hp := (law γ t _ cg' (dγ t interior).hasFDerivAt).hasDerivAt
    have total := H.hasFDerivAt.comp_hasDerivAt t hp
    simpa only [f,H,n,tangent,deriv,ContinuousLinearMap.comp_apply,_root_.neg_apply,
      Function.comp_apply,Function.comp_def,rawCrossContinuous_apply,physicalHeightCovector_apply,dotProduct_neg] using! total
  have cont : ContinuousOn f (Icc u v) := H.continuous.comp_continuousOn (fc.comp_continuousOn cg)
  have ends : f u = f v := congrArg (fun p => H (F p)) closed
  obtain ⟨t,it,dt⟩ := exists_hasDerivAt_eq_zero ord cont ends df
  refine ⟨t,it,raw_flux_level_cross_zero _ _ _ (regular t it) (orth t it) ?_ (neg_eq_zero.mp dt)⟩
  have heightDerivative := H.hasFDerivAt.comp_hasDerivAt t (dγ t it).hasDerivAt
  have constant : (fun s => H (X (γ s))) =ᶠ[𝓝 t] (fun _ => height) := by
    filter_upwards [isOpen_Ioo.mem_nhds it] with w hw
    exact (physicalHeightCovector_apply _ _).trans (level w ⟨hw.1.le,hw.2.le⟩)
  have zeroD := (hasDerivAt_const t height).congr_of_eventuallyEq constant
  exact (physicalHeightCovector_apply _ _).symm.trans (heightDerivative.unique zeroD)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.exact_conormal_implies_closed_level_critical_point
