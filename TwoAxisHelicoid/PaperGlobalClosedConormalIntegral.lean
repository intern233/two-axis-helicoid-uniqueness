import TwoAxisHelicoid.PaperJointConjugateOperator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
noncomputable section
namespace TwoAxisHelicoid.Paper
open Filter Set Function Metric Topology Matrix MeasureTheory
open scoped ContDiff Topology

/-- Exactness at every parametrized point gives the ordinary vanishing flux
on every closed regular or singular C¹ curve in a parametrized surface. -/
theorem exact_physical_closed_conormal_integral {M : Type} [TopologicalSpace M]
    (X : M → RawSpatialCoordinates) (N : M → E3) (F : M → RawSpatialCoordinates)
    (nc : Continuous N) (fc : Continuous F)
    (law : ∀ (γ : ℝ → M) t (D : ℝ →L[ℝ] RawSpatialCoordinates), ContinuousAt γ t →
      HasFDerivAt (X ∘ γ) D t → HasFDerivAt (fun w => F (γ w))
        ((-(rawCrossContinuous (surfaceCartesianEquiv (N (γ t))))).comp D) t)
    (γ : ℝ → M) {u v : ℝ} (ord : u ≤ v) (cg : ContinuousOn γ (Icc u v)) (smooth : ContDiff ℝ 1 (X ∘ γ))
    (closed : γ u = γ v) : (∫ t in u..v, surfaceCartesianEquiv (N (γ t)) ⨯₃ deriv (X ∘ γ) t) = 0 := by
  let T := fun t => rawCrossContinuous (surfaceCartesianEquiv (N (γ t))) (deriv (X ∘ γ) t)
  have cT : ContinuousOn T (Icc u v) := (rawCrossContinuous.continuous.comp_continuousOn
    (surfaceCartesianEquiv.continuous.comp_continuousOn (nc.comp_continuousOn cg))).clm_apply
    (smooth.continuous_deriv (by norm_num)).continuousOn
  have int : IntervalIntegrable T volume u v := (uIcc_of_le ord ▸ cT : ContinuousOn T (uIcc u v)).intervalIntegrable
  have d (t : ℝ) (openT : t ∈ Ioo u v) : HasDerivAt (fun s => -F (γ s)) (T t) t := by
    have ct := (cg t ⟨openT.1.le,openT.2.le⟩).continuousAt (mem_of_superset (isOpen_Ioo.mem_nhds openT) Ioo_subset_Icc_self)
    have hd := (smooth.differentiable (by norm_num) t).hasFDerivAt
    have derivative := (law γ t _ ct hd).hasDerivAt.neg
    simpa only [T,ContinuousLinearMap.comp_apply,_root_.neg_apply,neg_neg,deriv,Pi.neg_apply] using! derivative
  have integral := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ord (fc.comp_continuousOn cg).neg d int
  change (∫ t in u..v, T t) = 0
  rw [integral]
  change -F (γ v) - -F (γ u) = 0
  rw [closed,sub_self]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.exact_physical_closed_conormal_integral

