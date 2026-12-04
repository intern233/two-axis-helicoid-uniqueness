import TwoAxisHelicoid.PaperHarmonicChartSignedConormal
import TwoAxisHelicoid.PaperLocalConjugateAcrossFilledDisk
import TwoAxisHelicoid.PaperSpinFiniteDeletedDomains
import TwoAxisHelicoid.SpatialDifferentialNormal
noncomputable section
namespace TwoAxisHelicoid.Paper
open InnerProductSpace Matrix Complex Set Function Filter Metric Topology
open scoped ContDiff RealInnerProductSpace

theorem genuine_physical_normal_sign_on_disk (X : ℂ → RawSpatialCoordinates) {c : ℂ} {r : ℝ}
    (geo : ∀ z ∈ ball c r, (∀ i, HarmonicAt (fun w => X w i) z) ∧
      ConformalCoordinateDerivatives X z ∧ Injective (fderiv ℝ X z))
    (V : ℂ → E3)
    (vc : ContinuousOn V (ball c r))
    (unit : ∀ w ∈ ball c r, ‖V w‖ = 1)
    (orth : ∀ w ∈ ball c r, ∀ v : ℂ, inner ℝ (coordinateToEuclidean (fderiv ℝ X w v)) (V w) = 0)
    : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ w ∈ ball c r, surfaceCartesianEquiv (V w) = σ • harmonicChartNormal X w := by
  let B := ball c r
  let _ := isPreconnected_iff_preconnectedSpace.mp (convex_ball c r).isPreconnected
  let m := harmonicChartNormal X
  have an (w : ℂ) (hw : w ∈ B) : AnalyticAt ℝ X w :=
    analyticAt_pi_iff.mpr fun i => _root_.HarmonicAt.analyticAt ((geo w hw).1 i)
  have props (w : ℂ) (hw : w ∈ B) := harmonicChartNormal_data (an w hw) (geo w hw).2.1 (geo w hw).2.2
  have mc : ContinuousOn m B := fun w hw => (props w hw).1.continuousAt.continuousWithinAt
  have normM (w : ℂ) (hw : w ∈ B) : ‖coordinateToEuclidean (m w)‖ = 1 := by
    have eq := disk_cartesian_inner (m w) (m w)
    rw [real_inner_self_eq_norm_sq,(props w hw).2.2.2.2.2.1] at eq
    nlinarith only [eq,norm_nonneg (coordinateToEuclidean (m w))]
  let f₁ : C(B,RawSpatialCoordinates) := ⟨_,surfaceCartesianEquiv.continuous.comp (continuousOn_iff_continuous_domRestrict.mp vc)⟩
  let f₂ : C(B,RawSpatialCoordinates) := ⟨_,continuousOn_iff_continuous_domRestrict.mp mc⟩
  have nonzero (w : B) : f₂ w ≠ 0 := by
    intro eq
    have n := normM w w.2
    change m w = 0 at eq
    simp only [eq,map_zero,norm_zero,zero_ne_one] at n
  have signs (w : B) : f₁ w = f₂ w ∨ f₁ w = - f₂ w := by
    obtain pos|neg := harmonic_chart_physical_normal_choices (an w w.2) (geo w w.2).2.1
      (geo w w.2).2.2 (V w) (unit w w.2) (orth w w.2)
    · exact Or.inl ((congrArg surfaceCartesianEquiv pos).trans (surfaceCartesian_toEuclidean _))
    · exact Or.inr (by
        change surfaceCartesianEquiv (V w) = -harmonicChartNormal X w
        simpa only [map_neg,surfaceCartesian_toEuclidean] using congrArg surfaceCartesianEquiv neg)
  change ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ w ∈ B, surfaceCartesianEquiv (V w) = σ • m w
  
  rcases continuous_signed_normal_unique f₁ f₂ nonzero signs with h|h
  · exact ⟨1,Or.inl rfl,fun w hw => (h ⟨w,hw⟩).trans (one_smul ℝ (m w)).symm⟩
  · exact ⟨-1,Or.inr rfl,fun w hw => (h ⟨w,hw⟩).trans (neg_one_smul ℝ (m w)).symm⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.genuine_physical_normal_sign_on_disk
