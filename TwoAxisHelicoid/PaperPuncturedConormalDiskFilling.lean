import TwoAxisHelicoid.PaperHarmonicChartSignedConormal
import TwoAxisHelicoid.PaperLocalConjugateAcrossFilledDisk
import TwoAxisHelicoid.PaperSpinFiniteDeletedDomains
import TwoAxisHelicoid.SpatialDifferentialNormal
noncomputable section
namespace TwoAxisHelicoid.Paper
open InnerProductSpace Matrix Complex Set Function Filter Metric Topology
open scoped ContDiff RealInnerProductSpace

/-- Both a continuous choice of physical normal and its single-valued
conjugate through a punctured minimal disk extend across the puncture with
the exact same conormal differential. -/
theorem extend_punctured_conjugate_over_regular_disk (X : ℂ → RawSpatialCoordinates) {c : ℂ} {r : ℝ}
    (geo : ∀ z ∈ ball c r, (∀ i, HarmonicAt (fun w => X w i) z) ∧
      ConformalCoordinateDerivatives X z ∧ Injective (fderiv ℝ X z))
    (V : ℂ → E3) (F : ℂ → RawSpatialCoordinates)
    (vc : ContinuousOn V (ball c r \ {c}))
    (unit : ∀ w ∈ ball c r \ {c}, ‖V w‖ = 1)
    (orth : ∀ w ∈ ball c r \ {c}, ∀ v : ℂ, inner ℝ (coordinateToEuclidean (fderiv ℝ X w v)) (V w) = 0)
    (law : ∀ w ∈ ball c r \ {c}, HasFDerivAt F
      ((-(rawCrossContinuous (surfaceCartesianEquiv (V w)))).comp (fderiv ℝ X w)) w) :
    ∃ (v : ℂ → E3) (f : ℂ → RawSpatialCoordinates), ContinuousOn v (ball c r) ∧
      (∀ w ∈ ball c r, ‖v w‖ = 1 ∧ HasFDerivAt f ((-(rawCrossContinuous (surfaceCartesianEquiv (v w)))).comp (fderiv ℝ X w)) w) ∧
      (∀ w ∈ ball c r \ {c}, V w = v w ∧ F w = f w) := by
  let B := ball c r
  let D := B \ {c}
  have op : IsOpen D := isOpen_ball.sdiff isClosed_singleton
  have pc : IsPreconnected D := spin_connected_domain_delete_point B isOpen_ball (convex_ball c r).isPreconnected c
  let _ := isPreconnected_iff_preconnectedSpace.mp pc
  let m := harmonicChartNormal X
  have an (w : ℂ) (hw : w ∈ B) : AnalyticAt ℝ X w :=
    analyticAt_pi_iff.mpr fun i => _root_.HarmonicAt.analyticAt ((geo w hw).1 i)
  have props (w : ℂ) (hw : w ∈ B) := harmonicChartNormal_data (an w hw) (geo w hw).2.1 (geo w hw).2.2
  have mc : ContinuousOn m B := fun w hw => (props w hw).1.continuousAt.continuousWithinAt
  have normM (w : ℂ) (hw : w ∈ B) : ‖coordinateToEuclidean (m w)‖ = 1 := by
    have eq := disk_cartesian_inner (m w) (m w)
    rw [real_inner_self_eq_norm_sq,(props w hw).2.2.2.2.2.1] at eq
    nlinarith only [eq,norm_nonneg (coordinateToEuclidean (m w))]
  let f₁ : C(D,RawSpatialCoordinates) := ⟨_,surfaceCartesianEquiv.continuous.comp (continuousOn_iff_continuous_domRestrict.mp vc)⟩
  let f₂ : C(D,RawSpatialCoordinates) := ⟨_,continuousOn_iff_continuous_domRestrict.mp (mc.mono sdiff_subset)⟩
  have nonzero (w : D) : f₂ w ≠ 0 := by
    intro eq
    have n := normM w w.2.1
    change m w = 0 at eq
    simp only [eq,map_zero,norm_zero,zero_ne_one] at n
  have signs (w : D) : f₁ w = f₂ w ∨ f₁ w = - f₂ w := by
    obtain pos|neg := harmonic_chart_physical_normal_choices (an w w.2.1) (geo w w.2.1).2.1
      (geo w w.2.1).2.2 (V w) (unit w w.2) (orth w w.2)
    · exact Or.inl ((congrArg surfaceCartesianEquiv pos).trans (surfaceCartesian_toEuclidean _))
    · exact Or.inr (by
        change surfaceCartesianEquiv (V w) = -harmonicChartNormal X w
        simpa only [map_neg,surfaceCartesian_toEuclidean] using congrArg surfaceCartesianEquiv neg)
  obtain ⟨σ,hσ,sign⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ w ∈ D, surfaceCartesianEquiv (V w) = σ • m w := by
    rcases continuous_signed_normal_unique f₁ f₂ nonzero signs with h|h
    · exact ⟨1,Or.inl rfl,fun w hw => (h ⟨w,hw⟩).trans (one_smul ℝ (m w)).symm⟩
    · exact ⟨-1,Or.inr rfl,fun w hw => (h ⟨w,hw⟩).trans (neg_one_smul ℝ (m w)).symm⟩
  obtain ⟨g,dg⟩ := full_harmonic_disk_conormal_primitive X geo
  let v := fun w => coordinateToEuclidean (σ • m w)
  let h := fun w => σ • g w
  have V_eq (w : ℂ) (hw : w ∈ D) : V w = v w := by
    apply surfaceCartesianEquiv.injective
    exact (sign w hw).trans (surfaceCartesian_toEuclidean _).symm
  have dH (w : ℂ) (hw : w ∈ B) : HasFDerivAt h
      ((-(rawCrossContinuous (surfaceCartesianEquiv (v w)))).comp (fderiv ℝ X w)) w := by
    apply ((dg w hw).const_smul σ).congr_fderiv
    ext1 u
    simp only [v,surfaceCartesian_toEuclidean,ContinuousLinearMap.comp_apply,_root_.smul_apply,
      _root_.neg_apply,map_smul,smul_neg,m]
  obtain ⟨k,const⟩ := op.exists_eq_add_of_fderiv_eq pc
    (fun w hw => (law w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (dH w hw.1).differentiableAt.differentiableWithinAt) (fun w hw => by
      rw [(law w hw).fderiv,(dH w hw.1).fderiv,V_eq w hw])
  refine ⟨v,fun w => h w+k,coordinateToEuclidean.continuous.comp_continuousOn (mc.const_smul σ),?_,?_⟩
  · intro w hw
    refine ⟨?_,(dH w hw).add_const k⟩
    rcases hσ with hσ|hσ <;> simp only [v,hσ,one_smul,neg_one_smul,map_neg,norm_neg,normM w hw]
  · exact fun w hw => ⟨V_eq w hw,const hw⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.extend_punctured_conjugate_over_regular_disk

