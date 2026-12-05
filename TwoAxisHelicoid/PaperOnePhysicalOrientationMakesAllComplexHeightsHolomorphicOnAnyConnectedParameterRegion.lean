import TwoAxisHelicoid.PaperRealizedHolomorphicHeightPair
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Topology Metric Matrix InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- A single material normal chooses one orientation on the whole
connected parameter region, even when that region is an annulus. -/
theorem a_genuine_physical_normal_has_one_sign_on_a_connected_chart_domain (X : ℂ → RawSpatialCoordinates) {U:Set ℂ}(conn:IsPreconnected U)
    (geo : ∀ z ∈ U, (∀ i, HarmonicAt (fun w => X w i) z) ∧
      ConformalCoordinateDerivatives X z ∧ Injective (fderiv ℝ X z))
    (V : ℂ → E3)
    (vc : ContinuousOn V (U))
    (unit : ∀ w ∈ U, ‖V w‖ = 1)
    (orth : ∀ w ∈ U, ∀ v : ℂ, inner ℝ (coordinateToEuclidean (fderiv ℝ X w v)) (V w) = 0)
    : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ w ∈ U, surfaceCartesianEquiv (V w) = σ • harmonicChartNormal X w := by
  let B := U
  let _ := isPreconnected_iff_preconnectedSpace.mp conn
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

/-- The orientation sign is common to all three physical coordinates
and all real linear combinations on the complete connected domain. -/
theorem one_sign_makes_all_physical_complex_heights_holomorphic_on_a_connected_chart_domain (X : ℂ → RawSpatialCoordinates) {U:Set ℂ}(conn:IsPreconnected U)(op:IsOpen U)
    (geo : ∀ z ∈ U, (∀ i, HarmonicAt (fun w => X w i) z) ∧
      ConformalCoordinateDerivatives X z ∧ Injective (fderiv ℝ X z))
    (V : ℂ → E3) (F : ℂ → RawSpatialCoordinates) (vc : ContinuousOn V (U))
    (unit : ∀ z∈U, ‖V z‖=1)
    (orth : ∀ z∈U, ∀ w : ℂ, inner ℝ (coordinateToEuclidean (fderiv ℝ X z w)) (V z) = 0)
    (law : ∀ z∈U, HasFDerivAt F ((-(rawCrossContinuous (surfaceCartesianEquiv (V z)))).comp (fderiv ℝ X z)) z)
    :
    ∃ σ : ℝ, (σ=1 ∨ σ = -1) ∧ ∀m:RawSpatialCoordinates,AnalyticOnNhd ℂ
      (fun z => ((m ⬝ᵥ X z : ℝ) : ℂ) + I * ((σ * (m ⬝ᵥ F z) : ℝ) : ℂ)) (U) := by
  obtain ⟨σ,sign,normal⟩ := a_genuine_physical_normal_has_one_sign_on_a_connected_chart_domain X conn geo V vc unit orth
  refine ⟨σ,sign,?_⟩
  intro m
  apply DifferentiableOn.analyticOnNhd _ op
  intro z hz
  let D := fderiv ℝ X z
  let H := physicalHeightCovector m
  have an : AnalyticAt ℝ X z := analyticAt_pi_iff.mpr fun i => _root_.HarmonicAt.analyticAt ((geo z hz).1 i)
  have A := H.hasFDerivAt.comp z an.differentiableAt.hasFDerivAt
  have B := (H.hasFDerivAt.comp z (law z hz)).const_smul σ
  have cr (w : ℂ) : (σ • (H.comp ((-(rawCrossContinuous (surfaceCartesianEquiv (V z)))).comp D))) w =
      -(H.comp D (I*w)) := by
    simp only [ContinuousLinearMap.comp_apply,_root_.smul_apply,_root_.neg_apply,map_neg,rawCrossContinuous_apply, normal z hz]
    rw [map_smul,LinearMap.smul_apply,harmonic_chart_cross_normal_action an (geo z hz).2.1 (geo z hz).2.2]
    rcases sign with h|h <;> simp [h,D]
  have analytic := physical_conjugate_pair_differentiableAt A B cr
  simpa only [Function.comp_def,H,physicalHeightCovector_apply,Pi.smul_apply,smul_eq_mul] using analytic.differentiableWithinAt

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_genuine_physical_normal_has_one_sign_on_a_connected_chart_domain
#print axioms TwoAxisHelicoid.Paper.one_sign_makes_all_physical_complex_heights_holomorphic_on_a_connected_chart_domain
