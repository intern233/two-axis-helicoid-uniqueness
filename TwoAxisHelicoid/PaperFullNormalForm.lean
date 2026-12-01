import TwoAxisHelicoid.PaperMarkedWeierstrassForm
import TwoAxisHelicoid.PaperMarkedModelPeriods

/-! The complete normal-form existence statement for a surface in standard
position, with one fixed normal, induced complex structure, biholomorphism,
compactification and height coefficient throughout.

The proof uses the already closed classification of class C and transports
the certified model. Thus it proves a stronger existence statement with
(t,a,m)=(t0,a0,1), by an acyclic order different from the manuscript. -/

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Topology
open scoped ContDiff Manifold ComplexConjugate
set_option maxHeartbeats 1600000

def HasFullCertifiedNormalForm (M : Set E3) (κ : ℝ) : Prop :=
  κ≠0 ∧ ∃ (N : E3 → E3) (S : ChartedSpace ℂ M), ContinuousOn N M ∧
    ∃ unit : ∀ x∈M,‖N x‖=1, IsComplexStructureOf M N S ∧
    letI:=S
    ∃ X : PuncturedPeriodTorus certifiedPeriodPair ≃ₜ M,
      ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω X ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω X.symm ∧
      (∀ q,(X q : E3)=κ • paperX0 q) ∧ (X onePt : E3)=0 ∧
      (∀ z (hz : z∉certifiedPeriodPair.lattice),(X (torusPoint z hz) : E3)=scaledModelGlobal κ z) ∧
      (∀ z (hz : z∉certifiedPeriodPair.lattice),
        sphereGauss (unitNormalValue N unit (X (torusPoint z hz)))=sphereModelGauss z) ∧
      (∀ z (hz : z∉certifiedPeriodPair.lattice),∀ v : ℂ,
        paperHeightDifferentialAmbient (N (X (torusPoint z hz)))
          (fderiv ℝ (scaledModelGlobal κ) z v)=(κ:ℂ)*dh0 z*v) ∧
      (∀ z (hz : z∉certifiedPeriodPair.lattice),∀ v : ℂ,∀ j : Fin 3,
        paperCoordinateHodgeForm (N (X (torusPoint z hz)))
          (fderiv ℝ (scaledModelGlobal κ) z v) j=(κ:ℂ)*paperPhi0 z j*v) ∧
      (∀ q : PeriodTorus certifiedPeriodPair,∀ γ : Path q q,(∀ s,γ s≠0) →
        (∃ f : C(unitInterval,ℂ),periodTorusProjection certifiedPeriodPair ∘ f=γ) ∧
        ∀ f : C(unitInterval,ℂ),periodTorusProjection certifiedPeriodPair ∘ f=γ → ∀ j : Fin 3,
          (scaledModelComplexPrimitive κ j (f 1)-scaledModelComplexPrimitive κ j (f 0)).re=0) ∧
      (∀ z∉certifiedPeriodPair.lattice,
        scaledModelGlobal κ (conj z)=
          coordinateToEuclidean ![scaledModelGlobal κ z 0,-scaledModelGlobal κ z 1,-scaledModelGlobal κ z 2] ∧
        scaledModelGlobal κ (-conj z)=
          coordinateToEuclidean ![-scaledModelGlobal κ z 0,-scaledModelGlobal κ z 1,scaledModelGlobal κ z 2] ∧
        scaledModelGlobal κ (-z)=
          coordinateToEuclidean ![-scaledModelGlobal κ z 0,scaledModelGlobal κ z 1,-scaledModelGlobal κ z 2]) ∧
      (scaledModelGlobal κ '' modelRealParameters=x1Axis ∧
        scaledModelGlobal κ '' modelImaginaryParameters=x3Axis) ∧
      (∀ z∉certifiedPeriodPair.lattice,
        Nonempty (PiecewiseComplexPath certifiedPeriodPair.latticeᶜ 1 z) ∧
        ∀ p : PiecewiseComplexPath certifiedPeriodPair.latticeᶜ 1 z,
          scaledModelGlobal κ z=coordinateToEuclidean
            (fun j => (p.integral (fun w => (κ:ℂ)*paperPhi0 w j)).re)) ∧
      (∀ z w : ℂ,w∈certifiedPeriodPair.lattice →
        ∀ p : PiecewiseComplexPath certifiedPeriodPair.latticeᶜ z (z+w),
          ∀ j,(p.integral (fun w => (κ:ℂ)*paperPhi0 w j)).re=0) ∧
      ∃ T : ChartedSpace ℂ (OnePoint M),letI:=T
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧
        ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some : M → OnePoint M) ∧
        ∃ Xbar : PeriodTorus certifiedPeriodPair ≃ₜ OnePoint M,
          ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω Xbar ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω Xbar.symm ∧
          Xbar 0=OnePoint.infty ∧ ∀ q,Xbar q.1=((X q : M) : OnePoint M)

theorem scaled_model_full_normal_form {κ : ℝ} (hκ : κ≠0) :
    HasFullCertifiedNormalForm ((fun x : E3 => κ • x) '' paperM0) κ := by
  obtain ⟨N,S,hNc,hunit,hS,X,hX,hhol,hholi,hzero,hG,hbar⟩ := scaled_model_complex_marking_for κ hκ
  obtain ⟨_,_,_,_,_,_,hcover,_⟩ := theorem_1_5_part_1
  refine ⟨hκ,N,S,hNc,hunit,hS,X,hhol,hholi,hX,hzero,?_,
    sphere_gauss_of_marking_coordinates N X hNc hunit hG,
    marked_model_height_pullback hκ N X hNc hunit hX hG,
    marked_model_weierstrass_pullback hκ N X hNc hunit hX hG,
    scaled_model_all_continuous_torus_periods κ,
    fun _ hz => scaled_model_reflections κ hz,scaled_model_axis_images hκ,?_,
    fun _ _ hω p => scaled_model_all_torus_real_periods κ hω p,hbar⟩
  · intro z hz
    rw [hX]
    change κ • paperX0 ⟨periodTorusProjection certifiedPeriodPair z,_⟩=scaledModelGlobal κ z
    rw [hcover z hz]
    rfl
  · intro z hz
    exact ⟨model_integral_paths_nonempty hz,fun p => scaled_model_integral_formula κ p⟩

/-- Definition-Theorem 6.8, in a stronger form which already chooses the
certified parameters and integer 1. No normal form or end theorem is an
additional hypothesis: the input is the paper's standard-position class. -/
theorem paper_definition_theorem_6_8 {M : Set E3} {p : ℝ}
    (hM : InStandardPosition M p) :
    0<t0 ∧ a0∈Ioo (0:ℝ) 1 ∧
      certifiedPeriodPair.weierstrassP a0=((Real.pi/t0:ℝ):ℂ)-thetaZeta t0 1 ∧
      ∃ κ : ℝ,HasFullCertifiedNormalForm M κ := by
  obtain ⟨κ,hκ,hscale⟩ := standard_eq_scaled_model hM
  exact ⟨certifiedClosedParameters.height_pos,certifiedClosedParameters.abscissa_mem,
    model_vertical_root_literal,κ,by rw [hscale];exact scaled_model_full_normal_form hκ⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.scaled_model_full_normal_form
#print axioms TwoAxisHelicoid.Paper.paper_definition_theorem_6_8
