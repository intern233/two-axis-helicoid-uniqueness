import TwoAxisHelicoid.HarmonicComplexCoefficient
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.MeanValue

set_option autoImplicit false
namespace TwoAxisHelicoid
open Complex Set Metric Filter InnerProductSpace
open scoped Topology

/-- For actual weakly conformal coordinates the differential has rank
two exactly when its holomorphic null coefficient is nonzero. -/
theorem harmonic_conformal_regular_iff_coefficient_ne_zero
    {X : ℂ → Fin 3 → ℝ} {z : ℂ}
    (differentiable : DifferentiableAt ℝ X z)
    (conformal : ConformalCoordinateDerivatives X z) :
    Function.Injective (fderiv ℝ X z) ↔ immersionComplexCoefficient X z≠0 := by
  constructor
  · exact immersionComplexCoefficient_regular differentiable
  · intro nonzero
    rw [(immersionComplexCoefficient_hasFDerivAt differentiable).fderiv]
    exact nullRealDerivative_injective (immersionComplexCoefficient_null conformal) nonzero

/-- A nonconstant actual harmonic map on a connected open region has
a nonzero complex derivative somewhere. No immersion is assumed. -/
theorem harmonic_nonconstant_has_nonzero_coefficient
    {X : ℂ → Fin 3 → ℝ} {U : Set ℂ}
    (openU : IsOpen U) (connected : IsPreconnected U)
    (harmonic : ∀ z∈U, ∀ j, HarmonicAt (fun w => X w j) z)
    (nonconstant : ∃ x∈U, ∃ y∈U, X x≠X y) :
    ∃ z∈U, immersionComplexCoefficient X z≠0 := by
  by_contra missing
  have coefficientZero : ∀ z∈U, immersionComplexCoefficient X z=0 := by
    simpa only [not_exists,not_and,not_not] using missing
  have differentiable (z : ℂ) (hz : z∈U) : DifferentiableAt ℝ X z :=
    (analyticAt_pi_iff.mpr fun j => _root_.HarmonicAt.analyticAt (harmonic z hz j)).differentiableAt
  have zero : EqOn (fderiv ℝ X) 0 U := by
    intro z hz
    rw [(immersionComplexCoefficient_hasFDerivAt (differentiable z hz)).fderiv,
      coefficientZero z hz]
    ext v j
    simp
  obtain ⟨x,hx,y,hy,different⟩ := nonconstant
  exact different (openU.is_const_of_fderiv_eq_zero connected
    (fun z hz => (differentiable z hz).differentiableWithinAt) zero hx hy)

/-- Branch points of a nonconstant weakly conformal harmonic disk
are finite on every compact subset of the parameter interior. This
is a derived statement about the actual map, not a regularity input. -/
theorem harmonic_conformal_finite_branch_points
    {X : ℂ → Fin 3 → ℝ} {U : Set ℂ}
    (openU : IsOpen U) (connected : IsConnected U)
    (harmonic : ∀ z∈U, ∀ j, HarmonicAt (fun w => X w j) z)
    (conformal : ∀ z∈U, ConformalCoordinateDerivatives X z)
    (nonconstant : ∃ x∈U, ∃ y∈U, X x≠X y)
    {K : Set ℂ} (compact : IsCompact K) (inside : K⊆U) :
    {z∈K | ¬Function.Injective (fderiv ℝ X z)}.Finite := by
  obtain ⟨p,hp,nonzero⟩ := harmonic_nonconstant_has_nonzero_coefficient
    openU connected.isPreconnected harmonic nonconstant
  have analytic : AnalyticOnNhd ℂ (immersionComplexCoefficient X) U := by
    intro z hz
    exact AnalyticAt.pi fun j => scalarComplexCoefficient_analyticAt (harmonic z hz j)
  have discrete := analytic.preimage_zero_mem_codiscreteWithin nonzero hp connected
  have finiteZeros := compact.finite_sdiff_of_mem_codiscreteWithin
    ((Filter.codiscreteWithin_mono inside) discrete)
  apply finiteZeros.subset
  intro z hz
  refine ⟨hz.1,?_⟩
  change ¬immersionComplexCoefficient X z≠0
  intro nonzeroZ
  apply hz.2
  exact (harmonic_conformal_regular_iff_coefficient_ne_zero
    (analyticAt_pi_iff.mpr fun j => _root_.HarmonicAt.analyticAt
      (harmonic z (inside hz.1) j)).differentiableAt
    (conformal z (inside hz.1))).mpr nonzeroZ

/-- The regular locus is genuinely open and nonempty. In subsequent
stability statements, regular patches therefore exist for the actual map. -/
theorem harmonic_conformal_regular_locus_open_nonempty
    {X : ℂ → Fin 3 → ℝ} {U : Set ℂ}
    (openU : IsOpen U) (connected : IsPreconnected U)
    (harmonic : ∀ z∈U, ∀ j, HarmonicAt (fun w => X w j) z)
    (conformal : ∀ z∈U, ConformalCoordinateDerivatives X z)
    (nonconstant : ∃ x∈U, ∃ y∈U, X x≠X y) :
    IsOpen {z∈U | Function.Injective (fderiv ℝ X z)} ∧
      {z∈U | Function.Injective (fderiv ℝ X z)}.Nonempty := by
  have differentiable (z : ℂ) (hz : z∈U) : DifferentiableAt ℝ X z :=
    (analyticAt_pi_iff.mpr fun j => _root_.HarmonicAt.analyticAt (harmonic z hz j)).differentiableAt
  have equivalence (z : ℂ) (hz : z∈U) :=
    harmonic_conformal_regular_iff_coefficient_ne_zero (differentiable z hz) (conformal z hz)
  constructor
  · rw [isOpen_iff_mem_nhds]
    intro z hz
    have analytic : AnalyticAt ℂ (immersionComplexCoefficient X) z :=
      AnalyticAt.pi fun j => scalarComplexCoefficient_analyticAt (harmonic z hz.1 j)
    have nonzero : immersionComplexCoefficient X z≠0 := (equivalence z hz.1).mp hz.2
    have near := analytic.continuousAt.preimage_mem_nhds
      (isOpen_compl_singleton.mem_nhds nonzero)
    filter_upwards [openU.mem_nhds hz.1,near] with w hw hn
    exact ⟨hw,(equivalence w hw).mpr hn⟩
  · obtain ⟨p,hp,nonzero⟩ := harmonic_nonconstant_has_nonzero_coefficient
      openU connected harmonic nonconstant
    exact ⟨p,hp,(equivalence p hp).mpr nonzero⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.harmonic_conformal_finite_branch_points
#print axioms TwoAxisHelicoid.harmonic_conformal_regular_locus_open_nonempty
