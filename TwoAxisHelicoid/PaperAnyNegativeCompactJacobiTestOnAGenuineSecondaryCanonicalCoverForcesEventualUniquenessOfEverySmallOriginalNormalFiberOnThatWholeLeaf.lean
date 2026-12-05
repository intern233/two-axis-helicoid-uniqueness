import TwoAxisHelicoid.PaperTwoDistinctOriginalSheetsAtTheCenterOfAnyGenuineSecondaryHarmonicDiskForceTheFullCoefficientOneJacobiInequalityRegardlessOfTheirTotalMultiplicity
import TwoAxisHelicoid.PaperRawImageUnitNormal
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Complex InnerProductSpace MeasureTheory
open scoped Topology RealInnerProductSpace ContDiff Manifold ENNReal unitInterval
/-- A negative forced test on the canonical cover excludes even two
arbitrarily low original fiber points at any parameter value, including
a finite-multiplicity pair. -/
theorem RegularCenteredMaterialTrack.a_negative_compact_test_on_a_canonical_cover_forces_an_eventually_single_low_original_normal_fiber_at_every_mark
    {s:PaperSurface}{q:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(bp:∀i,0<b i)
    {F:ℂ→Fin 3→ℝ}{Ω:Set ℂ}(domain:Ω=univ ∨ Ω=ball (0:ℂ) 1)
    (track:RegularCenteredMaterialTrack q b l (coordinateToEuclidean ∘ F) Ω)
    (geom:∀z∈Ω,(∀j,HarmonicAt (fun w=>F w j) z) ∧ ConformalCoordinateDerivatives F z ∧ Injective (fderiv ℝ F z))
    (trial:∃φ:ℂ→ℝ,ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ⊆Ω ∧
      (∫z,planeGradientSq φ z-jacobiPotentialDensity F z*(φ z)^2)<0):
    let Z:=fun i v=>coordinateToEuclidean (centeredCurvatureDilation s.position (q i) (b i) v)
    let X:=coordinateToEuclidean ∘ F
    let V:=euclideanUnitChartNormal F
    ∀z∈Ω,∃η>0,∀ᶠ i in (l:Filter ℕ),∀u v:ℝ,|u|<η → |v|<η → X z+u • V z∈range (Z i) → X z+v • V z∈range (Z i) → u=v := by
  intro Z X V z iz
  obtain ⟨ν,normal⟩:=raw_punctured_torus_has_geometric_unit_normal (show IsEmbeddedMinimalPuncturedTorus s.image from ⟨s,rfl⟩)
  have dom:IsOpen Ω ∧ IsPathConnected Ω ∧ (0:ℂ)∈Ω:=by
    rcases domain with eq|eq
    · rw [eq];exact ⟨isOpen_univ,isPathConnected_univ,mem_univ _⟩
    · rw [eq];exact ⟨isOpen_ball,(convex_ball _ _).isPathConnected ⟨0,mem_ball_self zero_lt_one⟩,mem_ball_self zero_lt_one⟩
  have sm(w:ℂ)(hw:w∈Ω):ContDiffAt ℝ ∞ F w ∧ Injective (fderiv ℝ F w):=⟨(analyticAt_pi_iff.mpr fun j=>_root_.HarmonicAt.analyticAt ((geom w hw).1 j)).contDiffAt,(geom w hw).2.2⟩
  have no:¬TwoLowMaterialFiberSeeds (l:Filter ℕ) Z (X z) (V z):=by
    intro pair
    obtain ⟨γ,within⟩:=dom.2.1.joinedIn z iz 0 dom.2.2
    have root:=track.two_genuine_low_material_fiber_seeds_propagate_to_the_endpoint_of_every_parameter_path finer bp normal dom.1 sm γ.toContinuousMap within (by simpa only [Path.coe_toContinuousMap,Path.source] using pair)
    have on0:TwoLowMaterialFiberSeeds (l:Filter ℕ) Z (X 0) (V 0):=by simpa only [Path.coe_toContinuousMap,Path.target] using root
    obtain ⟨φ,sf,cf,supp,neg⟩:=trial
    obtain ⟨r,R,rp,big,inside,room⟩:=canonical_compact_test_has_nested_radii domain cf supp
    exact neg.not_ge (track.two_low_original_seeds_give_the_full_coefficient_one_jacobi_inequality_on_each_harmonic_conformal_parameter_disk finer bp normal dom.1 geom on0 r rp R big room φ sf cf inside)
  by_contra none
  apply no
  intro ε ep
  apply Ultrafilter.frequently_iff_eventually.mp
  intro empty
  apply none
  refine ⟨ε,ep,empty.mono ?_⟩
  intro i forbid u v us vs hu hv
  rcases lt_trichotomy u v with lt|eq|gt
  · exact False.elim (forbid ⟨u,v,lt,us,vs,hu,hv⟩)
  · exact eq
  · exact False.elim (forbid ⟨v,u,gt,vs,us,hv,hu⟩)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.RegularCenteredMaterialTrack.a_negative_compact_test_on_a_canonical_cover_forces_an_eventually_single_low_original_normal_fiber_at_every_mark
