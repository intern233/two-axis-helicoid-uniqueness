import TwoAxisHelicoid.PaperAnyTrueOriginalEndCompanionHasUniformPhysicalChordControlForAllOriginalMarksInOneFixedWindowAtEveryPointOfANegativeSecondaryCover
import TwoAxisHelicoid.PaperAtEveryRemoteSecondaryZoomOfAnOriginalPuncturedTorusAllOfItsBoundedPhysicalWindowsEventuallyAvoidEachPrescribedCompactSetOfOriginalMaterial
import TwoAxisHelicoid.PaperSingleValuedCompanionLimit
noncomputable section
namespace TwoAxisHelicoid.Paper
open Matrix Set Function Filter Metric Topology Manifold Complex InnerProductSpace MeasureTheory
open scoped Topology RealInnerProductSpace ContDiff Manifold ENNReal
/-- One normalization of the true original conjugate converges to one
single-valued spatial function on the entire immersed negative-test leaf,
for every sequence of original marks and with two-Lipschitz local chords. -/
theorem RegularCenteredMaterialTrack.every_actual_original_end_conjugate_has_a_single_mark_independent_normalized_spatial_limit_on_the_entire_image_of_a_remote_negative_test_cover
    {s:PaperSurface}{q:ℕ→s.carrier}{a t:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(ap:∀i,0<a i)(tp:∀i,0<t i)
    (az:Tendsto a (l:Filter ℕ) (𝓝 0))(tz:Tendsto t (l:Filter ℕ) (𝓝 0)){w:E3}(nz:w≠0)
    (ow:Tendsto (fun i=>a i • coordinateToEuclidean (s.position (q i))) (l:Filter ℕ) (𝓝 w))
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν){F:ℂ→Fin 3→ℝ}{Ω:Set ℂ}(domain:Ω=univ ∨ Ω=ball (0:ℂ) 1)
    (track:RegularCenteredMaterialTrack q (fun i=>a i/t i) l (coordinateToEuclidean ∘ F) Ω)
    (geom:∀z∈Ω,(∀j,HarmonicAt (fun w=>F w j) z) ∧ ConformalCoordinateDerivatives F z ∧ Injective (fderiv ℝ F z))
    (trial:∃φ:ℂ→ℝ,ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ⊆Ω ∧
      (∫z,planeGradientSq φ z-jacobiPotentialDensity F z*(φ z)^2)<0)
    (K:Set s.carrier)(ck:IsCompact K)(C R:s.carrier→Fin 3→ℝ)
    (companion:∀(p:ℂ→s.carrier)(z:ℂ),p z∉K → DifferentiableAt ℝ (s.position ∘ p) z →
      DifferentiableAt ℝ (C ∘ p) z ∧ ∀v:ℂ,fderiv ℝ (C ∘ p) z v= -(R (p z) ⨯₃ fderiv ℝ (s.position ∘ p) z v) ∧
        ‖coordinateToEuclidean (fderiv ℝ (C ∘ p) z v)‖=‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) z v)‖):
    let Z:=fun i v=>coordinateToEuclidean (centeredCurvatureDilation s.position (q i) (a i/t i) v)
    let X:=coordinateToEuclidean ∘ F
    let U:=X '' Ω
    let W:=fun i v=>(a i/t i) • coordinateToEuclidean (C v)
    ∀p:U,∃v:ℕ→s.carrier,∃G:U→E3,Tendsto (fun i=>Z i (v i)) (l:Filter ℕ) (𝓝 (p:E3)) ∧ G p=0 ∧
      (∀x:U,∀f:ℕ→s.carrier,Tendsto (fun i=>Z i (f i)) (l:Filter ℕ) (𝓝 (x:E3)) →
        Tendsto (fun i=>W i (f i)-W i (v i)) (l:Filter ℕ) (𝓝 (G x))) ∧
      (∀x:U,∃r>0,∀y z:U,dist (y:E3) x<r → dist (z:E3) x<r → dist (G y) (G z)≤2*dist (y:E3) z) ∧ Continuous G := by
  intro Z X U W root
  have conn:IsPreconnected Ω:=by rcases domain with eq|eq;exact eq ▸ isPreconnected_univ;exact eq ▸ (convex_ball _ _).isPreconnected
  have cc:ContinuousOn X Ω:=fun w iw=>(coordinateToEuclidean.continuous.continuousAt.comp (analyticAt_pi_iff.mpr (fun j=>_root_.HarmonicAt.analyticAt ((geom w iw).1 j))).continuousAt).continuousWithinAt
  apply single_valued_companion_on_connected_limit l Z W U root (conn.image X cc)
  · intro x
    obtain ⟨z,iz,eq⟩:=x.property
    obtain ⟨Q,u,iu,atU,_⟩:=track.germ z iz
    refine ⟨fun i=>Q.parameter i u,?_⟩
    have h:=coordinateToEuclidean.continuous.continuousAt.tendsto.comp (Q.values.tendsto_at iu)
    change coordinateToEuclidean (Q.position u)=X z at atU
    rw [←eq,←atU]
    exact h
  · intro x
    obtain ⟨z,iz,eq⟩:=x.property
    exact eq ▸ track.negative_test_leaves_have_a_local_two_lipschitz_original_companion_chord_bound_for_every_pair_of_approximating_material_marks finer (fun i=>div_pos (ap i) (tp i)) normal domain geom trial K C R companion
      (on_a_secondary_center_tending_to_a_nonzero_primary_point_every_bounded_secondary_window_eventually_avoids_each_compact_original_material_set s ap tp az tz q nz ow K ck) z iz
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.RegularCenteredMaterialTrack.every_actual_original_end_conjugate_has_a_single_mark_independent_normalized_spatial_limit_on_the_entire_image_of_a_remote_negative_test_cover
