import TwoAxisHelicoid.PaperGeometricInducedAtlas
import TwoAxisHelicoid.PaperHeightCriticalLocal
import TwoAxisHelicoid.PaperActualWeierstrassCoefficients
import TwoAxisHelicoid.PaperComplexStructureTransport

/-! Construction-Theorem 2.9(1), for the original geometric surface.
The conformal end and asymptotic assertions of parts (2)--(4) are not inputs. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology
open scoped ContDiff Manifold RealInnerProductSpace
set_option maxHeartbeats 2000000

theorem paper_surface_isometry {M:Set E3} (hM:IsEmbeddedMinimalPuncturedTorus M)
    (U:E3 ≃ᵢ E3) : IsEmbeddedMinimalPuncturedTorus (U '' M) := by
  obtain ⟨s,hs⟩:=hM
  obtain ⟨F,hF⟩:=frame_of_isometry U.symm
  refine ⟨s.transport F,?_⟩
  rw [← hs]
  ext x
  constructor
  · rintro ⟨q,hq⟩
    refine ⟨coordinateToEuclidean (s.position q),⟨q,rfl⟩,?_⟩
    exact (hF (s.position q)).symm.trans hq
  · rintro ⟨y,⟨q,rfl⟩,rfl⟩
    exact ⟨q,hF (s.position q)⟩

theorem paper_height_nonconstant {M:Set E3} (hM:IsEmbeddedMinimalPuncturedTorus M) :
    ∃ x∈M,∃ y∈M,(WithLp.ofLp x) 2≠(WithLp.ofLp y) 2 := by
  obtain ⟨s,rfl⟩:=hM
  obtain ⟨p,q,ne⟩:=s.height_nonconstant
  exact ⟨coordinateToEuclidean (s.position p),⟨p,rfl⟩,
    coordinateToEuclidean (s.position q),⟨q,rfl⟩,ne⟩

theorem paper_not_contained_in_plane {M:Set E3} (hM:IsEmbeddedMinimalPuncturedTorus M)
    (T:ℂ →L[ℝ] E3) (inj:Function.Injective T) (o:E3) :
    ¬ M⊆range (fun z=>o+T z) := by
  obtain ⟨s,rfl⟩:=hM
  intro contained
  apply s.not_contained_in_parametric_plane (surfaceCartesianEquiv.toContinuousLinearMap.comp T)
    (surfaceCartesianEquiv.injective.comp inj) (WithLp.ofLp o)
  rintro _ ⟨q,rfl⟩
  obtain ⟨z,hz⟩:=contained ⟨q,rfl⟩
  refine ⟨z,?_⟩
  exact congrArg WithLp.ofLp hz

/-- For every rotated actual subset and the rotated given normal, a true
induced complex structure and the literal local Weierstrass forms exist. -/
theorem paper_construction_2_9_part_1 {M:Set E3}
    (hM:IsEmbeddedMinimalPuncturedTorus M) {N:E3 → E3}
    (normal:IsGeometricUnitNormalField M N) :
    (∀ (T:ℂ →L[ℝ] E3),Function.Injective T → ∀ o:E3,¬ M⊆range (fun z=>o+T z)) ∧
    ∀ (R:E3 ≃ₗᵢ[ℝ] E3),paperRotationDeterminant R=1 →
      (∃ x∈R '' M,∃ y∈R '' M,(WithLp.ofLp x) 2≠(WithLp.ofLp y) 2) ∧
      ∃ S:ChartedSpace ℂ (R '' M),
        IsComplexStructureOf (R '' M) (fun x=>R (N (R.symm x))) S ∧
        letI:=S
        ∀ c∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω (R '' M),∀ z∈c.target,
          AnalyticAt ℂ (paperChartHeight (fun x=>R (N (R.symm x))) c) z ∧
          MeromorphicAt (paperChartGauss (fun x=>R (N (R.symm x))) c) z ∧
          MeromorphicAt (paperChartOmega (fun x=>R (N (R.symm x))) c) z := by
  refine ⟨fun T hi o=>paper_not_contained_in_plane hM T hi o,?_⟩
  intro R hR
  have rotated:=paper_surface_isometry hM R.toIsometryEquiv
  refine ⟨paper_height_nonconstant rotated,?_⟩
  obtain ⟨S,hS⟩:=geometric_unit_normal_has_induced_atlas hM normal
  obtain ⟨T,hT,_⟩:=isComplexStructureOf_rotation hS R hR
  have continuous:ContinuousOn (fun x=>R (N (R.symm x))) (R '' M):=by
    apply R.continuous.comp_continuousOn
    apply normal.continuous.comp R.symm.continuous.continuousOn
    rintro _ ⟨x,hx,rfl⟩
    simpa using hx
  have unit:∀ x∈R '' M,‖R (N (R.symm x))‖=1:=by
    rintro _ ⟨x,hx,rfl⟩
    simpa using normal.unit x hx
  exact ⟨T,hT,paper_chart_forms_regular rotated hT continuous unit⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_construction_2_9_part_1
