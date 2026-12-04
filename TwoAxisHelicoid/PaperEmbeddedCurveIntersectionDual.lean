import TwoAxisHelicoid.PaperGeometricTransversalityInCollar

/-! The intersection with any smooth embedded curve on any Riemann surface is
represented by a character on genuine mod-two singular H1. No auxiliary collar
or curve regularization is part of the input. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology CategoryTheory
open scoped Topology ContDiff Manifold
variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

theorem smooth_embedded_circle_has_singular_intersection_character (u : RegularSpinCurve Y)
    (su : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter u.map)) (iu : Function.Injective u.map) :
    ∃ χ : geometricSingularH1 Y ⟶ spinCoefficient,
      (∀ (v : C(OrientationCircle,Y)),ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 (circleRealParameter v) →
        spinCurvesMutuallyTransverse u.map v →
        (v ⁻¹' range u.map).Finite ∧ ((v ⁻¹' range u.map).ncard:ZMod 2)=χ (geometricCircleHomologyClass v)) ∧
      ∀ (v : C(OrientationCircle,Y)),ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 (circleRealParameter v) →
        Function.Injective v → spinCurvesMutuallyTransverse u.map v →
        (range u.map ∩ range v).Finite ∧ ((range u.map ∩ range v).ncard:ZMod 2)=χ (geometricCircleHomologyClass v) := by
  obtain ⟨K,F,a,δ,h,pos,dp,eq⟩ := smooth_embedded_circle_has_annular_collar u su iu
  refine ⟨K.singularIntersection,?_,?_⟩
  · intro v sv tr
    have reg := K.comp_zero_regular v (h.collar_transverse pos K dp eq v sv tr)
    have pp : v ⁻¹' range u.map=(K.cut.comp v) ⁻¹' {0} := by rw [←K.cut_zero_fiber];rfl
    exact pp ▸ ⟨reg.finite,regular_pullback_fiber_count_is_singular_character K.cut v reg⟩
  · intro v sv inj tr
    exact K.geometric_intersections_evaluate v inj (h.collar_transverse pos K dp eq v sv tr)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.smooth_embedded_circle_has_singular_intersection_character
