import TwoAxisHelicoid.PaperRadialLogTiltIdentity
import TwoAxisHelicoid.PlaneWeakIntegrationByParts

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Complex Matrix MeasureTheory InnerProductSpace Laplacian
open scoped Topology ContDiff

/-- The coordinate divergence of the actual log-radius flux against a
compact test integrates to zero even when the immersion is only defined
smoothly on a neighborhood of that test. -/
theorem actual_log_radius_compact_weak_equation {X:ℂ→Fin 3→ℝ} {φ:ℂ→ℝ}
    (sf:ContDiff ℝ ∞ φ) (cf:HasCompactSupport φ)
    (localData:∀ z∈tsupport φ,(∀ k,HarmonicAt (fun w=>X w k) z) ∧
      ConformalCoordinateDerivatives X z ∧ Function.Injective (fderiv ℝ X z)) :
    let h:=fun w=>Real.log (1+X w ⬝ᵥ X w)
    (∫ z, φ z * (4*(planePartial 1 X z ⬝ᵥ planePartial 1 X z)*
        (1+(harmonicChartNormal X z ⬝ᵥ X z)^2)/(1+X z ⬝ᵥ X z)^2) +
      planePartial 1 φ z*planePartial 1 h z + planePartial I φ z*planePartial I h z)=0 := by
  intro h
  let Q := fun v:ℂ=>fun z=>φ z*planePartial v h z
  have off (v z:ℂ) (o:z∉tsupport φ) : Q v z=0 := by simp [Q,image_eq_zero_of_notMem_tsupport o]
  have supp (v:ℂ):tsupport (Q v)⊆tsupport φ := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro y hy
    by_contra outside
    exact hy (off v y outside)
  have ha (z:ℂ) (hz:z∈tsupport φ):AnalyticAt ℝ h z := by
    have ax:AnalyticAt ℝ X z:=analyticAt_pi_iff.mpr fun i=>_root_.HarmonicAt.analyticAt ((localData z hz).1 i)
    have dots := (spatialDotBilinear.analyticAt_bilinear (X z,X z)).comp₂ ax ax
    have pos : 0 < 1+X z ⬝ᵥ X z := by
      have n : 0≤X z ⬝ᵥ X z := by simpa only [star_trivial] using dotProduct_star_self_nonneg (X z)
      linarith
    have a:AnalyticAt ℝ (fun w=>1+X w ⬝ᵥ X w) z:=analyticAt_const.add dots
    exact (analyticAt_log pos).comp (f:=fun w:ℂ=>1+X w ⬝ᵥ X w) a
  have smooth (v:ℂ):ContDiff ℝ ∞ (Q v):=by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz:z∈tsupport φ
    · exact sf.contDiffAt.mul (planePartial_analyticAt (ha z hz) v).contDiffAt
    · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp (fun hm=>hz (supp v hm)))
  have comp (v:ℂ):HasCompactSupport (Q v):=HasCompactSupport.intro cf (off v)
  have di (v:ℂ):Integrable (planePartial v (Q v)) :=
    (((smooth v).continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport ((comp v).fderiv_apply ℝ v)
  calc
    _ = ∫ z, planePartial 1 (Q 1) z + planePartial I (Q I) z := by
      apply integral_congr_ae (Eventually.of_forall fun z=>?_)
      by_cases hz:z∈tsupport φ
      · have ⟨harm,conf,inj⟩:=localData z hz
        have loc : (Δ h) z = _ := log_regularized_radius_laplacian_harmonic_immersion harm conf inj
        rw [←loc,laplacian_plane_partials (ha z hz)]
        simp only [Q,planePartial_mul (sf.differentiable (by simp) z) (planePartial_analyticAt (ha z hz) _).differentiableAt]
        ring
      · simp only [planePartial,image_eq_zero_of_notMem_tsupport hz,fderiv_of_notMem_tsupport ℝ hz,
          fderiv_of_notMem_tsupport ℝ (fun m=>hz (supp 1 m)),fderiv_of_notMem_tsupport ℝ (fun m=>hz (supp I m)),
          _root_.zero_apply,zero_mul,add_zero]
    _ = 0 := by
      rw [integral_add (di 1) (di I)]
      change (∫ z, fderiv ℝ (Q 1) z 1) + (∫ z, fderiv ℝ (Q I) z I) = 0
      rw [plane_compact_derivative_integral_zero (smooth 1) (comp 1) 1,
        plane_compact_derivative_integral_zero (smooth I) (comp I) I,zero_add]

end TwoAxisHelicoid.Paper
