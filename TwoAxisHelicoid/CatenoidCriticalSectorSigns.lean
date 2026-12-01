import TwoAxisHelicoid.SignedMinimalContactGerm
import TwoAxisHelicoid.AnalyticContactSectorSigns
import TwoAxisHelicoid.CatenoidCriticalTangency

namespace TwoAxisHelicoid
open Complex Set Filter Topology Metric InnerProductSpace
open scoped Topology ContDiff Laplacian

/-- The actual catenoid leaf parameter, not an auxiliary function
with only the same zero set, has alternating strict signs on all the
middle rays at a nontrivial critical contact. -/
theorem catenoid_critical_alternating_sector_rays {X : ℂ → Fin 3 → ℝ} {z : ℂ}
    (hx : ∀ᶠ w in 𝓝 z,
      (∀ j, HarmonicAt (fun u => X u j) w) ∧ ConformalCoordinateDerivatives X w)
    (regular : Function.Injective (fderiv ℝ X z)) (inside : X z∈CatenoidThinCone)
    (critical : fderiv ℝ (catenoidLeafScale ∘ X) z=0)
    (nontrivial : ¬ (fun w => catenoidLeafScale (X w)) =ᶠ[𝓝 z]
      fun _ => catenoidLeafScale (X z)) :
    ∃ (n : ℕ) (C : ℂ) (orientation r : ℝ), 2≤n ∧ C≠0 ∧ orientation≠0 ∧ 0<r ∧
      ∀ k : Fin (2*n), ∀ t∈Ioo 0 r,
        0<orientation*(-1:ℝ)^k.1*
          (catenoidLeafScale (X (z+t • circleMap 0 1 (contactSectorAngle n C k.1)))-
            catenoidLeafScale (X z)) := by
  let a := catenoidLeafScale (X z)
  obtain ⟨positive,b,band,meet⟩ := catenoidThinCone_actual_leaf inside
  let Y := fun v => a • standardCatenoid v
  have ax : AnalyticAt ℝ X z := analyticAt_pi_iff.mpr fun j =>
    _root_.HarmonicAt.analyticAt (hx.self_of_nhds.1 j)
  have dy : DifferentiableAt ℝ Y b :=
    (standardCatenoid_regular_minimal.1 b (mem_univ _)).differentiableAt.const_smul a
  have hy : ∀ᶠ v in 𝓝 b,
      (∀ j, HarmonicAt (fun w => Y w j) v) ∧ ConformalCoordinateDerivatives Y v := by
    apply Filter.Eventually.of_forall
    intro v
    have data := scaled_catenoid_minimal_data positive.ne' v
    exact ⟨fun j => data.1.comp_CLM (ContinuousLinearMap.proj j),data.2.1⟩
  have iy : Function.Injective (fderiv ℝ Y b) := (scaled_catenoid_minimal_data positive.ne' b).2.2
  have germ := catenoid_leaf_scale_germ positive band (meet ▸ inside)
  have tangent := noncritical_level_surface_tangency
    (catenoidLeafScale_analytic inside).differentiableAt ax.differentiableAt dy
    regular iy meet (catenoidLeafScale_radial_derivative inside).2 critical
    (show fderiv ℝ (catenoidLeafScale ∘ Y) b=0 from
      germ.fderiv_eq.trans (by simp))
  obtain ⟨f,A,B,k,an,zero,flat,ca,cb,ck,kn,equation,factor⟩ :=
    tangent_minimal_signed_scalar_germ hx hy regular iy meet tangent
      (catenoidLeafScale_analytic inside) (catenoidLeafScale_radial_derivative inside).2 germ
  have notZero : ¬f =ᶠ[𝓝 z] 0 := by
    intro vanishes
    apply nontrivial
    filter_upwards [factor,vanishes] with w equal zero
    apply sub_eq_zero.mp
    simpa only [zero,Pi.zero_apply,zero_mul] using equal
  obtain ⟨n,C,R,n2,cn,rp,rays⟩ :=
    analytic_drift_alternating_contact_rays an zero flat notZero ca cb equation
  have fixedSign : ∀ᶠ w in 𝓝 z, 0<k z*k w :=
    continuousAt_const.eventually_lt (ck.const_mul (k z)) (mul_self_pos.mpr kn)
  obtain ⟨d,dp,near⟩ := Metric.mem_nhds_iff.mp (factor.and fixedSign)
  refine ⟨n,C,k z,min R d,n2,cn,kn,lt_min rp dp,?_⟩
  intro j t ht
  let w := z+t • circleMap 0 1 (contactSectorAngle n C j.1)
  have inBall : w∈Metric.ball z d := by
    simp only [w,Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,
      Real.norm_eq_abs,norm_circleMap_zero,abs_one,mul_one,abs_of_pos ht.1]
    exact ht.2.trans_le (min_le_right _ _)
  have signed := rays j t ⟨ht.1,ht.2.trans_le (min_le_left _ _)⟩
  have equal := (near inBall).1
  have positive := mul_pos (near inBall).2 signed
  change 0<k z*(-1:ℝ)^j.1*(catenoidLeafScale (X w)-catenoidLeafScale (X z))
  rw [equal]
  convert positive using 1; ring

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.catenoid_critical_alternating_sector_rays
