import TwoAxisHelicoid.HomogeneousHarmonicPlaneProfile
import TwoAxisHelicoid.AnalyticContactAngles

namespace TwoAxisHelicoid
open Complex Real Set Filter Topology Metric
open scoped Topology ContDiff Laplacian

/-- The middle directions between the consecutive zero directions of
the leading harmonic polynomial, starting at its positive real phase. -/
noncomputable def contactSectorAngle (n : ℕ) (C : ℂ) (k : ℕ) : ℝ :=
  contactAngleBase n C+(k:ℝ)*(Real.pi/n)

theorem contact_sector_real_profile {n : ℕ} (positive : 0<n)
    (C : ℂ) (k : ℕ) :
    (C*(circleMap 0 1 (contactSectorAngle n C k))^n).re=
      ‖C‖*(-1:ℝ)^k := by
  rw [contact_circle_real_profile]
  have phase : C.arg+(n:ℝ)*contactSectorAngle n C k=(k:ℝ)*Real.pi := by
    have nonzero : (n:ℝ)≠0 := by exact_mod_cast positive.ne'
    dsimp [contactSectorAngle,contactAngleBase]
    field_simp
    ring
  rw [phase,Real.cos_nat_mul_pi]

theorem contact_sector_angles_strict {n : ℕ} (positive : 0<n) (C : ℂ) :
    StrictMono (contactSectorAngle n C) := by
  intro i j less
  apply add_lt_add_right
  apply mul_lt_mul_of_pos_right (by exact_mod_cast less)
  exact div_pos Real.pi_pos (by exact_mod_cast positive)

theorem contact_sector_angle_in_period {n : ℕ} (positive : 0<n)
    (C : ℂ) (k : Fin (2*n)) :
    contactSectorAngle n C k∈Ico (contactAngleBase n C)
      (contactAngleBase n C+2*Real.pi) := by
  have np : 0<(n:ℝ) := by exact_mod_cast positive
  have step : 0<Real.pi/n := div_pos Real.pi_pos np
  have bound : (k.1:ℝ)<2*(n:ℝ) := by exact_mod_cast k.isLt
  have width : (2*(n:ℝ))*(Real.pi/n)=2*Real.pi := by
    field_simp [np.ne']
  change _≤contactAngleBase n C+(k.1:ℝ)*(Real.pi/n) ∧ _<_
  refine ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) step.le),?_⟩
  exact add_lt_add_right ((mul_lt_mul_of_pos_right bound step).trans_eq width) _

/-- The actual analytic drift germ has alternating signs on all the
middle rays of its leading harmonic term, on one common positive
radius. Thus its multiple contact has actual positive and negative
sectors, rather than only an asserted description of its zero set. -/
theorem analytic_drift_alternating_contact_rays {f A B : ℂ → ℝ} {x : ℂ}
    (analytic : AnalyticAt ℝ f x) (zero : f x=0) (flat : fderiv ℝ f x=0)
    (nonzero : ¬ f =ᶠ[𝓝 x] 0) (continuousA : ContinuousAt A x)
    (continuousB : ContinuousAt B x)
    (equation : ∀ᶠ z in 𝓝 x,
      (Δ f) z=A z*planePartial 1 f z+B z*planePartial I f z) :
    ∃ (n : ℕ) (C : ℂ) (r : ℝ), 2≤n ∧ C≠0 ∧ 0<r ∧
      ∀ k : Fin (2*n), ∀ t∈Ioo 0 r,
        0<(-1:ℝ)^k.1*f (x+t • circleMap 0 1 (contactSectorAngle n C k.1)) := by
  obtain ⟨n,C,H,R,n2,cn,rp,smooth,profile,formula⟩ :=
    analytic_drift_germ_radial_normal_form analytic zero flat nonzero
      continuousA continuousB equation
  have np : 0<n := by omega
  let v := fun k : Fin (2*n) => circleMap 0 1 (contactSectorAngle n C k.1)
  have signAtZero (k : Fin (2*n)) : 0<(-1:ℝ)^k.1*H (0,v k) := by
    rw [profile,contact_sector_real_profile np]
    have unit : (-1:ℝ)^k.1*(-1:ℝ)^k.1=1 := by
      rw [←pow_add,show k.1+k.1=2*k.1 by omega,pow_mul]
      norm_num
    have equal : (-1:ℝ)^k.1*(‖C‖*(-1:ℝ)^k.1)=‖C‖ := by
      calc
        _=‖C‖*((-1:ℝ)^k.1*(-1:ℝ)^k.1) := by ring
        _=‖C‖ := by rw [unit,mul_one]
    rw [equal]
    exact norm_pos_iff.mpr cn
  have signed : ∀ᶠ t in 𝓝 (0:ℝ), ∀ k : Fin (2*n),
      0<(-1:ℝ)^k.1*H (t,v k) := by
    apply eventually_all.mpr
    intro k
    have continuous : Continuous (fun t : ℝ => (-1:ℝ)^k.1*H (t,v k)) :=
      (smooth.continuous.comp (continuous_id.prodMk continuous_const)).const_mul _
    exact continuousAt_const.eventually_lt continuous.continuousAt (signAtZero k)
  obtain ⟨d,dp,near⟩ := Metric.mem_nhds_iff.mp signed
  refine ⟨n,C,min d R,n2,cn,lt_min dp rp,?_⟩
  intro k t ht
  have td : t∈Metric.ball (0:ℝ) d := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht.1]
    exact ht.2.trans_le (min_le_left _ _)
  have small : ‖t • v k‖<R := by
    simp only [v,norm_smul,Real.norm_eq_abs,norm_circleMap_zero,
      abs_one,mul_one,abs_of_pos ht.1]
    exact ht.2.trans_le (min_le_right _ _)
  change 0<(-1:ℝ)^k.1*f (x+t • v k)
  rw [formula t (v k) small]
  have positive := mul_pos (pow_pos ht.1 n) (near td k)
  convert positive using 1; ring

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.analytic_drift_alternating_contact_rays
