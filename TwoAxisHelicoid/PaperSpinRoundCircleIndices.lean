import TwoAxisHelicoid.PaperSpinRoundCircleWinding

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Function Bundle SpinClosedScalarLoops
open scoped Topology BigOperators ContDiff Manifold

theorem spin_wind_of_close (s b : W) (close : ∀ t,‖s.val t-b.val t‖<‖b.val t‖) :
    wind s=wind b := by
  let h := spinScalarQuotient s b
  have pos (t : unitInterval) : 0<(h.val t).re := by
    have norm : ‖(s.val t/b.val t)-1‖<1 := by
      rw [div_sub_one (b.property.1 t),norm_div,div_lt_one (norm_pos_iff.mpr (b.property.1 t))]
      exact close t
    have bound := Complex.abs_re_le_norm (s.val t/b.val t-1)
    rw [Complex.sub_re,Complex.one_re] at bound
    change 0<(s.val t/b.val t).re
    have low := neg_abs_le ((s.val t/b.val t).re-1)
    linarith
  rw [←spinScalarQuotient_mul s b,wind_mul,spinPositiveRealPart_wind h pos,zero_add]

theorem spinRoundCircle_avoids (p : ℂ) {r : ℝ} (rp : 0<r) {S : Finset ℂ}
    (avoids : ∀ e∈S, ‖p-e‖ ≠ r) (a : OrientationCircle) :
    spinRoundCircle p r a ∉ S := by
  intro inc
  apply avoids _ inc
  change ‖p-(p+(r:ℂ)*orientationRay a)‖=r
  rw [show p-(p+(r:ℂ)*orientationRay a) = -((r:ℂ)*orientationRay a) by ring,norm_neg,norm_mul,
    orientationRay_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp]

theorem spinRoundCircle_factor_index (p : ℂ) {r : ℝ} (rp : 0<r) {S : Finset ℂ}
    (avoids : ∀ e∈S, ‖p-e‖ ≠ r) (e : S) :
    wind (spinPlaneFactor (spinRoundCircle p r) (spinRoundCircle_avoids p rp avoids) e) =
      if ‖p-(e:ℂ)‖<r then 1 else 0 := by
  let f := spinPlaneFactor (spinRoundCircle p r) (spinRoundCircle_avoids p rp avoids) e
  have val (t : unitInterval) : f.val t=p+(r:ℂ)*spinTurn.val t-(e:ℂ) := rfl
  have rn : (r:ℂ)≠0 := Complex.ofReal_ne_zero.mpr rp.ne'
  have normr : ‖(r:ℂ)‖=r := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp]
  change wind f=_
  split_ifs with inside
  · let b := spinConstLoop r rn*spinTurn
    have bv (t : unitInterval) : b.val t=(r:ℂ)*spinTurn.val t := rfl
    have nt (t : unitInterval) : ‖spinTurn.val t‖=1 := orientationRay_norm _
    have close (t : unitInterval) : ‖f.val t-b.val t‖<‖b.val t‖ := by
      rw [val,bv,norm_mul,normr,nt,mul_one,show p+(r:ℂ)*spinTurn.val t-(e:ℂ)-(r:ℂ)*spinTurn.val t=p-(e:ℂ) by ring]
      exact inside
    rw [spin_wind_of_close f b close,wind_mul,spinConstLoop_wind,spinTurn_wind,zero_add]
  · have out : r<‖p-(e:ℂ)‖ := lt_of_le_of_ne (le_of_not_gt inside) (avoids _ e.property).symm
    have nz : p-(e:ℂ)≠0 := norm_pos_iff.mp (rp.trans out)
    let b := spinConstLoop (p-(e:ℂ)) nz
    have close (t : unitInterval) : ‖f.val t-b.val t‖<‖b.val t‖ := by
      rw [val]
      change ‖p+(r:ℂ)*spinTurn.val t-(e:ℂ)-(p-(e:ℂ))‖<‖p-(e:ℂ)‖
      rw [show p+(r:ℂ)*spinTurn.val t-(e:ℂ)-(p-(e:ℂ))=(r:ℂ)*spinTurn.val t by ring,
        norm_mul,normr,show ‖spinTurn.val t‖=1 from orientationRay_norm _,mul_one]
      exact out
    rw [spin_wind_of_close f b close,spinConstLoop_wind]

theorem spinRoundCircle_reg (p : ℂ) {r : ℝ} (rp : 0<r) (t : ℝ) :
    spinPlaneVelocity (spinRoundCircle p r) t ≠ 0 := by
  rw [spinRoundCircle_speed]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr rp.ne')
    (Complex.ofReal_ne_zero.mpr (by positivity))) Complex.I_ne_zero) (orientationRay_ne_zero _)

theorem spinRoundCircle_velocity_index (p : ℂ) {r : ℝ} (rp : 0<r) :
    wind (spinPlaneVelocityLoop (spinRoundCircle p r) ((spinRoundCircle_smooth p r).of_le (by simp)) (spinRoundCircle_reg p rp))=1 := by
  let c := (r:ℂ)*(2*Real.pi:ℝ)*I
  have nz : c≠0 := mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr rp.ne')
    (Complex.ofReal_ne_zero.mpr (by positivity))) Complex.I_ne_zero
  have eq : spinPlaneVelocityLoop (spinRoundCircle p r) ((spinRoundCircle_smooth p r).of_le (by simp)) (spinRoundCircle_reg p rp)=spinConstLoop c nz*spinTurn :=
    Subtype.ext (ContinuousMap.ext fun t=>spinRoundCircle_speed p r t.val)
  rw [eq,wind_mul,spinConstLoop_wind,spinTurn_wind,zero_add]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinRoundCircle_factor_index
#print axioms TwoAxisHelicoid.Paper.spinRoundCircle_velocity_index
