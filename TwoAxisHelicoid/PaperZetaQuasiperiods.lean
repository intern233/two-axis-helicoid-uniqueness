import TwoAxisHelicoid.CoordinatePrimitiveUniqueness
import TwoAxisHelicoid.ZetaVerticalQuasi

/-!
# The additive quasiperiod map on the entire rhombic lattice

Definition-Proposition 2.6(2) quantifies over every lattice element. This
constructs its actual quasiperiod homomorphism from the normalized zeta
function, proving independence of the base point and all three displayed
values. No generator-only restriction is built into the statement.
-/

namespace TwoAxisHelicoid
open Complex Set
attribute [local irreducible] thetaZeta thetaEtaExpression

private theorem one_regular {t : ℝ} (ht : 0 < t) :
    (1:ℂ) ∉ (rhombicPeriodPair t ht).lattice := by
  simpa only [Complex.ofReal_one] using real_not_mem_rhombic_lattice_of_pos ht
    (by norm_num : (0:ℝ)<1) (by norm_num : (1:ℝ)<2)

private theorem add_regular {t : ℝ} (ht : 0 < t) {z ω : ℂ}
    (hz : z ∉ (rhombicPeriodPair t ht).lattice)
    (hω : ω ∈ (rhombicPeriodPair t ht).lattice) :
    z+ω ∉ (rhombicPeriodPair t ht).lattice := by
  intro h
  exact hz (by simpa only [add_sub_cancel_right] using (rhombicPeriodPair t ht).lattice.sub_mem h hω)

theorem thetaZeta_increment_independent {t : ℝ} (ht : 0 < t)
    (ω : (rhombicPeriodPair t ht).lattice) {z : ℂ}
    (hz : z ∉ (rhombicPeriodPair t ht).lattice) :
    thetaZeta t (z+ω)-thetaZeta t z = thetaZeta t (1+ω)-thetaZeta t 1 := by
  have hd (w : ℂ) (hw : w ∉ (rhombicPeriodPair t ht).lattice) :
      HasDerivAt (fun v => thetaZeta t (v+ω)-thetaZeta t v) 0 w := by
    have H := ((thetaZeta_hasDerivAt_of_pos ht ht (add_regular ht hw ω.property)).comp w
      ((hasDerivAt_id w).add_const (ω:ℂ))).sub (thetaZeta_hasDerivAt_of_pos ht ht hw)
    simpa only [Function.comp_def, id_eq, Pi.sub_apply, mul_one,
      PeriodPair.weierstrassP_add_coe, sub_self] using! H
  exact (rhombicPeriodPair t ht).isClosed_lattice.isOpen_compl.is_const_of_deriv_eq_zero
    (rhombic_punctured_plane_isConnected ht).2
    (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (hd w hw).deriv) hz (one_regular ht)

/-- This map is the actual change in ζ on translation, rather than an
independently postulated additive period datum. -/
noncomputable def paperZetaQuasiperiod (t : ℝ) (ht : 0 < t) :
    (rhombicPeriodPair t ht).lattice →+ ℂ where
  toFun ω := thetaZeta t (1+ω)-thetaZeta t 1
  map_zero' := by simp only [ZeroMemClass.coe_zero,add_zero,sub_self]
  map_add' ω ν := by
    have h := thetaZeta_increment_independent ht ν (add_regular ht (one_regular ht) ω.property)
    change thetaZeta t (1+((ω:ℂ)+(ν:ℂ)))-thetaZeta t 1 = _
    rw [← add_assoc]
    linear_combination h

theorem thetaZeta_add_lattice {t : ℝ} (ht : 0 < t)
    (ω : (rhombicPeriodPair t ht).lattice) {z : ℂ}
    (hz : z ∉ (rhombicPeriodPair t ht).lattice) :
    thetaZeta t (z+ω) = thetaZeta t z+paperZetaQuasiperiod t ht ω := by
  have h := thetaZeta_increment_independent ht ω hz
  change thetaZeta t (z+ω)-thetaZeta t z = paperZetaQuasiperiod t ht ω at h
  linear_combination h

theorem paperZetaQuasiperiod_two {t : ℝ} (ht : 0 < t) :
    paperZetaQuasiperiod t ht ⟨2,(rhombicPeriodPair t ht).ω₁_mem_lattice⟩ =
      2*thetaEtaExpression t := by
  change thetaZeta t (1+2)-thetaZeta t 1 = _
  rw [thetaZeta_add_two]
  ring

theorem paperZetaQuasiperiod_tau {t : ℝ} (ht : 0 < t) :
    paperZetaQuasiperiod t ht ⟨1+I*t,(rhombicPeriodPair t ht).ω₂_mem_lattice⟩ =
      thetaEtaExpression t*(1+I*t)-Real.pi*I := by
  change thetaZeta t (1+(1+I*t))-thetaZeta t 1 = _
  rw [thetaZeta_add_half_of_pos ht ht (one_regular ht)]
  ring

theorem rhombic_vertical_period_mem {t : ℝ} (ht : 0 < t) :
    (2*I*t:ℂ) ∈ (rhombicPeriodPair t ht).lattice := by
  have h := (rhombicPeriodPair t ht).lattice.sub_mem
    ((rhombicPeriodPair t ht).lattice.add_mem (rhombicPeriodPair t ht).ω₂_mem_lattice
      (rhombicPeriodPair t ht).ω₂_mem_lattice) (rhombicPeriodPair t ht).ω₁_mem_lattice
  convert h using 1
  dsimp [rhombicPeriodPair]
  ring

theorem paperZetaQuasiperiod_vertical {t : ℝ} (ht : 0 < t) :
    paperZetaQuasiperiod t ht ⟨2*I*t,rhombic_vertical_period_mem ht⟩ =
      2*I*((t:ℂ)*thetaEtaExpression t-Real.pi) := by
  change thetaZeta t (1+2*I*t)-thetaZeta t 1 = _
  rw [thetaZeta_add_vertical ht (one_regular ht)]
  simp only [add_sub_cancel_left,zetaImaginaryQuasi]

/-- The explicit integer formula follows from genuine additivity. -/
theorem paperZetaQuasiperiod_integer_formula {t : ℝ} (ht : 0 < t) (m n : ℤ) :
    paperZetaQuasiperiod t ht
      (m • (⟨2,(rhombicPeriodPair t ht).ω₁_mem_lattice⟩ : (rhombicPeriodPair t ht).lattice)+
       n • (⟨1+I*t,(rhombicPeriodPair t ht).ω₂_mem_lattice⟩ : (rhombicPeriodPair t ht).lattice)) =
      (m:ℂ)*(2*thetaEtaExpression t)+
      (n:ℂ)*(thetaEtaExpression t*(1+I*t)-Real.pi*I) := by
  rw [map_add,map_zsmul,map_zsmul,paperZetaQuasiperiod_two,paperZetaQuasiperiod_tau]
  simp only [zsmul_eq_mul]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.thetaZeta_add_lattice
#print axioms TwoAxisHelicoid.paperZetaQuasiperiod_integer_formula
