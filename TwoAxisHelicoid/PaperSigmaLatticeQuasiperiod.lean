import TwoAxisHelicoid.PaperZetaQuasiperiods

/-!
# The sigma quasiperiod law on every lattice vector

The multiplier is deduced from the actual logarithmic derivative of sigma
and its oddness. Its sign is then determined geometrically by membership
of the half-period in the lattice. This proves the full 2Λ versus Λ∖2Λ
alternative, not only the two basis transformations.
-/

namespace TwoAxisHelicoid
open Complex Set Filter Classical
open scoped Topology
attribute [local irreducible] thetaSigma thetaZeta

private theorem one_regular {t : ℝ} (ht : 0 < t) :
    (1:ℂ) ∉ (rhombicPeriodPair t ht).lattice := by
  simpa only [Complex.ofReal_one] using real_not_mem_rhombic_lattice_of_pos ht
    (by norm_num : (0:ℝ)<1) (by norm_num : (1:ℝ)<2)

private theorem add_regular {t : ℝ} (ht : 0 < t) {z : ℂ}
    (hz : z ∉ (rhombicPeriodPair t ht).lattice)
    (ω : (rhombicPeriodPair t ht).lattice) :
    z+ω ∉ (rhombicPeriodPair t ht).lattice := by
  intro h
  exact hz (by simpa only [add_sub_cancel_right] using (rhombicPeriodPair t ht).lattice.sub_mem h ω.property)

private noncomputable def sigmaTranslationQuotient (t : ℝ) (ht : 0 < t)
    (ω : (rhombicPeriodPair t ht).lattice) (z : ℂ) : ℂ :=
  Complex.exp (-paperZetaQuasiperiod t ht ω*z)*thetaSigma t (z+ω)/thetaSigma t z

private theorem sigmaTranslationQuotient_constant {t : ℝ} (ht : 0 < t)
    (ω : (rhombicPeriodPair t ht).lattice) {z : ℂ}
    (hz : z ∉ (rhombicPeriodPair t ht).lattice) :
    sigmaTranslationQuotient t ht ω z = sigmaTranslationQuotient t ht ω 1 := by
  have hd (w : ℂ) (hw : w ∉ (rhombicPeriodPair t ht).lattice) :
      HasDerivAt (sigmaTranslationQuotient t ht ω) 0 w := by
    have hs := (thetaSigma_hasDerivAt_zeta_of_pos ht ht (add_regular ht hw ω)).comp w
      ((hasDerivAt_id w).add_const (ω:ℂ))
    have he := ((hasDerivAt_id w).const_mul (-paperZetaQuasiperiod t ht ω)).cexp
    have hn := mt (thetaSigma_zero_iff_lattice_of_pos ht ht w).mp hw
    have H := (he.mul hs).div (thetaSigma_hasDerivAt_zeta_of_pos ht ht hw) hn
    convert H using 1
    · rfl
    · simp only [Function.comp_def,id_eq,Pi.mul_apply]
      rw [thetaZeta_add_lattice ht ω hw]
      ring
  exact (rhombicPeriodPair t ht).isClosed_lattice.isOpen_compl.is_const_of_deriv_eq_zero
    (rhombic_punctured_plane_isConnected ht).2
    (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (hd w hw).deriv) hz (one_regular ht)

private noncomputable def sigmaTranslationSign (t : ℝ) (ht : 0 < t)
    (ω : (rhombicPeriodPair t ht).lattice) : ℂ :=
  sigmaTranslationQuotient t ht ω 1*Complex.exp (-paperZetaQuasiperiod t ht ω*(ω:ℂ)/2)

private theorem sigma_translation_formula {t : ℝ} (ht : 0 < t)
    (ω : (rhombicPeriodPair t ht).lattice) (z : ℂ) :
    thetaSigma t (z+ω) = sigmaTranslationSign t ht ω*
      Complex.exp (paperZetaQuasiperiod t ht ω*(z+(ω:ℂ)/2))*thetaSigma t z := by
  by_cases hz : z ∈ (rhombicPeriodPair t ht).lattice
  · have h1 := (thetaSigma_zero_iff_lattice_of_pos ht ht z).mpr hz
    have h2 := (thetaSigma_zero_iff_lattice_of_pos ht ht (z+ω)).mpr
      ((rhombicPeriodPair t ht).lattice.add_mem hz ω.property)
    rw [h1,h2,mul_zero]
  · have hn := mt (thetaSigma_zero_iff_lattice_of_pos ht ht z).mp hz
    have hc := sigmaTranslationQuotient_constant ht ω hz
    have hc' : sigmaTranslationQuotient t ht ω 1 =
        Complex.exp (-paperZetaQuasiperiod t ht ω*z)*thetaSigma t (z+ω)/thetaSigma t z := hc.symm
    rw [sigmaTranslationSign,hc']
    have he : Complex.exp (-paperZetaQuasiperiod t ht ω*z)*
        Complex.exp (-paperZetaQuasiperiod t ht ω*(ω:ℂ)/2)*
        Complex.exp (paperZetaQuasiperiod t ht ω*(z+(ω:ℂ)/2)) = 1 := by
      rw [← Complex.exp_add,← Complex.exp_add]
      convert Complex.exp_zero using 1
      ring
    symm
    calc
      _ = (Complex.exp (-paperZetaQuasiperiod t ht ω*z)*
        Complex.exp (-paperZetaQuasiperiod t ht ω*(ω:ℂ)/2)*
        Complex.exp (paperZetaQuasiperiod t ht ω*(z+(ω:ℂ)/2)))*
          thetaSigma t (z+ω)*(thetaSigma t z/thetaSigma t z) := by ring
      _ = thetaSigma t (z+ω) := by rw [he,div_self hn,one_mul,mul_one]

private theorem sigma_translation_sign_sq {t : ℝ} (ht : 0 < t)
    (ω : (rhombicPeriodPair t ht).lattice) : sigmaTranslationSign t ht ω^2 = 1 := by
  have h1 := sigma_translation_formula ht ω 1
  have h2 := sigma_translation_formula ht ω (-1-(ω:ℂ))
  have he1 : (-1-(ω:ℂ))+(ω:ℂ) = -(1:ℂ) := by ring
  have he2 : -1-(ω:ℂ) = -((1:ℂ)+(ω:ℂ)) := by ring
  rw [he1,he2,thetaSigma_neg,thetaSigma_neg] at h2
  have hs : thetaSigma t 1 ≠ 0 := mt (thetaSigma_zero_iff_lattice_of_pos ht ht 1).mp (one_regular ht)
  have he : Complex.exp (paperZetaQuasiperiod t ht ω*(-(1+(ω:ℂ))+(ω:ℂ)/2))*
      Complex.exp (paperZetaQuasiperiod t ht ω*(1+(ω:ℂ)/2)) = 1 := by
    rw [← Complex.exp_add]
    convert Complex.exp_zero using 1
    ring
  rw [h1] at h2
  have hh : (sigmaTranslationSign t ht ω^2-1)*thetaSigma t 1 = 0 := by
    linear_combination h2 - sigmaTranslationSign t ht ω^2*thetaSigma t 1*he
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hs)

private theorem sigma_translation_sign_not_half {t : ℝ} (ht : 0 < t)
    (ω : (rhombicPeriodPair t ht).lattice)
    (hω : (ω:ℂ)/2 ∉ (rhombicPeriodPair t ht).lattice) :
    sigmaTranslationSign t ht ω = -1 := by
  have h := sigma_translation_formula ht ω (-((ω:ℂ)/2))
  have ha : -((ω:ℂ)/2)+(ω:ℂ) = (ω:ℂ)/2 := by ring
  rw [ha,thetaSigma_neg,neg_add_cancel,mul_zero,Complex.exp_zero,mul_one] at h
  have hn := mt (thetaSigma_zero_iff_lattice_of_pos ht ht ((ω:ℂ)/2)).mp hω
  have he : (sigmaTranslationSign t ht ω+1)*thetaSigma t ((ω:ℂ)/2) = 0 := by
    linear_combination h
  exact eq_neg_iff_add_eq_zero.mpr ((mul_eq_zero.mp he).resolve_right hn)

private theorem sigma_translation_sign_double {t : ℝ} (ht : 0 < t)
    (ν : (rhombicPeriodPair t ht).lattice) :
    sigmaTranslationSign t ht (ν+ν) = 1 := by
  have h0 := sigma_translation_formula ht (ν+ν) 1
  have h1 := sigma_translation_formula ht ν 1
  have h2 := sigma_translation_formula ht ν (1+(ν:ℂ))
  have he : Complex.exp (paperZetaQuasiperiod t ht ν*(1+(ν:ℂ)+(ν:ℂ)/2))*
      Complex.exp (paperZetaQuasiperiod t ht ν*(1+(ν:ℂ)/2)) =
      Complex.exp (paperZetaQuasiperiod t ht (ν+ν)*(1+((ν+ν : (rhombicPeriodPair t ht).lattice):ℂ)/2)) := by
    rw [← Complex.exp_add,map_add]
    push_cast
    congr 1
    ring
  have hend : (1:ℂ)+((ν+ν : (rhombicPeriodPair t ht).lattice):ℂ) = (1+(ν:ℂ))+(ν:ℂ) := by
    push_cast
    ring
  rw [hend,h2,h1] at h0
  have hsq := sigma_translation_sign_sq ht ν
  have H : (sigmaTranslationSign t ht (ν+ν)-1)*
      (Complex.exp (paperZetaQuasiperiod t ht (ν+ν)*(1+((ν+ν : (rhombicPeriodPair t ht).lattice):ℂ)/2))*
        thetaSigma t 1) = 0 := by
    linear_combination -h0 + thetaSigma t 1*he +
      Complex.exp (paperZetaQuasiperiod t ht ν*(1+(ν:ℂ)+(ν:ℂ)/2))*
        Complex.exp (paperZetaQuasiperiod t ht ν*(1+(ν:ℂ)/2))*thetaSigma t 1*hsq
  exact sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_right (mul_ne_zero (Complex.exp_ne_zero _)
    (mt (thetaSigma_zero_iff_lattice_of_pos ht ht 1).mp (one_regular ht))))

/-- The complete sign law of Definition-Proposition 2.6(3), on every lattice
vector and every complex point, including the zeros of sigma. -/
theorem thetaSigma_add_lattice {t : ℝ} (ht : 0 < t)
    (ω : (rhombicPeriodPair t ht).lattice) (z : ℂ) :
    thetaSigma t (z+ω) = (if (ω:ℂ)/2 ∈ (rhombicPeriodPair t ht).lattice then 1 else -1)*
      Complex.exp (paperZetaQuasiperiod t ht ω*(z+(ω:ℂ)/2))*thetaSigma t z := by
  rw [sigma_translation_formula ht ω z]
  congr 2
  split_ifs with hω
  · let ν : (rhombicPeriodPair t ht).lattice := ⟨(ω:ℂ)/2,hω⟩
    have he : ν+ν = ω := by apply Subtype.ext; change (ω:ℂ)/2+(ω:ℂ)/2=(ω:ℂ); ring
    rw [← he]
    exact sigma_translation_sign_double ht ν
  · exact sigma_translation_sign_not_half ht ω hω

/-- Membership of the half-period is exactly membership in 2Λ. -/
theorem lattice_half_mem_iff_double {t : ℝ} (ht : 0 < t) (ω : ℂ) :
    ω/2 ∈ (rhombicPeriodPair t ht).lattice ↔
      ∃ ν : (rhombicPeriodPair t ht).lattice, ω = 2*(ν:ℂ) := by
  constructor
  · intro h
    exact ⟨⟨ω/2,h⟩,by dsimp; ring⟩
  · rintro ⟨ν,rfl⟩
    simpa only [mul_div_cancel_left₀ _ (by norm_num : (2:ℂ)≠0)] using ν.property

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.thetaSigma_add_lattice
