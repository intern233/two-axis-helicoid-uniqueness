import TwoAxisHelicoid.PaperWeierstrassImaginaryAxis
import TwoAxisHelicoid.PaperWeierstrassZeroOrders

/-!
# All real fibers of the actual rhombic Weierstrass function

Each clause describes every regular complex point modulo the actual lattice,
not just the real or imaginary sampling path. Multiplicities are the standard
analytic orders of the actual level function.
-/

namespace TwoAxisHelicoid
open Complex Set Classical

private theorem imaginary_regular {t y : ℝ} (ht : 0 < t) (hy : 0 < y) (hyt : y < 2*t) :
    I*y ∉ (rhombicPeriodPair t ht).lattice := by
  have h0 := real_not_mem_rhombic_lattice_of_pos (one_div_pos.mpr ht) (div_pos hy ht)
    ((div_lt_iff₀ ht).mpr hyt)
  have he : (I*(t:ℂ))*((y/t:ℝ):ℂ) = I*y := by
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr ht.ne']
  exact he ▸ (mt (rhombic_reciprocal_mem_iff ht ((y/t:ℝ):ℂ)).mpr h0)

theorem paper_wp_imaginary_real {t : ℝ} (ht : 0 < t) (y : ℝ) :
    ((rhombicPeriodPair t ht).weierstrassP (I*y)).im = 0 := by
  have h := congrArg Complex.im (rhombic_weierstrassP_conj ht (I*y))
  simp only [map_mul,Complex.conj_I,Complex.conj_ofReal,neg_mul,
    PeriodPair.weierstrassP_neg,Complex.conj_im] at h
  linarith

private theorem fiber_order {t : ℝ} (ht : 0 < t) {a z : ℂ}
    (ha : a ∉ (rhombicPeriodPair t ht).lattice)
    (hz : z ∉ (rhombicPeriodPair t ht).lattice)
    (he : (rhombicPeriodPair t ht).weierstrassP z = (rhombicPeriodPair t ht).weierstrassP a) :
    analyticOrderAt (fun w => (rhombicPeriodPair t ht).weierstrassP w-
      (rhombicPeriodPair t ht).weierstrassP a) z =
        if 2*a ∈ (rhombicPeriodPair t ht).lattice then 2 else 1 := by
  have hsq : (rhombicPeriodPair t ht).derivWeierstrassP z^2 =
      (rhombicPeriodPair t ht).derivWeierstrassP a^2 := by
    rw [(rhombicPeriodPair t ht).derivWeierstrassP_sq z hz,
      (rhombicPeriodPair t ht).derivWeierstrassP_sq a ha,he]
  have hzero : (rhombicPeriodPair t ht).derivWeierstrassP z = 0 ↔
      (rhombicPeriodPair t ht).derivWeierstrassP a = 0 := by
    constructor
    · intro h
      apply sq_eq_zero_iff.mp
      rw [← hsq,h,zero_pow (by norm_num : (2:ℕ)≠0)]
    · intro h
      apply sq_eq_zero_iff.mp
      rw [hsq,h,zero_pow (by norm_num : (2:ℕ)≠0)]
  have htorsion : (2*z ∈ (rhombicPeriodPair t ht).lattice) ↔
      (2*a ∈ (rhombicPeriodPair t ht).lattice) :=
    (rhombic_weierstrassP_critical_iff_of_pos ht ht hz).symm.trans
      (hzero.trans (rhombic_weierstrassP_critical_iff_of_pos ht ht ha))
  rw [← he,paper_wp_level_zero_order ht hz,htorsion]

/-- The upper real fibers consist of two distinct simple classes ±a. -/
theorem paper_wp_real_fiber_above {t : ℝ} (ht : 0 < t) {u : ℝ}
    (hu : ((rhombicPeriodPair t ht).weierstrassP 1).re < u) :
    ∃ a : ℝ, a ∈ Ioo (0:ℝ) 1 ∧
      (rhombicPeriodPair t ht).weierstrassP a = (u:ℂ) ∧
      2*(a:ℂ) ∉ (rhombicPeriodPair t ht).lattice ∧
      ∀ z ∉ (rhombicPeriodPair t ht).lattice,
        ((rhombicPeriodPair t ht).weierstrassP z = (u:ℂ) ↔
          z-a ∈ (rhombicPeriodPair t ht).lattice ∨ z+a ∈ (rhombicPeriodPair t ht).lattice) ∧
        ((rhombicPeriodPair t ht).weierstrassP z = (u:ℂ) →
          analyticOrderAt (fun w => (rhombicPeriodPair t ht).weierstrassP w-(u:ℂ)) z = 1) := by
  obtain ⟨a,ha,_⟩ := (rhombic_weierstrassP_level_iff ht u).mpr hu
  have areg := real_not_mem_rhombic_lattice_of_pos ht ha.1.1 (by linarith [ha.1.2])
  have aval : (rhombicPeriodPair t ht).weierstrassP a = (u:ℂ) :=
    Complex.ext ha.2 (rhombic_weierstrassP_real ht a)
  have a2 : 2*(a:ℂ) ∉ (rhombicPeriodPair t ht).lattice := by
    simpa only [Complex.ofReal_mul,Complex.ofReal_ofNat] using
      real_not_mem_rhombic_lattice_of_pos ht (by linarith [ha.1.1] : 0<2*a) (by linarith [ha.1.2] : 2*a<2)
  refine ⟨a,ha.1,aval,a2,fun z hz => ⟨?_,?_⟩⟩
  · rw [← aval]
    exact rhombic_weierstrassP_eq_iff ht areg hz
  · intro hzval
    have h := fiber_order ht areg hz (hzval.trans aval.symm)
    simpa only [aval,ite_eq_right a2] using h

/-- The critical real fiber consists of exactly the class of 1, with order two. -/
theorem paper_wp_real_fiber_equal {t : ℝ} (ht : 0 < t) {z : ℂ}
    (hz : z ∉ (rhombicPeriodPair t ht).lattice) :
    ((rhombicPeriodPair t ht).weierstrassP z = (rhombicPeriodPair t ht).weierstrassP 1 ↔
      z-1 ∈ (rhombicPeriodPair t ht).lattice) ∧
    ((rhombicPeriodPair t ht).weierstrassP z = (rhombicPeriodPair t ht).weierstrassP 1 →
      analyticOrderAt (fun w => (rhombicPeriodPair t ht).weierstrassP w-
        (rhombicPeriodPair t ht).weierstrassP 1) z = 2) := by
  have h1 : (1:ℂ) ∉ (rhombicPeriodPair t ht).lattice := by
    simpa only [Complex.ofReal_one] using real_not_mem_rhombic_lattice_of_pos ht
      (by norm_num : (0:ℝ)<1) (by norm_num : (1:ℝ)<2)
  have h2 : (2:ℂ)*(1:ℂ) ∈ (rhombicPeriodPair t ht).lattice := by
    rw [mul_one]
    exact (rhombicPeriodPair t ht).ω₁_mem_lattice
  refine ⟨?_,fun he => ?_⟩
  · rw [rhombic_weierstrassP_eq_iff ht h1 hz]
    constructor
    · rintro (h|h)
      · exact h
      · have hh := (rhombicPeriodPair t ht).lattice.sub_mem h (rhombicPeriodPair t ht).ω₁_mem_lattice
        convert hh using 1
        change z-1=z+1-2
        ring
    · exact Or.inl
  · simpa only [ite_eq_left h2] using fiber_order ht h1 hz he

/-- Every lower real fiber consists of two distinct simple imaginary classes ±iy. -/
theorem paper_wp_real_fiber_below {t : ℝ} (ht : 0 < t) {u : ℝ}
    (hu : u < ((rhombicPeriodPair t ht).weierstrassP 1).re) :
    ∃ y : ℝ, y ∈ Ioo (0:ℝ) t ∧
      (rhombicPeriodPair t ht).weierstrassP (I*y) = (u:ℂ) ∧
      2*(I*y) ∉ (rhombicPeriodPair t ht).lattice ∧
      ∀ z ∉ (rhombicPeriodPair t ht).lattice,
        ((rhombicPeriodPair t ht).weierstrassP z = (u:ℂ) ↔
          z-I*y ∈ (rhombicPeriodPair t ht).lattice ∨ z+I*y ∈ (rhombicPeriodPair t ht).lattice) ∧
        ((rhombicPeriodPair t ht).weierstrassP z = (u:ℂ) →
          analyticOrderAt (fun w => (rhombicPeriodPair t ht).weierstrassP w-(u:ℂ)) z = 1) := by
  obtain ⟨y,hy,_⟩ := (paper_wp_imaginary_level_iff ht u).mpr hu
  have yreg := imaginary_regular ht hy.1.1 (by linarith [hy.1.2])
  have yval : (rhombicPeriodPair t ht).weierstrassP (I*y) = (u:ℂ) :=
    Complex.ext hy.2 (paper_wp_imaginary_real ht y)
  have y2 : 2*(I*y) ∉ (rhombicPeriodPair t ht).lattice := by
    have h := imaginary_regular ht (by linarith [hy.1.1] : 0<2*y) (by linarith [hy.1.2] : 2*y<2*t)
    have he : I*((2*y:ℝ):ℂ)=2*(I*y) := by push_cast; ring
    simpa only [he] using h
  refine ⟨y,hy.1,yval,y2,fun z hz => ⟨?_,?_⟩⟩
  · rw [← yval]
    exact rhombic_weierstrassP_eq_iff ht yreg hz
  · intro hzval
    have h := fiber_order ht yreg hz (hzval.trans yval.symm)
    simpa only [yval,ite_eq_right y2] using h

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.paper_wp_real_fiber_above
#print axioms TwoAxisHelicoid.paper_wp_real_fiber_equal
#print axioms TwoAxisHelicoid.paper_wp_real_fiber_below
