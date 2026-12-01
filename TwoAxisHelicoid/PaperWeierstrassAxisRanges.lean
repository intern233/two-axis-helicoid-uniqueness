import TwoAxisHelicoid.PaperWeierstrassRealFibers
import TwoAxisHelicoid.PaperZetaQuasiperiods

/-!
# Full axis ranges, symmetries, and equality cases

These statements retain arbitrary real axis parameters outside the actual
lattice; the global inequality is not restricted to a fundamental interval.
-/

namespace TwoAxisHelicoid
open Complex Set

/-- The closed endpoint is included in the real half-axis bijection. -/
theorem paper_wp_real_axis_bijOn {t : ℝ} (ht : 0 < t) :
    BijOn (fun x : ℝ => ((rhombicPeriodPair t ht).weierstrassP x).re)
      (Ioc 0 1) (Ici ((rhombicPeriodPair t ht).weierstrassP 1).re) := by
  have hm := rhombic_weierstrassP_strictAnti_to_one ht
  refine ⟨?_,hm.injOn,?_⟩
  · intro x hx
    exact hm.antitoneOn hx (by norm_num) hx.2
  · intro u hu
    by_cases he : u=((rhombicPeriodPair t ht).weierstrassP 1).re
    · exact ⟨1,by norm_num,by simpa only [Complex.ofReal_one] using he.symm⟩
    · obtain ⟨a,ha,_⟩ := (rhombic_weierstrassP_level_iff ht u).mpr
        (lt_of_le_of_ne hu (Ne.symm he))
      exact ⟨a,⟨ha.1.1,ha.1.2.le⟩,ha.2⟩

/-- The imaginary half-axis maps bijectively onto all levels at most e(t). -/
theorem paper_wp_imaginary_axis_bijOn {t : ℝ} (ht : 0 < t) :
    BijOn (fun y : ℝ => ((rhombicPeriodPair t ht).weierstrassP (I*y)).re)
      (Ioc 0 t) (Iic ((rhombicPeriodPair t ht).weierstrassP 1).re) := by
  have hm := paper_wp_imaginary_strictMono ht
  refine ⟨?_,hm.injOn,?_⟩
  · intro y hy
    have h := hm.monotoneOn hy ⟨ht,le_rfl⟩ hy.2
    simpa only [Set.mem_Iic,paper_wp_imaginary_endpoint ht] using! h
  · intro u hu
    by_cases he : u=((rhombicPeriodPair t ht).weierstrassP 1).re
    · exact ⟨t,⟨ht,le_rfl⟩,by simpa only [Set.mem_Iic,paper_wp_imaginary_endpoint ht] using! he.symm⟩
    · obtain ⟨y,hy,_⟩ := (paper_wp_imaginary_level_iff ht u).mpr
        (lt_of_le_of_ne hu he)
      exact ⟨y,⟨hy.1.1,hy.1.2.le⟩,hy.2⟩

theorem paper_wp_real_reflection {t : ℝ} (ht : 0 < t) (x : ℝ) :
    (rhombicPeriodPair t ht).weierstrassP (2-x:ℝ) =
      (rhombicPeriodPair t ht).weierstrassP x := by
  have h := (rhombicPeriodPair t ht).weierstrassP_add_coe (-(x:ℂ))
    ⟨2,(rhombicPeriodPair t ht).ω₁_mem_lattice⟩
  have he : ((2-x:ℝ):ℂ)=-(x:ℂ)+2 := by push_cast; ring
  rw [he,h,PeriodPair.weierstrassP_neg]

theorem paper_wp_imaginary_reflection {t : ℝ} (ht : 0 < t) (y : ℝ) :
    (rhombicPeriodPair t ht).weierstrassP (I*(2*t-y)) =
      (rhombicPeriodPair t ht).weierstrassP (I*y) := by
  have h := (rhombicPeriodPair t ht).weierstrassP_add_coe (-(I*y))
    ⟨2*I*t,rhombic_vertical_period_mem ht⟩
  have he : I*((2*t-y:ℝ):ℂ)=-(I*y)+2*I*t := by push_cast; ring
  push_cast at he
  rw [he,h,PeriodPair.weierstrassP_neg]

/-- Every regular point of the entire imaginary axis lies at or below e(t). -/
theorem paper_wp_imaginary_global_le {t y : ℝ} (ht : 0 < t)
    (hy : I*y ∉ (rhombicPeriodPair t ht).lattice) :
    ((rhombicPeriodPair t ht).weierstrassP (I*y)).re ≤
      ((rhombicPeriodPair t ht).weierstrassP 1).re := by
  by_contra hn
  obtain ⟨a,ha,_,_,hall⟩ := paper_wp_real_fiber_above ht (lt_of_not_ge hn)
  have hval : (rhombicPeriodPair t ht).weierstrassP (I*y) =
      (((rhombicPeriodPair t ht).weierstrassP (I*y)).re:ℂ) :=
    Complex.ext rfl (paper_wp_imaginary_real ht y)
  rcases (hall (I*y) hy).1.mp hval with hminus|hplus
  · have h := rhombic_noninteger_vertical_not_mem ht
      (by simpa only [abs_neg,abs_of_pos ha.1] using ha.2 : |(-a)|<1)
      (neg_ne_zero.mpr ha.1.ne') y
    apply h
    convert hminus using 1
    push_cast
    ring
  · have h := rhombic_noninteger_vertical_not_mem ht
      (by simpa only [abs_of_pos ha.1] using ha.2 : |a|<1) ha.1.ne' y
    apply h
    convert hplus using 1
    ring

/-- The actual lattice congruence has exactly the stated odd imaginary periods. -/
theorem paper_imaginary_one_congruence {t y : ℝ} (ht : 0 < t) :
    I*y-1 ∈ (rhombicPeriodPair t ht).lattice ↔ ∃ k : ℤ, y=t+2*t*k := by
  rw [rhombic_mem_lattice_iff ht]
  simp only [Complex.sub_re,Complex.mul_re,Complex.I_re,Complex.ofReal_re,
    Complex.I_im,Complex.ofReal_im,mul_zero,zero_mul,sub_zero,Complex.one_re,
    Complex.sub_im,Complex.mul_im,Complex.one_im,zero_add]
  constructor
  · rintro ⟨m,n,hr,hi⟩
    refine ⟨-m-1,?_⟩
    push_cast
    linear_combination hi-t*hr
  · rintro ⟨k,hk⟩
    refine ⟨-k-1,2*k+1,?_,?_⟩ <;> push_cast
    · ring
    · linear_combination hk

/-- Exact equality criterion on the full imaginary axis. -/
theorem paper_wp_imaginary_global_eq_iff {t y : ℝ} (ht : 0 < t)
    (hy : I*y ∉ (rhombicPeriodPair t ht).lattice) :
    ((rhombicPeriodPair t ht).weierstrassP (I*y)).re =
      ((rhombicPeriodPair t ht).weierstrassP 1).re ↔ ∃ k : ℤ, y=t+2*t*k := by
  have he : ((rhombicPeriodPair t ht).weierstrassP (I*y)).re =
      ((rhombicPeriodPair t ht).weierstrassP 1).re ↔
      (rhombicPeriodPair t ht).weierstrassP (I*y)=
        (rhombicPeriodPair t ht).weierstrassP 1 := by
    constructor
    · intro h
      exact Complex.ext h ((paper_wp_imaginary_real ht y).trans
        (by simpa only [Complex.ofReal_one] using (rhombic_weierstrassP_real ht 1).symm))
    · exact congrArg Complex.re
  rw [he,(paper_wp_real_fiber_equal ht hy).1,paper_imaginary_one_congruence ht]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.paper_wp_imaginary_global_le
#print axioms TwoAxisHelicoid.paper_wp_imaginary_global_eq_iff
