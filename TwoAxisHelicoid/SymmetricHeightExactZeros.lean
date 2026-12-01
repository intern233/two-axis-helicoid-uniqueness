import TwoAxisHelicoid.NullGaussDivisor
import TwoAxisHelicoid.HarmonicHeightUnique

/-! Exact height zero divisor and vertical-axis Gauss norm for the given
symmetric null differential, without changing its Gauss orientation. -/
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter
open scoped Topology ComplexConjugate
set_option maxHeartbeats 2200000

theorem symmetric_null_vertical_gauss_norm {L : PeriodPair} {p : ℂ → Fin 3 → ℂ}
    (hp : TwoAxisNullDifferential L p) {z : ℂ} (off : z∉L.lattice) (imaginary : conj z= -z) :
    ‖nullGauss (p z)‖=1 := by
  have height : p z 2≠0 := by
    intro zero
    apply hp.height_zero_not_vertical_fixed off zero
    rw [imaginary,neg_add_cancel]
    exact L.lattice.zero_mem
  have hc:=null_gauss_conjugation hp off
  rw [imaginary] at hc
  have prod:=congrArg norm (null_gauss_neg_product hp off height)
  rw [norm_mul,hc,norm_neg,norm_conj] at prod
  norm_num only [norm_neg,norm_one] at prod
  nlinarith [norm_nonneg (nullGauss (p z))]

theorem rhombic_wp_real_gt_endpoint {t a : ℝ} (ht : 0<t) (ha : a∈Ioo (0:ℝ) 1) :
    ((rhombicPeriodPair t ht).weierstrassP 1).re<((rhombicPeriodPair t ht).weierstrassP a).re := by
  have anti : StrictAntiOn (fun x : ℝ=>((rhombicPeriodPair t ht).weierstrassP x).re) (Ioc 0 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioc 0 1)
    · intro x hx
      exact (rhombic_weierstrassP_real_hasDerivAt_of_pos ht ht hx.1 (by linarith [hx.2])).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      rw [(rhombic_weierstrassP_real_hasDerivAt_of_pos ht ht hx.1 (by linarith [hx.2])).deriv]
      exact rhombic_weierstrassP_derivative_real_neg_of_pos ht ht hx.1 hx.2
  simpa only [Complex.ofReal_one] using anti ⟨ha.1,ha.2.le⟩ (by norm_num : (1:ℝ)∈Ioc 0 1) ha.2

theorem symmetric_height_exact_zeros {t : ℝ} (ht : 0<t) {p : ℂ → Fin 3 → ℂ}
    (hp : TwoAxisNullDifferential (rhombicPeriodPair t ht) p)
    {c : ℝ} (form : NormalizedHeightCoefficient ht (fun z=>p z 2) c) :
    ∃ a : ℝ,a∈Ioo (0:ℝ) 1 ∧
      (rhombicPeriodPair t ht).weierstrassP a=((Real.pi/t-(thetaEtaExpression t).re:ℝ):ℂ) ∧
      (∀ b∈Ioo (0:ℝ) 1,(rhombicPeriodPair t ht).weierstrassP b=
        ((Real.pi/t-(thetaEtaExpression t).re:ℝ):ℂ) → b=a) ∧
      ((rhombicPeriodPair t ht).weierstrassP 1).re<Real.pi/t-(thetaEtaExpression t).re ∧
      (∀ z∉(rhombicPeriodPair t ht).lattice,p z 2=0 ↔
        z-(a:ℂ)∈(rhombicPeriodPair t ht).lattice ∨ z+(a:ℂ)∈(rhombicPeriodPair t ht).lattice) ∧
      (∀ z∉(rhombicPeriodPair t ht).lattice,p z 2=0 → deriv (fun w=>p w 2) z≠0) ∧
      ∀ z∉(rhombicPeriodPair t ht).lattice,p z 2=I*(c:ℂ)*
        ((rhombicPeriodPair t ht).weierstrassP z-(rhombicPeriodPair t ht).weierstrassP a) := by
  have hn : I*(c:ℂ)≠0:=mul_ne_zero I_ne_zero (Complex.ofReal_ne_zero.mpr form.1)
  obtain ⟨a,ha,root,_⟩ := symmetric_height_normalized_root_and_simple ht hp hn form.2
  have offa:=real_not_mem_rhombic_lattice_of_pos ht ha.1 (by linarith [ha.2] : a<2)
  have full (z : ℂ) (hz : z∉(rhombicPeriodPair t ht).lattice) : p z 2=I*(c:ℂ)*
      ((rhombicPeriodPair t ht).weierstrassP z-(rhombicPeriodPair t ht).weierstrassP a) := by
    rw [root]
    exact form.2 z hz
  refine ⟨a,ha,root,?_,?_,?_,?_,full⟩
  · intro b hb eq
    apply (rhombic_weierstrassP_strictAnti_of_pos ht ht).injOn hb ha
    exact congrArg Complex.re (eq.trans root.symm)
  · simpa only [root,Complex.ofReal_re] using rhombic_wp_real_gt_endpoint ht ha
  · intro z hz
    rw [full z hz,mul_eq_zero,or_iff_right hn,sub_eq_zero]
    exact rhombic_weierstrassP_eq_iff ht offa hz
  · intro z hz zero
    rw [(null_height_hasDerivAt ht full hz).deriv]
    exact mul_ne_zero hn ((rhombic_weierstrassP_critical_iff_of_pos ht ht hz).not.mpr
      (hp.height_zero_not_two_torsion hz zero))

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.symmetric_null_vertical_gauss_norm
#print axioms TwoAxisHelicoid.symmetric_height_exact_zeros
