import TwoAxisHelicoid.PaperKernelZeroOrder
import TwoAxisHelicoid.WeierstrassFibers

/-!
# Actual ramification orders of the rhombic Weierstrass function

All orders are mathlib's `analyticOrderAt`. The proof uses the actual
sigma addition formula and the proved simplicity of every sigma lattice
zero, rather than defining a multiplicity predicate with a desired value.
-/

namespace TwoAxisHelicoid
open Complex Set Filter Classical
open scoped Topology
attribute [local irreducible] thetaSigma

private theorem sigma_affine_order_one {t : ℝ} (ht : 0 < t) (c b z : ℂ)
    (hc : c ≠ 0) (hz : c*z+b ∈ (rhombicPeriodPair t ht).lattice) :
    analyticOrderAt (fun w : ℂ => thetaSigma t (c*w+b)) z = 1 := by
  have ha := (thetaSigma_analyticAt ht (c*z+b)).comp
    (f := fun w : ℂ => c*w+b) ((analyticAt_const.mul analyticAt_id).add analyticAt_const)
  have he : thetaSigma t (c*z+b) = 0 := (thetaSigma_zero_iff_lattice_of_pos ht ht _).mpr hz
  apply ha.analyticOrderAt_eq_one_of_zero_deriv_ne_zero he
  have hd := ((thetaSigma_analyticAt ht (c*z+b)).differentiableAt.hasDerivAt).comp z
    (((hasDerivAt_id z).const_mul c).add_const b)
  simp only [Function.comp_def,id_eq,mul_one] at hd ⊢
  rw [hd.deriv]
  exact mul_ne_zero (thetaSigma_deriv_ne_zero_at_lattice ht hz) hc

/-- Every critical point of ℘ is a simple zero of ℘′. -/
theorem paper_wp_critical_zero_simple {t : ℝ} (ht : 0 < t) {a : ℂ}
    (ha : a ∉ (rhombicPeriodPair t ht).lattice)
    (hc : (rhombicPeriodPair t ht).derivWeierstrassP a = 0) :
    analyticOrderAt (rhombicPeriodPair t ht).derivWeierstrassP a = 1 := by
  have ha2 := (rhombic_weierstrassP_critical_iff_of_pos ht ht ha).mp hc
  have hn := mt (thetaSigma_zero_iff_lattice_of_pos ht ht a).mp ha
  let f : ℂ → ℂ := fun w => thetaSigma t (2*w)
  let B : ℂ → ℂ := fun w => -(1:ℂ)/thetaSigma t w^4
  have hf : AnalyticAt ℂ f a := (thetaSigma_analyticAt ht (2*a)).comp
    (f := fun w : ℂ => 2*w) (analyticAt_const.mul analyticAt_id)
  have hfo : analyticOrderAt f a = 1 := by
    simpa only [add_zero] using sigma_affine_order_one ht 2 0 a (by norm_num)
      (by simpa only [add_zero] using ha2)
  have hB : AnalyticAt ℂ B a :=
    analyticAt_const.div ((thetaSigma_analyticAt ht a).pow 4) (pow_ne_zero _ hn)
  have hBn : B a ≠ 0 := div_ne_zero (by norm_num) (pow_ne_zero _ hn)
  have eq : (rhombicPeriodPair t ht).derivWeierstrassP =ᶠ[𝓝 a] B*f := by
    filter_upwards [(rhombicPeriodPair t ht).isClosed_lattice.isOpen_compl.mem_nhds ha]
      with w hw
    rw [rhombic_weierstrassP_derivative_sigma_of_pos ht ht hw]
    change -thetaSigma t (2*w)/thetaSigma t w^4 = B w*f w
    dsimp [B,f]
    ring
  rw [analyticOrderAt_congr eq,analyticOrderAt_mul hB hf,hB.analyticOrderAt_eq_zero.mpr hBn,hfo]
  exact zero_add _

/-- The level multiplicity is two at half-periods and one elsewhere. -/
theorem paper_wp_level_zero_order {t : ℝ} (ht : 0 < t) {a : ℂ}
    (ha : a ∉ (rhombicPeriodPair t ht).lattice) :
    analyticOrderAt (fun z => (rhombicPeriodPair t ht).weierstrassP z-
      (rhombicPeriodPair t ht).weierstrassP a) a =
        if 2*a ∈ (rhombicPeriodPair t ht).lattice then 2 else 1 := by
  have hn := mt (thetaSigma_zero_iff_lattice_of_pos ht ht a).mp ha
  let f : ℂ → ℂ := fun w => thetaSigma t (w-a)
  let g : ℂ → ℂ := fun w => thetaSigma t (w+a)
  let B : ℂ → ℂ := fun w => -(1:ℂ)/(thetaSigma t w^2*thetaSigma t a^2)
  have hf : AnalyticAt ℂ f a := (thetaSigma_analyticAt ht (a-a)).comp
    (f := fun w : ℂ => w-a) (analyticAt_id.sub analyticAt_const)
  have hg : AnalyticAt ℂ g a := (thetaSigma_analyticAt ht (a+a)).comp
    (f := fun w : ℂ => w+a) (analyticAt_id.add analyticAt_const)
  have hB : AnalyticAt ℂ B a := analyticAt_const.div
    (((thetaSigma_analyticAt ht a).pow 2).mul analyticAt_const)
      (mul_ne_zero (pow_ne_zero _ hn) (pow_ne_zero _ hn))
  have hBn : B a ≠ 0 := div_ne_zero (by norm_num)
    (mul_ne_zero (pow_ne_zero _ hn) (pow_ne_zero _ hn))
  have hfo : analyticOrderAt f a = 1 := by
    simpa only [f,one_mul,add_neg_cancel,sub_eq_add_neg] using
      sigma_affine_order_one ht 1 (-a) a one_ne_zero
        (by simpa only [one_mul,add_neg_cancel] using (rhombicPeriodPair t ht).lattice.zero_mem)
  have eq : (fun z => (rhombicPeriodPair t ht).weierstrassP z-
      (rhombicPeriodPair t ht).weierstrassP a) =ᶠ[𝓝 a] B*f*g := by
    filter_upwards [(rhombicPeriodPair t ht).isClosed_lattice.isOpen_compl.mem_nhds ha]
      with w hw
    have h := thetaSigma_addition_of_pos ht ht ha hw
    change thetaSigma t (w-a)*thetaSigma t (w+a)/(thetaSigma t w^2*thetaSigma t a^2) =
      (rhombicPeriodPair t ht).weierstrassP a-(rhombicPeriodPair t ht).weierstrassP w at h
    change (rhombicPeriodPair t ht).weierstrassP w-(rhombicPeriodPair t ht).weierstrassP a =
      B w*f w*g w
    dsimp [B,f,g]
    linear_combination h
  rw [analyticOrderAt_congr eq,analyticOrderAt_mul (hB.mul hf) hg,
    analyticOrderAt_mul hB hf,hB.analyticOrderAt_eq_zero.mpr hBn,hfo,zero_add]
  split_ifs with ha2
  · have hgo : analyticOrderAt g a = 1 := by
      simpa only [one_mul] using sigma_affine_order_one ht 1 a a one_ne_zero
        (by simpa only [one_mul,← two_mul] using ha2)
    rw [hgo]
    norm_num
  · have hgn : g a ≠ 0 := by
      exact mt (thetaSigma_zero_iff_lattice_of_pos ht ht _).mp
        (by simpa only [g,← two_mul] using ha2)
    rw [hg.analyticOrderAt_eq_zero.mpr hgn,add_zero]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.paper_wp_critical_zero_simple
#print axioms TwoAxisHelicoid.paper_wp_level_zero_order
