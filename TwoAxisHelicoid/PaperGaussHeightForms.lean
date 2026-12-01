import TwoAxisHelicoid.WeierstrassCoordinateData
import TwoAxisHelicoid.LatticePoleSets
import Mathlib.Analysis.Meromorphic.Basic

/-! Lemma 9.6 as actual meromorphic differentials, including the finite
zeros and poles of the Gauss map. The raw quotient need not have the
correct point value at a removable zero-over-zero expression; equality
of punctured germs and uniqueness of the holomorphic extension are proved. -/

namespace TwoAxisHelicoid
open Complex Set Filter
open scoped Topology
attribute [local irreducible] thetaA thetaGauss

noncomputable def paperGaussHeightCoefficient (t a c : ℝ) (ht : 0<t)
    (inverse : Bool) (z : ℂ) : ℂ :=
  (if inverse then (thetaGauss t a 1 z)⁻¹ else thetaGauss t a 1 z)*
    (I*c*((rhombicPeriodPair t ht).weierstrassP z-
      (rhombicPeriodPair t ht).weierstrassP a))

noncomputable def paperGaussHeightHolomorphic (t a c : ℝ) (inverse : Bool) (z : ℂ) : ℂ :=
  if inverse then -(c:ℂ)*thetaA t a (-z) else (c:ℂ)*thetaA t a z

noncomputable def paperGaussHeightOneForm (t a c : ℝ) (inverse : Bool) (z : ℂ) :
    ℂ →L[ℂ] ℂ := paperGaussHeightHolomorphic t a c inverse z • ContinuousLinearMap.id ℂ ℂ

theorem paper_gauss_height_regular_identity {t a c : ℝ} (ht : 0<t)
    (ha : a∈Ioo (0:ℝ) 1) (inverse : Bool) {z : ℂ}
    (hz : z∉(rhombicPeriodPair t ht).lattice)
    (hm : z-a∉(rhombicPeriodPair t ht).lattice)
    (hp : z+a∉(rhombicPeriodPair t ht).lattice) :
    paperGaussHeightCoefficient t a c ht inverse z=
      paperGaussHeightHolomorphic t a c inverse z := by
  have haL := real_not_mem_rhombic_lattice_of_pos ht ha.1 (by linarith [ha.2])
  have hg := thetaGauss_height_sigma_of_pos ht ht c haL hz hp
  rw [thetaSigmaKernel_eq_thetaA_of_pos ht ht z haL hz] at hg
  cases inverse with
  | false => exact hg
  | true =>
    have hnz : -z∉(rhombicPeriodPair t ht).lattice := by simpa using hz
    have hnp : -z+a∉(rhombicPeriodPair t ht).lattice := by
      simpa only [show -z+(a:ℂ)=-(z-a) by ring,neg_mem_iff] using hm
    have hgn := thetaGauss_height_sigma_of_pos ht ht c haL hnz hnp
    rw [thetaSigmaKernel_eq_thetaA_of_pos ht ht (-z) haL hnz,
      (rhombicPeriodPair t ht).weierstrassP_neg] at hgn
    have hprod := thetaGauss_neg_product ht a 1 hm hp
    have hne := thetaGauss_ne_zero ht a 1 hm hp
    have he : thetaGauss t a 1 (-z)=-(thetaGauss t a 1 z)⁻¹ := by
      apply mul_right_cancel₀ hne
      rw [hprod]
      simp [hne]
    rw [he] at hgn
    change (thetaGauss t a 1 z)⁻¹*
      (I*c*((rhombicPeriodPair t ht).weierstrassP z-
        (rhombicPeriodPair t ht).weierstrassP a))=-(c:ℂ)*thetaA t a (-z)
    linear_combination -hgn

theorem paper_gauss_height_analytic {t a c : ℝ} (ht : 0<t) (inverse : Bool)
    {z : ℂ} (hz : z∉(rhombicPeriodPair t ht).lattice) :
    AnalyticAt ℂ (paperGaussHeightHolomorphic t a c inverse) z := by
  have hA := thetaA_analyticAt_off_lattice ht a hz
  have hN := (thetaA_analyticAt_off_lattice ht a
    (show -z∉(rhombicPeriodPair t ht).lattice by simpa using hz)).comp
      (f := fun w : ℂ => -w) (by fun_prop)
  cases inverse with
  | false =>
    change AnalyticAt ℂ (fun w => (c:ℂ)*thetaA t a w) z
    exact analyticAt_const.mul hA
  | true =>
    change AnalyticAt ℂ (fun w => -(c:ℂ)*thetaA t a (-w)) z
    exact analyticAt_const.mul hN

theorem paper_gauss_height_germ {t a c : ℝ} (ht : 0<t)
    (ha : a∈Ioo (0:ℝ) 1) (inverse : Bool) (z : ℂ) :
    paperGaussHeightCoefficient t a c ht inverse =ᶠ[𝓝[≠] z]
      paperGaussHeightHolomorphic t a c inverse := by
  let A : Set ℂ := {0,(a:ℂ),-(a:ℂ)}
  have finite : A.Finite := by simp [A]
  filter_upwards [latticePoleSet_punctured_avoids (rhombicPeriodPair t ht) finite z] with w hw
  have hw0 : w∉(rhombicPeriodPair t ht).lattice :=
    fun h => hw ⟨0,by simp [A],by simpa using h⟩
  have hwm : w-a∉(rhombicPeriodPair t ht).lattice :=
    fun h => hw ⟨(a:ℂ),by simp [A],h⟩
  have hwp : w+a∉(rhombicPeriodPair t ht).lattice :=
    fun h => hw ⟨-(a:ℂ),by simp [A],by simpa using h⟩
  exact paper_gauss_height_regular_identity ht ha inverse hw0 hwm hwp

theorem paper_gauss_height_meromorphic {t a c : ℝ} (ht : 0<t)
    (ha : a∈Ioo (0:ℝ) 1) (inverse : Bool) {z : ℂ}
    (hz : z∉(rhombicPeriodPair t ht).lattice) :
    MeromorphicAt (paperGaussHeightCoefficient t a c ht inverse) z :=
  ((paper_gauss_height_analytic ht inverse hz).meromorphicAt).congr
    (paper_gauss_height_germ ht ha inverse z).symm

theorem paper_gauss_height_one_form_analytic {t a c : ℝ} (ht : 0<t)
    (inverse : Bool) {z : ℂ} (hz : z∉(rhombicPeriodPair t ht).lattice) :
    AnalyticAt ℂ (paperGaussHeightOneForm t a c inverse) z := by
  exact (paper_gauss_height_analytic ht inverse hz).smul analyticAt_const

theorem paper_gauss_height_one_form_germ {t a c : ℝ} (ht : 0<t)
    (ha : a∈Ioo (0:ℝ) 1) (inverse : Bool) (z : ℂ) :
    (fun w : ℂ => paperGaussHeightCoefficient t a c ht inverse w •
      ContinuousLinearMap.id ℂ ℂ) =ᶠ[𝓝[≠] z] paperGaussHeightOneForm t a c inverse := by
  filter_upwards [paper_gauss_height_germ ht ha inverse z] with w hw
  exact congrArg (fun b : ℂ => b • ContinuousLinearMap.id ℂ ℂ) hw

theorem paper_gauss_height_extension_unique {t a c : ℝ} (ht : 0<t)
    (ha : a∈Ioo (0:ℝ) 1) (inverse : Bool) {z : ℂ}
    (hz : z∉(rhombicPeriodPair t ht).lattice) {f : ℂ → ℂ}
    (hf : ContinuousAt f z)
    (he : f =ᶠ[𝓝[≠] z] paperGaussHeightCoefficient t a c ht inverse) :
    f z=paperGaussHeightHolomorphic t a c inverse z := by
  exact tendsto_nhds_unique (hf.tendsto.mono_left nhdsWithin_le_nhds)
    ((tendsto_congr' (he.trans (paper_gauss_height_germ ht ha inverse z))).mpr
      ((paper_gauss_height_analytic ht inverse hz).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds))

/-- The manuscript's root hypothesis identifies the height coefficient
with the literal ν(t)=π/t−ζ_t(1), without a new end or regularity premise. -/
theorem paper_lemma_9_6 {t a c : ℝ} (ht : 0<t)
    (ha : a∈Ioo (0:ℝ) 1)
    (hroot : (rhombicPeriodPair t ht).weierstrassP a=
      ((Real.pi/t:ℝ):ℂ)-thetaZeta t 1) (inverse : Bool) {z : ℂ}
    (hz : z∉(rhombicPeriodPair t ht).lattice) :
    AnalyticAt ℂ (paperGaussHeightOneForm t a c inverse) z ∧
    (fun w : ℂ => ((if inverse then (thetaGauss t a 1 w)⁻¹ else thetaGauss t a 1 w)*
      (I*c*((rhombicPeriodPair t ht).weierstrassP w-
        (((Real.pi/t:ℝ):ℂ)-thetaZeta t 1)))) • ContinuousLinearMap.id ℂ ℂ)
      =ᶠ[𝓝[≠] z] paperGaussHeightOneForm t a c inverse := by
  refine ⟨paper_gauss_height_one_form_analytic ht inverse hz,?_⟩
  simpa only [paperGaussHeightCoefficient,hroot] using
    paper_gauss_height_one_form_germ (c := c) ht ha inverse z

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.paper_gauss_height_meromorphic
#print axioms TwoAxisHelicoid.paper_gauss_height_extension_unique
#print axioms TwoAxisHelicoid.paper_lemma_9_6
