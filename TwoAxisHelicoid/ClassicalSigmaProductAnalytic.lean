import TwoAxisHelicoid.ClassicalSigmaProductConvergence
import TwoAxisHelicoid.PaperClassicalZetaSeries
import Mathlib.Analysis.Calculus.LogDeriv

/-!
# Entirety and the actual logarithmic derivative of the classical sigma product

Every statement refers to the standard unordered canonical product. Normal
convergence of finite products supplies holomorphicity; the logarithmic
derivative is obtained as the locally uniform limit of the finite-product
logarithmic derivatives.
-/

namespace TwoAxisHelicoid
open Complex Set Filter
open scoped Topology

noncomputable def classicalSigmaUnitProduct (L : PeriodPair) (z : ℂ) : ℂ :=
  ∏' w : L.lattice,classicalSigmaFactor w z

theorem classicalSigmaProduct_locally_uniform (L : PeriodPair) :
    TendstoLocallyUniformly
      (fun s : Finset L.lattice => fun z => ∏ w ∈ s,classicalSigmaFactor w z)
      (classicalSigmaUnitProduct L) atTop := by
  rw [tendstoLocallyUniformly_iff_filter]
  intro z
  have hball : 𝓝 z≤𝓟 (Metric.ball (0:ℂ) (‖z‖+1)) :=
    Filter.le_principal_iff.mpr (Metric.isOpen_ball.mem_nhds (by simp))
  refine .mono_right ?_ hball
  rw [← tendstoUniformlyOn_iff_tendstoUniformlyOnFilter]
  exact classicalSigmaProduct_uniform L (by positivity)

theorem classicalSigmaUnitProduct_differentiable (L : PeriodPair) :
    Differentiable ℂ (classicalSigmaUnitProduct L) := by
  apply differentiableOn_univ.mp
  apply (classicalSigmaProduct_locally_uniform L).tendstoLocallyUniformlyOn.differentiableOn
    (.of_forall fun s => ?_) isOpen_univ
  apply DifferentiableOn.fun_finsetProd
  intro w hw z hz
  exact (classicalSigmaFactor_analyticAt w z).differentiableAt.differentiableWithinAt

theorem classicalSigmaProduct_differentiable (L : PeriodPair) :
    Differentiable ℂ (classicalSigmaProduct L) :=
  differentiable_id.mul (classicalSigmaUnitProduct_differentiable L)

theorem classicalSigmaFactor_ne_zero (L : PeriodPair) {z : ℂ} (hz : z∉L.lattice)
    (w : L.lattice) : classicalSigmaFactor w z≠0 := by
  by_cases hw : (w:ℂ)=0
  · rw [hw,classicalSigmaFactor_zero]
    exact one_ne_zero
  · have hzw : z≠(w:ℂ) := by intro h; exact hz (h ▸ w.property)
    have hquot : 1-z/(w:ℂ)≠0 := by
      intro h
      have hh : z/(w:ℂ)=1 := (sub_eq_zero.mp h).symm
      exact hzw ((div_eq_one_iff_eq hw).mp hh)
    exact mul_ne_zero hquot (Complex.exp_ne_zero _)

theorem classicalSigmaUnitProduct_ne_zero (L : PeriodPair) {z : ℂ} (hz : z∉L.lattice) :
    classicalSigmaUnitProduct L z≠0 := by
  have h := tprod_one_add_ne_zero_of_summable
    (f := fun w : L.lattice => classicalSigmaFactor w z-1)
    (fun w => by simpa using classicalSigmaFactor_ne_zero L hz w)
    (classicalSigmaProduct_summable_norm L z)
  simpa [classicalSigmaUnitProduct] using h

/-- The logarithmic derivative of each literal canonical factor is exactly
its regularized zeta-series summand. -/
theorem classicalSigmaFactor_logDeriv (L : PeriodPair) {z : ℂ} (hz : z∉L.lattice)
    (w : L.lattice) : logDeriv (classicalSigmaFactor w) z=classicalZetaTerm w z := by
  by_cases hw : (w:ℂ)=0
  · have he : classicalSigmaFactor (w:ℂ)=fun _ : ℂ => (1:ℂ) :=
      funext (fun u => by rw [hw,classicalSigmaFactor_zero])
    rw [he,logDeriv_const]
    simp only [classicalZetaTerm,hw,ite_true,Pi.zero_apply]
  · have hd := (sigmaCanonicalFactor_hasDerivAt (z/(w:ℂ))).comp z
      ((hasDerivAt_id z).div_const (w:ℂ))
    have hd' : HasDerivAt (classicalSigmaFactor w)
        (-(z/(w:ℂ))^2*Complex.exp (z/(w:ℂ)+(z/(w:ℂ))^2/2)/(w:ℂ)) z := by
      unfold classicalSigmaFactor
      simpa only [Function.comp_def,id_eq,mul_one,one_mul,div_eq_mul_inv] using! hd
    have hn : z-(w:ℂ)≠0 := sub_ne_zero.mpr (by intro h; exact hz (h ▸ w.property))
    rw [logDeriv_apply,hd'.deriv,classicalZetaTerm,ite_eq_right hw]
    change (-(z/(w:ℂ))^2*Complex.exp (z/(w:ℂ)+(z/(w:ℂ))^2/2)/(w:ℂ))/
      ((1-z/(w:ℂ))*Complex.exp (z/(w:ℂ)+(z/(w:ℂ))^2/2)) =
        1/(z-(w:ℂ))+1/(w:ℂ)+z/(w:ℂ)^2
    have hn' : -z+(w:ℂ)≠0 := by intro h; apply hn; linear_combination -h
    field_simp [hw,hn,hn']
    ring_nf
    field_simp [hn']
    ring

/-- The infinite-product logarithmic derivative is the genuine convergent
DLMF zeta remainder, by the complex locally uniform limit theorem. -/
theorem classicalSigmaUnitProduct_logDeriv (L : PeriodPair) {z : ℂ} (hz : z∉L.lattice) :
    logDeriv (classicalSigmaUnitProduct L) z=classicalZetaRemainder L z := by
  have hconv := Complex.logDeriv_tendsto isOpen_univ (mem_univ z)
    (classicalSigmaProduct_locally_uniform L).tendstoLocallyUniformlyOn
    (.of_forall fun s => by
      apply DifferentiableOn.fun_finsetProd
      intro w hw v hv
      exact (classicalSigmaFactor_analyticAt w v).differentiableAt.differentiableWithinAt)
    (classicalSigmaUnitProduct_ne_zero L hz)
  have hsum := (classicalZetaRemainder_locally_uniform L).hasSum (x := z)
  change Tendsto (fun s : Finset L.lattice => ∑ w ∈ s,classicalZetaTerm w z) atTop
    (𝓝 (classicalZetaRemainder L z)) at hsum
  apply tendsto_nhds_unique hconv
  convert hsum using 1
  funext s
  rw [logDeriv_fun_prod (fun w _ => classicalSigmaFactor_ne_zero L hz w)
    (fun w _ => (classicalSigmaFactor_analyticAt w z).differentiableAt)]
  exact Finset.sum_congr rfl (fun w _ => classicalSigmaFactor_logDeriv L hz w)

theorem classicalSigmaProduct_zero (L : PeriodPair) : classicalSigmaProduct L 0=0 := by
  simp only [classicalSigmaProduct,zero_mul]

theorem classicalSigmaUnitProduct_zero (L : PeriodPair) : classicalSigmaUnitProduct L 0=1 := by
  simp [classicalSigmaUnitProduct,classicalSigmaFactor,sigmaCanonicalFactor_zero]

theorem classicalSigmaProduct_hasDerivAt_zero (L : PeriodPair) :
    HasDerivAt (classicalSigmaProduct L) 1 0 := by
  have hd := (hasDerivAt_id (0:ℂ)).mul ((classicalSigmaUnitProduct_differentiable L 0).hasDerivAt)
  have he : id*classicalSigmaUnitProduct L=classicalSigmaProduct L := rfl
  rw [he] at hd
  simpa only [id_eq,classicalSigmaUnitProduct_zero,mul_one,one_mul,zero_mul,add_zero] using! hd


theorem classicalSigmaProduct_hasDerivAt_zeta (L : PeriodPair) {z : ℂ} (hz : z∉L.lattice) :
    HasDerivAt (classicalSigmaProduct L) (classicalZetaSeries L z*classicalSigmaProduct L z) z := by
  have zn : z≠0 := by intro h; subst z; exact hz L.lattice.zero_mem
  have hn := classicalSigmaUnitProduct_ne_zero L hz
  have hlog : logDeriv (classicalSigmaProduct L) z=classicalZetaSeries L z := by
    change logDeriv (fun w : ℂ => w*classicalSigmaUnitProduct L w) z=_
    have h := logDeriv_fun_mul z zn hn differentiableAt_id (classicalSigmaUnitProduct_differentiable L z)
    simp only [id_eq] at h
    rw [h,logDeriv_id,classicalSigmaUnitProduct_logDeriv L hz]
    rfl
  have hsig : classicalSigmaProduct L z≠0 := mul_ne_zero zn hn
  have hd : deriv (classicalSigmaProduct L) z=classicalZetaSeries L z*classicalSigmaProduct L z := by
    exact (div_eq_iff hsig).mp hlog
  exact hd ▸ (classicalSigmaProduct_differentiable L z).hasDerivAt

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.classicalSigmaUnitProduct_logDeriv
#print axioms TwoAxisHelicoid.classicalSigmaProduct_hasDerivAt_zeta
