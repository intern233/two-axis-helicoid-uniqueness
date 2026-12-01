import TwoAxisHelicoid.ClassicalSigmaProductAnalytic
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Literal DLMF sigma product equals the implemented normalized sigma

The comparison uses only the two already proved actual logarithmic derivative
identities and their actual normalization at the origin. Thus the paper's
classical sigma object and the theta realization are identified, rather than
being interchanged by a convention.
-/

namespace TwoAxisHelicoid
open Complex Set Filter
open scoped Topology
attribute [local irreducible] thetaSigma thetaZeta

private theorem normalized_sigma_unique {t : ℝ} (ht : 0<t) (f : ℂ → ℂ)
    (hfa : Differentiable ℂ f) (hf0 : f 0=0) (hfd : HasDerivAt f 1 0)
    (hfeq : ∀ z∉(rhombicPeriodPair t ht).lattice,
      HasDerivAt f (thetaZeta t z*f z) z) : f=thetaSigma t := by
  let L := rhombicPeriodPair t ht
  let Q : ℂ → ℂ := fun z => f z/thetaSigma t z
  have h1 : (1:ℂ)∉L.lattice := by
    simpa only [Complex.ofReal_one] using real_not_mem_rhombic_lattice_of_pos ht
      (by norm_num : (0:ℝ)<1) (by norm_num : (1:ℝ)<2)
  have hd (z : ℂ) (hz : z∉L.lattice) : HasDerivAt Q 0 z := by
    have hn := mt (thetaSigma_zero_iff_lattice_of_pos ht ht z).mp hz
    have h := (hfeq z hz).div (thetaSigma_hasDerivAt_zeta_of_pos ht ht hz) hn
    convert h using 1
    ring
  have hconstant (z : ℂ) (hz : z∉L.lattice) : Q z=Q 1 :=
    L.isClosed_lattice.isOpen_compl.is_const_of_deriv_eq_zero
      (rhombic_punctured_plane_isConnected ht).2
      (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hd w hw).deriv) hz h1
  have hfSlope : Tendsto (fun z : ℂ => z⁻¹*f z) (𝓝[≠] 0) (𝓝 1) := by
    simpa only [zero_add,hf0,sub_zero,smul_eq_mul] using! hfd.tendsto_slope_zero
  have hsSlope : Tendsto (fun z : ℂ => z⁻¹*thetaSigma t z) (𝓝[≠] 0) (𝓝 1) := by
    simpa only [zero_add,thetaSigma_zero,sub_zero,smul_eq_mul] using!
      (thetaSigma_hasDerivAt_zero_of_pos ht).tendsto_slope_zero
  have hlimit : Tendsto Q (𝓝[≠] (0:ℂ)) (𝓝 1) := by
    have hh := hfSlope.div hsSlope (one_ne_zero : (1:ℂ)≠0)
    simp only [div_self (one_ne_zero : (1:ℂ)≠0)] at hh
    apply hh.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact mul_div_mul_left (f z) (thetaSigma t z) (inv_ne_zero hz)
  have near : ∀ᶠ z in 𝓝[≠] (0:ℂ), z∉L.lattice := by
    filter_upwards [nhdsWithin_le_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0),
      self_mem_nhdsWithin] with z hz hn
    exact fun h => hz ⟨h,hn⟩
  have hconstLimit : Tendsto Q (𝓝[≠] (0:ℂ)) (𝓝 (Q 1)) :=
    tendsto_const_nhds.congr' (near.mono fun z hz => (hconstant z hz).symm)
  have hC : Q 1=1 := tendsto_nhds_unique hconstLimit hlimit
  have hreg (z : ℂ) (hz : z∉L.lattice) : f z=thetaSigma t z := by
    have hh := (hconstant z hz).trans hC
    exact (div_eq_one_iff_eq (mt (thetaSigma_zero_iff_lattice_of_pos ht ht z).mp hz)).mp hh
  have hfA : AnalyticOnNhd ℂ f univ := fun z _ => hfa.analyticAt z
  have hsA : AnalyticOnNhd ℂ (thetaSigma t) univ := fun z _ => thetaSigma_analyticAt ht z
  have he := hfA.eqOn_of_preconnected_of_eventuallyEq hsA isPreconnected_univ (mem_univ (1:ℂ))
    (Filter.Eventually.mono (L.isClosed_lattice.isOpen_compl.mem_nhds h1) fun z hz => hreg z hz)
  exact funext (fun z => he (mem_univ z))

/-- Equality of the actual entire product and the theta-realized sigma at
every complex point, including all lattice zeros. -/
theorem classicalSigmaProduct_eq_thetaSigma {t : ℝ} (ht : 0<t) :
    classicalSigmaProduct (rhombicPeriodPair t ht)=thetaSigma t := by
  apply normalized_sigma_unique ht _ (classicalSigmaProduct_differentiable _)
    (classicalSigmaProduct_zero _) (classicalSigmaProduct_hasDerivAt_zero _)
  intro z hz
  simpa only [classicalZetaSeries_eq_thetaZeta ht hz] using
    classicalSigmaProduct_hasDerivAt_zeta (rhombicPeriodPair t ht) hz

/-- The displayed product excludes the origin exactly as in DLMF 23.2.6. -/
theorem classicalSigmaProduct_literal (L : PeriodPair) (z : ℂ) :
    classicalSigmaProduct L z = z*∏' w : {w : L.lattice // (w:ℂ)≠0},
      (1-z/(w:ℂ))*Complex.exp (z/(w:ℂ)+z^2/(2*(w:ℂ)^2)) := by
  have hs : Function.mulSupport (fun w : L.lattice => classicalSigmaFactor w z) ⊆
      {w : L.lattice | (w:ℂ)≠0} := by
    intro w hw hzero
    apply hw
    change classicalSigmaFactor (w:ℂ) z=1
    rw [hzero,classicalSigmaFactor_zero]
  rw [classicalSigmaProduct,← tprod_subtype_eq_of_mulSupport_subset hs]
  congr 1
  apply tprod_congr
  intro w
  unfold classicalSigmaFactor sigmaCanonicalFactor
  congr 2
  ring

/-- The sigma product as literally printed in the classical definition is
identical to the formalized function, with no unstated normalization constant. -/
theorem paper_sigma_DLMF_product {t : ℝ} (ht : 0<t) (z : ℂ) :
    thetaSigma t z = z*∏' w : {w : (rhombicPeriodPair t ht).lattice // (w:ℂ)≠0},
      (1-z/(w:ℂ))*Complex.exp (z/(w:ℂ)+z^2/(2*(w:ℂ)^2)) := by
  rw [← classicalSigmaProduct_eq_thetaSigma ht]
  exact classicalSigmaProduct_literal _ z

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.classicalSigmaProduct_eq_thetaSigma
#print axioms TwoAxisHelicoid.paper_sigma_DLMF_product
