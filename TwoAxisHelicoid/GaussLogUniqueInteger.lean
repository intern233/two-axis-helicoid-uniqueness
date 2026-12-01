import TwoAxisHelicoid.NullGaussDivisor
import TwoAxisHelicoid.EvenMeromorphicDoublePole
import Mathlib.Analysis.Calculus.LogDeriv

/-! Full logarithmic differential and its UNIQUE integer, for a genuine
Gauss map with the specified divisor and a measured end pole. -/
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter
open scoped Topology
set_option maxHeartbeats 2400000

theorem GaussZeroPoleData.log_even {t a : ℝ} {ht : 0<t} {g : ℂ → ℂ}
    (data : GaussZeroPoleData t a ht g) {z : ℂ}
    (hz : z∉gaussLogPoleSet (rhombicPeriodPair t ht) a) : logDeriv g (-z)=logDeriv g z := by
  have hn:=gaussLogPoleSet_neg ht hz
  have eq : (fun w=>g (-w)*g w) =ᶠ[𝓝 z] fun _=>(-1:ℂ) :=
    Filter.mem_of_superset ((gaussLogPoleSet_isClosed _ _).isOpen_compl.mem_nhds hz) (fun w hw=>data.neg_product w hw)
  have hd:=((((data.analytic (-z) hn).differentiableAt.hasDerivAt).comp z (hasDerivAt_id z).neg).mul
    (data.analytic z hz).differentiableAt.hasDerivAt).congr_of_eventuallyEq eq.symm
  have e:=hd.unique (hasDerivAt_const z (-1:ℂ))
  dsimp only [Function.comp_def] at e
  change deriv g (-z)/g (-z)=deriv g z/g z
  field_simp [data.nonzero z hz,data.nonzero (-z) hn]
  linear_combination -e

theorem gauss_log_integer_formula_unique {t a : ℝ} (ht : 0<t) (ha : a∈Ioo (0:ℝ) 1)
    {m n : ℤ}
    (eq : ∀ z∉gaussLogPoleSet (rhombicPeriodPair t ht) a,
      thetaGaussLogDerivative t a ht m z=thetaGaussLogDerivative t a ht n z) : m=n := by
  have x : a/4∈Ioo (0:ℝ) a:=⟨by linarith [ha.1],by linarith [ha.1]⟩
  have y : a/2∈Ioo (0:ℝ) a:=⟨by linarith [ha.1],by linarith [ha.1]⟩
  have e₁:=eq ((a/4:ℝ):ℂ) (real_below_a_not_mem_gaussLogPoleSet ht ha x)
  have e₂:=eq ((a/2:ℝ):ℂ) (real_below_a_not_mem_gaussLogPoleSet ht ha y)
  have wp:=rhombic_weierstrassP_strictAnti_of_pos ht ht
    (show a/4∈Ioo (0:ℝ) 1 from ⟨x.1,by linarith [ha.2,x.2]⟩)
    (show a/2∈Ioo (0:ℝ) 1 from ⟨y.1,by linarith [ha.2,y.2]⟩) (by linarith [ha.1] : a/4<a/2)
  have ne : (rhombicPeriodPair t ht).weierstrassP ((a/4:ℝ):ℂ)-
      (rhombicPeriodPair t ht).weierstrassP ((a/2:ℝ):ℂ)≠0 := by
    intro h
    exact (ne_of_gt wp) (congrArg Complex.re (sub_eq_zero.mp h))
  have prod : ((m:ℂ)-n)*((rhombicPeriodPair t ht).weierstrassP ((a/4:ℝ):ℂ)-
      (rhombicPeriodPair t ht).weierstrassP ((a/2:ℝ):ℂ))=0 := by
    unfold thetaGaussLogDerivative at e₁ e₂
    linear_combination (e₁-e₂)/2
  exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_right ne)

def GaussIntegerLogFormula {t a : ℝ} (ht : 0<t) (g : ℂ → ℂ) (m : ℤ) : Prop :=
  (∀ z∉gaussLogPoleSet (rhombicPeriodPair t ht) a,logDeriv g z=thetaGaussLogDerivative t a ht m z) ∧
  ∃ C : ℂ,C≠0 ∧ ∀ z∉gaussLogPoleSet (rhombicPeriodPair t ht) a,g z= -I*C*thetaGauss t a m z

theorem GaussZeroPoleData.unique_integer_log_formula {t a : ℝ} (ht : 0<t) (ha : a∈Ioo (0:ℝ) 1)
    {g : ℂ → ℂ} (data : GaussZeroPoleData t a ht g)
    (order : meromorphicOrderAt (logDeriv g) 0=(-2:ℤ)) :
    ∃! m : ℤ,GaussIntegerLogFormula (a:=a) ht g m := by
  have mer : MeromorphicAt (logDeriv g) 0:=meromorphicAt_of_meromorphicOrderAt_ne_zero (by rw [order];norm_num)
  have even : ∀ᶠ z in 𝓝[≠] (0:ℂ),logDeriv g (-z)=logDeriv g z := by
    filter_upwards [latticePoleSet_punctured_avoids (rhombicPeriodPair t ht)
      (show ({0,(a:ℂ),-(a:ℂ)}:Set ℂ).Finite by simp) 0] with z hz
    exact data.log_even hz
  obtain ⟨κ,r,_,ar,polar⟩ := even_meromorphic_double_pole_principal_part mer order even
  obtain ⟨m,_,cases⟩ := data.integer_classification ht ha ar polar
  have log (z : ℂ) (hz : z∉gaussLogPoleSet (rhombicPeriodPair t ht) a) :
      logDeriv g z=thetaGaussLogDerivative t a ht m z := by
    have info:=(not_mem_gaussLogPoleSet _ _ _).mp hz
    have nhds:=(gaussLogPoleSet_isClosed (rhombicPeriodPair t ht) a).isOpen_compl.mem_nhds hz
    rcases cases with same | same
    · have loc : g =ᶠ[𝓝 z] thetaGauss t a m:=Filter.mem_of_superset nhds (fun w hw=>same w hw)
      rw [(logDeriv_congr_nhds loc).self_of_nhds]
      exact thetaGauss_log_derivative ht a m info.1 info.2.1 info.2.2
    · have loc : g =ᶠ[𝓝 z] fun w=> -thetaGauss t a m w:=Filter.mem_of_superset nhds (fun w hw=>same w hw)
      rw [(logDeriv_congr_nhds loc).self_of_nhds,logDeriv_neg]
      exact thetaGauss_log_derivative ht a m info.1 info.2.1 info.2.2
  refine ⟨m,⟨log,?_⟩,?_⟩
  · rcases cases with same | same
    · refine ⟨I,I_ne_zero,?_⟩
      intro z hz
      rw [same z hz]
      simp
    · refine ⟨-I,neg_ne_zero.mpr I_ne_zero,?_⟩
      intro z hz
      rw [same z hz]
      simp
  · intro n hn
    exact gauss_log_integer_formula_unique ht ha (fun z hz=>(hn.1 z hz).symm.trans (log z hz))

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.GaussZeroPoleData.log_even
#print axioms TwoAxisHelicoid.gauss_log_integer_formula_unique
#print axioms TwoAxisHelicoid.GaussZeroPoleData.unique_integer_log_formula
