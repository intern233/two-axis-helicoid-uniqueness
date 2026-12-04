import TwoAxisHelicoid.PaperFCSJacobiTestTransfer
import TwoAxisHelicoid.PlanarSmallEnergyCutoffs
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Complex MeasureTheory Topology Metric
open scoped Topology ContDiff

/-- Compactly supported smooth tests on the complex plane, equal to one on its unit disk, have arbitrarily small Dirichlet integral. -/
theorem exists_complex_smooth_cutoff_small_energy {ε:ℝ} (ep:0<ε):
  ∃ f:ℂ→ℝ,ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ (∀ z,‖z‖≤1→f z=1) ∧ (∫ z,planeGradientSq f z)<ε := by
  obtain ⟨v,sv,cv,_,one,low⟩:=exists_planar_smooth_cutoff_small_energy ep
  let e:=Complex.equivRealProdCLM
  let f:=v ∘ e
  refine ⟨f,sv.comp e.contDiff,cv.comp_homeomorph e.toHomeomorph,?_,?_⟩
  · intro z hz
    apply one (e z)
    change max ‖z.re‖ ‖z.im‖≤1
    exact max_le ((Complex.abs_re_le_norm z).trans hz) ((Complex.abs_im_le_norm z).trans hz)
  · let P:=fun p:ℝ×ℝ=>(fderiv ℝ v p (1,0))^2+(fderiv ℝ v p (0,1))^2
    have eq(z:ℂ):planeGradientSq f z=P (Complex.measurableEquivRealProd z):=by
      have der:fderiv ℝ f z=(fderiv ℝ v (e z)).comp e.toContinuousLinearMap:=
        ((sv.differentiable (by simp) (e z)).hasFDerivAt.comp z e.hasFDerivAt).fderiv
      simp only [planeGradientSq,planePartial,der,ContinuousLinearMap.comp_apply,P,Complex.measurableEquivRealProd_apply]
      rfl
    simp_rw [eq]
    rw [Complex.volume_preserving_equiv_real_prod.integral_comp' P]
    simpa only [planarQuadraticEnergy,zero_mul,sub_zero,P] using low

/-- Dilation of the argument leaves the planar Dirichlet integral unchanged. -/
theorem plane_dirichlet_integral_invariant_under_positive_dilation
    {f:ℂ→ℝ} (sf:ContDiff ℝ ∞ f) {t:ℝ} (tp:0<t):
    (∫ z,planeGradientSq (fun w:ℂ=>f (t • w)) z)=∫ z,planeGradientSq f z := by
  let T:ℂ→L[ℝ]ℂ:=t • ContinuousLinearMap.id ℝ ℂ
  have d(z:ℂ):fderiv ℝ (fun w:ℂ=>f (t • w)) z=(fderiv ℝ f (t • z)).comp T:=
    ((sf.differentiable (by simp) (T z)).hasFDerivAt.comp z T.hasFDerivAt).fderiv
  have e(z:ℂ):planeGradientSq (fun w:ℂ=>f (t • w)) z=t^2*planeGradientSq f (t • z):=by
    simp only [planeGradientSq,planePartial,d,ContinuousLinearMap.comp_apply,T,smul_apply,ContinuousLinearMap.id_apply,map_smul,smul_eq_mul]
    ring
  simp_rw [e]
  rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg volume (planeGradientSq f) t (hR:=tp.le),Complex.finrank_real_complex,smul_eq_mul]
  field_simp [tp.ne']

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.exists_complex_smooth_cutoff_small_energy
#print axioms TwoAxisHelicoid.Paper.plane_dirichlet_integral_invariant_under_positive_dilation
