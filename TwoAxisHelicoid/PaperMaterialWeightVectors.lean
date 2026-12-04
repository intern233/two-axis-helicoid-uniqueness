import TwoAxisHelicoid.PaperGluedChartRankWeights
import TwoAxisHelicoid.PaperFiniteTranslatedWeights

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric

/-- The integer shifts in each chart are realized in a common finite
Euclidean space. Empty overlaps have shift zero and contribute no error. -/
theorem material_chart_amplitude_vectors {ι : Type*} [Fintype ι] {o : ℂ} {Ω : Set ℂ}
    (G : MaterialDiskRoutes ι o Ω) [DecidableEq G.Edge] (D : G.Edge→ℤ)
    (n : ℕ) (i : ι) :
    let w:=bufferedMaterialAmplitude n D
    ∃ T : Finset ℤ, ∃ a : EuclideanSpace ℝ T, ∃ v : ι→EuclideanSpace ℝ T,
      (∀ s:T,a s=w s) ∧ (∀ k (s:T),v k s=w (s+G.displacement D i k)) ∧
      (∀ s∉T,w s=0 ∧ ∀ k,w (s+G.displacement D i k)=0) ∧
      ‖a‖=1 ∧ ∀ k,‖v k-a‖≤Real.sqrt (2/((n:ℝ)+1)) := by
  intro w
  have est:=buffered_material_amplitude_estimates n D
  have nn : 0≤2/((n:ℝ)+1) := by positivity
  apply finite_translated_weight_vectors _ w (Real.sqrt_nonneg _) (buffered_material_finite_support n D) est.1
  intro k
  rw [Real.sq_sqrt nn]
  by_cases h:(G.disk i ∩ G.disk k).Nonempty
  · rw [G.displacement_eq D i k h]
    exact est.2 ⟨(i,k),h⟩
  · have off:G.displacement D i k=0:=by classical simp [MaterialDiskRoutes.displacement,h]
    simpa only [off,add_zero,sub_self,zero_pow (by decide : 2≠0),tsum_zero] using nn

/-- Differentiate the vector-valued cutoff interpolant itself. Both the
zeroth order and derivative bounds use the same finite material shifts. -/
theorem material_weight_vector_first_jet {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (χ : ι→ℂ→ℝ) (v : ι→E)
    (a:E) (δ:ℝ) {z:ℂ} (smooth:∀ k,DifferentiableAt ℝ (χ k) z)
    (unit:‖a‖=1) (near:∀ k,‖v k-a‖≤δ) (pos:∀ k,0≤χ k z)
    (one:∑ k,χ k z=1) (zero:∀ e:ℂ,∑ k,fderiv ℝ (χ k) z e=0) :
    let U:=fun x=>∑ k,χ k x • v k
    |‖U z‖-1|≤δ ∧ ∀ e:ℂ,‖fderiv ℝ U z e‖≤(∑ k,|fderiv ℝ (χ k) z e|)*δ := by
  intro U
  have derivative:=HasFDerivAt.fun_sum (u:=Finset.univ)
    (fun k _=> (smooth k).hasFDerivAt.smul_const (v k))
  have eq (e:ℂ) : fderiv ℝ U z e=∑ k,fderiv ℝ (χ k) z e • v k := by
    have T:=congrArg (fun L : ℂ→L[ℝ]E=>L e) derivative.fderiv
    simpa [U] using T
  have bound (e:ℂ):=sheet_amplitude_partition_bounds (fun k=>χ k z) (fun k=>fderiv ℝ (χ k) z e)
    v a δ unit pos one (zero e) (fun k _=>near k)
  exact ⟨(bound 0).1,fun e=>by rw [eq e];exact (bound e).2⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.material_chart_amplitude_vectors
#print axioms TwoAxisHelicoid.Paper.material_weight_vector_first_jet
