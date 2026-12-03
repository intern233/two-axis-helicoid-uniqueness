import TwoAxisHelicoid.TwoAxisLeafDoubleSheet

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex Manifold
open scoped Topology RealInnerProductSpace ContDiff Manifold

theorem scaled_original_surface_smooth_normal_chart (s:PaperSurface) {N:s.carrier→E3}
    (hN_perp:∀ p v,⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p) v), N p⟫=0)
    {t:ℝ} (tp:0<t) (p:s.carrier) :
    let e:=chartAt ℂ p
    let T:=fun q=>t • coordinateToEuclidean (s.position q)
    ContDiffAt ℝ ∞ (T ∘ e.symm) (e p) ∧ Injective (fderiv ℝ (T ∘ e.symm) (e p)) ∧ ∀ w,⟪fderiv ℝ (T ∘ e.symm) (e p) w,N p⟫=0 := by
  intro e T
  obtain ⟨sm,re⟩:=s.regular_charts p (e p) (e.map_source (mem_chart_source ℂ p))
  have b:=coordinateToEuclidean.contDiff.contDiffAt.comp (e p) sm
  have derived:fderiv ℝ (T ∘ e.symm) (e p)=t • (coordinateToEuclidean.comp (fderiv ℝ (s.position ∘ e.symm) (e p))):=
    (((coordinateToEuclidean.hasFDerivAt.comp _ (sm.differentiableAt (by simp)).hasFDerivAt).const_smul (t))).fderiv
  refine ⟨b.const_smul _,?_,?_⟩
  · rw [derived]
    exact (Homeomorph.smulOfNeZero (t) tp.ne').injective.comp (surfaceCartesianEquiv.symm.injective.comp re)
  · intro w
    rw [derived,smul_apply,real_inner_smul_left]
    exact mul_eq_zero_of_right _ (hN_perp p w)

end TwoAxisHelicoid.Paper
