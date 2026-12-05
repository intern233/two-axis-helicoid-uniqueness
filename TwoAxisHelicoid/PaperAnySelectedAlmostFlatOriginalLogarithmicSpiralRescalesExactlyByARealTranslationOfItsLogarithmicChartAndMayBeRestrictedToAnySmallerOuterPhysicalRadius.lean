import TwoAxisHelicoid.LogarithmicGraphRegularity
import TwoAxisHelicoid.MinimalSurfaceReparametrization
import TwoAxisHelicoid.CurvatureScaleDilation
import TwoAxisHelicoid.AlmostFlatSubsectorStrip
noncomputable section
namespace TwoAxisHelicoid
open Set Function Filter Metric Topology Complex Matrix
open scoped Topology ContDiff
theorem positive_dilation_of_a_selected_true_logarithmic_spiral_is_the_real_translation_of_its_material_chart_with_the_same_slope_bound_and_inverse_dilated_curvature_on_every_smaller_outer_radius
    {M:Type*}[TopologicalSpace M]{X:M→Fin 3→ℝ}{κ:M→ℝ}{T:(Fin 3→ℝ)≃L[ℝ](Fin 3→ℝ)}
    {Ψ:ℂ→M}{u:ℂ→ℝ}{r L α σ:ℝ}{N:ℕ}(G:AlmostFlatMultigraph X κ T Ψ u r L α N σ)
    {c R:ℝ}(cp:0<c)(rp:0<r)(Lp:0<L)(Rp:0<R)(lim:R≤c*L):
    let ψ:=fun z:ℂ=>z-(Real.log c:ℂ)
    let f:=fun z:ℂ=>c*u (ψ z)
    (∀z∈almostFlatLogRegion (c*r) R α N,ψ z∈almostFlatLogRegion r L α N) ∧
      AlmostFlatMultigraph (fun p=>c • X p) (fun p=>κ p/c) T (Ψ ∘ ψ) f (c*r) R α N σ:=by
  intro ψ f
  have shift(z:ℂ):HasFDerivAt ψ (ContinuousLinearMap.id ℝ ℂ) z:=(hasFDerivAt_id z).sub_const _
  have log:Real.log R≤Real.log c+Real.log L:=by rw [←Real.log_mul cp.ne' Lp.ne'];exact Real.log_le_log Rp lim
  have valid(z:ℂ)(hz:z∈almostFlatLogRegion (c*r) R α N):ψ z∈almostFlatLogRegion r L α N:=by
    obtain ⟨lo,hi,a,b⟩:=hz
    rw [Real.log_mul cp.ne' rp.ne'] at lo
    change Real.log r<z.re-Real.log c ∧ z.re-Real.log c<Real.log L ∧ α<z.im-0 ∧ z.im-0<α+2*Real.pi*(N:ℝ)
    exact ⟨by linarith only [lo],by linarith only [hi,log],by simpa only [sub_zero] using a,by simpa only [sub_zero] using b⟩
  have ez(z:ℂ):Complex.exp z=(c:ℂ)*Complex.exp (ψ z):=by
    calc Complex.exp z=Complex.exp ((Real.log c:ℂ)+ψ z):=by congr 1;dsimp only [ψ];abel
         _=(c:ℂ)*Complex.exp (ψ z):=by rw [Complex.exp_add,←Complex.ofReal_exp,Real.exp_log cp]
  have graph:logarithmicGraph f=fun z=>c • logarithmicGraph u (ψ z):=by
    funext z j
    fin_cases j <;> simp [logarithmicGraph,f,ez z,Complex.mul_re,Complex.mul_im]
  refine ⟨valid,G.orthogonal,G.continuous.comp ((continuous_id.sub continuous_const).continuousOn) valid,?_,?_,?_,?_,?_⟩
  · intro z hz
    rw [map_smul,Function.comp_apply,G.graph _ (valid z hz),graph]
  · intro z hz
    exact contDiffAt_const.mul ((G.smooth _ (valid z hz)).comp z (contDiffAt_id.sub contDiffAt_const))
  · intro z hz
    have smooth:ContDiffAt ℝ 2 (logarithmicGraph u) (ψ z):=(logarithmicGraph_contDiffAt (G.smooth _ (valid z hz))).of_le (by simp)
    have hm:=minimal_surface_reparametrization smooth (contDiffAt_id.sub contDiffAt_const) (G.minimal _ (valid z hz))
    have scaled:=coordinate_minimal_dilation_translation cp.ne' 0 hm
    rw [graph]
    simpa only [sub_zero,Function.comp_apply] using scaled
  · intro z hz
    have d:=((G.smooth _ (valid z hz)).differentiableAt (by simp)).hasFDerivAt.comp z (shift z)
    have df:HasFDerivAt f (c • fderiv ℝ u (ψ z)) z:=by
      change HasFDerivAt (c • (u ∘ ψ)) (c • fderiv ℝ u (ψ z)) z
      simpa only [ContinuousLinearMap.comp_id] using d.const_smul c
    rw [df.fderiv]
    simp only [_root_.smul_apply,smul_eq_mul,mul_pow,←mul_add]
    have ex:Real.exp (2*z.re)=c^2*Real.exp (2*(ψ z).re):=by
      rw [show 2*z.re=(Real.log c+Real.log c)+2*(ψ z).re by change 2*z.re=(Real.log c+Real.log c)+2*(z.re-Real.log c);ring,Real.exp_add,Real.exp_add,Real.exp_log cp,pow_two]
    rw [ex]
    have b:=mul_le_mul_of_nonneg_left (G.gradient _ (valid z hz)) (sq_nonneg c)
    linarith only [b]
  · intro z hz
    have ex:Real.exp z.re=c*Real.exp (ψ z).re:=by rw [show z.re=Real.log c+(ψ z).re by change z.re=Real.log c+(z.re-Real.log c);ring,Real.exp_add,Real.exp_log cp]
    rw [ex]
    convert G.curvature (ψ z) (valid z hz) using 1
    dsimp only [Function.comp_apply]
    field_simp
end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.positive_dilation_of_a_selected_true_logarithmic_spiral_is_the_real_translation_of_its_material_chart_with_the_same_slope_bound_and_inverse_dilated_curvature_on_every_smaller_outer_radius
