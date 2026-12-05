import TwoAxisHelicoid.PaperNonminimumAnalyticCriticalValueIsTransversallyIsolated
import TwoAxisHelicoid.AnalyticPlaneLaplacian
import Mathlib.Analysis.Complex.Basic
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Complex

/-- The square-radius contact test is invariant under either choice of
positive transverse coordinate in a complex chart. Nonminimal contact
precludes nearby local minima on the same level. -/
theorem analytic_planar_nonminimum_excludes_nearby_same_level_local_minima
    {f:ℂ→ℝ}{p:ℂ}(an:AnalyticAt ℝ f p)(notmin:¬IsLocalMin f p)
    (positive:0<planePartial 1 (planePartial 1 f) p ∨ 0<planePartial I (planePartial I f) p):
    ∀ᶠ z in 𝓝 p,f z=f p→IsLocalMin f z→z=p:=by
  obtain ⟨L,hess⟩:∃L:(ℝ×ℝ)≃L[ℝ]ℂ,0<planePartial (L (0,1)) (planePartial (L (0,1)) f) p:=by
    rcases positive with one|imag
    · let S:=ContinuousLinearEquiv.prodComm ℝ ℝ ℝ
      let L:=S.trans Complex.equivRealProdCLM.symm
      have eq:L (0,1)=1:=by change Complex.equivRealProdCLM.symm (1,0)=1;rw [Complex.equivRealProdCLM_symm_apply];norm_num
      exact ⟨L,eq ▸ one⟩
    · have eq:Complex.equivRealProdCLM.symm (0,1)=I:=by rw [Complex.equivRealProdCLM_symm_apply];norm_num
      exact ⟨Complex.equivRealProdCLM.symm,eq ▸ imag⟩
  let F:=f ∘ L
  let v:=L ((0,1):ℝ×ℝ)
  let g:=planePartial v f
  let t:=L.symm p
  have lt0:L t=p:=L.apply_symm_apply p
  have af:AnalyticAt ℝ F t:=AnalyticAt.comp (f:=fun w=>L w) (lt0.symm ▸ an) (L.analyticAt _)
  have ag:AnalyticAt ℝ g p:=planePartial_analyticAt an v
  have trans:∀ᶠ w in 𝓝 t,fderiv ℝ F w (0,1)=g (L w):=by
    have cv:Tendsto (fun w=>L w) (𝓝 t) (𝓝 p):=lt0 ▸ L.continuous.continuousAt.tendsto
    filter_upwards [cv.eventually an.eventually_analyticAt] with w ok
    exact DFunLike.congr_fun ((ok.differentiableAt.hasFDerivAt.comp w L.hasFDerivAt).fderiv) (0,1)
  have pos:0<fderiv ℝ (fun w=>fderiv ℝ F w (0,1)) t (0,1):=by
    have germ:(fun w=>fderiv ℝ F w (0,1))=ᶠ[𝓝 t] (g ∘ L):=trans
    rw [germ.fderiv_eq]
    have atg:AnalyticAt ℝ g (L t):=lt0.symm ▸ ag
    rw [(atg.differentiableAt.hasFDerivAt.comp t L.hasFDerivAt).fderiv]
    change 0<fderiv ℝ g (L t) v
    rwa [lt0]
  have no:¬IsLocalMin F t:=by
    intro mm
    apply notmin
    filter_upwards [L.symm.continuous.continuousAt.eventually mm] with z hz
    simpa only [F,comp_apply,lt0,L.apply_symm_apply] using hz
  have reduced:∀ᶠ w in 𝓝 t,F w=F t→IsLocalMin F w→w=t:=by
    by_cases dz:fderiv ℝ F t (0,1)=0
    · filter_upwards [nonminimum_analytic_critical_level_is_transversally_isolated af dz pos no] with w ok same minimum
      exact ok same (by rw [minimum.fderiv_eq_zero];rfl)
    · let ev:=ContinuousLinearMap.apply ℝ ℝ ((0,1):ℝ×ℝ)
      have continuous:ContinuousAt (fun w=>fderiv ℝ F w (0,1)) t:=(ev.continuous.continuousAt.comp af.fderiv.continuousAt)
      filter_upwards [continuous.eventually_ne dz] with w non _ minimum
      exact (non (by rw [minimum.fderiv_eq_zero];rfl)).elim
  filter_upwards [L.symm.continuous.continuousAt.eventually reduced] with z near
  intro same minimum
  have nearbyMin:IsLocalMin F (L.symm z):=by
    have cv:Tendsto (fun w=>L w) (𝓝 (L.symm z)) (𝓝 z):=by simpa only [L.apply_symm_apply] using (L.continuous.continuousAt (x:=L.symm z)).tendsto
    filter_upwards [cv.eventually minimum] with w hw
    simpa only [F,comp_apply,L.apply_symm_apply] using hw
  apply L.symm.injective
  exact near (by simpa only [F,comp_apply,lt0,L.apply_symm_apply] using same) nearbyMin
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.analytic_planar_nonminimum_excludes_nearby_same_level_local_minima

