import TwoAxisHelicoid.PaperAnalyticConvexTransverseCriticalLociHaveLocallyOneValue
import TwoAxisHelicoid.PaperSameLevelLocalMinimaCannotAccumulateAtANonminimum
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Complex

/-- Critical values are locally constant on the entire critical set. A
nonminimum critical point is isolated among all critical points, including
ones with a different value. -/
theorem planar_transverse_analytic_critical_values_and_nonminimum_isolation
    {f:ℂ→ℝ}{p:ℂ}(an:AnalyticAt ℝ f p)
    (positive:0<planePartial 1 (planePartial 1 f) p ∨ 0<planePartial I (planePartial I f) p):
    ∀ᶠ z in 𝓝 p,fderiv ℝ f z=0→f z=f p ∧ (z=p ∨ IsLocalMin f z) ∧ (¬IsLocalMin f p→z=p):=by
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
  have reduced:=positive_transverse_analytic_critical_points_have_one_local_value af pos
  have extra:∀ᶠ z in 𝓝 p,¬IsLocalMin f p→f z=f p→IsLocalMin f z→z=p:=by
    by_cases min:IsLocalMin f p
    · exact .of_forall fun z no=>False.elim (no min)
    · exact (analytic_planar_nonminimum_excludes_nearby_same_level_local_minima an min positive).mono fun z h _=>h
  filter_upwards [L.symm.continuous.continuousAt.eventually reduced,an.eventually_analyticAt,extra] with z near az isolate dz
  have z0:L (L.symm z)=z:=L.apply_symm_apply z
  have diff:fderiv ℝ F (L.symm z)=0:=by
    rw [show fderiv ℝ F (L.symm z)=(fderiv ℝ f (L (L.symm z))).comp (L: (ℝ×ℝ)→L[ℝ]ℂ) from
      (((z0.symm ▸ az).differentiableAt.hasFDerivAt.comp (L.symm z) L.hasFDerivAt).fderiv),z0,dz]
    rfl
  obtain ⟨same,or⟩:=near diff
  have val:f z=f p:=by simpa only [F,comp_apply,z0,lt0] using same
  rcases or with eq|min
  · have zp:z=p:=L.symm.injective eq
    exact ⟨val,Or.inl zp,fun _=>zp⟩
  · have mz:IsLocalMin f z:=by
      filter_upwards [L.symm.continuous.continuousAt.eventually min] with v hv
      simpa only [F,comp_apply,L.apply_symm_apply] using hv
    exact ⟨val,Or.inr mz,fun no=>isolate no val mz⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.planar_transverse_analytic_critical_values_and_nonminimum_isolation
