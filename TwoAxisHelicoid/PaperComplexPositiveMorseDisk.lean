import TwoAxisHelicoid.PaperPositiveHessianMorseDisk
import TwoAxisHelicoid.CenteredGraphContactHessian
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology
open scoped Topology ContDiff

/-- A smooth actual chart for a strictly positive critical point on the
complex coordinate plane, centered at the given point. -/
theorem complex_positive_critical_point_has_smooth_disk {f:ℂ→ℝ} {x:ℂ}
    (sm:∀ᶠ z in 𝓝 x,ContDiffAt ℝ ∞ f z) (critical:fderiv ℝ f x=0)
    (pos:∀ v:ℂ,v≠0 → 0<fderiv ℝ (fderiv ℝ f) x v v) :
    ∃ e:OpenPartialHomeomorph ℂ (ℝ×ℝ),x∈e.source ∧ e x=0 ∧
      (∀ᶠ z in 𝓝 x,ContDiffAt ℝ ∞ e z) ∧
      (∀ᶠ z in 𝓝 (0:ℝ×ℝ),ContDiffAt ℝ ∞ e.symm z) ∧
      ∀ᶠ z in 𝓝 x,f z=f x+(e z).1^2+(e z).2^2 := by
  let E:=Complex.equivRealProdCLM.symm
  let T:=E.toHomeomorph.trans (Homeomorph.addRight x)
  let A:=fun u:ℝ×ℝ=>x+E u
  let F:=f ∘ A
  have zero:A 0=x:=by simp [A]
  have da(u:ℝ×ℝ):HasFDerivAt A E.toContinuousLinearMap u:=E.hasFDerivAt.const_add x
  have sa:ContDiff ℝ ∞ A:=contDiff_const.add E.contDiff
  have toX:Tendsto A (𝓝 0) (𝓝 x):=zero ▸ (da 0).continuousAt.tendsto
  have sf:∀ᶠ z in 𝓝 (0:ℝ×ℝ),ContDiffAt ℝ ∞ F z:=(toX.eventually sm).mono (fun z hz=>hz.comp z sa.contDiffAt)
  have ds: fderiv ℝ F=ᶠ[𝓝 (0:ℝ×ℝ)] fun z=>(fderiv ℝ f (A z)).comp E.toContinuousLinearMap:=by
    filter_upwards [toX.eventually sm] with z hz
    exact ((hz.differentiableAt (by simp)).hasFDerivAt.comp z (da z)).fderiv
  have crit:fderiv ℝ F 0=0:=by
    rw [ds.self_of_nhds]
    change (fderiv ℝ f (A 0)).comp E.toContinuousLinearMap=0
    rw [zero,critical];rfl
  have df:DifferentiableAt ℝ (fderiv ℝ f) (A 0):=by
    rw [zero];exact (sm.self_of_nhds.fderiv_right (m:=1) (by simp)).differentiableAt one_ne_zero
  have dd:=(df.hasFDerivAt.comp 0 (da 0)).clm_comp (hasFDerivAt_const E.toContinuousLinearMap (0:ℝ×ℝ))
  have hess(v:ℝ×ℝ):fderiv ℝ (fderiv ℝ F) 0 v v=fderiv ℝ (fderiv ℝ f) x (E v) (E v):=by
    rw [ds.fderiv_eq (𝕜:=ℝ)]
    change fderiv ℝ (fun y=>((fderiv ℝ f ∘ A) y).comp E.toContinuousLinearMap) 0 v v=_
    rw [dd.fderiv]
    rw [ContinuousLinearMap.comp_zero,zero_add,zero]
    rfl
  obtain ⟨d,src,cent,sd,bd,form⟩:=positive_hessian_has_smooth_disk_coordinates_at_origin sf crit
    (fun v ne=>by rw [hess];exact pos (E v) (E.map_ne_zero_iff.mpr ne))
  let e:=T.symm.toOpenPartialHomeomorph.trans d
  have eqT(u:ℝ×ℝ):T u=A u:=add_comm _ _
  have T0:T 0=x:=(eqT 0).trans zero
  have ix:T.symm x=0:=T.injective ((T.apply_symm_apply x).trans T0.symm)
  have si:ContDiff ℝ ∞ T.symm:=E.symm.contDiff.comp (contDiff_id.sub contDiff_const)
  have st:ContDiff ℝ ∞ T:=E.contDiff.add contDiff_const
  have near:Tendsto T.symm (𝓝 x) (𝓝 0):=ix ▸ (T.symm.continuous.continuousAt (x:=x)).tendsto
  have srcQ:x∈e.source:=⟨mem_univ _,by change T.symm x∈d.source;simpa only [ix] using src⟩
  refine ⟨e,srcQ,by change d (T.symm x)=0;rw [ix,cent],?_,?_,?_⟩
  · filter_upwards [near.eventually sd] with z hz
    exact hz.comp z si.contDiffAt
  · filter_upwards [bd] with z hz
    exact st.contDiffAt.comp z hz
  · filter_upwards [near.eventually form] with z hz
    change f (A (T.symm z))=f (A 0)+_+_ at hz
    rw [←eqT,T.apply_symm_apply,zero] at hz
    exact hz
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.complex_positive_critical_point_has_smooth_disk
