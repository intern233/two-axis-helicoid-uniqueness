import TwoAxisHelicoid.PaperExactTangentProjectionAndInverseRadiusDifferenceBoundsForThePhysicalTwoPoleWeightOnAGenuineOrthonormalMinimalTangentPlane
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Topology Metric InnerProductSpace Laplacian
open scoped Topology ContDiff RealInnerProductSpace

/-- Exact Laplacian in any orthonormalization of the real derivatives. -/
theorem log_pole_laplacian_eq_two_times_tangent_projection_defect
    {Z:ℂ→E3}{z:ℂ}(hm:HarmonicAt Z z)(p:E3)(off:Z z≠p)
    {a b:E3}{k:ℝ}(au:‖a‖=1)(bu:‖b‖=1)(orth:⟪a,b⟫=0)
    (da:fderiv ℝ Z z 1=k • a)(db:fderiv ℝ Z z I=k • b):
    let v:=Z z-p
    (Δ (fun w=>Real.log ‖Z w-p‖)) z=2*k^2*(‖v-twoFaceTangentPart a b v‖/‖v‖^2)^2:=by
  intro v
  let V:=fun w=>Z w-p
  have hv:HarmonicAt V z:=hm.sub (harmonicAt_const p)
  have eqV:fderiv ℝ V z=fderiv ℝ Z z:=fderiv_sub_const p
  have ca:AnalyticAt ℝ (surfaceCartesianEquiv ∘ V) z:=analyticAt_pi_iff.mpr fun i=>
    _root_.HarmonicAt.analyticAt ((hv.comp_CLM surfaceCartesianEquiv.toContinuousLinearMap).comp_CLM (ContinuousLinearMap.proj i))
  have av:AnalyticAt ℝ V z:=by
    have h:AnalyticAt ℝ (surfaceCartesianEquiv.symm ∘ (surfaceCartesianEquiv ∘ V)) z:=
      (surfaceCartesianEquiv.symm.toContinuousLinearMap.analyticAt _).comp ca
    exact h.congr (Filter.Eventually.of_forall (fun w=>surfaceCartesianEquiv.symm_apply_apply _))
  let S:=fun w=>⟪V w,V w⟫
  have as:AnalyticAt ℝ S z:=((innerSL ℝ).analyticAt_bilinear (V z,V z)).comp₂ av av
  have pos:0<S z:=by change 0<⟪v,v⟫;rw [real_inner_self_eq_norm_sq];exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr off))
  have dd (e:ℂ):fderiv ℝ S z e=2*⟪v,fderiv ℝ Z z e⟫:=by
    change planePartial e (fun w=>(innerSL ℝ) (V w) (V w)) z=_
    rw [planePartial_bilinear _ av.differentiableAt av.differentiableAt]
    change ⟪v,fderiv ℝ V z e⟫+⟪fderiv ℝ V z e,v⟫=_
    rw [eqV,real_inner_comm v (fderiv ℝ Z z e)]
    ring
  have zero:(Δ V) z=0:=hv.2.self_of_nhds
  have lap:(Δ S) z=4*k^2:=by
    rw [show S=(fun w=>(innerSL ℝ) (V w) (V w)) from rfl,laplacian_bilinear_plane _ av av,zero]
    change ⟪V z,0⟫+⟪(0:E3),V z⟫+(⟪fderiv ℝ V z 1,fderiv ℝ V z 1⟫+⟪fderiv ℝ V z I,fderiv ℝ V z I⟫)+(⟪fderiv ℝ V z 1,fderiv ℝ V z 1⟫+⟪fderiv ℝ V z I,fderiv ℝ V z I⟫)=_
    rw [inner_zero_right,inner_zero_left,eqV,da,db]
    simp only [real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,au,bu,mul_one,sq_abs]
    ring
  have eq:(fun w=>Real.log ‖Z w-p‖)=(1/2:ℝ) • (fun w=>Real.log (S w)):=by
    funext w
    change Real.log ‖Z w-p‖=(1/2:ℝ)*Real.log ⟪V w,V w⟫
    rw [real_inner_self_eq_norm_sq,Real.log_pow];dsimp only [V];ring
  rw [eq,laplacian_smul (1/2:ℝ) (as.contDiffAt.log pos.ne'),smul_eq_mul,
    DifferentialGeometry.Analysis.laplacian_log (as.contDiffAt (n:=2)) pos.ne',lap,dd,dd,da,db,
    real_inner_smul_right,real_inner_smul_right]
  have val:S z=‖v‖^2:=real_inner_self_eq_norm_sq _
  rw [val,div_pow,(twoFaceTangentPart_algebra au bu orth v v).2.2.1]
  have hn:‖v‖≠0:=norm_ne_zero_iff.mpr (sub_ne_zero.mpr off)
  field_simp
  ring
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.log_pole_laplacian_eq_two_times_tangent_projection_defect
