import TwoAxisHelicoid.PaperMaterialGraphAngleDistortion
import TwoAxisHelicoid.PaperRawDirichletParameter
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Metric Function Filter Topology
open scoped Topology ContDiff Manifold RealInnerProductSpace
/-- The true end chart in a physical parameter with uniform metric
comparison has bounded planar distortion, independently of the homothety. -/
theorem actual_material_parameter_collar_coordinate (s:PaperSurface) {M:Set E3} (hs:s.image=M)
    (j:s.carrier≃ₜM) (jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    {N:E3→E3} (normal:IsGeometricUnitNormalField M N) {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (d:OpenPartialHomeomorph M ℂ) (hd:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    {U:Set ℂ} (op:IsOpen U) (f:ℂ→M) (fc:ContinuousOn f U) (inside:MapsTo f U d.source)
    {σ:ℝ} (sp:0<σ) (W:ℂ→E3) (posEq:∀z∈U,σ • (f z:E3)=W z)
    (sm:ContDiffOn ℝ ∞ W U) (speed:∀z∈U,∀v:ℂ,‖v‖≤‖fderiv ℝ W z v‖ ∧ ‖fderiv ℝ W z v‖≤2*‖v‖)
    (inj:InjOn f U):
    ∃e:OpenPartialHomeomorph ℂ ℂ,e.source=U ∧ (e:ℂ→ℂ)=d ∘ f ∧
      ∀z∈U,ContDiffAt ℝ ∞ e z ∧ ∀v:ℂ,‖fderiv ℝ e z v‖^2≤4*|(fderiv ℝ e z).det| *‖v‖^2:=by
  let X:ℂ→E3:=fun z=>(d.symm z:E3)
  let Y:ℂ→E3:=fun z=>σ • X z
  let G:ℂ→ℂ:=d ∘ f
  obtain ⟨_,_,_,sx,ix,cx,_⟩:=raw_dirichlet_parameter s hs j jp normal hS d hd
  have data(z:ℂ)(hz:z∈U):ContDiffAt ℝ ∞ G z ∧ Injective (fderiv ℝ G z) ∧
      ∀v:ℂ,‖fderiv ℝ G z v‖^2≤4*|(fderiv ℝ G z).det| *‖v‖^2:=by
    have gz:G z∈d.target:=d.map_source (inside hz)
    have dx:ContDiffAt ℝ ∞ X (G z):=sx.contDiffAt (d.open_target.mem_nhds gz)
    have dg:fderiv ℝ Y (G z)=σ • fderiv ℝ X (G z):=
      ((dx.differentiableAt (by simp)).hasFDerivAt.const_smul σ).fderiv
    have cont:ContinuousAt G z:=(d.continuousAt (inside hz)).comp (fc.continuousAt (op.mem_nhds hz))
    have sy:ContDiffAt ℝ ∞ Y (G z):=dx.const_smul σ
    have iy:Injective (fderiv ℝ Y (G z)):=by
      intro v w eq
      rw [dg] at eq
      exact ix (G z) gz ((smul_right_injective E3 sp.ne') eq)
    have same:Y ∘ G=ᶠ[𝓝 z] W:=by
      filter_upwards [op.mem_nhds hz] with w hw
      change σ • ((d.symm (d (f w))):E3)=_
      rw [d.left_inv (inside hw),posEq w hw]
    have sg:=contDiffAt_of_comp_immersion sy iy cont ((sm.contDiffAt (op.mem_nhds hz)).congr_of_eventuallyEq same)
    have orth:inner ℝ (fderiv ℝ Y (G z) 1) (fderiv ℝ Y (G z) I)=0:=by
      rw [dg,smul_apply,smul_apply,real_inner_smul_left,real_inner_smul_right]
      change σ*(σ*inner ℝ (fderiv ℝ X (G z) 1) (fderiv ℝ X (G z) I))=0
      rw [(cx (G z) gz).1,mul_zero,mul_zero]
    have equal:‖fderiv ℝ Y (G z) 1‖=‖fderiv ℝ Y (G z) I‖:=by
      rw [dg,smul_apply,smul_apply,norm_smul,norm_smul]
      exact congrArg _ (cx (G z) gz).2
    let L:=fderiv ℝ G z
    let kappa:=‖fderiv ℝ Y (G z) 1‖
    have kp:0<kappa:=norm_pos_iff.mpr (fun h=>one_ne_zero (iy (h.trans (map_zero _).symm)))
    have comp:(fderiv ℝ Y (G z)).comp L=fderiv ℝ W z:=(fderiv_comp z
      (sy.differentiableAt (by simp)) (sg.differentiableAt (by simp))).symm.trans same.fderiv_eq
    have bounds(v:ℂ):‖v‖≤kappa*‖L v‖ ∧ kappa*‖L v‖≤2*‖v‖:=by
      have w:=speed z hz v
      rw [←comp,ContinuousLinearMap.comp_apply,complex_linear_parameter_conformal_speed _ orth equal] at w
      exact w
    refine ⟨sg,(injective_iff_map_eq_zero L).mpr ?_,fun v=>?_⟩
    · intro v h
      have b:=(bounds v).1
      simp only [h,norm_zero,mul_zero] at b
      exact norm_le_zero_iff.mp b
    · apply directional_distortion_of_conformal_bounds L (m:=kappa^2) (c:=1) (sq_pos_of_pos kp) _ v
      intro w
      obtain ⟨lo,hi⟩:=bounds w
      have a:=pow_le_pow_left₀ (norm_nonneg _) lo 2
      have b:=pow_le_pow_left₀ (mul_nonneg kp.le (norm_nonneg _)) hi 2
      rw [mul_pow] at a b
      constructor <;> nlinarith
  have gi:InjOn G U:=fun _ hx _ hy eq=>inj hx hy (d.injOn (inside hx) (inside hy) eq)
  obtain ⟨e,es,fn⟩:=regular_injective_planar_chart op (fun z hz=>(data z hz).1) (fun z hz=>(data z hz).2.1) gi
  refine ⟨e,es,fn,?_⟩
  intro z hz
  rw [fn]
  exact ⟨(data z hz).1,(data z hz).2.2⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actual_material_parameter_collar_coordinate
