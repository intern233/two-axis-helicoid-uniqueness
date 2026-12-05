import TwoAxisHelicoid.PaperSmoothPhysicalTestsHaveTheirIntrinsicLaplacianGivenByTheConformalParameterLaplacianOnTheEntireSurface
import TwoAxisHelicoid.PaperPhysicalThinEnergyBallBound
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter MeasureTheory Manifold Complex Topology Matrix Laplacian InnerProductSpace
open scoped Manifold Topology ContDiff RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- The Hessian trace of any compact ambient smooth test, evaluated on
an orthonormal tangent pair of the entire original immersed surface at
any positive dilation, has integral zero for the true induced area. -/
theorem PaperSurface.integral_tangential_hessian_trace_at_every_physical_scale (s:PaperSurface)
    {a:ℝ}(ap:0<a)(ψ:E3→ℝ)(sm:ContDiff ℝ ∞ ψ)(cp:HasCompactSupport ψ):
    let X:=fun p:s.carrier=>a • coordinateToEuclidean (s.position p)
    let μ:=s.physicalRiemannianArea
    ∃T:s.carrier→ℝ,Continuous T ∧ Integrable T μ ∧ (∫p,T p ∂μ)=0 ∧
      ∀p,∃v w:E3,inner ℝ v w=0 ∧ ‖v‖=1 ∧ ‖w‖=1 ∧
        T p=fderiv ℝ (fderiv ℝ ψ) (X p) v v+fderiv ℝ (fderiv ℝ ψ) (X p) w w:=by
  intro X μ
  let _ : MeasurableSpace s.carrier:=borel s.carrier
  let _ : BorelSpace s.carrier:=⟨rfl⟩
  let _:=s.physical_sigmaCompactSpace
  let g:=s.physicalInducedMetric
  let h:=ψ ∘ X
  let L:(Fin 3→ℝ)→L[ℝ]E3:=a • coordinateToEuclidean
  have xs:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) ∞ X:=L.contDiff.contMDiff.comp s.smooth
  have hs:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ h:=sm.contMDiff.comp xs
  have proper:IsProperMap X:=by
    let hom:E3≃ₜE3:=
      {toFun:=fun v=>a • v,invFun:=fun v=>a⁻¹ • v,left_inv:=inv_smul_smul₀ ap.ne',
       right_inv:=smul_inv_smul₀ ap.ne',continuous_toFun:=by fun_prop,
       continuous_invFun:=by fun_prop}
    exact ((hom.isClosedEmbedding.comp surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding).comp s.closedEmbedding).isProperMap
  have hc:HasCompactSupport h:=by
    apply (proper.isCompact_preimage cp).of_isClosed_subset (isClosed_tsupport _) 
    apply closure_minimal _ ((isClosed_tsupport ψ).preimage proper.continuous)
    exact fun p hp=>subset_tsupport _ (show X p∈support ψ from hp)
  let V:=gradG (I:=𝓘(ℝ,ℂ)) g ⟨h,hs⟩
  let D:=divergenceG g V
  have vc:HasCompactSupport V:=hasCompactSupport_grad_g (I:=𝓘(ℝ,ℂ)) g ⟨h,hs⟩ hc
  have dc:Continuous D:=(divergence_g_contMDiff g V).continuous
  have di:Integrable D μ:=Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure (I:=𝓘(ℝ,ℂ)) g dc
    (hasCompactSupport_divergence_g g vc)
  have zero:(∫p,D p ∂μ)=0:=integral_divergence_eq_zero_of_hasCompactSupport g V vc
  refine ⟨fun p=>(a^2)⁻¹*D p,continuous_const.mul dc,di.const_mul _,?_,?_⟩
  · rw [integral_const_mul,zero,mul_zero]
  intro p
  obtain ⟨_,_,_,_,chart⟩:=s.raw_normal_with_physical_harmonic_parameters
  obtain ⟨q,z,src,center,geom,_⟩:=chart p
  let Y:=s.position ∘ q
  let Z:=L ∘ Y
  have an:AnalyticAt ℝ Y z:=analyticAt_pi_iff.mpr fun j=>_root_.HarmonicAt.analyticAt ((geom z src).1 j)
  have diff:=an.differentiableAt
  have zz:ContDiffAt ℝ ∞ Z z:=L.contDiff.contDiffAt.comp z an.contDiffAt
  have hl:(Δ Z) z=0:=by
    calc
      (Δ Z) z=L ((Δ Y) z):=(an.contDiffAt (n:=2)).laplacian_CLM_comp_left (l:=L)
      _=0:=(congrArg L (harmonic_coordinate_laplacian_zero (X:=Y) (z:=z) (geom z src).1)).trans L.map_zero
  have dz:fderiv ℝ Z z=L.comp (fderiv ℝ Y z):=(L.hasFDerivAt.comp z diff.hasFDerivAt).fderiv
  let U:=fun v:ℂ=>coordinateToEuclidean (fderiv ℝ Y z v)
  have ds(v:ℂ):fderiv ℝ Z z v=a • U v:=by rw [dz];rfl
  obtain ⟨same,perp⟩:=(conformalCoordinateDerivatives_iff_dot diff).mp (geom z src).2.1
  have met(v:ℂ):‖U v‖^2=planePartial v Y z ⬝ᵥ planePartial v Y z:=by rw [←real_inner_self_eq_norm_sq];exact disk_cartesian_inner _ _
  have eq:‖U 1‖=‖U I‖:=by apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp;rw [met,met];exact same
  have hp:0<‖U 1‖^2:=(met 1).symm ▸ (s.harmonic_parameter_bilinear_metric q src (geom z src).1 (geom z src).2.1 (geom z src).2.2).1
  have bp:0<‖U 1‖:=lt_of_le_of_ne (norm_nonneg _) (fun h=>by rw [←h] at hp;norm_num at hp)
  let b:=‖U 1‖
  let v:=b⁻¹ • U 1
  let w:=b⁻¹ • U I
  have ort:inner ℝ (U 1) (U I)=0:=(disk_cartesian_inner _ _).trans perp
  have edges(i:ℂ)(n:‖U i‖=b):‖b⁻¹ • U i‖=1:=by rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr bp).le,n,inv_mul_cancel₀ bp.ne']
  refine ⟨v,w,by simp [v,w,real_inner_smul_left,real_inner_smul_right,ort],edges 1 rfl,edges I eq.symm,?_⟩
  let H:=fderiv ℝ (fderiv ℝ ψ) (X p)
  have ht:=s.physical_laplacian_in_any_genuine_conformal_disk q geom hs src
  change (planePartial 1 Y z ⬝ᵥ planePartial 1 Y z)*D (q z)=(Δ (ψ ∘ Z)) z at ht
  have tr:=smooth_spatial_test_laplacian_on_harmonic_parameter zz hl sm
  have atz:Z z=X p:=by change a • coordinateToEuclidean (s.position (q z))=X p;rw [center]
  rw [center,←met 1,tr,atz,ds,ds] at ht
  change b^2*D p=H (a • U 1) (a • U 1)+H (a • U I) (a • U I) at ht
  change (a^2)⁻¹*D p=H (b⁻¹ • U 1) (b⁻¹ • U 1)+H (b⁻¹ • U I) (b⁻¹ • U I)
  simp only [map_smul,_root_.smul_apply,smul_eq_mul] at ht ⊢
  have bn:b≠0:=ne_of_gt bp
  field_simp [bn,ap.ne']
  nlinarith only [ht]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.PaperSurface.integral_tangential_hessian_trace_at_every_physical_scale
