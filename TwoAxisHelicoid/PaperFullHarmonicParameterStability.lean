import TwoAxisHelicoid.IntrinsicGaussianContinuity
import TwoAxisHelicoid.PaperHalfspaceParameterGeometry
import TwoAxisHelicoid.PaperFCSIntrinsicJacobiTests
import TwoAxisHelicoid.PaperHalfspaceWeightedIntrinsicEnergy
import TwoAxisHelicoid.PaperCoverGaussian

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Manifold Complex Filter Metric Topology InnerProductSpace MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

private local instance (U:TopologicalSpace.Opens ℂ):LocallyCompactSpace U:=U.isOpen.locallyCompactSpace
private local instance (U:TopologicalSpace.Opens ℂ):SigmaCompactSpace U:=by infer_instance

/-- Canonical harmonic coordinates transfer every compactly supported Jacobi test back to the full input surface when the parameter is a diffeomorphism onto that surface. The Cartesian metric and the physical Gaussian potential are identified exactly. -/
theorem full_harmonic_parameter_intrinsic_stability {M:Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [SigmaCompactSpace M]
    (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (Y:M→Fin 3→ℝ)
    (realMetric:∀ p v w,g.inner p v w=
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) (coordinateToEuclidean ∘ Y) p w))
    (c:OpenPartialHomeomorph M ℂ) (src:c.source=univ)
    (real:c∈IsManifold.maximalAtlas 𝓘(ℝ,ℂ) ∞ M) (geom:HarmonicImmersionChart Y c)
    (planar:∀ f:ℂ→ℝ,ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f⊆c.target →
      0≤∫ z,planeGradientSq f z-jacobiPotentialDensity (Y ∘ c.symm) z*(f z)^2)
    (φ:M→ℝ) (sφ:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ φ) (cφ:HasCompactSupport φ):
    0 ≤ intrinsicJacobiEnergy g (fun p=> -2*surfaceGaussianCurvature g p) φ := by
  let U:TopologicalSpace.Opens ℂ:=⟨c.target,c.open_target⟩
  let D:=fullParameterDiffeomorph c src U rfl real
  let X:=coordinateToEuclidean ∘ Y
  let Z:=X ∘ c.symm
  have data (w:ℂ) (hw:w∈U):HarmonicAt Z w ∧
      (⟪fderiv ℝ Z w 1,fderiv ℝ Z w I⟫=0 ∧ ‖fderiv ℝ Z w 1‖=‖fderiv ℝ Z w I‖) ∧ Injective (fderiv ℝ Z w):=
    physical_geometry_of_harmonic_immersion_chart c geom hw
  have sm:ContDiffOn ℝ ∞ Z U:=fun w hw=>
    (coordinateToEuclidean.contDiff.contDiffAt.comp w (contDiffAt_pi.mpr fun j=>(_root_.HarmonicAt.analyticAt ((geom w hw).1 j)).contDiffAt)).contDiffWithinAt
  let k:=euclideanChartMetric U Z sm (fun z hz=>(data z hz).2.2)
  have kstable (ψ:U→ℝ) (sψ:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ ψ) (cψ:HasCompactSupport ψ):
      0 ≤ intrinsicJacobiEnergy k (fun p=> -2*surfaceGaussianCurvature k p) ψ:=by
    let f:= (Subtype.val:U→ℂ).extend ψ 0
    have sf:ContDiff ℝ ∞ f:=contMDiff_iff_contDiff.mp (ContMDiff.extend_zero cψ sψ)
    have cf:HasCompactSupport f:=cψ.extend_zero continuous_subtype_val
    have hf:tsupport f⊆U:=(cψ.tsupport_extend_zero_subset continuous_subtype_val).trans (Subtype.coe_image_subset _ _)
    have eq:(fun q:U=>f q)=ψ:=funext (fun q=>Subtype.val_injective.extend_apply ψ 0 q)
    have st:=fcs_intrinsic_disk_jacobi_energy U sm (fun z hz=>(data z hz).1) (fun z hz=>(data z hz).2.1)
      (fun z hz=>(data z hz).2.2) hf
    change intrinsicJacobiEnergy k (fun p=> -2*surfaceGaussianCurvature k p) (fun q:U=>f q)=_ at st
    rw [eq] at st
    rw [st]
    exact planar f sf cf hf
  have der (p:M) (v:TangentSpace 𝓘(ℝ,ℂ) p):mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) X p v=
      fderiv ℝ Z (D.symm p:ℂ) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) D.symm p v):=by
    have same:(fun u:U=>Z u) ∘ D.symm=X:=funext fun j=>congrArg X (c.left_inv (src ▸ mem_univ j))
    have sZ:=euclidean_chart_restriction_smooth U Z sm
    have ch:=mfderiv_comp p (sZ.mdifferentiableAt (by simp)) (D.symm.contMDiff.mdifferentiableAt (by simp))
    rw [same,mfderiv_restrict_open,mfderiv_eq_fderiv] at ch
    exact congrArg (fun B=>B v) ch
  have form (p:M) (v w:TangentSpace 𝓘(ℝ,ℂ) p):g.inner p v w=k.inner (D.symm p)
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) D.symm p v) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) D.symm p w):=by
    exact (realMetric p v w).trans ((congrArg₂ (inner ℝ) (der p v) (der p w)).trans
      (euclideanChartMetric_inner U Z sm (fun z hz=>(data z hz).2.2) (D.symm p)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) D.symm p v) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) D.symm p w)).symm)
  have metric:localPullMetric k D.symm D.symm.isLocalDiffeomorph=g:=SmoothRiemannianMetric.ext_inner
    (fun p v w=>(localPullMetric_inner k D.symm D.symm.isLocalDiffeomorph p v w).trans (form p v w).symm)
  have pot:(fun q=> -2*surfaceGaussianCurvature k q) ∘ D.symm=(fun p=> -2*surfaceGaussianCurvature g p):=by
    funext p
    rw [←metric,local_pullback_gaussian_curvature]
    rfl
  rw [←pot]
  exact intrinsic_jacobi_stability_local_isometry g k D.symm.isLocalDiffeomorph form
    (continuous_const.mul (surfaceGaussianCurvature_continuous k)) kstable sφ cφ

end TwoAxisHelicoid.Paper
