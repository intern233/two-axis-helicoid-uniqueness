import TwoAxisHelicoid.PaperActualStableCoverDiskExcluded
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Manifold Complex Filter Metric Topology InnerProductSpace MeasureTheory Laplacian
open scoped Manifold ContDiff Topology RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- A genuine conformally parametrized disk cover of a surface with complete radius-rescaled metric carries an actual smooth compactly supported negative Jacobi test. No stability inequality on the underlying leaf is assumed. -/
theorem actual_complete_radial_disk_cover_has_unstable_test {N:Type*} [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℝ,ℂ) ∞ N] [T2Space N] [SigmaCompactSpace N] [PreconnectedSpace N]
    (X:N→E3) (sX:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) ∞ X) (away:∀ p,X p≠0)
    (g radial:SmoothRiemannianMetric 𝓘(ℝ,ℂ) N) (complete:DifferentialGeometry.RiemannianMetricComplete radial)
    (actual:∀ p v w,g.inner p v w=inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) X p v) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) X p w))
    (scaled:∀ p v w,radial.inner p v w=(‖X p‖^2)⁻¹*g.inner p v w)
    {c:ℝ} (half:1/2≤c)
    (F:RiemannUnitDisk→N) (loc:IsLocalDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F) (cover:IsCoveringMap F)
    (Z:ℂ→E3) (eq:∀ q:RiemannUnitDisk,X (F q)=Z q)
    (smooth:ContDiffOn ℝ ∞ Z unitDiskOpen) (harm:∀ z∈unitDiskOpen,HarmonicAt Z z)
    (iso:∀ z∈unitDiskOpen,⟪fderiv ℝ Z z 1,fderiv ℝ Z z I⟫=0 ∧ ‖fderiv ℝ Z z 1‖=‖fderiv ℝ Z z I‖)
    (reg:∀ z∈unitDiskOpen,Function.Injective (fderiv ℝ Z z)) :
    ∃ u:ℂ→ℝ,ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ tsupport u⊆unitDiskOpen ∧
      (∫ z,planeGradientSq u z-(c*jacobiPotentialDensity (surfaceCartesianEquiv ∘ Z) z)*(u z)^2)<0 := by
  let _ : PreconnectedSpace RiemannUnitDisk:=Subtype.preconnectedSpace (convex_ball (0:ℂ) 1).isPreconnected
  let rad:=localPullMetric radial F loc
  obtain ⟨_,Rform⟩:=covering_disk_physical_metric_identities X sX g radial actual scaled F loc Z eq smooth reg iso
  have full:=riemannian_covering_pullback_complete radial complete loc cover
  let h:=fun z:ℂ=>‖Z z‖/‖fderiv ℝ Z z 1‖
  have nz (z:ℂ) (hz:z∈unitDiskOpen):Z z≠0:=by rw [←eq ⟨z,hz⟩];exact away _
  have H (z:ℂ) (hz:z∈unitDiskOpen):AnalyticAt ℝ h z ∧ 0<h z:=
    harmonic_disk_reciprocal_density_analytic unitDiskOpen.isOpen harm iso reg nz hz
  obtain ⟨v,sv,cv,supp,neg⟩:=fcs_negative_test_on_canonical_disk rad full H Rform
  obtain ⟨cj,cl⟩:=harmonic_disk_radial_potentials_continuous smooth harm iso reg nz
  have bound (z:ℂ) (hz:z∈unitDiskOpen) : -(c*jacobiPotentialDensity (surfaceCartesianEquiv ∘ Z) z)≤(Δ (fun w=>Real.log (h w))) z :=
    reciprocal_radius_disk_potential_dominates smooth harm iso reg nz half ⟨z,hz⟩
  by_contra absent
  have planar (u:ℂ→ℝ) (su:ContDiff ℝ ∞ u) (cu:HasCompactSupport u) (sub:tsupport u⊆unitDiskOpen):
      0≤∫ z,planeGradientSq u z-(c*jacobiPotentialDensity (surfaceCartesianEquiv ∘ Z) z)*(u z)^2 := by
    apply le_of_not_gt
    intro fail
    exact absent ⟨u,su,cu,sub,fail⟩
  exact neg.not_ge (fcs_transfer_smaller_potential_of_complex_tests unitDiskOpen.isOpen (continuousOn_const.mul cj) cl bound planar sv cv supp)

end TwoAxisHelicoid.Paper
