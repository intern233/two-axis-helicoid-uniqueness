import TwoAxisHelicoid.PaperCanonicalFiniteDiskDistance
import TwoAxisHelicoid.PaperCompactBaseBallCovering
import TwoAxisHelicoid.PaperFinitePhysicalJacobiMass
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Manifold Complex Filter Metric Topology InnerProductSpace MeasureTheory Laplacian
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- The physical Jacobi mass bound on any pointed isothermal covering of a domain containing the ambient radial ball of radius 2R. The distance returned here is exactly that of the physical radial metric pulled to the cover. -/
theorem local_compact_collar_radial_disk_mass {N:Type*} [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℝ,ℂ) ∞ N] [T2Space N] [SigmaCompactSpace N] [PreconnectedSpace N]
    (X:N→E3) (sX:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) ∞ X) (away:∀ p,X p≠0)
    (g radial:SmoothRiemannianMetric 𝓘(ℝ,ℂ) N)
    (actual:∀ p v w,g.inner p v w=inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) X p v) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) X p w))
    (scaled:∀ p v w,radial.inner p v w=(‖X p‖^2)⁻¹*g.inner p v w)
    {R:ℝ} (rp:0<R) {U:Set N}
    (F:RiemannUnitDisk→N) (loc:IsLocalDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F) (inside:∀ z,F z∈U) (cover:IsCoveringMap (fun z:RiemannUnitDisk=>(⟨F z,inside z⟩:U)))
    (baseCompact:IsCompact {q|riemannianEDistOf radial (F ⟨0,mem_ball_self zero_lt_one⟩) q≤ENNReal.ofReal (2*R)})
    (room:{q|riemannianEDistOf radial (F ⟨0,mem_ball_self zero_lt_one⟩) q≤ENNReal.ofReal (2*R)}⊆U)
    (Z:ℂ→E3) (eq:∀ q:RiemannUnitDisk,X (F q)=Z q)
    (smooth:ContDiffOn ℝ ∞ Z unitDiskOpen) (harm:∀ z∈unitDiskOpen,HarmonicAt Z z)
    (iso:∀ z∈unitDiskOpen,⟪fderiv ℝ Z z 1,fderiv ℝ Z z I⟫=0 ∧ ‖fderiv ℝ Z z 1‖=‖fderiv ℝ Z z I‖)
    (reg:∀ z∈unitDiskOpen,Function.Injective (fderiv ℝ Z z))
    (stable:∀ v:ℂ→ℝ,ContDiff ℝ ∞ v→HasCompactSupport v→tsupport v⊆unitDiskOpen→
      0≤∫ z,planeGradientSq v z-jacobiPotentialDensity (surfaceCartesianEquiv ∘ Z) z*(v z)^2) :
    ∃ D:ℂ→ℝ,(∀ q:RiemannUnitDisk,D q=(riemannianEDistOf (localPullMetric radial F loc)
      ⟨0,mem_ball_self zero_lt_one⟩ q).toReal) ∧ ∀ K:Set ℂ,IsCompact K→K⊆(unitDiskOpen:Set ℂ)→(∀ z∈K,D z≤R)→
      (∫ z in K,(‖Z z‖/‖fderiv ℝ Z z 1‖)^2*((1/2)*jacobiPotentialDensity (surfaceCartesianEquiv ∘ Z) z))≤
      volume.real (unitDiskOpen:Set ℂ)*(8/R^2) := by
  let _ : PreconnectedSpace RiemannUnitDisk:=Subtype.preconnectedSpace (convex_ball (0:ℂ) 1).isPreconnected
  let rad:=localPullMetric radial F loc
  obtain ⟨_,Rform⟩:=covering_disk_physical_metric_identities X sX g radial actual scaled F loc Z eq smooth reg iso
  have compact:=compact_base_ball_has_compact_intrinsic_ball_in_cover radial loc inside cover ⟨0,mem_ball_self zero_lt_one⟩ (by positivity : 0≤2*R) baseCompact room
  let h:=fun z:ℂ=>‖Z z‖/‖fderiv ℝ Z z 1‖
  have nz (z:ℂ) (hz:z∈unitDiskOpen):Z z≠0:=by rw [←eq ⟨z,hz⟩];exact away _
  have H (z:ℂ) (hz:z∈unitDiskOpen):AnalyticAt ℝ h z ∧ 0<h z:=
    harmonic_disk_reciprocal_density_analytic unitDiskOpen.isOpen harm iso reg nz hz
  obtain ⟨D,eqD,kD,slope⟩:=canonical_disk_finite_physical_distance rad (by positivity : 0≤2*R) compact H Rform
  refine ⟨D,eqD,?_⟩
  intro K kc ku kR
  exact finite_radius_controls_physical_disk_jacobi_mass smooth harm iso reg nz D kc ku rp kD kR slope stable

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.local_compact_collar_radial_disk_mass
