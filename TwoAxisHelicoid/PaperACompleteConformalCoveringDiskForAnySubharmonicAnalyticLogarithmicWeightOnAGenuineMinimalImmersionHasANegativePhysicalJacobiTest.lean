import TwoAxisHelicoid.PaperIsolatedHalfspaceLeafPlanar
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Manifold Complex Filter Metric Topology InnerProductSpace MeasureTheory Laplacian Matrix
open scoped Manifold ContDiff Topology RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- Coefficient-one Jacobi instability, for any analytic subharmonic logarithmic
weight which makes the actual conformal covering disk complete. -/
theorem an_actual_complete_canonical_disk_for_a_subharmonic_log_weight_has_a_negative_compact_jacobi_test
    {Z:ℂ→E3}(smooth:ContDiffOn ℝ ∞ Z unitDiskOpen)
    (harm:∀z∈unitDiskOpen,HarmonicAt Z z)
    (iso:∀z∈unitDiskOpen,⟪fderiv ℝ Z z 1,fderiv ℝ Z z I⟫=0 ∧ ‖fderiv ℝ Z z 1‖=‖fderiv ℝ Z z I‖)
    (inj:∀z∈unitDiskOpen,Injective (fderiv ℝ Z z))
    (F:ℂ→ℝ)(weight:∀z∈unitDiskOpen,AnalyticAt ℝ F z ∧ 0≤(Δ F) z)
    (k:SmoothRiemannianMetric 𝓘(ℝ,ℂ) RiemannUnitDisk)(complete:DifferentialGeometry.RiemannianMetricComplete k)
    (metric:∀q:RiemannUnitDisk,∀v:ℂ,Real.sqrt (k.inner q v v)=
      (Real.exp (F q-Real.log ‖fderiv ℝ Z q 1‖))⁻¹*‖v‖):
    ∃u:ℂ→ℝ,ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ tsupport u⊆unitDiskOpen ∧
      (∫ z,planeGradientSq u z-jacobiPotentialDensity (surfaceCartesianEquiv ∘ Z) z*(u z)^2)<0:=by
  let speed:=fun z:ℂ=>Real.log ‖fderiv ℝ Z z 1‖
  let h:=fun z:ℂ=>Real.exp (F z-speed z)
  have ax (z:ℂ)(hz:z∈unitDiskOpen):AnalyticAt ℝ Z z:=by
    have geo:=(euclidean_coordinate_data_of_harmonic_conformal (harm z hz) (iso z hz)).1
    have ac:AnalyticAt ℝ (surfaceCartesianEquiv ∘ Z) z:=analyticAt_pi_iff.mpr fun i=>_root_.HarmonicAt.analyticAt (geo i)
    have eq:coordinateToEuclidean ∘ (surfaceCartesianEquiv ∘ Z)=Z:=funext fun y=>surfaceEuclidean_toCartesian (Z y)
    rw [←eq]
    exact (coordinateToEuclidean.analyticAt _).comp ac
  have sp(z:ℂ)(hz:z∈unitDiskOpen):AnalyticAt ℝ speed z:=
    spatial_analytic_log_norm (planePartial_analyticAt (ax z hz) 1) (fun zero=>one_ne_zero (inj z hz (zero.trans (map_zero _).symm)))
  have H(z:ℂ)(hz:z∈unitDiskOpen):AnalyticAt ℝ h z ∧ 0<h z:=⟨((weight z hz).1.sub (sp z hz)).rexp,Real.exp_pos _⟩
  obtain ⟨v,sv,cv,supp,neg⟩:=fcs_negative_test_on_canonical_disk k complete H metric
  have id:(fun z=>Real.log (h z))=F-speed:=funext (fun z=>Real.log_exp _)
  have cj:ContinuousOn (jacobiPotentialDensity (surfaceCartesianEquiv ∘ Z)) unitDiskOpen:=
    (continuousOn_const.mul (plane_laplacian_continuousOn_of_analytic sp)).congr
      (fun z hz=>harmonic_disk_jacobi_eq_log_speed_laplacian smooth harm iso inj ⟨z,hz⟩)
  have cl:ContinuousOn (Δ (fun z=>Real.log (h z))) unitDiskOpen:=plane_laplacian_continuousOn_of_analytic
    (fun z hz=>by rw [id];exact (weight z hz).1.sub (sp z hz))
  have estimate(z:ℂ)(hz:z∈unitDiskOpen): -(jacobiPotentialDensity (surfaceCartesianEquiv ∘ Z) z)≤
      (Δ (fun w=>Real.log (h w))) z:=by
    rw [id,(weight z hz).1.contDiffAt.laplacian_sub (sp z hz).contDiffAt]
    have jl:=harmonic_disk_jacobi_eq_log_speed_laplacian smooth harm iso inj ⟨z,hz⟩
    change jacobiPotentialDensity (surfaceCartesianEquiv ∘ Z) z=2*(Δ speed) z at jl
    have dot(v:Fin 3→ℝ):0≤v ⬝ᵥ v:=Finset.sum_nonneg (fun i _=>mul_self_nonneg (v i))
    have nonnegative:0≤jacobiPotentialDensity (surfaceCartesianEquiv ∘ Z) z:=add_nonneg (dot _) (dot _)
    linarith only [jl,nonnegative,(weight z hz).2]
  by_contra! stable
  exact neg.not_ge (fcs_transfer_smaller_potential_of_complex_tests unitDiskOpen.isOpen cj cl estimate stable sv cv supp)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_actual_complete_canonical_disk_for_a_subharmonic_log_weight_has_a_negative_compact_jacobi_test
