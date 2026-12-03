import TwoAxisHelicoid.PaperRadialDiskPotentialComparison

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Filter Topology Metric Laplacian InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace

theorem plane_laplacian_continuousOn_of_analytic {U:Set ℂ} {f:ℂ→ℝ}
    (an:∀ z∈U,AnalyticAt ℝ f z) : ContinuousOn (Δ f) U := by
  have c (v:ℂ) : ContinuousOn (planePartial v (planePartial v f)) U := fun z hz=>
    (planePartial_analyticAt (planePartial_analyticAt (an z hz) v) v).continuousAt.continuousWithinAt
  exact ((c 1).add (c I)).congr fun z hz=>c2_plane_laplacian_columns (an z hz).contDiffAt

/-- The two potentials compared in the radial stability argument are
continuous on the parameter disk of the actual immersion. -/
theorem harmonic_disk_radial_potentials_continuous {r:ℝ} {X:ℂ→E3}
    (smooth:ContDiffOn ℝ ∞ X (cm1OpenDisk r))
    (harm:∀ z∈cm1OpenDisk r,HarmonicAt X z)
    (iso:∀ z∈cm1OpenDisk r,⟪fderiv ℝ X z 1,fderiv ℝ X z I⟫=0 ∧ ‖fderiv ℝ X z 1‖=‖fderiv ℝ X z I‖)
    (reg:∀ z∈cm1OpenDisk r,Function.Injective (fderiv ℝ X z))
    (away:∀ z∈cm1OpenDisk r,X z≠0) :
    ContinuousOn (jacobiPotentialDensity (surfaceCartesianEquiv ∘ X)) (cm1OpenDisk r) ∧
    ContinuousOn (Δ (fun w=>Real.log (‖X w‖/‖fderiv ℝ X w 1‖))) (cm1OpenDisk r) := by
  let D := cm1OpenDisk r
  have ax (z:ℂ) (hz:z∈D) : AnalyticAt ℝ X z := by
    have data := (euclidean_coordinate_data_of_harmonic_conformal (harm z hz) (iso z hz)).1
    have ac : AnalyticAt ℝ (surfaceCartesianEquiv ∘ X) z :=
      analyticAt_pi_iff.mpr fun i=>_root_.HarmonicAt.analyticAt (data i)
    have eq : coordinateToEuclidean ∘ (surfaceCartesianEquiv ∘ X)=X :=
      funext fun y=>surfaceEuclidean_toCartesian (X y)
    rw [←eq];exact (coordinateToEuclidean.analyticAt _).comp ac
  have speed (z:ℂ) (hz:z∈D) : AnalyticAt ℝ (fun w=>Real.log ‖fderiv ℝ X w 1‖) z :=
    spatial_analytic_log_norm (planePartial_analyticAt (ax z hz) 1)
      (fun ze=>one_ne_zero (reg z hz (ze.trans (map_zero _).symm)))
  refine ⟨(continuousOn_const.mul (plane_laplacian_continuousOn_of_analytic speed)).congr
    (fun z hz=>harmonic_disk_jacobi_eq_log_speed_laplacian smooth harm iso reg ⟨z,hz⟩),?_⟩
  apply plane_laplacian_continuousOn_of_analytic
  intro z hz
  have H := harmonic_disk_reciprocal_density_analytic D.isOpen harm iso reg away hz
  exact (analyticAt_log H.2).comp (f:=fun w:ℂ=>‖X w‖/‖fderiv ℝ X w 1‖) H.1

end TwoAxisHelicoid.Paper
