import TwoAxisHelicoid.PaperHarmonicDiskPotentialsContinuous
import TwoAxisHelicoid.PaperFCSJacobiTestTransfer
import TwoAxisHelicoid.PaperFCSCanonicalDisk
import TwoAxisHelicoid.PaperHalfspaceWeightedIntrinsicEnergy

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Filter Metric Topology InnerProductSpace MeasureTheory Laplacian Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian

/-- On a complete unrescaled minimal disk the logarithmic reciprocal
speed has Laplacian exactly minus half the Jacobi density. Consequently
even half stability is impossible. No distinguished point is removed
from the ambient space. -/
theorem induced_halfstable_complete_disk_impossible {Z:ℂ→E3}
    (smooth:ContDiffOn ℝ ∞ Z unitDiskOpen) (harm:∀ z∈unitDiskOpen,HarmonicAt Z z)
    (iso:∀ z∈unitDiskOpen,⟪fderiv ℝ Z z 1,fderiv ℝ Z z I⟫=0 ∧ ‖fderiv ℝ Z z 1‖=‖fderiv ℝ Z z I‖)
    (reg:∀ z∈unitDiskOpen,Function.Injective (fderiv ℝ Z z)) {c:ℝ} (half:1/2≤c)
    (complete:DifferentialGeometry.RiemannianMetricComplete (euclideanChartMetric unitDiskOpen Z smooth reg))
    (stable:∀ u:RiemannUnitDisk→ℝ,ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ u → HasCompactSupport u →
      0 ≤ intrinsicJacobiEnergy (euclideanChartMetric unitDiskOpen Z smooth reg)
        (fun p=>c*(-2*surfaceGaussianCurvature (euclideanChartMetric unitDiskOpen Z smooth reg) p)) u) : False := by
  let g:=euclideanChartMetric unitDiskOpen Z smooth reg
  let u:=fun w:ℂ=>Real.log ‖fderiv ℝ Z w 1‖
  let h:=fun w:ℂ=>Real.exp (-u w)
  let J:=jacobiPotentialDensity (surfaceCartesianEquiv ∘ Z)
  have pos (z:ℂ) (hz:z∈unitDiskOpen) : 0<‖fderiv ℝ Z z 1‖ :=
    norm_pos_iff.mpr (fun e=>one_ne_zero (reg z hz (e.trans (map_zero _).symm)))
  have ua (z:ℂ) (hz:z∈unitDiskOpen) : AnalyticAt ℝ u z := by
    have data:=(euclidean_coordinate_data_of_harmonic_conformal (harm z hz) (iso z hz)).1
    have ac:AnalyticAt ℝ (surfaceCartesianEquiv ∘ Z) z:=
      analyticAt_pi_iff.mpr fun i=>_root_.HarmonicAt.analyticAt (data i)
    have ax:AnalyticAt ℝ Z z:=by
      have eq:coordinateToEuclidean ∘ (surfaceCartesianEquiv ∘ Z)=Z:=
        funext fun w=>surfaceEuclidean_toCartesian (Z w)
      rw [←eq];exact (coordinateToEuclidean.analyticAt _).comp ac
    exact spatial_analytic_log_norm (planePartial_analyticAt ax 1) (norm_pos_iff.mp (pos z hz))
  have analytic (z:ℂ) (hz:z∈unitDiskOpen) : AnalyticAt ℝ h z ∧ 0<h z:=
    ⟨(ua z hz).neg.rexp,Real.exp_pos _⟩
  have metric (q:RiemannUnitDisk) (v:ℂ):Real.sqrt (g.inner q v v)=(h q)⁻¹*‖v‖:=by
    have form:=conformal_linear_inner (fderiv ℝ Z q) (iso q q.property).1 (iso q q.property).2 v v
    have eq:g.inner q v v=(‖fderiv ℝ Z q 1‖*‖v‖)^2:=by
      rw [euclideanChartMetric_inner,form,real_inner_self_eq_norm_sq,mul_pow]
    rw [eq,Real.sqrt_sq (by positivity)]
    simp only [h,u,Real.exp_neg,Real.exp_log (pos q q.property),inv_inv]
  have logeq:(fun w=>Real.log (h w))=(-1:ℝ) • u:=by
    funext w
    simp [h]
  have lap (z:ℂ) (hz:z∈unitDiskOpen) : (Δ (fun w=>Real.log (h w))) z= -(Δ u) z:=by
    rw [logeq,laplacian_smul (-1:ℝ) (ua z hz).contDiffAt,smul_eq_mul,neg_one_mul]
  have cj:ContinuousOn J unitDiskOpen:=
    (continuousOn_const.mul (plane_laplacian_continuousOn_of_analytic ua)).congr
      (fun z hz=>harmonic_disk_jacobi_eq_log_speed_laplacian smooth harm iso reg ⟨z,hz⟩)
  have ch:ContinuousOn (Δ (fun w=>Real.log (h w))) unitDiskOpen:=
    (plane_laplacian_continuousOn_of_analytic ua).neg.congr lap
  have bd (z:ℂ) (hz:z∈unitDiskOpen): -(c*J z)≤(Δ (fun w=>Real.log (h w))) z:=by
    have j:J z=2*(Δ u) z:=harmonic_disk_jacobi_eq_log_speed_laplacian smooth harm iso reg ⟨z,hz⟩
    have nn:0≤J z:=add_nonneg (Finset.sum_nonneg (fun i _=>mul_self_nonneg _))
      (Finset.sum_nonneg (fun i _=>mul_self_nonneg _))
    rw [lap z hz]
    linarith only [j,mul_nonneg (sub_nonneg.mpr half) nn]
  obtain ⟨f,sf,cf,supp,neg⟩:=fcs_negative_test_on_canonical_disk g complete analytic metric
  apply neg.not_ge
  exact fcs_transfer_smaller_potential_of_complex_tests unitDiskOpen.isOpen (continuousOn_const.mul cj) ch bd
    (fun _ su cu sub=>weighted_intrinsic_stability_plane_test unitDiskOpen c smooth harm iso reg stable su cu sub)
    sf cf supp

end TwoAxisHelicoid.Paper
