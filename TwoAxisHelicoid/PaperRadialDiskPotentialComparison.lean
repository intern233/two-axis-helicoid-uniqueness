import TwoAxisHelicoid.PaperDiskJacobiLogSpeed
import TwoAxisHelicoid.PaperPuncturedDiskReciprocalDensity
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Filter Topology Metric InnerProductSpace Laplacian Matrix
open scoped Topology ContDiff RealInnerProductSpace

theorem harmonic_chart_spatial_log_norm_subharmonic
    {X:ℂ→E3} {z:ℂ} (harm:HarmonicAt X z)
    (iso:⟪fderiv ℝ X z 1,fderiv ℝ X z I⟫=0 ∧ ‖fderiv ℝ X z 1‖=‖fderiv ℝ X z I‖)
    (away:X z≠0) :
    0≤(Δ (fun w=>Real.log ‖X w‖)) z := by
  let f (i:Fin 3) := fun w:ℂ=>X w i
  have ⟨h,⟨eq,orth⟩⟩ := euclidean_coordinate_data_of_harmonic_conformal harm iso
  change (∑ i:Fin 3,(planePartial 1 (f i) z)^2)=(∑ i:Fin 3,(planePartial I (f i) z)^2) at eq
  change (∑ i:Fin 3,planePartial 1 (f i) z*planePartial I (f i) z)=0 at orth
  simp only [Fin.sum_univ_three] at eq orth
  let d := fun w=>f 0 w*f 0 w+f 1 w*f 1 w+f 2 w*f 2 w
  have dd (w:ℂ) : d w=‖X w‖^2 := by
    rw [←real_inner_self_eq_norm_sq,inner_eq_dot]
    simp only [d,f,dotProduct,Fin.sum_univ_three]
  have dp : 0<d z := (dd z).symm ▸ sq_pos_of_pos (norm_pos_iff.mpr away)
  have ⟨a,l⟩ := harmonic_conformal_log_spatial_radius_subharmonic (x:=f 0) (y:=f 1) (h:=f 2)
    (h 0) (h 1) (h 2) (by linarith only [eq]) (by linarith only [orth]) dp
  have same : (fun w=>Real.log ‖X w‖)=(1/2:ℝ) • (fun w=>Real.log (d w)) := by
    funext w
    change Real.log ‖X w‖=(1/2:ℝ)*Real.log (d w)
    rw [dd,Real.log_pow];push_cast;ring
  rw [same,laplacian_smul (1/2:ℝ) a.contDiffAt,smul_eq_mul]
  exact mul_nonneg (by norm_num) l

/-- The scalar potential of the reciprocal-radius conformal disk
dominates the negative Jacobi density of every c-stable immersion
with c ≥ 1/2, including a half-stable limit leaf. -/
theorem reciprocal_radius_disk_potential_dominates
    {r:ℝ} {X:ℂ→E3} (smooth:ContDiffOn ℝ ∞ X (cm1OpenDisk r))
    (harm:∀ z∈cm1OpenDisk r,HarmonicAt X z)
    (iso:∀ z∈cm1OpenDisk r,⟪fderiv ℝ X z 1,fderiv ℝ X z I⟫=0 ∧ ‖fderiv ℝ X z 1‖=‖fderiv ℝ X z I‖)
    (reg:∀ z∈cm1OpenDisk r, Function.Injective (fderiv ℝ X z))
    (away:∀ z∈cm1OpenDisk r,X z≠0) {c:ℝ} (half:1/2≤c) (z:cm1OpenDisk r) :
    -(c*jacobiPotentialDensity (surfaceCartesianEquiv ∘ X) z)≤
      (Δ (fun w=>Real.log (‖X w‖/‖fderiv ℝ X w 1‖))) z := by
  let D := cm1OpenDisk r
  have ne (w:ℂ) (hw:w∈D):fderiv ℝ X w 1≠0 := fun ze=>one_ne_zero (reg w hw (ze.trans (map_zero _).symm))
  have germ : (fun w=>Real.log (‖X w‖/‖fderiv ℝ X w 1‖)) =ᶠ[𝓝 (z:ℂ)]
      (fun w=>Real.log ‖X w‖)-(fun w=>Real.log ‖fderiv ℝ X w 1‖) := by
    filter_upwards [D.isOpen.mem_nhds z.property] with w hw
    exact Real.log_div (norm_ne_zero_iff.mpr (away w hw)) (norm_ne_zero_iff.mpr (ne w hw))
  have sx := smooth.contDiffAt (D.isOpen.mem_nhds z.property)
  have sf : ContDiffAt ℝ 2 (fun w=>Real.log ‖X w‖) (z:ℂ) :=
    ((sx.of_le (by simp)).norm ℝ (away z z.property)).log (norm_ne_zero_iff.mpr (away z z.property))
  have sd : ContDiffAt ℝ 2 (fun w=>fderiv ℝ X w 1) (z:ℂ) :=
    (sx.fderiv_right (m:=2) (by simp)).clm_apply contDiffAt_const
  have sl := (sd.norm ℝ (ne z z.property)).log (norm_ne_zero_iff.mpr (ne z z.property))
  rw [(laplacian_congr_nhds germ).self_of_nhds,sf.laplacian_sub sl]
  have radius := harmonic_chart_spatial_log_norm_subharmonic (harm z z.property) (iso z z.property) (away z z.property)
  have speed := harmonic_disk_jacobi_eq_log_speed_laplacian smooth harm iso reg z
  have positive : 0≤jacobiPotentialDensity (surfaceCartesianEquiv ∘ X) z := by
    have dot (v:Fin 3→ℝ) : 0≤v ⬝ᵥ v := Finset.sum_nonneg (fun i _ => mul_self_nonneg (v i))
    exact add_nonneg (dot _) (dot _)
  linarith only [radius,speed,mul_nonneg (sub_nonneg.mpr half) positive]

end TwoAxisHelicoid.Paper
