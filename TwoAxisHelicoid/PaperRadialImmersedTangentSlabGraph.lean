import TwoAxisHelicoid.RadialDiskNormalVariation
import TwoAxisHelicoid.QuantitativeProjectedImmersionSection
import TwoAxisHelicoid.TubeGreenDisk
import Mathlib.Tactic
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology
open scoped Topology ContDiff RealInnerProductSpace
local notation "E3" => EuclideanSpace ℝ (Fin 3)
noncomputable section

/-- A radial immersed chart with bounded curvature and controlled radial
speed contains a graph over its center tangent plane. Its height is
quadratic in the chart radius, with explicit coefficient. -/
theorem radial_immersed_tangent_slab_graph {Y : ℂ → Fin 3 → ℝ} {R B r : ℝ}
    (positive : 0<r) (room : 4*r<R) (bpos : 0≤B) (tilt : B*R≤1/2)
    (data : ∀ z∈ball (0:ℂ) R, ContDiffAt ℝ ∞ Y z ∧ Injective (fderiv ℝ Y z))
    (nBound : ∀ z∈ball (0:ℂ) R,∀ v,‖fderiv ℝ (euclideanUnitChartNormal Y) z v‖≤
      B*‖coordinateToEuclidean (fderiv ℝ Y z v)‖)
    (speed : ∀ z∈ball (0:ℂ) R,∀ t∈Icc (0:ℝ) 1,‖coordinateToEuclidean (fderiv ℝ Y (t • z) z)‖≤‖z‖)
    (lower : ∀ z∈ball (0:ℂ) R,∀ v, ‖v‖≤‖coordinateToEuclidean (fderiv ℝ Y z v)‖) :
    let X := coordinateToEuclidean ∘ Y
    let V := euclideanUnitChartNormal Y 0
    ‖V‖=1 ∧ ∃ s : normalReferencePlane V → ℂ, s 0=0 ∧
      ∀ u∈ball (0:normalReferencePlane V) r,s u∈ball (0:ℂ) (R/2) ∧
        (normalReferencePlane V).orthogonalProjectionOnto (X (s u)-X 0)=u ∧
        ContDiffAt ℝ ∞ (X ∘ s) u ∧ |⟪V,X (s u)-X 0⟫|≤B*R^2 := by
  intro X V
  have Rp : 0<R := by linarith
  have unit : ‖V‖=1 := euclideanUnitChartNormal_unit (data 0 (mem_ball_self Rp)).2
  have variation {z : ℂ} (hz : z∈ball (0:ℂ) R) : ‖euclideanUnitChartNormal Y z-V‖≤B*‖z‖ :=
    radial_disk_normal_variation (fun w hw => ⟨(data w hw).1.of_le (by simp), (data w hw).2⟩) nBound bpos speed hz
  have fd {z : ℂ} (hz : z∈ball (0:ℂ) R) :
      HasFDerivAt X (coordinateToEuclidean.comp (fderiv ℝ Y z)) z :=
    coordinateToEuclidean.hasFDerivAt.comp z ((data z hz).1.differentiableAt (by simp)).hasFDerivAt
  have tangent {z : ℂ} (hz : z∈ball (0:ℂ) R) (v : ℂ) :
      |⟪V,fderiv ℝ X z v⟫|≤B*R*‖fderiv ℝ X z v‖ := by
    let N := euclideanUnitChartNormal Y z
    have orth : ⟪N,fderiv ℝ X z v⟫=0 := by
      rw [(fd hz).fderiv]
      exact tube_unit_normal_tangent (data z hz).2 v
    have vdist : ‖V-N‖≤B*R := by
      rw [norm_sub_rev]
      exact (variation hz).trans (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hz).le bpos)
    have a : ⟪V-N,fderiv ℝ X z v⟫=⟪V,fderiv ℝ X z v⟫ := by rw [inner_sub_left,orth,sub_zero]
    rw [←a]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right vdist (norm_nonneg _))
  have slab {z : ℂ} (hz : z∈ball (0:ℂ) R) : |⟪V,X z-X 0⟫|≤B*R^2 := by
    let h := fun t : ℝ => ⟪V,X (t • z)⟫
    let hv := fun t : ℝ => ⟪V,fderiv ℝ X (t • z) z⟫
    have derivAt (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : HasDerivAt h (hv t) t := by
      have htz := smul_mem_centered_ball_of_mem_unit_interval hz ht
      have hd := (fd htz).differentiableAt.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).smul_const z)
      simpa only [h,hv,Function.comp_def,id_eq,one_smul,innerSL_apply_apply] using
        ((innerSL ℝ V).hasFDerivAt.comp_hasDerivAt t hd)
    have estimate (t : ℝ) (ht : t∈Ico (0:ℝ) 1) : ‖hv t‖≤B*R^2 := by
      have htz := smul_mem_centered_ball_of_mem_unit_interval hz (Ico_subset_Icc_self ht)
      have b : ‖fderiv ℝ X (t • z) z‖≤R := by
        rw [(fd htz).fderiv]
        exact (speed z hz t (Ico_subset_Icc_self ht)).trans (mem_ball_zero_iff.mp hz).le
      calc ‖hv t‖ = |⟪V,fderiv ℝ X (t • z) z⟫| := Real.norm_eq_abs _
           _ ≤ B*R*‖fderiv ℝ X (t • z) z‖ := tangent htz z
           _ ≤ B*R*R := mul_le_mul_of_nonneg_left b (mul_nonneg bpos Rp.le)
           _ = _ := by ring
    have a := norm_image_sub_le_of_norm_deriv_le_segment' (fun t ht => (derivAt t ht).hasDerivWithinAt)
      estimate 1 (right_mem_Icc.mpr zero_le_one)
    simpa [h,Real.norm_eq_abs,inner_sub_right] using a
  have smooth : ContDiffOn ℝ ∞ X (ball 0 R) := fun z hz =>
    (coordinateToEuclidean.contDiff.contDiffAt.comp z (data z hz).1).contDiffWithinAt
  obtain ⟨s,zero,spec⟩ := quantitative_projected_immersion_section (a := (0:ℂ)) (D := 1) unit
    Rp (by norm_num) positive (by linarith) smooth (fun z hz v => by
      rw [(fd hz).fderiv,one_mul]; exact lower z hz v) (fun z hz v => by
      rw [real_inner_comm]
      calc _ ≤ B*R*‖fderiv ℝ X z v‖ := tangent hz v
           _ ≤ (1/2:ℝ)*‖fderiv ℝ X z v‖ := mul_le_mul_of_nonneg_right tilt (norm_nonneg _)
           _ = _ := by ring)
  refine ⟨unit,s,zero,?_⟩
  intro u hu
  obtain ⟨inside,right,_,cs,_⟩ := spec u hu
  exact ⟨inside,right,cs,slab (ball_subset_ball (by linarith) inside)⟩
end
end TwoAxisHelicoid.Paper
