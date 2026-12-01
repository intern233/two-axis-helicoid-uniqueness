import TwoAxisHelicoid.PrescribedPlanarSchoenflies
import TwoAxisHelicoid.PlaneCircleWinding

/-! The winding of an embedded plane circle about a point outside it is
zero or a unit. This is proved from the parameter-preserving Schoenflies
homeomorphism and actual integer degrees, not assumed as a Jordan theorem. -/
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Function Metric Topology Bornology
open scoped Topology
set_option maxHeartbeats 1400000

theorem embedded_plane_circle_winding_unit_or_zero
    (u : OrientationCircle → ℂ) (hu : IsEmbedding u) (hne : ∀ a,u a≠0)
    {n : ℤ} (hn : HasOrientationCircleDegree (fun a => planeOrientationDirection (u a)) n) :
    n=0 ∨ n=1 ∨ n= -1 := by
  let g : sphere (0 : ℂ) 1 → ℂ := u ∘ orientationCircleHomeomorph.symm
  have hg : IsEmbedding g := hu.comp orientationCircleHomeomorph.symm.isEmbedding
  obtain ⟨H,hH⟩ := planar_schoenflies_between_parametrizations g Subtype.val hg IsEmbedding.subtypeVal
  have ray (a : OrientationCircle) : H (u a)=orientationRay a := by
    have he := hH (orientationCircleHomeomorph a)
    change H (u (orientationCircleHomeomorph.symm (orientationCircleHomeomorph a)))=orientationRay a at he
    simpa only [Homeomorph.symm_apply_apply] using he
  have outside : ‖H 0‖≠1 := by
    intro hnorm
    let c : Circle := ⟨H 0,by change H 0∈sphere (0 : ℂ) 1; exact mem_sphere_zero_iff_norm.mpr hnorm⟩
    have he := ray (orientationCircleHomeomorph.symm c)
    have he' : H (u (orientationCircleHomeomorph.symm c))=H 0 := by
      simpa only [orientationRay,Homeomorph.apply_symm_apply] using he
    exact hne _ (H.injective he')
  obtain ⟨m,hm,R,hR,hdegree⟩ :=
    openPartialHomeomorph_orientation_sign H.toOpenPartialHomeomorph (p:=0) (by simp)
  obtain ⟨B,hB⟩ := (isCompact_range hu.continuous).isBounded.exists_norm_le
  let T := max (B+1) R
  let s := R/2
  have hs : s∈Ioo (0 : ℝ) T :=
    ⟨half_pos hR,(half_lt_self hR).trans_le (le_max_right _ _)⟩
  have hc : HasOrientationCircleDegree
      (fun a => planeOrientationDirection (H (u a)-H 0)) (m*n) := by
    simpa only [zero_add] using circle_degree_of_radial_composition hs H.continuous.continuousOn
      H.injective.injOn hu.continuous hne
      (fun a => (hB _ (mem_range_self a)).trans_lt
        ((lt_add_one B).trans_le (le_max_left _ _)))
      (hdegree s ⟨half_pos hR,half_lt_self hR⟩) hn
  have hc' : HasOrientationCircleDegree
      (fun a => planeOrientationDirection (orientationRay a-H 0)) (m*n) := by
    simpa only [ray] using hc
  rcases lt_or_gt_of_ne outside with hin | hout
  · have hd : HasOrientationCircleDegree
        (fun a => planeOrientationDirection (orientationRay a-H 0)) 1 := by
      apply circle_degree_small_perturbation (orientationRay_continuous.sub continuous_const)
        orientationRay_continuous
      · have he : (fun a => planeOrientationDirection (orientationRay a))=id := by
          funext a
          change planeOrientationDirection (orientationRay a)=a
          simpa only [one_smul] using planeOrientationDirection_scaled_ray zero_lt_one a
        rw [he]
        exact orientationCircle_degree_id
      · intro a
        change ‖orientationRay a-H 0-orientationRay a‖<‖orientationRay a‖
        rw [sub_sub_cancel_left,norm_neg,orientationRay_norm]
        exact hin
    have he := hc'.unique hd
    rcases hm with rfl | rfl
    · exact Or.inr (Or.inl (by simpa using he))
    · exact Or.inr (Or.inr (by linarith))
  · have hd : HasOrientationCircleDegree
        (fun a => planeOrientationDirection (orientationRay a-H 0)) 0 := by
      apply circle_degree_small_perturbation (orientationRay_continuous.sub continuous_const)
        (continuous_const (y:= -H 0)) (orientationCircle_degree_const _)
      intro a
      change ‖orientationRay a-H 0-(-H 0)‖<‖-H 0‖
      rw [sub_neg_eq_add,sub_add_cancel,norm_neg,orientationRay_norm]
      exact hout
    have he := hc'.unique hd
    rcases hm with rfl | rfl
    · exact Or.inl (by simpa using he)
    · exact Or.inl (by linarith)

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.embedded_plane_circle_winding_unit_or_zero
