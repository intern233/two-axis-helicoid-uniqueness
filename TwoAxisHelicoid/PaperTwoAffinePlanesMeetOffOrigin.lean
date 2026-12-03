import TwoAxisHelicoid.PaperParallelLeafClosure
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology InnerProductSpace
open scoped Topology Manifold ContDiff RealInnerProductSpace
noncomputable section

/-- Two homogeneous real plane equations in three-space have a
nonzero common direction. -/
theorem two_real_normal_planes_have_nonzero_common_direction (m n:E3) (um:‖m‖=1) :
    ∃ z:E3,z≠0 ∧ ⟪z,m⟫_ℝ=0 ∧ ⟪z,n⟫_ℝ=0 := by
  let K:=normalReferencePlane m
  let f:K→ₗ[ℝ]ℝ:=(innerSL ℝ n).toLinearMap.comp K.subtype
  have bad:¬Injective f := by
    intro inj
    have h:=LinearMap.finrank_le_finrank_of_injective inj
    change Module.finrank ℝ (normalReferencePlane m)≤Module.finrank ℝ ℝ at h
    rw [normalReferencePlane_finrank um,Module.finrank_self] at h
    omega
  unfold Function.Injective at bad
  push Not at bad
  obtain ⟨u,v,same,ne⟩:=bad
  refine ⟨(u:E3)-(v:E3),sub_ne_zero.mpr (fun eq=>ne (Subtype.ext eq)),?_,?_⟩
  · rw [inner_sub_left,(normalReferencePlane_mem m _).mp u.property,(normalReferencePlane_mem m _).mp v.property,sub_self]
  · rw [real_inner_comm,inner_sub_right,sub_eq_zero]
    exact same

/-- Two nonparallel planes meet away from the origin. This form uses
a displayed tangent vector of the second plane transversal to the
first. -/
theorem affine_planes_meet_off_origin_of_transverse_direction (x y m n v:E3) (um:‖m‖=1)
    (flat:⟪v,m⟫_ℝ=0) (cross:⟪v,n⟫_ℝ≠0) :
    ∃ z:E3,z≠0 ∧ ⟪z,m⟫_ℝ=⟪y,m⟫_ℝ ∧ ⟪z,n⟫_ℝ=⟪x,n⟫_ℝ := by
  let t:=(⟪x,n⟫_ℝ-⟪y,n⟫_ℝ)/⟪v,n⟫_ℝ
  let z:=y+t • v
  have zm:⟪z,m⟫_ℝ=⟪y,m⟫_ℝ:=by simp [z,inner_add_left,real_inner_smul_left,flat]
  have zn:⟪z,n⟫_ℝ=⟪x,n⟫_ℝ:=by
    rw [show z=y+t • v from rfl,inner_add_left,real_inner_smul_left]
    dsimp [t];field_simp;ring
  by_cases nz:z=0
  · obtain ⟨w,wn,wm,wp⟩:=two_real_normal_planes_have_nonzero_common_direction m n um
    simp only [nz,inner_zero_left] at zm zn
    exact ⟨w,wn,wm.trans zm,wp.trans zn⟩
  · exact ⟨z,nz,zm,zn⟩
end
end TwoAxisHelicoid.Paper
