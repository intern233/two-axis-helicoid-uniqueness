import TwoAxisHelicoid.AnnulusBoundarySector
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex

/-- A univalent holomorphic square ends on a positive inner circle. -/
theorem positive_inner_circle_square {r R:ℝ} (hr:0<r) (hrR:r<R):
    ∃E:ℂ→ℂ,(∀p∈openComplexUnitSquare,DifferentiableAt ℂ E p) ∧
      InjOn E openComplexUnitSquare ∧
      (∀p∈openComplexUnitSquare,r<‖E p‖ ∧ ‖E p‖<R) ∧
      ∀y:ℝ,Tendsto (fun t:ℝ=>‖E ⟨t,y⟩‖) (𝓝[<] 1) (𝓝 r):=by
  have rp:0<R:=hr.trans hrR
  obtain ⟨d,dp,one,image⟩:=annulusBoundarySector_maps (inv_pos.mpr hr) (inv_lt_inv₀ rp hr |>.mpr hrR)
  let F:=annulusBoundarySector r⁻¹ d
  let E:=fun z=>(F z)⁻¹
  have nz(p:ℂ)(hp:p∈openComplexUnitSquare):F p≠0:=norm_pos_iff.mp ((inv_pos.mpr rp).trans (image p hp).1)
  refine ⟨E,fun p hp=>(annulusBoundarySector_hasDerivAt r⁻¹ d p).differentiableAt.inv (nz p hp),?_,?_,?_⟩
  · exact inv_injective.injOn.comp (annulusBoundarySector_injOn (inv_pos.mpr hr) dp one) (fun _ _=>mem_univ _)
  · intro p hp
    have q:=image p hp
    change r<‖(F p)⁻¹‖ ∧ ‖(F p)⁻¹‖<R
    rw [norm_inv]
    have fp:=norm_pos_iff.mpr (nz p hp)
    exact ⟨by simpa only [inv_inv] using (inv_lt_inv₀ (inv_pos.mpr hr) fp).mpr q.2,
      by simpa only [inv_inv] using (inv_lt_inv₀ fp (inv_pos.mpr rp)).mpr q.1⟩
  · intro y
    simpa only [E,F,norm_inv,inv_inv] using (annulusBoundarySector_radius_limit (inv_pos.mpr hr) d y).inv₀ (inv_ne_zero hr.ne')
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.positive_inner_circle_square
