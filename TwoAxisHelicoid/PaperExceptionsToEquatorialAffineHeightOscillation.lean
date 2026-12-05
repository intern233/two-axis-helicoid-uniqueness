import TwoAxisHelicoid.PaperAllRealAffineHeightsUnboundedOnACountableFamilyOfExactRadii
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Matrix
open scoped Topology Manifold ContDiff RealInnerProductSpace

/-- Vanishing on the equator forces this actual orthogonal-frame
height to be a nonzero multiple of latitude in the perpendicular axis. -/
theorem frame_annihilating_the_unit_equator_is_a_nonzero_multiple_of_axial_height
    {m:E3}(mn:‖m‖=1)(U:E3≃ₗᵢ[ℝ]E3)
    (eq:∀v:E3,‖v‖=1→inner ℝ v m=0→(U v) 2=0):
    (U m) 2≠0 ∧ ∀x:E3,(U x) 2=inner ℝ x m*(U m) 2:=by
  have all(v:E3)(orth:inner ℝ v m=0):(U v) 2=0:=by
    by_cases e:v=0
    · simp [e]
    have nn:0<‖v‖:=norm_pos_iff.mpr e
    have unit:‖‖v‖⁻¹ • v‖=1:=by rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr nn).le,inv_mul_cancel₀ nn.ne']
    have h:=eq _ unit (by rw [real_inner_smul_left,orth,mul_zero])
    rw [map_smul] at h
    change ‖v‖⁻¹*(U v) 2=0 at h
    exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero nn.ne')
  have law(x:E3):(U x) 2=inner ℝ x m*(U m) 2:=by
    have ort:inner ℝ (x-inner ℝ x m • m) m=0:=by rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,mn,one_pow,mul_one,sub_self]
    have zero:=all _ ort
    rw [map_sub,map_smul] at zero
    exact sub_eq_zero.mp zero
  refine ⟨?_,law⟩
  intro bad
  let e:E3:=coordinateToEuclidean ![0,0,1]
  have h:=law (U.symm e)
  rw [U.apply_symm_apply,bad,mul_zero] at h
  exact one_ne_zero h
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.frame_annihilating_the_unit_equator_is_a_nonzero_multiple_of_axial_height
