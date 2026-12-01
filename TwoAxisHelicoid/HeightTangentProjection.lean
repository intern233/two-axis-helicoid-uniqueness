import TwoAxisHelicoid.NormalPlaneProjectionIsomorphism

namespace TwoAxisHelicoid
open Complex Set Metric Submodule Topology
open scoped RealInnerProductSpace

/-- Small directional height on a tangent plane implies a lower bound
for its projection onto the horizontal reference plane. No orientation
choice for the surface normal is needed. -/
theorem height_controlled_projection_length_lower {n u : SurfaceEuclideanSpace}
    (unit : ‖n‖=1) (height : |⟪u,n⟫|≤‖u‖/2) :
    ‖u‖≤2*‖fixedNormalProjection n u‖ := by
  have sum := norm_add_le (fixedNormalProjection n u) (⟪u,n⟫ • n)
  have split : fixedNormalProjection n u + ⟪u,n⟫ • n=u := by
    rw [fixedNormalProjection_apply, projectedTangentVelocity]
    abel
  rw [split, norm_smul, Real.norm_eq_abs, unit, mul_one] at sum
  linarith

/-- Projection is an actual linear isomorphism on a regular surface
tangent plane when its height differential is at most half the physical
speed. The physical inverse has norm at most two. -/
theorem height_controlled_projected_differential_isomorphism
    {D : ℂ →L[ℝ] SurfaceEuclideanSpace} (injective : Function.Injective D)
    {n : SurfaceEuclideanSpace} (unit : ‖n‖=1)
    (height : ∀ v : ℂ, |⟪D v,n⟫|≤‖D v‖/2) :
    ∃ e : ℂ ≃L[ℝ] normalReferencePlane n,
      (e : ℂ →L[ℝ] normalReferencePlane n)=(normalReferencePlane n).orthogonalProjectionOnto.comp D ∧
      ∀ u : normalReferencePlane n, ‖D (e.symm u)‖≤2*‖u‖ := by
  let A := (normalReferencePlane n).orthogonalProjectionOnto.comp D
  have lower (v : ℂ) : ‖D v‖≤2*‖A v‖ := by
    have h := height_controlled_projection_length_lower unit (height v)
    rw [← normalReferencePlane_projection unit] at h
    exact h
  have inj : Function.Injective A := by
    intro v w equal
    apply injective
    have bound := lower (v-w)
    rw [A.map_sub, equal, sub_self, norm_zero, mul_zero] at bound
    have zero := norm_le_zero_iff.mp bound
    simpa only [map_sub, sub_eq_zero] using zero
  have dimension : Module.finrank ℝ ℂ=Module.finrank ℝ (normalReferencePlane n) :=
    Complex.finrank_real_complex.trans (normalReferencePlane_finrank unit).symm
  have onto : Function.Surjective A :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dimension).mp inj
  let e := (LinearEquiv.ofBijective A.toLinearMap ⟨inj, onto⟩).toContinuousLinearEquiv
  refine ⟨e, rfl, ?_⟩
  intro u
  have h := lower (e.symm u)
  change ‖D (e.symm u)‖≤2*‖e (e.symm u)‖ at h
  simpa only [e.apply_symm_apply] using h

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.height_controlled_projection_length_lower
#print axioms TwoAxisHelicoid.height_controlled_projected_differential_isomorphism
