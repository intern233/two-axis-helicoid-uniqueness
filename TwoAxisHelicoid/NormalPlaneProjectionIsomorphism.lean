import TwoAxisHelicoid.MinimalCurvatureProjectionSection
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace TwoAxisHelicoid
open Complex Set Metric Submodule Topology
open scoped RealInnerProductSpace

noncomputable def normalReferencePlane (n : SurfaceEuclideanSpace) :
    Submodule ℝ SurfaceEuclideanSpace := (ℝ ∙ n)ᗮ

theorem normalReferencePlane_mem (n u : SurfaceEuclideanSpace) :
    u ∈ normalReferencePlane n ↔ ⟪u,n⟫ = 0 :=
  mem_orthogonal_singleton_iff_inner_left

theorem normalReferencePlane_finrank {n : SurfaceEuclideanSpace} (unit : ‖n‖ = 1) :
    Module.finrank ℝ (normalReferencePlane n) = 2 := by
  have nonzero : n ≠ 0 := by intro h; simp [h] at unit
  let _ : Fact (Module.finrank ℝ SurfaceEuclideanSpace = 2+1) := ⟨finrank_euclideanSpace_fin⟩
  exact Submodule.finrank_orthogonal_span_singleton (n := 2) nonzero

theorem normalReferencePlane_projection {n : SurfaceEuclideanSpace} (unit : ‖n‖ = 1)
    (u : SurfaceEuclideanSpace) :
    ((normalReferencePlane n).orthogonalProjectionOnto u : SurfaceEuclideanSpace) =
      fixedNormalProjection n u := by
  rw [Submodule.coe_orthogonalProjectionOnto_apply, fixedNormalProjection_apply]
  exact surface_starProjection_from_normal (normalReferencePlane n) u n unit (normalReferencePlane_mem n)

/-- A tangent plane whose unit normal is within one quarter of the
reference normal projects with inverse physical length bound two. -/
theorem normal_plane_projection_length_lower {n₀ n u : SurfaceEuclideanSpace}
    (unit : ‖n₀‖ = 1) (near : ‖n - n₀‖ ≤ 1/4) (tangent : ⟪u,n⟫ = 0) :
    ‖u‖ ≤ 2 * ‖fixedNormalProjection n₀ u‖ := by
  have scalar : |⟪u,n₀⟫| ≤ ‖u‖ / 4 := by
    have h := abs_real_inner_le_norm u (n₀ - n)
    rw [inner_sub_right, tangent, sub_zero, norm_sub_rev] at h
    exact h.trans (by simpa only [div_eq_mul_inv, one_mul] using mul_le_mul_of_nonneg_left near (norm_nonneg u))
  have sum := norm_add_le (fixedNormalProjection n₀ u) (⟪u,n₀⟫ • n₀)
  have split : fixedNormalProjection n₀ u + ⟪u,n₀⟫ • n₀ = u := by
    rw [fixedNormalProjection_apply, projectedTangentVelocity]
    abel
  rw [split, norm_smul, Real.norm_eq_abs, unit, mul_one] at sum
  nlinarith [norm_nonneg (fixedNormalProjection n₀ u)]

/-- For an actual regular two-dimensional tangent differential, the
reference-plane projection is a linear isomorphism. Its inverse followed
by the spatial differential has a uniform norm bound. -/
theorem normal_plane_projected_differential_isomorphism
    {D : ℂ →L[ℝ] SurfaceEuclideanSpace} (injective : Function.Injective D)
    {n₀ n : SurfaceEuclideanSpace} (unit : ‖n₀‖ = 1) (near : ‖n - n₀‖ ≤ 1/4)
    (tangent : ∀ v : ℂ, ⟪D v,n⟫ = 0) :
    ∃ e : ℂ ≃L[ℝ] normalReferencePlane n₀,
      (e : ℂ →L[ℝ] normalReferencePlane n₀) = (normalReferencePlane n₀).orthogonalProjectionOnto.comp D ∧
      ∀ u : normalReferencePlane n₀, ‖D (e.symm u)‖ ≤ 2 * ‖u‖ := by
  let A := (normalReferencePlane n₀).orthogonalProjectionOnto.comp D
  have lower (v : ℂ) : ‖D v‖ ≤ 2 * ‖A v‖ := by
    have h := normal_plane_projection_length_lower unit near (tangent v)
    rw [← normalReferencePlane_projection unit] at h
    exact h
  have inj : Function.Injective A := by
    intro v w equal
    apply injective
    have bound := lower (v-w)
    rw [A.map_sub, equal, sub_self, norm_zero, mul_zero] at bound
    have zero := norm_le_zero_iff.mp bound
    simpa only [map_sub, sub_eq_zero] using zero
  have dimension : Module.finrank ℝ ℂ = Module.finrank ℝ (normalReferencePlane n₀) :=
    Complex.finrank_real_complex.trans (normalReferencePlane_finrank unit).symm
  have surjective : Function.Surjective A :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dimension).mp inj
  let e := (LinearEquiv.ofBijective A.toLinearMap ⟨inj, surjective⟩).toContinuousLinearEquiv
  refine ⟨e, rfl, ?_⟩
  intro u
  have h := lower (e.symm u)
  change ‖D (e.symm u)‖ ≤ 2 * ‖e (e.symm u)‖ at h
  simpa only [e.apply_symm_apply] using h

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.normal_plane_projection_length_lower
#print axioms TwoAxisHelicoid.normal_plane_projected_differential_isomorphism
