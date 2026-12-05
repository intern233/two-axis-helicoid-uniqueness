import TwoAxisHelicoid.PaperTheSameInitiallyDetachedFirstMergerSeedProducesAnImmersedHarmonicLimitDiskThroughTheNormalizedOriginAlongTheOriginalBlowdownUltrafilter
import TwoAxisHelicoid.PaperUniformTrueEquatorialProjectionChartsLiftEverySmallComplexDisplacementAtEveryDistantMaterialRadius
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace
private theorem axis_of_zero_projection {n:E3}(nu:‖n‖=1) {v:E3}(null:concentrationPlaneProjection nu v=0):
    v=inner ℝ v n • n := by
  have h:=(the_oriented_normal_plane_coordinate_preserves_projection_lengths_and_removes_the_axial_component nu v).1
  rw [null,norm_zero,eq_comm,norm_eq_zero,fixedNormalProjection_apply] at h
  exact sub_eq_zero.mp h
/-- Projection onto the tangent plane is nonsingular at the center of an immersed disk contained in that plane. -/
theorem the_central_projected_differential_of_a_planar_immersed_limit_disk_is_a_linear_equivalence {n:E3}(nu:‖n‖=1)
    {F:ℂ→Fin 3→ℝ}(diff:DifferentiableAt ℝ F 0)(inj:Injective (fderiv ℝ F 0))
    (flat:∀ᶠ z in 𝓝 (0:ℂ),inner ℝ n (coordinateToEuclidean (F z))=0) :
    ∃E:ℂ≃L[ℝ]ℂ,(E:ℂ→L[ℝ]ℂ)=(concentrationPlaneProjection nu).comp (coordinateToEuclidean.comp (fderiv ℝ F 0)) := by
  let D:=coordinateToEuclidean.comp (fderiv ℝ F 0)
  let P:=concentrationPlaneProjection nu
  have jet:=((innerSL ℝ n).hasFDerivAt.comp 0 (coordinateToEuclidean.hasFDerivAt.comp 0 diff.hasFDerivAt))
  have ev : (fun _ : ℂ => (0:ℝ)) =ᶠ[𝓝 (0:ℂ)] ((innerSL ℝ n) ∘ coordinateToEuclidean ∘ F) := flat.mono (fun z hz=>hz.symm)
  have zero : (innerSL ℝ n).comp D=0 := (jet.congr_of_eventuallyEq ev).unique (hasFDerivAt_const (0:ℝ) (0:ℂ))
  have ji : Injective (P.comp D):=by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    have nv : inner ℝ n (D v)=0 := congrArg (fun T:ℂ→L[ℝ]ℝ=>T v) zero
    change P (D v)=0 at hv
    have un : D v=0 := by rw [axis_of_zero_projection nu hv,real_inner_comm,nv,zero_smul]
    apply inj
    have h:=congrArg surfaceCartesianEquiv un
    simpa only [D,ContinuousLinearMap.comp_apply,surfaceCartesian_toEuclidean,map_zero] using h
  let E:ℂ≃L[ℝ]ℂ:=(LinearEquiv.ofBijective (P.comp D).toLinearMap ⟨ji,LinearMap.injective_iff_surjective.mp ji⟩).toContinuousLinearEquiv
  exact ⟨E,rfl⟩
/-- The true unit normal must have a nonzero component along the projection axis at each surjective projected material parameter. -/
theorem a_surjective_projected_differential_on_a_genuine_material_parameter_forces_the_original_geometric_normal_to_be_transverse {s:PaperSurface}{N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {n:E3}(nu:‖n‖=1){a:ℝ}(ap:0<a){ψ:ℂ→s.carrier}{z:ℂ}
    (diff:DifferentiableAt ℝ (fun w=>a • s.position (ψ w)) z)
    (sur:Surjective ((concentrationPlaneProjection nu).comp (coordinateToEuclidean.comp (fderiv ℝ (fun w=>a • s.position (ψ w)) z)))) :
    inner ℝ n (N (coordinateToEuclidean (s.position (ψ z))))≠0 := by
  let A:=coordinateToEuclidean.comp (fderiv ℝ (fun w=>a • s.position (ψ w)) z)
  let v:=N (coordinateToEuclidean (s.position (ψ z)))
  have uv:‖v‖=1:=normal.unit _ ⟨ψ z,rfl⟩
  have d:=((coordinateToEuclidean.hasFDerivAt.comp z diff.hasFDerivAt).const_smul a⁻¹)
  have live(w:ℂ):a⁻¹ • coordinateToEuclidean (a • s.position (ψ w))∈s.image:=by rw [map_smul,inv_smul_smul₀ ap.ne'];exact ⟨ψ w,rfl⟩
  have nv(w:ℂ):inner ℝ (A w) v=0:=by
    have eq:=normal.perpendicular _ z _ d (.of_forall live) w
    change inner ℝ (a⁻¹ • A w) (N (a⁻¹ • coordinateToEuclidean (a • s.position (ψ z))))=0 at eq
    rw [map_smul,inv_smul_smul₀ ap.ne',real_inner_smul_left] at eq
    exact (mul_eq_zero.mp eq).resolve_left (inv_ne_zero ap.ne')
  intro perp
  obtain ⟨w,eq⟩:=sur (concentrationPlaneProjection nu v)
  have null:concentrationPlaneProjection nu (A w-v)=0:=by rw [map_sub,show concentrationPlaneProjection nu (A w)=_ from eq,sub_self]
  have axis:=congrArg (fun b:E3=>inner ℝ b v) (axis_of_zero_projection nu null)
  change inner ℝ n v=0 at perp
  rw [inner_sub_left,nv,real_inner_self_eq_norm_sq,uv,one_pow,real_inner_smul_left,perp,mul_zero] at axis
  norm_num at axis
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_central_projected_differential_of_a_planar_immersed_limit_disk_is_a_linear_equivalence
#print axioms TwoAxisHelicoid.Paper.a_surjective_projected_differential_on_a_genuine_material_parameter_forces_the_original_geometric_normal_to_be_transverse
