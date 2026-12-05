import TwoAxisHelicoid.PaperEverySufficientlyLargeOriginalCurvatureRadiusProductAllowsShortMaterialPathsToAllOrientedNormalCapsSimultaneously
import TwoAxisHelicoid.SurfacePositiveDilation
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Function Filter Metric Topology
open scoped Topology Manifold ContDiff RealInnerProductSpace

/-- A uniform multiple of the inverse curvature suffices, at every
positive dilation, from the specified material core itself. -/
theorem every_original_material_curvature_core_with_exterior_room_reaches_every_oriented_normal_cap_within_a_fixed_multiple_of_its_own_curvature_length
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S) (ε:ℝ) (ep:0<ε):
    ∃A C:ℝ,0≤A ∧ 0<C ∧ ∀a:ℝ,0<a →
      let X:=fun w=>a • coordinateToEuclidean (s.position w)
      let κ:=surfaceCurvatureScale (fun w=>a • s.position w)
      ∀p:s.carrier,0<κ p → a*A+C/κ p<‖X p‖ → ∀n:E3,‖n‖=1 →
        ∃q:s.carrier,HasShortPhysicalPath X p q (C/κ p) ∧ dist (N (coordinateToEuclidean (s.position q))) n<ε:=by
  obtain ⟨A,B,an,bp,hit⟩:=a_single_exterior_seed_with_large_curvature_radius_product_has_short_material_paths_to_every_oriented_normal_cap s hs normal hS ε ep
  let C:=B+1
  have cp:0<C:=by dsimp [C];linarith
  refine ⟨A,C,an,cp,?_⟩
  intro a ap X κ p kp exterior n un
  have scale:κ p=surfaceCurvatureScale s.position p/a:=by
    simpa only [sub_zero] using positive_surface_dilation_curvature s.regular_charts s.minimal ap 0 p
  let r:=C/κ p/a
  have rp:0<r:=div_pos (div_pos cp kp) ap
  have ar:r*a=C/κ p:=div_mul_cancel₀ _ ap.ne'
  have outside:A+r<‖coordinateToEuclidean (s.position p)‖:=by
    apply (mul_lt_mul_iff_left₀ ap).mp
    rw [add_mul,ar]
    change a*A+C/κ p<‖a • coordinateToEuclidean (s.position p)‖ at exterior
    rw [norm_smul,Real.norm_of_nonneg ap.le] at exterior
    linarith
  have cur:surfaceCurvatureScale s.position p=κ p*a:=(div_mul_cancel₀ _ ap.ne' ▸ congrArg (·*a) scale).symm
  have eq:r*surfaceCurvatureScale s.position p=C:=by rw [cur];dsimp [r];field_simp
  have high:B<r*surfaceCurvatureScale s.position p:=by rw [eq];dsimp [C];linarith
  obtain ⟨q,short,angle⟩:=hit p r rp outside high n un
  have metric(w z:s.carrier):dist (X w) (X z)=a*dist (coordinateToEuclidean (s.position w)) (coordinateToEuclidean (s.position z)):=by
    change dist (a • _) (a • _)=_
    rw [dist_eq_norm,←smul_sub,norm_smul,Real.norm_of_nonneg ap.le,dist_eq_norm]
  exact ⟨q,(mul_comm a r ▸ ar) ▸ HasShortPhysicalPath.of_dist_scale ap metric short,angle⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_original_material_curvature_core_with_exterior_room_reaches_every_oriented_normal_cap_within_a_fixed_multiple_of_its_own_curvature_length
