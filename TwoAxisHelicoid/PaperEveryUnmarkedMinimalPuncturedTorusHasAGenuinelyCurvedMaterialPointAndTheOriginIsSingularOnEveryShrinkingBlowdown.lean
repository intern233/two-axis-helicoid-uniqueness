import TwoAxisHelicoid.PaperEveryUnmarkedMinimalPuncturedTorusApproachesEveryPhysicalNormalEquatorArbitrarilyFarOut
import TwoAxisHelicoid.PaperGeometricInducedAtlas
import TwoAxisHelicoid.PaperRawImageUnitNormal
import TwoAxisHelicoid.PaperBlowdownSingularOrigin
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- Every unmarked paper surface has a genuine curved material point,
since a constant physical normal would omit its own equator entirely. -/
theorem every_unmarked_original_minimal_punctured_torus_has_a_point_of_strictly_positive_original_curvature
    (s:PaperSurface):∃p:s.carrier,0<surfaceCurvatureScale s.position p:=by
  have raw:IsEmbeddedMinimalPuncturedTorus s.image:=⟨s,rfl⟩
  obtain ⟨N,normal⟩:=raw_punctured_torus_has_geometric_unit_normal raw
  obtain ⟨S,str⟩:=geometric_unit_normal_has_induced_atlas raw normal
  obtain ⟨nc,un,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  let _:=punctured_torus_is_path_connected s.modelTorus
  let :ConnectedSpace s.carrier:=s.topologicalType.symm.surjective.connectedSpace s.topologicalType.symm.continuous
  let o:=s.topologicalType.symm (Classical.arbitrary (PuncturedPeriodTorus s.modelTorus))
  by_contra! no
  have flat(p:s.carrier):surfaceCurvatureScale s.position p=0:=le_antisymm (no p) (surfaceCurvatureScale_nonnegative _ _)
  obtain ⟨constant,_⟩:=minimal_zero_curvature_affine_plane s.closedEmbedding.isEmbedding s.regular_charts s.minimal nc un orth flat o
  let m:=(N ∘ coordinateToEuclidean ∘ s.position) o
  obtain ⟨p,_,near⟩:=every_unmarked_original_minimal_punctured_torus_has_arbitrarily_far_normals_near_each_equator s rfl normal str m (un o) 0 1 zero_lt_one
  have eq:N (coordinateToEuclidean (s.position p))=m:=constant p
  rw [eq,real_inner_self_eq_norm_sq,show ‖m‖=1 from un o,one_pow,abs_one] at near
  exact (lt_irrefl _) near

/-- The collapsed core is a genuine curvature point on every shrinking
blowdown, without axes or any conformal filling assumptions. -/
theorem the_origin_is_a_curvature_singularity_of_every_actual_shrinking_blowdown_of_every_unmarked_original_minimal_punctured_torus
    (s:PaperSurface){a:ℕ→ℝ}(positive:∀i,0<a i)(shrinks:Tendsto a atTop (𝓝 0))
    {S:Set E3}(regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B): (0:E3)∈S:=by
  obtain ⟨p,curved⟩:=every_unmarked_original_minimal_punctured_torus_has_a_point_of_strictly_positive_original_curvature s
  have positiveLimit : Tendsto a atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨shrinks,Eventually.of_forall positive⟩
  have inverse := tendsto_inv_nhdsGT_zero.comp positiveLimit
  have diverges := inverse.const_mul_atTop curved
  have actual : Tendsto (fun n => surfaceCurvatureScale (fun q => a n • s.position q) p) atTop atTop := by
    have equal (n : ℕ) : surfaceCurvatureScale (fun q => a n • s.position q) p=
        surfaceCurvatureScale s.position p*(a n)⁻¹ := by
      simpa only [sub_zero,div_eq_mul_inv] using positive_surface_dilation_curvature
        s.regular_charts s.minimal (positive n) 0 p
    simpa only [equal,Function.comp_def] using diverges
  have converges : Tendsto (fun n => a n • coordinateToEuclidean (s.position p)) atTop (𝓝 (0:E3)) := by
    simpa only [zero_smul] using shrinks.smul_const (coordinateToEuclidean (s.position p))
  exact curvature_blowup_seed_mem_singular regular (fun _ => p) converges actual
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_unmarked_original_minimal_punctured_torus_has_a_point_of_strictly_positive_original_curvature
#print axioms TwoAxisHelicoid.Paper.the_origin_is_a_curvature_singularity_of_every_actual_shrinking_blowdown_of_every_unmarked_original_minimal_punctured_torus
