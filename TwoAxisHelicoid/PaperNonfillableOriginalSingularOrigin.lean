import TwoAxisHelicoid.PaperConformalFillOfTransverseOriginalEnd
import TwoAxisHelicoid.FlatMinimalSurfacePlane
import TwoAxisHelicoid.PaperTwoAxisNonflat
import TwoAxisHelicoid.PaperBlowdownSingularSet

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- Without any axes, failure of the specified conformal filling already
forces genuine nonzero curvature, because an everywhere-flat surface has
one global normal and hence an everywhere transverse projection. -/
theorem raw_no_fill_has_a_curved_material_point
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (no:letI:=S
      ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M)):
    ∃p:s.carrier,0<surfaceCurvatureScale s.position p:=by
  let _:=punctured_torus_is_path_connected s.modelTorus
  let : ConnectedSpace s.carrier:=
    s.topologicalType.symm.surjective.connectedSpace s.topologicalType.symm.continuous
  let o:=s.topologicalType.symm (Classical.arbitrary (PuncturedPeriodTorus s.modelTorus))
  obtain ⟨nc,un,orth⟩:=original_geometric_normal_in_physical_chart s hs normal
  by_contra! flat
  have zero(p:s.carrier):surfaceCurvatureScale s.position p=0:=le_antisymm (flat p) (surfaceCurvatureScale_nonnegative _ _)
  obtain ⟨equal,_⟩:=minimal_zero_curvature_affine_plane s.closedEmbedding.isEmbedding
    s.regular_charts s.minimal nc un orth zero o
  apply no
  apply paper_construction_2_9_part_2_of_original_transverse_end s hs normal hS (un o) (R:=0) zero_lt_one
  intro p _
  change 1≤|inner ℝ ((N ∘ coordinateToEuclidean ∘ s.position) o) ((N ∘ coordinateToEuclidean ∘ s.position) p)|
  rw [equal p,real_inner_self_eq_norm_sq]
  change 1≤|‖N ((coordinateToEuclidean ∘ s.position) o)‖^2|
  rw [un o,one_pow,abs_one]

/-- On every shrinking blowdown the origin is a genuine curvature singular
point, without any reflection or original straight-line hypothesis. -/
theorem raw_no_fill_blowdown_singular_origin
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (no:letI:=S
      ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
    (a : ℕ → ℝ) (positive : ∀ n, 0<a n) (shrinks : Tendsto a atTop (𝓝 0))
    {S : Set E3}
    (regular : ∀ x∉S, ∃ V∈𝓝 x, ∃ K : ℝ, ∀ᶠ n in atTop,
      ∀ p : s.carrier, a n • coordinateToEuclidean (s.position p)∈V →
        surfaceCurvatureScale (fun q => a n • s.position q) p≤K) : (0:E3)∈S := by
  obtain ⟨p,curved⟩:=raw_no_fill_has_a_curved_material_point s hs normal hS no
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
#print axioms TwoAxisHelicoid.Paper.raw_no_fill_blowdown_singular_origin
