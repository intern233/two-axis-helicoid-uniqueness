import TwoAxisHelicoid.PaperDeepNoncoreRadiusSequence
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Manifold
open scoped Topology RealInnerProductSpace
theorem original_radial_critical_point_has_radial_normal (s:PaperSurface) {N:E3→E3} (normal:IsGeometricUnitNormalField s.image N)
    (p:s.carrier) (positive:0<‖coordinateToEuclidean (s.position p)‖)
    (critical:∀v:ℂ,inner ℝ (coordinateToEuclidean (s.position p)) (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p) v))=0):
    let X:=coordinateToEuclidean (s.position p)
    let n:=‖X‖⁻¹ • X
    ‖n‖=1 ∧ (N X=n ∨ N X= -n):=by
  intro X n
  have unit:‖n‖=1:=by change ‖‖X‖⁻¹ • X‖=1;rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ positive.ne']
  obtain ⟨_,un,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  let T:=coordinateToEuclidean.comp (fderiv ℝ (s.position ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p))
  have inj:Injective T:=surfaceCartesianEquiv.symm.injective.comp (s.regular_charts p _ ((chartAt ℂ p).map_source (mem_chart_source ℂ p))).2
  refine ⟨unit,regular_plane_unit_normal_choices inj unit (un p) ?_ (orth p)⟩
  intro v
  change inner ℝ (T v) (‖X‖⁻¹ • X)=0
  rw [real_inner_smul_right]
  exact mul_eq_zero_of_right _ ((real_inner_comm _ _).trans (critical v))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.original_radial_critical_point_has_radial_normal

