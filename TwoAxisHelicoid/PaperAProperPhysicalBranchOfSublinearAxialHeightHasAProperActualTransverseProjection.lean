import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import TwoAxisHelicoid.PaperPhysicalPlanarDiskFamily

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- On any actual proper material branch with sublinear axial height,
the true perpendicular projection is proper, including the branch boundary. -/
theorem positional_sublinearity_forces_properness_of_the_true_planar_projection_on_the_closed_material_branch
    {Q:Type*}[TopologicalSpace Q][T2Space Q][CompactlyGeneratedSpace Q]
    (X:Q→E3)(proper:IsProperMap X){m:E3}(mu:‖m‖=1)(P:E3→L[ℝ]ℂ)
    (iso:∀v,‖fixedNormalProjection m v‖=‖P v‖)
    (control:∀ε>0,∃R>0,∀q:Q,R≤‖X q‖→|inner ℝ (X q) m|<ε*‖X q‖):
    IsProperMap (P ∘ X):=by
  obtain ⟨R,_,small⟩:=control (1/2) (by norm_num)
  have decomposition(v:E3):fixedNormalProjection m v+inner ℝ v m • m=v:=by rw [fixedNormalProjection_apply,projectedTangentVelocity,sub_add_cancel]
  have estimate(q:Q):‖X q‖ ≤ max R (2*‖P (X q)‖):=by
    by_cases far:R≤‖X q‖
    · have tr:=norm_add_le (fixedNormalProjection m (X q)) (inner ℝ (X q) m • m)
      rw [decomposition,iso,norm_smul,Real.norm_eq_abs,mu,mul_one] at tr
      exact (by linarith only [tr,small q far]:‖X q‖≤2*‖P (X q)‖).trans (le_max_right _ _)
    · exact (le_of_not_ge far).trans (le_max_left _ _)
  have cont:Continuous (P ∘ X):=P.continuous.comp proper.continuous
  refine isProperMap_iff_isCompact_preimage.mpr ⟨cont,?_⟩
  intro K ck
  obtain ⟨C,sub⟩:=ck.isBounded.subset_closedBall (0:ℂ)
  have big:=proper.isCompact_preimage (isCompact_closedBall (0:E3) (max R (2*C)))
  apply big.of_isClosed_subset (ck.isClosed.preimage cont)
  intro q hq
  apply mem_closedBall_zero_iff.mpr
  have pq:‖P (X q)‖≤C:=mem_closedBall_zero_iff.mp (sub hq)
  exact (estimate q).trans (max_le_max_left _ (by linarith))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.positional_sublinearity_forces_properness_of_the_true_planar_projection_on_the_closed_material_branch
