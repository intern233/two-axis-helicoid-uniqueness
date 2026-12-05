import TwoAxisHelicoid.PaperAllDirectionalComplexHeightsOfOneActualNonfillableCollarVaryUniformlyOnCompactsAndTheirWholeHighRegularPlaneLevelsAreProperWithOneRealConjugateCoordinate
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped Topology RealInnerProductSpace
namespace OriginalSphereCountingCollar
variable {M:Set E3}(B:OriginalSphereCountingCollar M)
theorem outer_physical_shell_compact (closed:IsClosed M){D:ℝ}(bd:B.bound<D)(R:ℝ):
    IsCompact {p:B.region|D≤‖B.X p.val‖ ∧ ‖B.X p.val‖≤R}:=by
  apply B.embedding.isInducing.isCompact_iff.mpr
  let A:Set E3:=closedBall 0 R∩M∩{q:E3|D≤‖q‖}
  have eq:(fun p:B.region=>B.X p.val) '' {p:B.region|D≤‖B.X p.val‖ ∧ ‖B.X p.val‖≤R}=A:=by
    ext x
    constructor
    · rintro ⟨p,⟨lo,hi⟩,rfl⟩
      exact ⟨⟨mem_closedBall_zero_iff.mpr hi,B.inside _ p.property⟩,lo⟩
    · rintro ⟨⟨room,inside⟩,big⟩
      obtain ⟨p,pu,hp⟩:=B.outer x inside (bd.trans_le big)
      exact ⟨⟨p,pu⟩,by change D≤‖B.X p‖ ∧ ‖B.X p‖≤R;rw [hp];exact ⟨big,mem_closedBall_zero_iff.mp room⟩,hp⟩
  rw [eq]
  exact ((isCompact_closedBall (0:E3) R).inter_right closed).inter_right (isClosed_le continuous_const continuous_norm)
theorem all_unit_normal_directions_share_one_finite_bound_for_their_true_conjugates_on_each_fixed_outer_spatial_sphere_of_the_same_collar
    (closed:IsClosed M){D:ℝ}(bd:B.bound<D):
    ∃Q:ℝ,∀m:E3,‖m‖=1 → ∀p:B.region,‖B.X p.val‖=D → (directionalComplexHeightOnOriginalCollar B.W m p.val).im≤Q:=by
  let K:={p:B.region|D≤‖B.X p.val‖ ∧ ‖B.X p.val‖≤D}
  have compact:IsCompact K:=B.outer_physical_shell_compact closed bd D
  have cb(k:Fin 3):Continuous (fun p:B.region=>B.W k p.val):=continuousOn_iff_continuous_domRestrict.mp (B.analytic k).continuousOn
  choose A bound using fun k=>compact.exists_bound_of_continuousOn (cb k).continuousOn
  refine ⟨∑k,A k,?_⟩
  intro m unit p pe
  have mem:p∈K:=⟨pe.ge,pe.le⟩
  apply (Complex.im_le_norm _).trans
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro k _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have bd':|m k|≤1:=by simpa only [Real.norm_eq_abs,unit] using PiLp.norm_apply_le m k
  exact (mul_le_of_le_one_left (norm_nonneg _) bd').trans (bound k p mem)
end OriginalSphereCountingCollar
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.OriginalSphereCountingCollar.all_unit_normal_directions_share_one_finite_bound_for_their_true_conjugates_on_each_fixed_outer_spatial_sphere_of_the_same_collar
