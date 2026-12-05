import TwoAxisHelicoid.PaperTheActualNormalsOfEveryProperlyEmbeddedUnmarkedMinimalPuncturedTorusApproachEveryPointOfTheUnitSphere
import TwoAxisHelicoid.ExteriorHeightEscape
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Function Filter Metric Topology
open scoped Topology Manifold ContDiff RealInnerProductSpace

/-- The positive and negative caps on any axis are both visited cofinally.
Connected compact tails force every interior signed latitude to be attained
exactly, arbitrarily far out, with no conformal assumption on the end. -/
theorem every_signed_interior_latitude_is_realized_exactly_at_infinity_on_every_unmarked_original_minimal_punctured_torus
    {M:Set E3} (raw:IsEmbeddedMinimalPuncturedTorus M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (n:E3) (unit:‖n‖=1) (c:ℝ) (hc:c∈Ioo (-1:ℝ) 1):
    ∃ᶠ p:M in cocompact M,inner ℝ n (N (p:E3))=c := by
  let F:=fun p:M=>N (p:E3)
  let f:=fun p:M=>inner ℝ n (F p)
  have osc (x y:E3): |inner ℝ n x-inner ℝ n y|≤dist x y := by
    rw [←inner_sub_right,dist_eq_norm]
    simpa only [unit,one_mul] using abs_real_inner_le_norm n (x-y)
  have above:∃ᶠ p:M in cocompact M, c<f p := by
    apply (the_unconditional_cluster_set_of_true_normals_at_infinity_of_any_unmarked_original_minimal_punctured_torus_is_the_entire_sphere raw normal hS n unit (1-c) (sub_pos.mpr hc.2)).mono
    intro p h
    have v:=(osc (F p) n).trans_lt h
    rw [real_inner_self_eq_norm_sq,unit,one_pow] at v
    dsimp [f];linarith [(abs_lt.mp v).1]
  have below:∃ᶠ p:M in cocompact M, f p<c := by
    apply (the_unconditional_cluster_set_of_true_normals_at_infinity_of_any_unmarked_original_minimal_punctured_torus_is_the_entire_sphere raw normal hS (-n) (by simpa only [norm_neg] using unit) (1+c) (by linarith [hc.1])).mono
    intro p h
    have v:=(osc (F p) (-n)).trans_lt h
    rw [inner_neg_right,real_inner_self_eq_norm_sq,unit,one_pow] at v
    dsimp [f];linarith [(abs_lt.mp v).2]
  intro missing
  obtain ⟨s,hs⟩:=raw
  let emb:=surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  let j:s.carrier≃ₜM:=emb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hs)
  obtain ⟨K,compact,out⟩:=mem_cocompact.mp missing
  obtain ⟨U,conn,cover,disj⟩:=homeomorphic_punctured_surface_connected_tails (0:PeriodTorus s.modelTorus) (j.symm.trans s.topologicalType) K compact
  have tail:U∈cocompact M:=by simpa only [compl_compl] using cover.compl_mem_cocompact
  obtain ⟨p,lo,pU⟩:=(below.and_eventually tail).exists
  obtain ⟨q,hi,qU⟩:=(above.and_eventually tail).exists
  have cf:Continuous f:=continuous_const.inner (continuousOn_iff_continuous_domRestrict.mp normal.continuous)
  obtain ⟨x,hx,e⟩:=conn.intermediate_value pU qU cf.continuousOn ⟨lo.le,hi.le⟩
  exact out (fun k=>disjoint_left.mp disj hx k) e
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_signed_interior_latitude_is_realized_exactly_at_infinity_on_every_unmarked_original_minimal_punctured_torus
