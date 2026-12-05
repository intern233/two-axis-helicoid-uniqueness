import TwoAxisHelicoid.PaperAnyEventuallyOmittedPhysicalNormalIsApproachedOnEveryLargePrescribedProperExhaustionLevelWithoutFilling
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Function Filter Metric Topology
open scoped Topology Manifold ContDiff RealInnerProductSpace

/-- An omitted point of the Gauss sphere must be approached on every
sufficiently large original ambient sphere about any prescribed center. -/
theorem any_eventually_omitted_true_normal_is_approached_on_every_sufficiently_large_original_ambient_sphere
    {M:Set E3} (raw:IsEmbeddedMinimalPuncturedTorus M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (o n:E3) (unit:‖n‖=1) (omission:∀ᶠ p:M in cocompact M,N (p:E3)≠n):
    ∀ ε>0,∀ᶠ R:ℝ in atTop,∃p:M,dist o (p:E3)=R ∧ dist (N (p:E3)) n<ε := by
  obtain ⟨s,hs⟩:=raw
  have cm:IsClosed M:=hs ▸ (surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding).isClosed_range
  have proper:=cm.isClosedEmbedding_subtypeVal.isProperMap
  exact any_eventually_omitted_true_normal_is_approached_on_every_sufficiently_high_prescribed_proper_exhaustion_level
    ⟨s,hs⟩ normal hS (dist o ∘ (Subtype.val:M→E3)) ((isProperMap_dist o).comp proper)
    ((tendsto_dist_left_cocompact_atTop o).comp cm.isClosedEmbedding_subtypeVal.tendsto_cocompact) n unit omission

/-- On a given original sequence of physical scales, either every chosen
cap is eventually represented on the exact corresponding unit sphere, or
the given normal value itself is attained cofinally in the original end. -/
theorem a_prescribed_physical_blowdown_sees_an_arbitrary_unit_normal_on_its_exact_unit_spheres_or_the_direction_is_hit_exactly_at_infinity
    {M:Set E3} (raw:IsEmbeddedMinimalPuncturedTorus M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (o n:E3) (unit:‖n‖=1) (a:ℕ→ℝ) (ap:∀i,0<a i) (shrink:Tendsto a atTop (𝓝 0)):
    (∀ ε>0,∀ᶠ i in atTop,∃p:M,‖a i • ((p:E3)-o)‖=1 ∧ dist (N (p:E3)) n<ε) ∨
      ∃ᶠ p:M in cocompact M,N (p:E3)=n := by
  by_cases exactHit:∃ᶠ p:M in cocompact M,N (p:E3)=n
  · exact Or.inr exactHit
  left
  intro ε ep
  have missing:∀ᶠ p:M in cocompact M,N (p:E3)≠n:=not_frequently.mp exactHit
  have pos:Tendsto a atTop (𝓝[>] (0:ℝ)):=tendsto_nhdsWithin_iff.mpr ⟨shrink,.of_forall ap⟩
  have large: Tendsto (fun i=>(a i)⁻¹) atTop atTop:=tendsto_inv_nhdsGT_zero.comp pos
  filter_upwards [large.eventually (any_eventually_omitted_true_normal_is_approached_on_every_sufficiently_large_original_ambient_sphere raw normal hS o n unit missing ε ep)] with i h
  obtain ⟨p,hr,angle⟩:=h
  refine ⟨p,?_,angle⟩
  rw [dist_comm,dist_eq_norm] at hr
  rw [norm_smul,Real.norm_of_nonneg (ap i).le,hr,mul_inv_cancel₀ (ap i).ne']
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.any_eventually_omitted_true_normal_is_approached_on_every_sufficiently_large_original_ambient_sphere
#print axioms TwoAxisHelicoid.Paper.a_prescribed_physical_blowdown_sees_an_arbitrary_unit_normal_on_its_exact_unit_spheres_or_the_direction_is_hit_exactly_at_infinity
