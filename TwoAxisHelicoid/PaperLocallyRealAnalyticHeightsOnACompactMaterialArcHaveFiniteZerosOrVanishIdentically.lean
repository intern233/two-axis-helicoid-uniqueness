import TwoAxisHelicoid.PaperASingleCompactMaterialBoundaryArcWithFinitelyManyZerosMeetsOnlyFinitelyManyNodalDomains
import Mathlib.Analysis.Analytic.IsolatedZeros
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Function
open scoped Topology unitInterval
/-- Analytic extensions through both endpoints of a compact arc obey the
global identity alternative independently of the chosen local extensions. -/
theorem locally_real_analytic_heights_on_a_compact_material_arc_have_finite_zeros_or_vanish_identically
    (h:unitInterval→ℝ)(ch:Continuous h)
    (germs:∀t:unitInterval,∃F:ℝ→ℝ,AnalyticAt ℝ F (t:ℝ) ∧ ∀ᶠ u in 𝓝 t,h u=F (u:ℝ)):
    {t|h t=0}.Finite ∨ ∀t,h t=0:=by
  let Z:={t:unitInterval|h t=0}
  let U:={t:unitInterval|∀ᶠ u in 𝓝 t,h u=0}
  have alt(t:unitInterval):t∈U ∨ ∀ᶠ u in 𝓝 t,u≠t → h u≠0:=by
    obtain ⟨F,aj,eq⟩:=germs t
    rcases aj.eventually_eq_zero_or_eventually_ne_zero with van|iso
    · exact Or.inl (by filter_upwards [eq,continuous_subtype_val.continuousAt van] with u he hz;exact he.trans hz)
    · have near:=eventually_nhdsWithin_iff.mp iso
      right
      filter_upwards [eq,continuous_subtype_val.continuousAt near] with u he hn ut
      exact he ▸ hn (fun hv=>ut (Subtype.ext hv))
  have ou:IsOpen U:=isOpen_iff_mem_nhds.mpr (fun t ht=>(show ∀ᶠ u in 𝓝 t,h u=0 from ht).eventually_nhds)
  have oc:IsOpen Uᶜ:=by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    have isolation:=(alt t).resolve_left ht
    filter_upwards [isolation] with u iso hu
    by_cases ut:u=t
    · exact ht (ut ▸ hu)
    · exact iso ut (show ∀ᶠ w in 𝓝 u,h w=0 from hu).self_of_nhds
  rcases isClopen_iff.mp (show IsClopen U from ⟨isOpen_compl_iff.mp oc,ou⟩) with empty|all
  · left
    have compact:IsCompact Z:=(isClosed_eq ch continuous_const).isCompact
    apply compact.finite (isDiscrete_iff_forall_mem_exists_isOpen.mpr ?_)
    intro t ht
    have iso:=(alt t).resolve_left (by simp [empty])
    obtain ⟨V,sub,vo,tv⟩:=mem_nhds_iff.mp iso
    refine ⟨V,vo,Subset.antisymm ?_ ?_⟩
    · rintro u ⟨uv,zu⟩
      by_contra unable
      exact sub uv (show u≠t from unable) zu
    · rintro u rfl
      exact ⟨tv,ht⟩
  · right
    intro t
    have ht:t∈U:=all.symm ▸ mem_univ t
    exact (show ∀ᶠ w in 𝓝 t,h w=0 from ht).self_of_nhds
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.locally_real_analytic_heights_on_a_compact_material_arc_have_finite_zeros_or_vanish_identically
