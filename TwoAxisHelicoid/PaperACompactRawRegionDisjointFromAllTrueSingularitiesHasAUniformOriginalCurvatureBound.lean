import TwoAxisHelicoid.PaperEveryPositiveRangeOfRawProjectionRadiiContainsAnEntireSingularityFreeCylinderAnnulus
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Function Complex Metric
open scoped Topology BigOperators
/-- Finite cover form of the actual raw regular-set condition, uniform
over all original material sheets and over the whole final sequence. -/
theorem a_compact_region_missing_all_raw_singularities_has_uniform_actual_curvature_on_every_original_sheet
    (s:PaperSurface){a:ℕ→ℝ}{S:Set E3}
    (reg:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ n in atTop,∀q:s.carrier,a n • coordinateToEuclidean (s.position q)∈V →
      surfaceCurvatureScale (fun w=>a n • s.position w) q≤B)
    {K:Set E3}(compact:IsCompact K)(away:Disjoint K S):
    ∃B>0,∀ᶠ i in atTop,∀q:s.carrier,a i • coordinateToEuclidean (s.position q)∈K →
      surfaceCurvatureScale (fun w=>a i • s.position w) q≤B:=by
  classical
  choose U nh C bd using fun x:K=>reg x (Set.disjoint_left.mp away x.property)
  obtain ⟨t,cover⟩:=compact.elim_nhds_subcover' (fun x hx=>U ⟨x,hx⟩) (fun x hx=>nh ⟨x,hx⟩)
  let b:=1+∑j∈t,|C j|
  have pos:0<b:=by dsimp [b];positivity
  refine ⟨b,pos,?_⟩
  have eventual:∀ᶠ i in atTop,∀j∈t,∀q:s.carrier,a i • coordinateToEuclidean (s.position q)∈U j →
      surfaceCurvatureScale (fun w=>a i • s.position w) q≤C j:=
    (t.eventually_all).mpr (fun j _=>bd j)
  filter_upwards [eventual] with i all q hq
  obtain ⟨j,mem,inside⟩:=mem_iUnion₂.mp (cover hq)
  have cap:|C j|≤∑u∈t,|C u|:=Finset.single_le_sum (f:=fun u:K=>|C u|) (fun u _=>abs_nonneg (C u)) mem
  exact (all j mem q inside).trans ((le_abs_self _).trans (by dsimp [b];linarith only [cap]))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_compact_region_missing_all_raw_singularities_has_uniform_actual_curvature_on_every_original_sheet
