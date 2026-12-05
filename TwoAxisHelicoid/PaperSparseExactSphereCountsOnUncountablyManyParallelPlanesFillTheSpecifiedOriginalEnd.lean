import TwoAxisHelicoid.PaperEveryNonfillableOriginalSurfaceHasInfinitelyManyWholeProperPlaneSectionsAtEveryRegularHeightThroughEachIdealWindow
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Function Metric
open scoped Topology Manifold ContDiff RealInnerProductSpace

/-- If just an infinite subfamily of the whole components is properly
parametrized by real lines, the exact spatial sphere meets more than
any fixed number of distinct components for every large radius. -/
theorem an_infinite_family_of_whole_proper_plane_lines_forces_diverging_exact_sphere_component_counts
    {L:Type*}[TopologicalSpace L](X:L→E3)
    (many:{C:Set L|∃p:L,C=connectedComponent p ∧ ∃k:ℝ≃ₜC,IsProperMap (fun a=>X (k a).val)}.Infinite)
    (n:ℕ):∀ᶠ R:ℝ in atTop,(n:ℕ∞)<(connectedComponent '' {p:L|‖X p‖=R}).encard:=by
  classical
  obtain ⟨Q,sub,finite,size⟩:=many.exists_subset_ncard_eq (n+1)
  have eventually_seen(C:Set L)(qc:C∈Q):∀ᶠ R:ℝ in atTop,C∈connectedComponent '' {p:L|‖X p‖=R}:=by
    obtain ⟨p,eq,k,proper⟩:=sub qc
    filter_upwards [eventually_gt_atTop ‖X (k 0).val‖] with R large
    obtain ⟨⟨a,_,rad⟩,_⟩:=both_tails_of_a_proper_physical_line_cross_each_strictly_larger_sphere _ proper 0 large
    have cp:(k a).val∈connectedComponent p:=eq ▸ (k a).property
    exact ⟨(k a).val,rad,(connectedComponent_eq cp).symm.trans eq.symm⟩
  filter_upwards [finite.eventually_all.mpr eventually_seen] with R cover
  have card:Q.encard=(n+1:ℕ):=by rw [←finite.cast_ncard_eq,size]
  exact (show (n:ℕ∞)<Q.encard from card ▸ (by exact_mod_cast Nat.lt_succ_self n)).trans_le (encard_le_encard cover)

/-- The given one-point complex filling follows if, in one fixed
direction, uncountably many parallel planes have bounded numbers of whole
section components on arbitrarily large exact spheres. Both the bound and
the radii may depend on the plane. -/
theorem paper_construction_2_9_part_2_of_sparse_whole_plane_component_counts_on_exact_spheres
    (s:PaperSurface){M:Set E3}(hs:s.image=M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)(m:E3)(unit:‖m‖=1)
    (sparse:¬{c:ℝ|let L:={p:M|inner ℝ (p:E3) m=c}
      ∃n:ℕ,∃ᶠ R:ℝ in atTop,(connectedComponent '' {p:L|‖(p.val:E3)‖=R}).encard≤n}.Countable):
    letI:=S
    ∃T:ChartedSpace ℂ (OnePoint M),letI:=T
      IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M):=by
  let _:=S
  by_contra no
  obtain ⟨d,r,R,t,F,rp,rt,_,_,_,_,_,_,_,all⟩:=
    every_nonfillable_original_surface_has_infinitely_many_whole_proper_plane_lines_through_each_ideal_window_at_each_regular_height
      s hs normal hS no
  obtain ⟨E,count,each⟩:=all m unit
  apply sparse (count.mono ?_)
  rintro c ⟨n,often⟩
  by_contra outside
  obtain ⟨G,_,dense,marked⟩:=each c outside
  obtain ⟨y,gy⟩:=dense.nonempty
  have ru:‖(r:ℂ)‖=r:=by rw [norm_real,Real.norm_eq_abs,abs_of_pos rp]
  let L:={p:M|inner ℝ (p:E3) m=c}
  let X(p:L):E3:=p.val.val
  have many:{C:Set L|∃p:L,C=connectedComponent p ∧ ∃k:ℝ≃ₜC,IsProperMap (fun a=>X (k a).val)}.Infinite:=by
    apply (marked y gy (r:ℂ) ru univ univ_mem t rt 0).mono
    rintro C ⟨p,_,_,_,_,_,same,_,k,_,proper⟩
    exact ⟨p,same,k,proper⟩
  obtain ⟨a,small,large⟩:=(often.and_eventually (an_infinite_family_of_whole_proper_plane_lines_forces_diverging_exact_sphere_component_counts X many n)).exists
  exact large.not_ge small
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_infinite_family_of_whole_proper_plane_lines_forces_diverging_exact_sphere_component_counts
#print axioms TwoAxisHelicoid.Paper.paper_construction_2_9_part_2_of_sparse_whole_plane_component_counts_on_exact_spheres

