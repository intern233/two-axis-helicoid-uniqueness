import TwoAxisHelicoid.PaperSameFilterDivergingDiagonal
import TwoAxisHelicoid.PaperAnyOriginalMaterialPathStayingOverAProjectedDiskAgreesWithTheUniqueContinuousSectionThroughItsSeedAcrossTheWholeSpecifiedTimeInterval
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology
/-- Distinct marks on the same exact fiber extend to disjoint material disks.
The disk and its spatial confinement hold simultaneously for every sheet. -/
theorem original_marks_coalescing_on_one_exact_projected_fiber_with_uniform_through_mark_sections_have_pairwise_disjoint_material_disks
    {M:Type*}[TopologicalSpace M][T2Space M][ChartedSpace ℂ M][Nonempty M]
    (l:Ultrafilter ℕ)(fine:(l:Filter ℕ)≤atTop)(Z:ℕ→M→E3)(P:E3→ℂ)(x:E3)
    {ρ:ℝ}(rp:0<ρ)(U:Set E3)(N:ℕ)
    (many:∀ε>0,∀ᶠ i in (l:Filter ℕ),∃q:Fin N→M,Injective q ∧ ∀j,P (Z i (q j))=P x ∧ dist (Z i (q j)) x<ε)
    (grow:∀q:ℕ→M,Tendsto (fun i=>Z i (q i)) (l:Filter ℕ) (𝓝 x) →
      (∀ᶠ i in (l:Filter ℕ),P (Z i (q i))=P x) → ∀ᶠ i in (l:Filter ℕ),∃g:ℂ→M,
        ContinuousOn g (ball (P x) ρ) ∧ g (P x)=q i ∧ ∀z∈ball (P x) ρ,P (Z i (g z))=z ∧ Z i (g z)∈U):
    ∀ᶠ i in (l:Filter ℕ),∃g:Fin N→ℂ→M,Pairwise (Disjoint on (fun j=>g j '' ball (P x) ρ)) ∧
      ∀j,ContinuousOn (g j) (ball (P x) ρ) ∧ ∀z∈ball (P x) ρ,P (Z i (g j z))=z ∧ Z i (g j z)∈U:=by
  classical
  let Good:=fun (k i:ℕ)(q:Fin N→M)=>Injective q ∧ ∀j,P (Z i (q j))=P x ∧ dist (Z i (q j)) x<1/((k:ℝ)+1)
  obtain ⟨k,diverge,ok⟩:=diverging_diagonal_of_eventually_each fine (fun k i=>∃q,Good k i q)
    (fun k=>many _ (by positivity))
  let q:=fun i=>if h:∃v,Good (k i) i v then h.choose else fun _=>Classical.arbitrary M
  have good:∀ᶠ i in (l:Filter ℕ),Good (k i) i (q i):=by
    filter_upwards [ok] with i h
    dsimp only [q];rw [dite_eq_left h];exact h.choose_spec
  have hit(j:Fin N):Tendsto (fun i=>Z i (q i j)) (l:Filter ℕ) (𝓝 x):=by
    apply Metric.tendsto_nhds.mpr
    intro ε ep
    obtain ⟨n,hn⟩:=exists_nat_one_div_lt ep
    filter_upwards [good,diverge (eventually_ge_atTop n)] with i gg hi
    apply ((gg.2 j).2).trans_le
    exact (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hi)).trans hn.le
  have all:∀ᶠ i in (l:Filter ℕ),∀j:Fin N,∃g:ℂ→M,ContinuousOn g (ball (P x) ρ) ∧ g (P x)=q i j ∧
      ∀z∈ball (P x) ρ,P (Z i (g z))=z ∧ Z i (g z)∈U:=eventually_all.mpr fun j=>
    grow _ (hit j) (good.mono fun _ h=>(h.2 j).1)
  filter_upwards [good,all] with i gg hh
  choose g cg center law using hh
  refine ⟨g,?_,fun j=>⟨cg j,law j⟩⟩
  intro j k jk
  apply Set.disjoint_left.mpr
  rintro v ⟨z,hz,rfl⟩ ⟨w,hw,eq⟩
  have zw:w=z:=(law k w hw).1.symm.trans ((congrArg (P ∘ Z i) eq).trans (law j z hz).1)
  subst w
  let B:=ball (P x) ρ
  let _:PreconnectedSpace B:=isPreconnected_iff_preconnectedSpace.mp (convex_ball (P x) ρ).isPreconnected
  let T:=P ∘ Z i
  let A:Fin N→C(B,M):=fun j=>⟨fun z=>g j z.val,continuousOn_iff_continuous_domRestrict.mp (cg j)⟩
  obtain ⟨_,loc⟩:=the_union_of_material_projection_charts_is_open_and_the_projection_is_a_local_homeomorphism_there T
  have e:=one_regular_lift_determines_every_other_lift_on_a_connected_parameter_space T loc (A k) (A j)
    (fun t=>an_exact_continuous_section_through_an_open_planar_disk_is_in_the_original_projection_chart_region T isOpen_ball (g k) (cg k) (fun z hz=>(law k z hz).1) t.property)
    (fun t=>(law k t.val t.property).1.trans (law j t.val t.property).1.symm) (⟨z,hz⟩:B) eq (⟨P x,mem_ball_self rp⟩:B)
  change g k (P x)=g j (P x) at e
  exact jk (gg.1 ((center j).symm.trans (e.symm.trans (center k))))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.original_marks_coalescing_on_one_exact_projected_fiber_with_uniform_through_mark_sections_have_pairwise_disjoint_material_disks
