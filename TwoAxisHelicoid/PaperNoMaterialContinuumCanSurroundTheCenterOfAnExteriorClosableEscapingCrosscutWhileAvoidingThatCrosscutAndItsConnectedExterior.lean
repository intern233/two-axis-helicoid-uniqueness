import TwoAxisHelicoid.PaperAContinuumInASurfaceCannotJoinBothLocalSidesOfAnEndChartJordanCurveWhileAvoidingTheTwoGeneratingArmsAndTheirExteriorClosingArc
import TwoAxisHelicoid.PaperTheExteriorOfOneFixedCompactCoreOfAnUnmarkedOriginalSurfaceHasComplexDiskCoordinatesInsideItsActualTopologicalTorusCompactification
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology

/-- The exterior closure of the transversal may be any open connected material
region. Its planar chart supplies a simple closing subarc, even if a path initially
found there has self-intersections. -/
theorem an_actual_material_crosscut_escaping_the_topological_core_and_closable_in_a_connected_exterior_excludes_any_global_detour_covering_both_of_its_local_sides
    (s:PaperSurface)(base:s.carrier):∃K:Set s.carrier,IsCompact K ∧
    ∀(u:ℝ→s.carrier),ContinuousOn u (Icc (-1:ℝ) 1)→InjOn u (Icc (-1:ℝ) 1)→
    Disjoint (u '' Icc (-1:ℝ) 1) K→∀G:Set s.carrier,IsOpen G→IsPreconnected G→
    Disjoint G K→u (-1)∈G→u 1∈G→u 0∉G→∀T:Set s.carrier,IsPreconnected T→
    Disjoint T (u '' Icc (-1:ℝ) 1 ∪ G)→(∀ᶠ p in 𝓝 (u 0),p∉u '' Icc (-1:ℝ) 1→p∈T)→False := by
  obtain ⟨K,j,k,d,kc,je,ke,chart,law⟩:=one_fixed_compact_original_core_contains_the_complement_of_a_true_topological_end_chart_whose_coordinates_lie_in_a_single_compact_torus_disk s base
  refine ⟨K,kc,?_⟩
  intro u cu iu uk G go gc gk left right away T pre off sides
  let I:=Icc (-1:ℝ) 1
  have um(t:ℝ)(ht:t∈I):u t∈d.source ∧ ‖d (u t)‖<1:=chart _ (disjoint_left.mp uk (mem_image_of_mem _ ht))
  have gm(x:s.carrier)(hx:x∈G):x∈d.source ∧ ‖d x‖<1:=chart _ (disjoint_left.mp gk hx)
  let f:=d ∘ u
  have cf:ContinuousOn f I:=d.continuousOn.comp cu (fun t ht=>(um t ht).1)
  have fi:InjOn f I:=d.injOn.comp iu (fun t ht=>(um t ht).1)
  have li:Icc (-1:ℝ) 0⊆I:=Icc_subset_Icc le_rfl zero_le_one
  have ri:Icc (0:ℝ) 1⊆I:=Icc_subset_Icc (by norm_num) le_rfl
  let A:=f '' Icc (-1:ℝ) 0
  let B:=f '' Icc (0:ℝ) 1
  have ar:param_disk_cross_arc A (f 0) (f (-1)) :=(param_disk_cross_arc_of_Icc (by norm_num:-1<(0:ℝ)) (cf.mono li) (fi.mono li)).symm
  have br:param_disk_cross_arc B (f 0) (f 1):=param_disk_cross_arc_of_Icc zero_lt_one (cf.mono ri) (fi.mono ri)
  have meet(z:ℂ)(za:z∈A)(zb:z∈B):z=f 0:=by
    obtain ⟨a,ha,rfl⟩:=za
    obtain ⟨b,hb,eq⟩:=zb
    have same:=fi (ri hb) (li ha) eq
    have at0:a=0:=ha.2.antisymm (same ▸ hb.1)
    rw [at0]
  have gOpen:IsOpen (d '' G):=d.isOpen_image_of_subset_source go (fun x gx=>(gm x gx).1)
  have gPre:IsPreconnected (d '' G):=gc.image _ (d.continuousOn.mono (fun x gx=>(gm x gx).1))
  have eqEnds:f (-1)≠f 1:=fun h=>((by norm_num:(-1:ℝ)≠1) (fi (by constructor <;> norm_num) (by constructor <;> norm_num) h))
  obtain ⟨P,pG,closing⟩:=param_disk_cross_exists_arc gOpen gPre (mem_image_of_mem d left) (mem_image_of_mem d right) eqEnds
  have zeroI:(0:ℝ)∈I:=by constructor <;> norm_num
  have notP:f 0∉P:=by
    intro z
    obtain ⟨q,qg,e⟩:=pG z
    exact away ((d.injOn (gm q qg).1 (um _ zeroI).1 e) ▸ qg)
  have both:A∪B=f '' I:=by
    refine Subset.antisymm (union_subset (image_mono li) (image_mono ri)) ?_
    rintro _ ⟨t,ht,rfl⟩
    rcases le_total t 0 with tl|tr
    · exact Or.inl ⟨t,⟨ht.1,tl⟩,rfl⟩
    · exact Or.inr ⟨t,⟨tr,ht.2⟩,rfl⟩
  have pulled(z:ℂ)(hz:z∈(A∪B)∪P):∃p∈u '' I ∪ G,p∈d.source ∧ d p=z ∧ ‖z‖<1:=by
    rcases hz with mid|endz
    · rw [both] at mid
      obtain ⟨t,ht,rfl⟩:=mid
      exact ⟨u t,Or.inl ⟨t,ht,rfl⟩,(um t ht).1,rfl,(um t ht).2⟩
    · obtain ⟨q,qg,rfl⟩:=pG endz
      exact ⟨q,Or.inr qg,(gm q qg).1,rfl,(gm q qg).2⟩
  apply no_preconnected_material_detour_in_the_whole_surface_can_cover_both_local_sides_of_two_transverse_end_chart_arms_closed_by_an_exterior_arc ke ar br meet closing notP
    (fun z hz=>mem_closedBall_zero_iff.mpr (pulled z hz).choose_spec.2.2.2.le) (pre.image j je.continuous.continuousOn)
  · apply disjoint_left.mpr
    rintro _ ⟨p,pt,rfl⟩ ⟨z,hz,eq⟩
    obtain ⟨q,qv,qs,rfl,_⟩:=pulled z hz
    have same:q=p:=je.injective ((law _ qs).symm.trans eq)
    exact disjoint_left.mp off pt (same ▸ qv)
  · have src:=d.map_source (um 0 zeroI).1
    have back:Tendsto d.symm (𝓝 (f 0)) (𝓝 (u 0)):=by
      change Tendsto d.symm (𝓝 (d (u 0))) (𝓝 (u 0))
      simpa only [d.left_inv (um 0 zeroI).1] using (d.symm.continuousAt src).tendsto
    filter_upwards [back sides,d.open_target.mem_nhds src] with z passes zt avoid
    have stay:d.symm z∉u '' I:=by
      rintro ⟨t,ht,e⟩
      apply avoid
      rw [both]
      exact ⟨t,ht,(congrArg d e).trans (d.right_inv zt)⟩
    refine ⟨d.symm z,passes stay,?_⟩
    rw [←law _ (d.map_target zt),d.right_inv zt]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_actual_material_crosscut_escaping_the_topological_core_and_closable_in_a_connected_exterior_excludes_any_global_detour_covering_both_of_its_local_sides
