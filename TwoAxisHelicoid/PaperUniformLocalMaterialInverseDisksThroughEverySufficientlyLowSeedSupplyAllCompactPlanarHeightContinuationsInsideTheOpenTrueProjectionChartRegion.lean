import TwoAxisHelicoid.PaperEveryContinuousMaterialSectionOfAPlanarProjectionOnAnOpenDomainIsAnOpenEmbeddingAndItsEntireImageIsATrueLocalHomeomorphismRegionForTheProjection
import TwoAxisHelicoid.PaperCompactFamiliesOfPathsThroughUniformLocalSheetWindowsHaveOneSeedThresholdAndOneEventualIndexForEveryPath
import TwoAxisHelicoid.PaperSingleProperProjectionEnd

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff

def OriginalProjectionChartRegion {M:Type*}[TopologicalSpace M](P:M→ℂ):Set M:=
  {p|∃e:OpenPartialHomeomorph M ℂ,p∈e.source ∧ EqOn P e e.source}

theorem the_union_of_material_projection_charts_is_open_and_the_projection_is_a_local_homeomorphism_there
    {M:Type*}[TopologicalSpace M](P:M→ℂ):
    IsOpen (OriginalProjectionChartRegion P) ∧ IsLocalHomeomorphOn P (OriginalProjectionChartRegion P) := by
  refine ⟨isOpen_iff_mem_nhds.mpr ?_,IsLocalHomeomorphOn.mk _ _ (fun _ hp=>hp)⟩
  rintro _ ⟨e,inside,law⟩
  exact mem_of_superset (e.open_source.mem_nhds inside) (fun _ z=>⟨e,z,law⟩)

theorem an_exact_continuous_section_through_an_open_planar_disk_is_in_the_original_projection_chart_region
    {M:Type*}[TopologicalSpace M][ChartedSpace ℂ M](P:M→ℂ){D:Set ℂ}(op:IsOpen D)
    (g:ℂ→M)(cg:ContinuousOn g D)(sec:∀z∈D,P (g z)=z){z:ℂ}(inside:z∈D):
    g z∈OriginalProjectionChartRegion P := by
  obtain ⟨_,e,src,_,law,_⟩:=every_continuous_material_right_inverse_on_a_nonempty_open_plane_domain_is_an_open_chart_for_the_original_projection_on_its_entire_image
    op ⟨z,inside⟩ P (fun z:D=>g z) (continuousOn_iff_continuous_domRestrict.mp cg) (fun z=>sec _ z.property)
  exact ⟨e,src ▸ ⟨⟨z,inside⟩,rfl⟩,law⟩

theorem a_spatial_point_with_prescribed_projection_is_the_exact_normal_displacement_from_its_planar_foot
    {n:E3}(un:‖n‖=1)(p w:E3)(same:concentrationPlaneProjection un p=concentrationPlaneProjection un w):
    p=w+(inner ℝ n p-inner ℝ n w) • n := by
  apply plane_projection_and_height_separate_points un
  · rw [map_add,map_smul,(concentrationPlaneProjection_properties un).2.1,smul_zero,add_zero]
    exact same
  · rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,un,one_pow,mul_one,real_inner_comm n p,real_inner_comm n w]
    ring

/-- A whole open disk of right inverses through any low seed supplies the
uniform continuation property on every compact planar piece. Its points
lie in the true local-homeomorphism region for the material projection. -/
theorem uniform_projected_original_disks_at_all_low_seeds_give_compact_continuation_with_every_point_in_the_true_projection_chart_region
    {M ι:Type*}[TopologicalSpace M][ChartedSpace ℂ M](l:Filter ι)(Z:ι→M→E3)
    {n:E3}(un:‖n‖=1)(h:ℝ)(x:E3){r d:ℝ}(rp:0<r)(dp:0<d) :
    let P:=concentrationPlaneProjection un
    let U:=fun i=>OriginalProjectionChartRegion (P ∘ Z i)
    (∀ε>0,∃η>0,∀ᶠ i in l,∀p:M,dist (Z i p) x<r → |inner ℝ n (Z i p)-h|<η →
      ∃g:ℂ→M,ContinuousOn g (ball (P (Z i p)) d) ∧ g (P (Z i p))=p ∧
        ∀z∈ball (P (Z i p)) d,P (Z i (g z))=z ∧ |inner ℝ n (Z i (g z))-h|<ε) →
    (∀i,Continuous (Z i)) →
    let hit:=fun i (w:E3)(b:ℝ)=>∃p∈U i,Z i p=w+b • n
    ∃O:Set E3,IsOpen O ∧ x∈O ∧ ∀K:Set E3,IsCompact K→K⊆O→K⊆{w|inner ℝ n w=h}→
      ∀ε>0,∃η>0,∀ᶠ i in l,∀w∈K,∀a:ℝ,|a|<η→hit i w a→
        ∃g:E3→ℝ,ContinuousOn g K ∧ g w=a ∧ ∀v∈K,|g v|<ε ∧ hit i v (g v) := by
  intro P U graph cz hit
  let ρ:=min (r/3) (d/3)
  have pos:0<ρ:=lt_min (by positivity) (by positivity)
  refine ⟨ball x ρ,isOpen_ball,mem_ball_self pos,?_⟩
  intro K _ sub plane ε ep
  obtain ⟨η,ηp,all⟩:=graph ε ep
  refine ⟨min η ρ,lt_min ηp pos,?_⟩
  filter_upwards [all] with i graphs
  rintro w wk a small ⟨p,_,atp⟩
  have hw:=mem_ball.mp (sub wk)
  have wa:dist (Z i p) w=|a|:=by rw [atp,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,un,mul_one]
  have wh:inner ℝ n w=h:=plane wk
  have ht:inner ℝ n (Z i p)=h+a:=by rw [atp,inner_add_right,wh,real_inner_smul_right,real_inner_self_eq_norm_sq,un,one_pow,mul_one]
  have pr:P (Z i p)=P w:=by rw [atp,map_add,map_smul,(concentrationPlaneProjection_properties un).2.1,smul_zero,add_zero]
  have close:dist (Z i p) x<r:=by
    have tri:=dist_triangle (Z i p) w x
    rw [wa] at tri
    linarith only [tri,hw,small.trans_le (min_le_right _ _),show ρ≤r/3 from min_le_left _ _,rp]
  obtain ⟨g,cg,g0,law⟩:=graphs p close (by rw [ht,add_sub_cancel_left];exact small.trans_le (min_le_left _ _))
  have room(v:E3)(vk:v∈K):P v∈ball (P (Z i p)) d:=by
    rw [pr,mem_ball,dist_eq_norm,←map_sub]
    apply ((concentrationPlaneProjection_properties un).2.2.1 _).trans_lt
    rw [←dist_eq_norm]
    have tri:=dist_triangle v x w
    rw [dist_comm x w] at tri
    linarith only [tri,mem_ball.mp (sub vk),hw,show ρ≤d/3 from min_le_right _ _,dp]
  let f:=fun v:E3=>inner ℝ n (Z i (g (P v)))-h
  have cf:ContinuousOn f K:=((innerSL ℝ n).continuous.comp_continuousOn ((cz i).comp_continuousOn
    (cg.comp P.continuous.continuousOn room))).sub continuousOn_const
  refine ⟨f,cf,?_,?_⟩
  · dsimp only [f]
    rw [←pr,g0,ht,add_sub_cancel_left]
  · intro v vk
    have vi:=room v vk
    have eq:=a_spatial_point_with_prescribed_projection_is_the_exact_normal_displacement_from_its_planar_foot un (Z i (g (P v))) v (law _ vi).1
    have vh:inner ℝ n v=h:=plane vk
    rw [vh] at eq
    exact ⟨(law _ vi).2,g (P v),an_exact_continuous_section_through_an_open_planar_disk_is_in_the_original_projection_chart_region (P ∘ Z i) isOpen_ball g cg (fun z hz=>(law z hz).1) vi,eq⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.uniform_projected_original_disks_at_all_low_seeds_give_compact_continuation_with_every_point_in_the_true_projection_chart_region
