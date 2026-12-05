import TwoAxisHelicoid.PaperUniformLocalMaterialInverseDisksThroughEverySufficientlyLowSeedSupplyAllCompactPlanarHeightContinuationsInsideTheOpenTrueProjectionChartRegion
import TwoAxisHelicoid.PaperArbitraryPointwiseChosenControlledLiftsGlueIntoOneOriginalMaterialFamily

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff unitInterval

/-- Lift all the straight radii of a specified plane disk using genuine
local material sections through arbitrary seeds. Relative heights stay
uniformly small and the lifted section is everywhere locally invertible. -/
theorem one_complete_plane_of_low_material_seed_windows_gives_an_actual_projection_section_on_every_closed_disk
    {M ι:Type*}[TopologicalSpace M][T2Space M][ChartedSpace ℂ M](l:Filter ι)(Z:ι→M→E3)
    (emb:∀i,IsEmbedding (Z i)){n:E3}(un:‖n‖=1)(h:ℝ)(p:ι→M)
    (center:Tendsto (fun i=>Z i (p i)) l (𝓝 (h • n))) :
    let P:=concentrationPlaneProjection un
    (∀x:E3,inner ℝ n x=h→∃r>0,∃d>0,∀ε>0,∃η>0,∀ᶠ i in l,
      ∀u:M,dist (Z i u) x<r → |inner ℝ n (Z i u)-h|<η →
        ∃g:ℂ→M,ContinuousOn g (ball (P (Z i u)) d) ∧ g (P (Z i u))=u ∧
          ∀z∈ball (P (Z i u)) d,P (Z i (g z))=z ∧ |inner ℝ n (Z i (g z))-h|<ε) →
    ∀B:ℝ,∀ε>0,∀ᶠ i in l,∃F:C(closedBall (0:ℂ) B,M),∀z:closedBall (0:ℂ) B,
      P (Z i (F z))=z.val ∧ |inner ℝ n (Z i (F z))-h|<ε ∧
      ∃V∈𝓝 (F z),InjOn (P ∘ Z i) V := by
  classical
  intro P disks B ε ep
  let W:=closedBall (0:ℂ) B
  let _ :CompactSpace W:=isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let J:=concentrationPlaneInclusion un
  let x:=h • n
  let plane:Set E3:={v|inner ℝ n v=h}
  let U:=fun i=>OriginalProjectionChartRegion (P ∘ Z i)
  let hit:=fun i (w:E3)(a:ℝ)=>∃v∈U i,Z i v=w+a • n
  have xh:inner ℝ n x=h:=by dsimp only [x];rw [real_inner_smul_right,real_inner_self_eq_norm_sq,un,one_pow,mul_one]
  have px:P x=0:=by dsimp only [x];rw [map_smul,(concentrationPlaneProjection_properties un).2.1,smul_zero]
  have seeds(ν:ℝ)(vp:0<ν):∀ᶠ i in l,∃v:M,∃a:ℝ,|a|<ν ∧ v∈U i ∧ Z i v=x+a • n:=by
    obtain ⟨r,rp,d,dp,start⟩:=disks x xh
    obtain ⟨η,ηp,window⟩:=start ν vp
    have pc:Tendsto (fun i=>P (Z i (p i))) l (𝓝 0):=px ▸ P.continuous.continuousAt.tendsto.comp center
    have hc:Tendsto (fun i=>inner ℝ n (Z i (p i))) l (𝓝 h):=xh ▸ (innerSL ℝ n).continuous.continuousAt.tendsto.comp center
    filter_upwards [window,Metric.tendsto_nhds.mp center r rp,Metric.tendsto_nhds.mp pc d dp,Metric.tendsto_nhds.mp hc η ηp] with i go near small low
    obtain ⟨g,cg,_,law⟩:=go (p i) near (by simpa only [Real.dist_eq] using low)
    have yi:(0:ℂ)∈ball (P (Z i (p i))) d:=(dist_comm _ _).trans_lt small
    have mark:=an_exact_continuous_section_through_an_open_planar_disk_is_in_the_original_projection_chart_region
      (P ∘ Z i) isOpen_ball g cg (fun z hz=>(law z hz).1) yi
    have val:=a_spatial_point_with_prescribed_projection_is_the_exact_normal_displacement_from_its_planar_foot un (Z i (g 0)) x
      ((law 0 yi).1.trans px.symm)
    rw [xh] at val
    exact ⟨g 0,_,(law 0 yi).2,mark,val⟩
  let β:C(unitInterval×W,E3):=⟨fun v=>x+J ((v.1:ℝ) • (v.2:ℂ)),continuous_const.add
    (J.continuous.comp ((continuous_subtype_val.comp continuous_fst).smul (continuous_subtype_val.comp continuous_snd)))⟩
  have βh(t:unitInterval)(z:W):inner ℝ n (β (t,z))=h:=by
    have per:inner ℝ (J ((t:ℝ) • (z:ℂ))) n=0:=(normalReferencePlane_mem _ _).mp (normalReferencePlaneCoordinates un _).property
    change inner ℝ n (x+J _)=h
    rw [inner_add_right,xh,real_inner_comm (J _) n,per,add_zero]
  have βp(t:unitInterval)(z:W):P (β (t,z))=(t:ℝ) • (z:ℂ):=by
    change P (x+J _)=_
    rw [map_add,px,zero_add];exact (concentrationPlaneProjection_properties un).1 _
  have closed:IsClosed plane:=isClosed_eq (continuous_const.inner continuous_id) continuous_const
  obtain ⟨η,ηp,paths⟩:=compact_path_families_in_a_regular_physical_region_have_uniform_seeded_height_continuation l β plane hit βh closed
    (fun t z=>by obtain ⟨r,rp,d,dp,go⟩:=disks (β (t,z)) (βh t z);exact uniform_projected_original_disks_at_all_low_seeds_give_compact_continuation_with_every_point_in_the_true_projection_chart_region (M:=M) l Z un h (β (t,z)) rp dp go (fun i=>(emb i).continuous)) ε ep
  filter_upwards [paths,seeds η ηp] with i lifts ⟨u,a,small,atU,start⟩
  let Q:=P ∘ Z i
  let target:C(unitInterval×W,ℂ):=⟨P ∘ β,P.continuous.comp β.continuous⟩
  let law:=fun (z:W)(t:unitInterval)(v:M)=>∃c:ℝ,|c|<ε ∧ Z i v=β (t,z)+c • n
  have independent(z:W):∃γ:C(unitInterval,M),γ 0=u ∧ ∀t:unitInterval,γ t∈U i ∧ Q (γ t)=target (t,z) ∧ law z t (γ t):=by
    have first:β (0,z)=x:=by simp [β]
    have initial:hit i (β (0,z)) a:=⟨u,atU,first ▸ start⟩
    obtain ⟨g,g0,data⟩:=lifts z a small initial
    choose f inside position using fun t=>(data t).2
    have cf:Continuous f:=(emb i).continuous_iff.mpr (by
      have c0:Continuous (fun t:unitInterval=>β (t,z)+g t • n):=(β.continuous.comp (continuous_id.prodMk continuous_const)).add (g.continuous.smul continuous_const)
      exact c0.congr (fun t=>(position t).symm))
    refine ⟨⟨f,cf⟩,(emb i).injective ((position 0).trans (by rw [first,g0,start])),?_⟩
    intro t
    refine ⟨inside t,?_,g t,(data t).1,position t⟩
    change P (Z i (f t))=P (β (t,z))
    rw [position,map_add,map_smul,(concentrationPlaneProjection_properties un).2.1,smul_zero,add_zero]
  obtain ⟨op,loc⟩:=the_union_of_material_projection_charts_is_open_and_the_projection_is_a_local_homeomorphism_there Q
  obtain ⟨G,_,good⟩:=independently_chosen_controlled_physical_lifts_give_a_continuous_family Q op loc target (fun _:W=>u) continuous_const law independent
  let F:C(W,M):=⟨fun z=>G (1,z),G.continuous.comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨F,?_⟩
  intro z
  obtain ⟨tr,eq,⟨k,kp,position⟩⟩:=good 1 z
  obtain ⟨e,src,act⟩:=tr
  refine ⟨eq.trans (by change P (β (1,z))=z.val;rw [βp];simp),?_,e.source,e.open_source.mem_nhds src,?_⟩
  · change |inner ℝ n (Z i (G (1,z)))-h|<ε
    rw [position,inner_add_right,βh,real_inner_smul_right,real_inner_self_eq_norm_sq,un,one_pow,mul_one,add_sub_cancel_left]
    exact kp
  · intro v iv w iw same
    exact e.injOn iv iw ((act iv).symm.trans (same.trans (act iw)))

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_complete_plane_of_low_material_seed_windows_gives_an_actual_projection_section_on_every_closed_disk
