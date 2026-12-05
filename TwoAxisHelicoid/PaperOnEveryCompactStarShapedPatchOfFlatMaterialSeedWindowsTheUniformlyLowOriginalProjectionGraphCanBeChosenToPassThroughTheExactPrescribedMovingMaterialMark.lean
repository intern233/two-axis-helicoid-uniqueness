import TwoAxisHelicoid.PaperOneRegularPhysicalLiftForcesUniquenessOnTheEntireConnectedParameterSet
import TwoAxisHelicoid.PaperUniformLocalMaterialInverseDisksThroughEverySufficientlyLowSeedSupplyAllCompactPlanarHeightContinuationsInsideTheOpenTrueProjectionChartRegion
import TwoAxisHelicoid.PaperArbitraryPointwiseChosenControlledLiftsGlueIntoOneOriginalMaterialFamily

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff unitInterval

/-- Lift all the straight radii of a specified plane disk using genuine
local material sections through arbitrary seeds. Relative heights stay
uniformly small and the lifted section is everywhere locally invertible. -/
theorem every_compact_star_shaped_patch_of_local_low_seed_windows_carries_a_uniformly_shallow_original_section_through_the_prescribed_moving_mark
    {M ι:Type*}[TopologicalSpace M][T2Space M][ChartedSpace ℂ M](l:Filter ι)(Z:ι→M→E3)
    (emb:∀i,IsEmbedding (Z i)){n:E3}(un:‖n‖=1)(h:ℝ)(p:ι→M)
    (x:E3)(xh:inner ℝ n x=h)(center:Tendsto (fun i=>Z i (p i)) l (𝓝 x))
    (W:Set ℂ)(wc:IsCompact W):
    let P:=concentrationPlaneProjection un
    (P x∈interior W)→(∀z∈W,∀t:unitInterval,P x+(t:ℝ) • (z-P x)∈W) →
    (∀y:E3,inner ℝ n y=h→P y∈W→∃r>0,∃d>0,∀ε>0,∃η>0,∀ᶠ i in l,
      ∀u:M,dist (Z i u) y<r → |inner ℝ n (Z i u)-h|<η →
        ∃g:ℂ→M,ContinuousOn g (ball (P (Z i u)) d) ∧ g (P (Z i u))=u ∧
          ∀z∈ball (P (Z i u)) d,P (Z i (g z))=z ∧ |inner ℝ n (Z i (g z))-h|<ε) →
    ∀ε>0,∀ᶠ i in l,∃F:C(W,M),p i∈range F ∧ ∀z:W,
      P (Z i (F z))=z.val ∧ |inner ℝ n (Z i (F z))-h|<ε ∧
      F z∈OriginalProjectionChartRegion (P ∘ Z i) := by
  classical
  intro P origin radial disks ε ep
  have baseW:P x∈W:=interior_subset origin
  let J:=concentrationPlaneInclusion un
  let _ :CompactSpace W:=isCompact_iff_compactSpace.mp wc
  let plane:Set E3:={v|inner ℝ n v=h}
  let U:=fun i=>OriginalProjectionChartRegion (P ∘ Z i)
  let hit:=fun i (w:E3)(a:ℝ)=>∃v∈U i,Z i v=w+a • n
  have seeds(ν:ℝ)(vp:0<ν):∀ᶠ i in l,∃v:M,∃a:ℝ,|a|<ν ∧ v∈U i ∧ Z i v=x+a • n ∧ ∃L:C(unitInterval,M),L 0=v ∧ L 1=p i ∧ ∀t:unitInterval,P (Z i (L t))∈W:=by
    obtain ⟨r,rp,d,dp,start⟩:=disks x xh baseW
    obtain ⟨η,ηp,window⟩:=start ν vp
    have pc:Tendsto (fun i=>P (Z i (p i))) l (𝓝 (P x)):=P.continuous.continuousAt.tendsto.comp center
    have hc:Tendsto (fun i=>inner ℝ n (Z i (p i))) l (𝓝 h):=xh ▸ (innerSL ℝ n).continuous.continuousAt.tendsto.comp center
    filter_upwards [window,Metric.tendsto_nhds.mp center r rp,Metric.tendsto_nhds.mp pc d dp,Metric.tendsto_nhds.mp hc η ηp,pc (mem_interior_iff_mem_nhds.mp origin)] with i go near small low piW
    obtain ⟨g,cg,base,law⟩:=go (p i) near (by simpa only [Real.dist_eq] using low)
    have yi:P x∈ball (P (Z i (p i))) d:=(dist_comm _ _).trans_lt small
    have mark:=an_exact_continuous_section_through_an_open_planar_disk_is_in_the_original_projection_chart_region
      (P ∘ Z i) isOpen_ball g cg (fun z hz=>(law z hz).1) yi
    have val:=a_spatial_point_with_prescribed_projection_is_the_exact_normal_displacement_from_its_planar_foot un (Z i (g (P x))) x
      ((law (P x) yi).1)
    rw [xh] at val
    let c:=P (Z i (p i))
    let k:unitInterval→ℂ:=fun j=>P x+(j:ℝ) • (c-P x)
    have ck:Continuous k:=continuous_const.add (continuous_subtype_val.smul continuous_const)
    have inD(j:unitInterval):k j∈ball c d:=(convex_ball c d).add_smul_sub_mem yi (mem_ball_self dp) j.property
    let L:C(unitInterval,M):=⟨g ∘ k,cg.comp_continuous ck inD⟩
    have k0:k 0=P x:=by simp [k]
    have k1:k 1=c:=by simp [k]
    refine ⟨g (P x),_,(law (P x) yi).2,mark,val,L,congrArg g k0,(congrArg g k1).trans base,?_⟩
    intro j
    exact (law _ (inD j)).1.symm ▸ radial c piW j
  let β:C(unitInterval×W,E3):=⟨fun v=>x+J ((v.1:ℝ) • ((v.2:ℂ)-P x)),continuous_const.add
    (J.continuous.comp ((continuous_subtype_val.comp continuous_fst).smul ((continuous_subtype_val.comp continuous_snd).sub continuous_const)))⟩
  have βh(t:unitInterval)(z:W):inner ℝ n (β (t,z))=h:=by
    have per:inner ℝ (J ((t:ℝ) • ((z:ℂ)-P x))) n=0:=(normalReferencePlane_mem _ _).mp (normalReferencePlaneCoordinates un _).property
    change inner ℝ n (x+J _)=h
    rw [inner_add_right,xh,real_inner_comm (J _) n,per,add_zero]
  have βp(t:unitInterval)(z:W):P (β (t,z))=P x+(t:ℝ) • ((z:ℂ)-P x):=by
    change P (x+J _)=_
    rw [map_add];exact congrArg (P x+·) ((concentrationPlaneProjection_properties un).1 _)
  have closed:IsClosed plane:=isClosed_eq (continuous_const.inner continuous_id) continuous_const
  obtain ⟨η,ηp,paths⟩:=compact_path_families_in_a_regular_physical_region_have_uniform_seeded_height_continuation l β plane hit βh closed
    (fun t z=>by obtain ⟨r,rp,d,dp,go⟩:=disks (β (t,z)) (βh t z) (βp t z ▸ radial _ z.property t);exact uniform_projected_original_disks_at_all_low_seeds_give_compact_continuation_with_every_point_in_the_true_projection_chart_region (M:=M) l Z un h (β (t,z)) rp dp go (fun i=>(emb i).continuous)) ε ep
  filter_upwards [paths,seeds η ηp] with i lifts ⟨u,a,small,atU,start,L,L0,L1,LW⟩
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
  obtain ⟨G,g0,good⟩:=independently_chosen_controlled_physical_lifts_give_a_continuous_family Q op loc target (fun _:W=>u) continuous_const law independent
  let F:C(W,M):=⟨fun z=>G (1,z),G.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have graph:∀z:W,P (Z i (F z))=z.val ∧ |inner ℝ n (Z i (F z))-h|<ε ∧ F z∈U i:=by
    intro z
    obtain ⟨tr,eq,⟨k,kp,position⟩⟩:=good 1 z
    refine ⟨eq.trans (by change P (β (1,z))=z.val;rw [βp];simp),?_,tr⟩
    · change |inner ℝ n (Z i (G (1,z)))-h|<ε
      rw [position,inner_add_right,βh,real_inner_smul_right,real_inner_self_eq_norm_sq,un,one_pow,mul_one,add_sub_cancel_left]
      exact kp

  let atBase:W:=⟨P x,baseW⟩
  let R:C(unitInterval,M):=⟨fun t=>G (t,atBase),G.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have qu:Q u=P x:=by change P (Z i u)=P x;rw [start,map_add,map_smul,(concentrationPlaneProjection_properties un).2.1,smul_zero,add_zero]
  have same(t:unitInterval):Q (R t)=Q ((ContinuousMap.const unitInterval u) t):=by
    change Q (G (t,atBase))=Q u
    rw [(good t atBase).2.1,qu]
    change P (β (t,atBase))=P x
    rw [βp];simp [atBase]
  have baseEq:F atBase=u:=one_regular_lift_determines_every_other_lift_on_a_connected_parameter_space Q loc R (ContinuousMap.const unitInterval u) (fun t=>(good t atBase).1) same 0 (g0 atBase) 1
  let route:C(unitInterval,W):=⟨fun t=>⟨P (Z i (L t)),LW t⟩,Continuous.subtype_mk (P.continuous.comp ((emb i).continuous.comp L.continuous)) _⟩
  have init:route 0=atBase:=Subtype.ext (by change Q (L 0)=P x;rw [L0,qu])
  have lift:=one_regular_lift_determines_every_other_lift_on_a_connected_parameter_space Q loc (F.comp route) L (fun t=>(graph _).2.2) (fun t=>(graph _).1) 0 (show F (route 0)=L 0 by rw [init,baseEq,L0])
  exact ⟨F,⟨route 1,(lift 1).trans L1⟩,graph⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_compact_star_shaped_patch_of_local_low_seed_windows_carries_a_uniformly_shallow_original_section_through_the_prescribed_moving_mark
