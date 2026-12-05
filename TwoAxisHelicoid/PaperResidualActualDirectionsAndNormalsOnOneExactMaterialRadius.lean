import TwoAxisHelicoid.PaperRoundAnnularRadialClusterMaximality
import TwoAxisHelicoid.PaperActualSequencesInTheJointIdealFiber
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- At residual ideal angles all genuine joint direction/Gauss limits
are witnessed on the very same straight material radius, with actual
points on the original surface and physical norm tending to infinity. -/
theorem residual_ideal_angles_realize_the_entire_joint_fiber_on_the_single_exact_material_radius
    (s:PaperSurface){M:Set E3}{N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    (j:s.carrier≃ₜM)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    (d:OpenPartialHomeomorph M ℂ){r R:ℝ}(rp:0<r)(rr:r<R)(target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (base:RoundEndIdealCircle r)(cofinal:∀K:Set M,IsCompact K→∃t>r,∀z:ℂ,r<‖z‖→‖z‖<t→d.symm z∉K):
    let X:=coordinateToEuclidean ∘ s.position
    ∃h>r,h≤R ∧ (∀z:ℂ,r<‖z‖ → ‖z‖<h → 0<‖(d.symm z:E3)‖) ∧ ∃G:Set (RoundEndIdealCircle r),IsGδ G ∧ Dense G ∧ ∀w∈G,∀y:E3×E3,
      y∈idealJointSpatialGaussCluster d w N ↔
        ∃(t:ℕ→ℝ)(p:ℕ→s.carrier),(∀k,r<t k ∧ t k<h ∧ j (p k)∈d.source ∧ d (j (p k))=roundIdealRadialPoint w (t k)) ∧
        Tendsto t atTop (𝓝 r) ∧ Tendsto (fun k=>‖X (p k)‖) atTop atTop ∧
        Tendsto (fun k=>physicalDirectionGaussPair N (X (p k))) atTop (𝓝 y):=by
  intro X
  let f:=fun z:ℂ=>physicalDirectionGaussPair N (d.symm z)
  have proper:IsProperMap X:=surfaceCartesianEquiv.symm.toHomeomorph.isProperMap.comp s.closedEmbedding.isProperMap
  let K:=j '' (X ⁻¹' closedBall (0:E3) 1)
  have compact:IsCompact K:=(proper.isCompact_preimage (isCompact_closedBall _ _)).image j.continuous
  obtain ⟨c,rc,avoid⟩:=cofinal K compact
  let h:=min R c
  have rh:r<h:=lt_min rr rc
  let A:Set ℂ:={z|r<‖z‖ ∧ ‖z‖<h}
  have inT:A⊆d.target:=by intro z hz;rw [target];exact ⟨hz.1,hz.2.trans_le (min_le_left _ _)⟩
  have away(z:ℂ)(hz:z∈A):0<‖(d.symm z:E3)‖:=by
    by_contra! zero
    apply avoid z hz.1 (hz.2.trans_le (min_le_right _ _))
    refine ⟨j.symm (d.symm z),mem_closedBall_zero_iff.mpr ?_,j.apply_symm_apply _⟩
    change ‖coordinateToEuclidean (s.position _)‖≤1
    rw [←jp,j.apply_symm_apply]
    linarith
  have cx:ContinuousOn (fun z:ℂ=>(d.symm z:E3)) A:=continuous_subtype_val.comp_continuousOn (d.continuousOn_symm.mono inT)
  have cf:ContinuousOn f A:=by
    apply ContinuousOn.prodMk
    · exact (cx.norm.inv₀ (fun z hz=>(away z hz).ne')).smul cx
    · exact normal.continuous.comp cx (fun z _=>(d.symm z).property)
  obtain ⟨G,gd,dense,maximal⟩:=round_annular_continuous_observable_has_full_exact_radial_cluster_at_residual_angles rp rh base f cf
  refine ⟨h,rh,min_le_left _ _,fun z lo hi=>away z ⟨lo,hi⟩,G,gd,dense,?_⟩
  intro w gw y
  have cv:Continuous (roundIdealRadialPoint w):=(continuous_id.div_const r).smul continuous_const
  have edge:roundIdealRadialPoint w r=(w:ℂ):=by rw [roundIdealRadialPoint,div_self rp.ne',one_smul]
  constructor
  · intro mem
    obtain ⟨t,ts,near,cl⟩:=(maximal w gw y).mp mem
    let z:=fun k=>roundIdealRadialPoint w (t k)
    have inner(k:ℕ):z k∈A:=by
      change r<‖roundIdealRadialPoint w (t k)‖ ∧ ‖roundIdealRadialPoint w (t k)‖<h
      rw [roundIdealRadialPoint_norm rp w (rp.trans (ts k).1)];exact ts k
    let p:=fun k=>j.symm (d.symm (z k))
    have idj(k:ℕ):j (p k)=d.symm (z k):=j.apply_symm_apply _
    have idx(k:ℕ):X (p k)=(d.symm (z k):E3):=(jp _).symm.trans (congrArg Subtype.val (idj k))
    have zl:Tendsto z atTop (𝓝[{z:ℂ|r<‖z‖}] (w:ℂ)):=tendsto_nhdsWithin_iff.mpr
      ⟨by simpa only [edge,z,Function.comp_def] using ((cv.tendsto r).comp near),.of_forall (fun k=>(inner k).1)⟩
    refine ⟨t,p,fun k=>⟨(ts k).1,(ts k).2,idj k ▸ d.map_target (inT (inner k)),?_⟩,near,?_,?_⟩
    · rw [idj,d.right_inv (inT (inner k))]
    · simpa only [idx,Function.comp_def] using (approaching_fixed_round_ideal_angle_escapes_in_physical_space s j jp d w cofinal).comp zl
    · simpa only [idx,z,f] using cl
  · rintro ⟨t,p,ts,near,far,cl⟩
    apply (mem_joint_ideal_spatial_Gauss_cluster_iff_actual_escaping_samples s N j jp d rr target w cofinal y.1 y.2).mpr
    refine ⟨p,.of_forall (fun k=>(ts k).2.2.1),?_,far,(continuous_fst.tendsto y).comp cl,(continuous_snd.tendsto y).comp cl⟩
    have al:=((cv.tendsto r).comp near)
    rw [edge] at al
    exact al.congr' (.of_forall fun k=>(ts k).2.2.2.symm)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.residual_ideal_angles_realize_the_entire_joint_fiber_on_the_single_exact_material_radius
