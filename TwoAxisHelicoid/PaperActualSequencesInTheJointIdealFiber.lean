import TwoAxisHelicoid.PaperFixedIdealJointSpatialGaussCluster
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- Membership is witnessed by original material points attaining both
limits along a single sequence escaping in physical space. Conversely,
any such sequence gives a point of this very same ideal fiber. -/
theorem mem_joint_ideal_spatial_Gauss_cluster_iff_actual_escaping_samples
    (s:PaperSurface){M:Set E3}(N:E3→E3)
    (j:s.carrier≃ₜM)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    (d:OpenPartialHomeomorph M ℂ){r R:ℝ}(rr:r<R)(target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (w:RoundEndIdealCircle r)(cofinal:∀K:Set M,IsCompact K→∃t>r,∀z:ℂ,r<‖z‖→‖z‖<t→d.symm z∉K)
    (x b:E3):
    let X:=coordinateToEuclidean ∘ s.position
    (x,b)∈idealJointSpatialGaussCluster d w N ↔ ∃p:ℕ→s.carrier,(∀ᶠ i in atTop,j (p i)∈d.source) ∧
      Tendsto (fun i=>d (j (p i))) atTop (𝓝 (w:ℂ)) ∧ Tendsto (fun i=>‖X (p i)‖) atTop atTop ∧
      Tendsto (fun i=>‖X (p i)‖⁻¹ • X (p i)) atTop (𝓝 x) ∧
      Tendsto (fun i=>N (X (p i))) atTop (𝓝 b):=by
  intro X
  let l:=𝓝[{z:ℂ|r<‖z‖}] (w:ℂ)
  let f:=fun z:ℂ=>physicalDirectionGaussPair N (d.symm z)
  change MapClusterPt (x,b) l f ↔ _
  constructor
  · intro cp
    obtain ⟨z,joint,ang⟩:=cp.exists_seq_tendsto
    let p:=fun i=>j.symm (d.symm (z i))
    have idj(i:ℕ):j (p i)=d.symm (z i):=j.apply_symm_apply _
    have idx(i:ℕ):X (p i)=(d.symm (z i):E3):=(jp _).symm.trans (congrArg Subtype.val (idj i))
    have wlim:Tendsto z atTop (𝓝 (w:ℂ)):=ang.mono_right nhdsWithin_le_nhds
    have normL:Tendsto (fun i=>‖z i‖) atTop (𝓝 r):=by simpa only [w.property] using wlim.norm
    have inz:∀ᶠ i in atTop,z i∈d.target:=by
      rw [target];exact (ang.eventually self_mem_nhdsWithin).and (normL.eventually (gt_mem_nhds rr))
    refine ⟨p,inz.mono (fun i hi=>idj i ▸ d.map_target hi),wlim.congr' ?_,?_,?_,?_⟩
    · filter_upwards [inz] with i hi
      rw [idj,d.right_inv hi]
    · simpa only [idx,Function.comp_def] using (approaching_fixed_round_ideal_angle_escapes_in_physical_space s j jp d w cofinal).comp ang
    · simpa only [idx,Function.comp_def,f,physicalDirectionGaussPair] using (continuous_fst.tendsto (x,b)).comp joint
    · simpa only [idx,Function.comp_def,f,physicalDirectionGaussPair] using (continuous_snd.tendsto (x,b)).comp joint
  · rintro ⟨p,inside,ang,_,spatial,gauss⟩
    let z:=fun i=>d (j (p i))
    have outer:∀ᶠ i in atTop,z i∈{z:ℂ|r<‖z‖}:=by
      filter_upwards [inside] with i hi
      exact ((Set.ext_iff.mp target _).mp (d.map_source hi)).1
    have al:Tendsto z atTop l:=tendsto_nhdsWithin_iff.mpr ⟨ang,outer⟩
    apply MapClusterPt.of_comp al
    apply Tendsto.mapClusterPt
    apply (spatial.prodMk_nhds gauss).congr'
    filter_upwards [inside] with i hi
    change physicalDirectionGaussPair N (X (p i))=physicalDirectionGaussPair N (d.symm (d (j (p i))))
    rw [d.left_inv hi,jp]
    rfl
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.mem_joint_ideal_spatial_Gauss_cluster_iff_actual_escaping_samples
