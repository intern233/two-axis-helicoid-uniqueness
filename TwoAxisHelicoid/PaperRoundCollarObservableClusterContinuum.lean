import TwoAxisHelicoid.PaperRoundEndSectorSingleComponent
import TwoAxisHelicoid.PaperRoundIdealCircleBoundaryContinuity
import Mathlib.Topology.ClusterPt
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology
/-- Full two-dimensional set of limits of a continuous observable at
one prescribed ideal point of a finite round material collar. -/
def roundIdealObservableCluster {M E:Type*}[TopologicalSpace M][TopologicalSpace E]
    (d:OpenPartialHomeomorph M ℂ){r:ℝ}(w:RoundEndIdealCircle r)(f:M→E):Set E:=
  {y|MapClusterPt y (𝓝[{z:ℂ|r<‖z‖}] (w:ℂ)) (f ∘ d.symm)}

/-- Any eventually relatively compact, continuous material observable has a
nonempty compact connected set of joint limits at each ideal angle. -/
theorem round_ideal_observable_cluster_is_a_continuum
    {M E:Type*}[TopologicalSpace M][MetricSpace E](d:OpenPartialHomeomorph M ℂ)
    {r R:ℝ}(rp:0<r)(rr:r<R)(target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})(w:RoundEndIdealCircle r)
    (f:M→E){U:Set M}(cont:ContinuousOn f U)
    (deep:∀ᶠ z in 𝓝[{z:ℂ|r<‖z‖}] (w:ℂ),d.symm z∈U)
    {K:Set E}(compact:IsCompact K)(bound:∀ᶠ z in 𝓝[{z:ℂ|r<‖z‖}] (w:ℂ),f (d.symm z)∈K):
    let F:=roundIdealObservableCluster d w f
    IsCompact F ∧ IsConnected F ∧ F⊆K:=by
  intro F
  let l:=𝓝[{z:ℂ|r<‖z‖}] (w:ℂ)
  let H:=f ∘ d.symm
  let :NeBot l:=round_ideal_outer_neBot rp w
  have cl:IsClosed F:=isClosed_setOfPred_clusterPt
  have sub:F⊆K:=fun _ h=>compact.isClosed.mem_of_mapClusterPt h bound
  have bk:K∈Filter.map H l:=bound
  obtain ⟨y,_,yc⟩:=compact.exists_clusterPt (le_principal_iff.mpr bk)
  refine ⟨compact.of_isClosed_subset cl sub,⟨⟨y,yc⟩,(isPreconnected_iff_subset_of_fully_disjoint_closed cl).mpr ?_⟩,sub⟩
  intro C D cc dc cover sep
  by_contra! both
  obtain ⟨p,fp,np⟩:=Set.not_subset.mp both.1
  obtain ⟨q,fq,nq⟩:=Set.not_subset.mp both.2
  obtain ⟨O,P,ou,pu,cs,ds,dis⟩:=normal_separation cc dc sep
  have inP:p∈P:=ds ((cover fp).resolve_left np)
  have inO:q∈O:=cs ((cover fq).resolve_right nq)
  have region:F⊆O∪P:=fun _ h=>(cover h).elim (fun c=>Or.inl (cs c)) (fun e=>Or.inr (ds e))
  have eventuallyIn:∀ᶠ z in l,H z∈O∪P:=
    (compact.le_nhdsSet_of_clusterPt bk (s':=F) (fun _ _ h=>h)) ((ou.union pu).mem_nhdsSet.mpr region)
  let V:=U ∩ f ⁻¹' (O∪P)
  obtain ⟨v,_,vs⟩:=round_end_sector_has_one_material_component d rp rr target w V (deep.and eventuallyIn)
  let C₀:=connectedComponentIn V v
  have subV:C₀⊆V:=connectedComponentIn_subset _ _
  have pre:IsPreconnected (f '' C₀):=isPreconnected_connectedComponentIn.image f (cont.mono (subV.trans inter_subset_left))
  have inside:f '' C₀⊆O∪P:=by rintro _ ⟨v,h,rfl⟩;exact (subV h).2
  obtain ⟨z,zO,zC⟩:=((mapClusterPt_iff_frequently.mp fq O (ou.mem_nhds inO)).and_eventually vs).exists
  obtain ⟨t,tP,tC⟩:=((mapClusterPt_iff_frequently.mp fp P (pu.mem_nhds inP)).and_eventually vs).exists
  have left:=pre.subset_left_of_subset_union ou pu dis inside ⟨_,⟨d.symm z,zC,rfl⟩,zO⟩
  exact Set.disjoint_left.mp dis (left ⟨d.symm t,tC,rfl⟩) tP
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.round_ideal_observable_cluster_is_a_continuum
