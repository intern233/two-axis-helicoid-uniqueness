import TwoAxisHelicoid.PaperBaireAsymptoticallyRadialMaterialSampling
import TwoAxisHelicoid.PaperActualSequencesInTheJointIdealFiber
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology TopologicalSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- On a single dense G-delta set of actual boundary angles, the full
joint spatial/Gauss fiber is recovered without tangential drift. This
applies to every joint observable value, not just countably many target
vectors; the countable set in the proof is a basis of neighborhoods. -/
theorem residual_round_material_angles_recover_every_joint_spatial_Gauss_limit_asymptotically_radially
    (s:PaperSurface){M:Set E3}(N:E3→E3)(j:s.carrier≃ₜM)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    (d:OpenPartialHomeomorph M ℂ){r R:ℝ}(rp:0<r)(rr:r<R)(target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (base:RoundEndIdealCircle r)(cofinal:∀K:Set M,IsCompact K→∃t>r,∀z:ℂ,r<‖z‖→‖z‖<t→d.symm z∉K):
    let X:=coordinateToEuclidean ∘ s.position
    let D:=d ∘ j
    ∃G:Set (RoundEndIdealCircle r),IsGδ G ∧ Dense G ∧ ∀w∈G,∀y:E3×E3,
      y∈idealJointSpatialGaussCluster d w N ↔
        ∃q:ℕ→s.carrier,(∀i,j (q i)∈d.source) ∧ Tendsto (D ∘ q) atTop (𝓝 (w:ℂ)) ∧
          Tendsto (fun i=>‖X (q i)‖) atTop atTop ∧
          Tendsto (fun i=>physicalDirectionGaussPair N (X (q i))) atTop (𝓝 y) ∧
          Tendsto (fun i=>dist (roundMaterialDirection rp base (D (q i))) w/(‖D (q i)‖-r)) atTop (𝓝 0):=by
  intro X D
  let S:=fun q:s.carrier=>physicalDirectionGaussPair N (X q)
  obtain ⟨U,baseU⟩:=TopologicalSpace.exists_seq_basis (E3×E3)
  let P:=fun (i:ℕ)(q:s.carrier)=>j q∈d.source ∧ S q∈U i
  obtain ⟨G,gd,dense,recover⟩:=residual_ideal_angles_recover_each_locally_recurring_countable_material_test rp base D
    (fun q=>‖X q‖) P
  refine ⟨G,gd,dense,?_⟩
  intro w gw y
  constructor
  · intro real
    obtain ⟨v,src,ang,far,dx,dn⟩:=(mem_joint_ideal_spatial_Gauss_cluster_iff_actual_escaping_samples s N j jp d rr target w cofinal y.1 y.2).mp real
    have joint:Tendsto (S ∘ v) atTop (𝓝 y):=dx.prodMk_nhds dn
    let e(i:ℕ):ℝ:=1/((i:ℝ)+1)
    have ep(i:ℕ):0<e i:=by dsimp [e];positivity
    have et:Tendsto e atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
    have choose(n:ℕ):∃p:s.carrier,j p∈d.source ∧ r<‖D p‖ ∧ (n:ℝ)≤‖X p‖ ∧ dist (D p) (w:ℂ)<e n ∧
        dist (S p) y<e n ∧ dist (roundMaterialDirection rp base (D p)) w/(‖D p‖-r)<e n:=by
      obtain ⟨V,⟨i,rfl⟩,yv,small⟩:=baseU.exists_subset_of_mem_open (mem_ball_self (ep n)) isOpen_ball
      have mid:=joint.eventually ((baseU.isOpen (mem_range_self i)).mem_nhds yv)
      have rich:∀ᶠ k in atTop,P i (v k) ∧ r<‖D (v k)‖:=by
        filter_upwards [src,mid] with k keep hit
        exact ⟨⟨keep,hit⟩,((Set.ext_iff.mp target _).mp (d.map_source keep)).1⟩
      obtain ⟨p,obs,escape,atAngle,radial⟩:=recover w gw i ⟨v,rich,ang,far⟩
      obtain ⟨k,high,close,accurate⟩:=((escape.eventually_ge_atTop (n:ℝ)).and
        ((Metric.tendsto_nhds.mp atAngle (e n) (ep n)).and (radial.eventually (gt_mem_nhds (ep n))))).exists
      exact ⟨p k,(obs k).1.1,(obs k).2,high,close,small (obs k).1.2,accurate⟩
    choose q inside exterior large close jointClose tilt using choose
    refine ⟨q,inside,tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _=>dist_nonneg) (fun i=>(close i).le) et),
      tendsto_atTop_mono large tendsto_natCast_atTop_atTop,tendsto_iff_dist_tendsto_zero.mpr
        (squeeze_zero (fun _=>dist_nonneg) (fun i=>(jointClose i).le) et),
      squeeze_zero (fun i=>div_nonneg dist_nonneg (sub_pos.mpr (exterior i)).le) (fun i=>(tilt i).le) et⟩
  · rintro ⟨q,src,ang,far,joint,_⟩
    exact (mem_joint_ideal_spatial_Gauss_cluster_iff_actual_escaping_samples s N j jp d rr target w cofinal y.1 y.2).mpr
      ⟨q,.of_forall src,ang,far,(continuous_fst.tendsto y).comp joint,(continuous_snd.tendsto y).comp joint⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.residual_round_material_angles_recover_every_joint_spatial_Gauss_limit_asymptotically_radially
