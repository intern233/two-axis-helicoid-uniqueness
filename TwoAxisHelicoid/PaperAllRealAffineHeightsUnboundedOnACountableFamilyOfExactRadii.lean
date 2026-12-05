import TwoAxisHelicoid.PaperEveryTrueIdealAngleHasOriginalSamplesOnEachExactAffinePlane
import TwoAxisHelicoid.PaperRoundAnnularRadialClusterMaximality
import TwoAxisHelicoid.PaperRadialIntervalExactIntermediateValues
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Function Metric Matrix
open scoped Topology Manifold ContDiff RealInnerProductSpace

/-- On every terminal subinterval of the specified straight material
radius, the original physical coordinate takes the prescribed real value. -/
def ExactPhysicalHeightOnEveryTerminalRadius {M:Set E3}(d:OpenPartialHomeomorph M ℂ){r:ℝ}
    (w:RoundEndIdealCircle r)(U:E3≃ₗᵢ[ℝ]E3)(t:ℝ):Prop:=
  ∀h>r,∃ρ:ℝ,r<ρ ∧ ρ<h ∧ roundIdealRadialPoint w ρ∈d.target ∧ (U (d.symm (roundIdealRadialPoint w ρ):E3)) 2=t

/-- One residual set works for any prescribed countable family of
directions. Each affine height is attained exactly, at arbitrary depth,
on these individual exact material radii of the genuine original end. -/
theorem a_residual_family_of_material_radii_attains_all_real_heights_in_countably_many_original_frames
    (s:PaperSurface){M:Set E3}(hs:s.image=M)(j:s.carrier≃ₜM)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    {N:E3→E3}(normal:IsGeometricUnitNormalField M N){S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)
    (d:OpenPartialHomeomorph M ℂ){r R:ℝ}(rp:0<r)(rr:r<R)
    (ad:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)(target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (cofinal:∀K:Set M,IsCompact K→∃t>r,∀z:ℂ,r<‖z‖→‖z‖<t→d.symm z∉K)
    (base:RoundEndIdealCircle r){ι:Type*}[Countable ι](frames:ι→E3≃ₗᵢ[ℝ]E3):
    ∃G:Set (RoundEndIdealCircle r),IsGδ G ∧ Dense G ∧ ∀w∈G,∀i:ι,∀t:ℝ,
      ExactPhysicalHeightOnEveryTerminalRadius d w (frames i) t:=by
  classical
  let _:CompleteSpace (RoundEndIdealCircle r):=(show IsClosed {z:ℂ|‖z‖=r} from isClosed_eq continuous_norm continuous_const).completeSpace_coe
  let f:=fun (i:ι)(z:ℂ)=>(frames i (d.symm z:E3)) 2
  have cx:ContinuousOn (fun z:ℂ=>(d.symm z:E3)) {z:ℂ|r<‖z‖ ∧ ‖z‖<R}:=target ▸ continuous_subtype_val.comp_continuousOn d.continuousOn_symm
  have cf(i:ι):ContinuousOn (f i) {z:ℂ|r<‖z‖ ∧ ‖z‖<R}:=
    ((_root_.PiLp.continuous_apply 2 _ 2).comp (frames i).continuous).comp_continuousOn cx
  choose GS gd de lb using fun i:ι=>round_annular_continuous_observable_has_full_exact_radial_cluster_at_residual_angles rp rr base (f i) (cf i)
  refine ⟨⋂i,GS i,IsGδ.iInter gd,dense_iInter_of_Gδ gd de,?_⟩
  intro w gw i t
  have cluster(v:ℝ):MapClusterPt v (𝓝[{z:ℂ|r<‖z‖}] (w:ℂ)) (f i):=by
    let e(k:ℕ):ℝ:=1/((k:ℝ)+1)
    have ep(k:ℕ):0<e k:=by dsimp [e];positivity
    let b:E3:=coordinateToEuclidean ![0,0,v]
    have data(k:ℕ):∃z:ℂ,r<‖z‖ ∧ dist z (w:ℂ)<e k ∧ f i z=v:=by
      obtain ⟨q,src,label,_,_,eq⟩:=every_true_round_ideal_angle_has_arbitrarily_far_material_on_each_exact_affine_plane
        s hs j jp normal hS d rp rr ad target cofinal w w.property _ (ball_mem_nhds _ (ep k)) R 0 rr (frames i) b
      have valid:=d.map_source src;rw [target] at valid
      have ht:(frames i (coordinateToEuclidean (s.position q))) 2=v:=by
        change (frames i (coordinateToEuclidean (s.position q))) 2-v=0 at eq;exact sub_eq_zero.mp eq
      refine ⟨d (j q),valid.1,label,?_⟩
      dsimp only [f];rw [d.left_inv src,jp,ht]
    choose z lo near same using data
    have approaching:Tendsto z atTop (𝓝[{z:ℂ|r<‖z‖}] (w:ℂ)):=tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _=>dist_nonneg) (fun k=>(near k).le) tendsto_one_div_add_atTop_nhds_zero_nat),.of_forall lo⟩
    apply MapClusterPt.of_comp approaching
    exact (tendsto_const_nhds.congr' (.of_forall fun k=>(same k).symm)).mapClusterPt
  obtain ⟨a,ain,al,fa⟩:=(lb i w (mem_iInter.mp gw i) (t-1)).mp (cluster _)
  obtain ⟨b,bin,bl,fb⟩:=(lb i w (mem_iInter.mp gw i) (t+1)).mp (cluster _)
  have rz:Continuous (roundIdealRadialPoint w):=(continuous_id.div_const r).smul continuous_const
  have inside:MapsTo (roundIdealRadialPoint w) (Ioo r R) {z:ℂ|r<‖z‖ ∧ ‖z‖<R}:=by
    intro u hu
    change r<‖roundIdealRadialPoint w u‖ ∧ ‖roundIdealRadialPoint w u‖<R
    rw [roundIdealRadialPoint_norm rp w (rp.trans hu.1)];exact hu
  obtain ⟨c,ci,cl⟩:=along_one_real_radius_all_strict_intermediate_levels_occur_exactly rr ((cf i).comp rz.continuousOn inside)
    (fun k=>(ain k).1) (fun k=>(bin k).1) al bl fa fb (show t-1<t by linarith) (show t<t+1 by linarith)
  intro h rh
  obtain ⟨k,small⟩:=(cl.eventually (gt_mem_nhds rh)).exists
  exact ⟨c k,(ci k).1,small,target ▸ inside ⟨(ci k).1,(ci k).2.1⟩,(ci k).2.2⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_residual_family_of_material_radii_attains_all_real_heights_in_countably_many_original_frames
