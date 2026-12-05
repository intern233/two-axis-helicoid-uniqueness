import TwoAxisHelicoid.PaperActualSequencesInTheJointIdealFiber
import TwoAxisHelicoid.PaperSeparatedEndWindowsExcludeRawCurvatureSingularity
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal
/-- Positive marked concentration in each observation window over the
same unit spatial point yields an actual joint spatial/Gauss cluster
at that very ideal angle. The marked points are taken on the original
surface and the Gauss normal is evaluated on those points. -/
theorem spatial_concentration_in_all_windows_gives_joint_cluster_over_that_direction
    (s:PaperSurface){M:Set E3}{N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    (j:s.carrier≃ₜM)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    (d:OpenPartialHomeomorph M ℂ){r R:ℝ}(rr:r<R)(target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (w:RoundEndIdealCircle r)(cofinal:∀K:Set M,IsCompact K→∃t>r,∀z:ℂ,r<‖z‖→‖z‖<t→d.symm z∉K)
    {a:ℕ→ℝ}(pos:∀i,0<a i){l:Filter ℕ}[NeBot l]{x:E3}(xn:‖x‖=1)
    (mass:∀V∈𝓝 (w:ℂ),x∈areaConcentrationSet (s.rescaledAreaFrom {q|j q∈d.source ∧ d (j q)∈V} a) l):
    ∃b:E3,(x,b)∈idealJointSpatialGaussCluster d w N:=by
  let X:=coordinateToEuclidean ∘ s.position
  let e(i:ℕ):ℝ:=1/((i:ℝ)+1)
  have ep(i:ℕ):0<e i:=by dsimp [e];positivity
  have data(i:ℕ):∃k:ℕ,∃p:s.carrier,j p∈d.source ∧ dist (d (j p)) (w:ℂ)<e i ∧ dist (a k • X p) x<e i:=by
    obtain ⟨k,p,⟨source,mark⟩,space⟩:=(marked_concentration_has_material_sample_in_every_ball s
      (mass (ball (w:ℂ) (e i)) (ball_mem_nhds _ (ep i))) (ep i)).exists
    exact ⟨k,p,source,mark,space⟩
  choose k p src marked sampled using data
  let z(i:ℕ):=d (j (p i))
  let Y(i:ℕ):=a (k i) • X (p i)
  have dx:Tendsto Y atTop (𝓝 x):=tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _=>dist_nonneg) (fun i=>(sampled i).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  have ang:Tendsto z atTop (𝓝 (w:ℂ)):=tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _=>dist_nonneg) (fun i=>(marked i).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  have extz:Tendsto z atTop (𝓝[{z:ℂ|r<‖z‖}] (w:ℂ)):=tendsto_nhdsWithin_iff.mpr
    ⟨ang,.of_forall fun i=>((Set.ext_iff.mp target _).mp (d.map_source (src i))).1⟩
  have idx(i:ℕ):X (p i)=(d.symm (z i):E3):=by rw [show d.symm (z i)=j (p i) from d.left_inv (src i),jp];rfl
  have far:Tendsto (fun i=>‖X (p i)‖) atTop atTop:=by
    simpa only [idx,Function.comp_def] using (approaching_fixed_round_ideal_angle_escapes_in_physical_space s j jp d w cofinal).comp extz
  have spatial:Tendsto (fun i=>‖X (p i)‖⁻¹ • X (p i)) atTop (𝓝 x):=by
    have cv:=((dx.norm.inv₀ (by rw [xn];norm_num)).smul dx)
    rw [xn,inv_one,one_smul] at cv
    apply cv.congr'
    apply Eventually.of_forall
    intro i
    change ‖a (k i) • X (p i)‖⁻¹ • (a (k i) • X (p i))=_
    rw [norm_smul,Real.norm_of_nonneg (pos _).le,mul_inv_rev,smul_smul,mul_assoc,inv_mul_cancel₀ (pos _).ne',mul_one]
  have sphere' (i:ℕ):N (X (p i))∈sphere (0:E3) 1:=mem_sphere_zero_iff_norm.mpr
    (normal.unit _ (by rw [←show (j (p i):E3)=X (p i) from jp _];exact (j (p i)).property))
  obtain ⟨b,_,v,inc,cl⟩:=(isCompact_sphere (0:E3) 1).tendsto_subseq sphere'
  refine ⟨b,(mem_joint_ideal_spatial_Gauss_cluster_iff_actual_escaping_samples s N j jp d rr target w cofinal x b).mpr
    ⟨p ∘ v,.of_forall (fun i=>src _),ang.comp inc.tendsto_atTop,far.comp inc.tendsto_atTop,spatial.comp inc.tendsto_atTop,cl⟩⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spatial_concentration_in_all_windows_gives_joint_cluster_over_that_direction
