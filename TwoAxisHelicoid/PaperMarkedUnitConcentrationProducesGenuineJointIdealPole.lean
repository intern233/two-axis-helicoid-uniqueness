import TwoAxisHelicoid.PaperActualSequencesInTheJointIdealFiber
import TwoAxisHelicoid.PaperPointwiseMarkedCurvatureConcentrationProducesOneGenuineSingularBlowdown
import TwoAxisHelicoid.PaperBlowdownUniformCollarLocalization
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology ContDiff Manifold RealInnerProductSpace
/-- Genuine unit-direction concentration with an ideal mark yields a
joint point over that precise direction and mark. The normal is taken on
the marked material samples rather than on the separate curvature witnesses. -/
theorem marked_curvature_concentration_at_an_actual_unit_pole_gives_joint_ideal_member
    (s:PaperSurface){M:Set E3}{N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    (j:s.carrier≃ₜM)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    (d:OpenPartialHomeomorph M ℂ){r R:ℝ}(rr:r<R)(target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (core:IsCompact d.sourceᶜ)(rad:Tendsto (fun p:M=>‖d p‖) (cocompact M) (𝓝 r))
    (w:RoundEndIdealCircle r)(cofinal:∀K:Set M,IsCompact K→∃t>r,∀z:ℂ,r<‖z‖→‖z‖<t→d.symm z∉K)
    {x:E3}(xn:‖x‖=1)(concentration:OriginalMarkedCurvatureConcentration s (d ∘ j) x w):
    ∃b:E3,(x,b)∈idealJointSpatialGaussCluster d w N:=by
  let X:=coordinateToEuclidean ∘ s.position
  obtain ⟨a,_,p,pos,sh,_,_,space,ang⟩:=original_joint_curvature_concentration_has_actual_marked_sequences s (d ∘ j) x w concentration
  have lim:Tendsto (fun i=>a i • X (p i)) atTop (𝓝 x):=space
  have one:Tendsto (fun i=>‖a i • X (p i)‖) atTop (𝓝 1):=by simpa only [xn] using lim.norm
  have src:∀ᶠ i in atTop,j (p i)∈d.source:=by
    have all:=blowdown_points_away_from_origin_in_collar d core target rad pos sh (by norm_num:0<(1/2:ℝ)) (by norm_num:0<(1:ℝ))
    filter_upwards [all,one.eventually (lt_mem_nhds (by norm_num:(1/2:ℝ)<1))] with i inC big
    exact (inC (j (p i)) (by rw [jp];exact big.le)).1
  let z(i:ℕ):=d (j (p i))
  have extz:Tendsto z atTop (𝓝[{z:ℂ|r<‖z‖}] (w:ℂ)):=tendsto_nhdsWithin_iff.mpr
    ⟨ang,src.mono fun _ h=>((Set.ext_iff.mp target _).mp (d.map_source h)).1⟩
  have far:Tendsto (fun i=>‖X (p i)‖) atTop atTop:=by
    apply ((approaching_fixed_round_ideal_angle_escapes_in_physical_space s j jp d w cofinal).comp extz).congr'
    filter_upwards [src] with i hi
    change ‖(d.symm (d (j (p i))):E3)‖=‖X (p i)‖
    rw [d.left_inv hi,jp]
    rfl
  have dir:Tendsto (fun i=>‖X (p i)‖⁻¹ • X (p i)) atTop (𝓝 x):=by
    have cv:=((lim.norm.inv₀ (by rw [xn];norm_num)).smul lim)
    rw [xn,inv_one,one_smul] at cv
    apply cv.congr'
    apply Eventually.of_forall
    intro i
    change ‖a i • X (p i)‖⁻¹ • (a i • X (p i))=_
    rw [norm_smul,Real.norm_of_nonneg (pos _).le,mul_inv_rev,smul_smul,mul_assoc,inv_mul_cancel₀ (pos _).ne',mul_one]
  have sn(i:ℕ):N (X (p i))∈sphere (0:E3) 1:=mem_sphere_zero_iff_norm.mpr
    (normal.unit _ (by rw [←show (j (p i):E3)=X (p i) from jp _];exact (j (p i)).property))
  obtain ⟨b,_,k,inc,cv⟩:=(isCompact_sphere (0:E3) 1).tendsto_subseq sn
  exact ⟨b,(mem_joint_ideal_spatial_Gauss_cluster_iff_actual_escaping_samples s N j jp d rr target w cofinal x b).mpr
    ⟨p ∘ k,inc.tendsto_atTop.eventually src,ang.comp inc.tendsto_atTop,far.comp inc.tendsto_atTop,dir.comp inc.tendsto_atTop,cv⟩⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.marked_curvature_concentration_at_an_actual_unit_pole_gives_joint_ideal_member
