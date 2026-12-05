import TwoAxisHelicoid.PaperRoundCollarObservableClusterContinuum
import TwoAxisHelicoid.PaperGeometricUnitNormalCore
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- An ordered pair retains the true physical direction and the actual
oriented Gauss normal of one and the same material sample. -/
def physicalDirectionGaussPair (N:E3→E3)(x:E3):E3×E3:=(‖x‖⁻¹ • x,N x)

def idealJointSpatialGaussCluster {M:Set E3}(d:OpenPartialHomeomorph M ℂ)
    {r:ℝ}(w:RoundEndIdealCircle r)(N:E3→E3):Set (E3×E3):=
  roundIdealObservableCluster d w (fun q:M=>physicalDirectionGaussPair N q)

/-- Approaching the specific ideal angle from anywhere in the collar
escapes every physical Euclidean ball, along the entire two-dimensional filter. -/
theorem approaching_fixed_round_ideal_angle_escapes_in_physical_space
    (s:PaperSurface){M:Set E3}(j:s.carrier≃ₜM)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    (d:OpenPartialHomeomorph M ℂ){r:ℝ}(w:RoundEndIdealCircle r)
    (cofinal:∀K:Set M,IsCompact K→∃t>r,∀z:ℂ,r<‖z‖→‖z‖<t→d.symm z∉K):
    Tendsto (fun z:ℂ=>‖(d.symm z:E3)‖) (𝓝[{z:ℂ|r<‖z‖}] (w:ℂ)) atTop:=by
  let X:=coordinateToEuclidean ∘ s.position
  have proper:IsProperMap X:=surfaceCartesianEquiv.symm.toHomeomorph.isProperMap.comp s.closedEmbedding.isProperMap
  apply Filter.tendsto_atTop.mpr
  intro B
  let K:=j '' (X ⁻¹' closedBall (0:E3) B)
  have compact:IsCompact K:=(proper.isCompact_preimage (isCompact_closedBall _ _)).image j.continuous
  obtain ⟨t,rt,escape⟩:=cofinal K compact
  have radial:Tendsto (fun z:ℂ=>‖z‖) (𝓝[{z:ℂ|r<‖z‖}] (w:ℂ)) (𝓝 r):=by
    simpa only [w.property] using ((continuous_norm.tendsto (w:ℂ)).mono_left (nhdsWithin_le_nhds (s:={z:ℂ|r<‖z‖})))
  filter_upwards [self_mem_nhdsWithin,radial.eventually (gt_mem_nhds rt)] with z lo hi
  by_contra! h
  apply escape z lo hi
  refine ⟨j.symm (d.symm z),mem_closedBall_zero_iff.mpr ?_,j.apply_symm_apply _⟩
  change ‖coordinateToEuclidean (s.position _)‖≤B
  rw [←jp,j.apply_symm_apply]
  exact h.le

/-- The complete joint fiber at a single finite ideal angle is a
continuum in the product of the two unit spheres. -/
theorem joint_spatial_Gauss_cluster_at_one_ideal_angle_is_compact_connected
    (s:PaperSurface){M:Set E3}{N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    (j:s.carrier≃ₜM)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    (d:OpenPartialHomeomorph M ℂ){r R:ℝ}(rp:0<r)(rr:r<R)(target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (w:RoundEndIdealCircle r)(cofinal:∀K:Set M,IsCompact K→∃t>r,∀z:ℂ,r<‖z‖→‖z‖<t→d.symm z∉K):
    let F:=idealJointSpatialGaussCluster d w N
    IsCompact F ∧ IsConnected F ∧ F⊆(sphere (0:E3) 1) ×ˢ (sphere (0:E3) 1):=by
  let U:Set M:={p|0<‖(p:E3)‖}
  have cf:ContinuousOn (fun p:M=>physicalDirectionGaussPair N p) U:=by
    apply ContinuousOn.prodMk
    · exact (continuous_subtype_val.norm.continuousOn.inv₀ (fun q h=>(show 0<‖(q:E3)‖ from h).ne')).smul continuous_subtype_val.continuousOn
    · exact (normal.continuous.comp continuous_subtype_val.continuousOn (fun q _=>q.property))
  have deep:∀ᶠ z in 𝓝[{z:ℂ|r<‖z‖}] (w:ℂ),d.symm z∈U:=
    (approaching_fixed_round_ideal_angle_escapes_in_physical_space s j jp d w cofinal).eventually (eventually_gt_atTop 0)
  apply round_ideal_observable_cluster_is_a_continuum d rp rr target w _ cf deep ((isCompact_sphere (0:E3) 1).prod (isCompact_sphere (0:E3) 1))
  filter_upwards [deep] with z hz
  have hp:0<‖(d.symm z:E3)‖:=hz
  constructor
  · apply mem_sphere_zero_iff_norm.mpr
    change ‖‖(d.symm z:E3)‖⁻¹ • (d.symm z:E3)‖=1
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,inv_mul_cancel₀ hp.ne']
  · exact mem_sphere_zero_iff_norm.mpr (normal.unit _ (d.symm z).property)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.approaching_fixed_round_ideal_angle_escapes_in_physical_space
#print axioms TwoAxisHelicoid.Paper.joint_spatial_Gauss_cluster_at_one_ideal_angle_is_compact_connected
