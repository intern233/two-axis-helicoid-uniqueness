import TwoAxisHelicoid.PaperActualRoundReflectionUniformRadialDisplacement
import TwoAxisHelicoid.PaperIdealCircleFixedPointMetricDisplacement
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Topology Metric
open scoped Topology ComplexConjugate Manifold ContDiff

/-- Uniform Stolz cone at a specified fixed ideal point of a true
surface reflection, for all nearby surface points it fixes. -/
theorem original_fixed_material_points_approach_each_reflection_end_nontangentially
    {M:Type*}[TopologicalSpace M][ChartedSpace ℂ M]
    (d:OpenPartialHomeomorph M ℂ)(f:M≃ₜM)(anti:AntiholomorphicInSurfaceCharts f)
    {r R:ℝ}(rp:0<r)(rr:r<R)(atlas:d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    (core:IsCompact d.sourceᶜ)(target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (atR:Tendsto (fun x=>‖d x‖) (cocompact M) (𝓝 r))
    (escape:∀K:Set M,IsCompact K→∃t>r,∀z:ℂ,r<‖z‖→‖z‖<t→d.symm z∉K)
    (B:RoundEndIdealCircle r≃ₜRoundEndIdealCircle r)(inv:Involutive B)
    (non:(B:RoundEndIdealCircle r→RoundEndIdealCircle r)≠id)
    (trace:∀w:RoundEndIdealCircle r,Tendsto (d ∘ f ∘ d.symm) (𝓝[{z:ℂ|r<‖z‖}] (w:ℂ)) (𝓝 (B w:ℂ)))
    (p q:RoundEndIdealCircle r)(pq:p≠q)(fp:B p=p)(fq:B q=q):
    ∃C>0,∀ᶠ z in 𝓝[{z:ℂ|r<‖z‖}] (p:ℂ),d (f (d.symm z))=z → dist z (p:ℂ)≤C*(‖z‖-r):=by
  obtain ⟨h,rh,K,kp,radial⟩:=actual_round_antiholomorphic_action_has_uniform_radial_displacement d f anti rp rr atlas core target atR escape B trace
  obtain ⟨L,lp,control⟩:=fixed_ideal_angle_distance_controlled_by_involution_displacement rp B inv non p q pq fp fq
  let U:Set ℂ:={z|r<‖z‖}
  let π:=roundMaterialDirection rp p
  obtain ⟨cont,fix⟩:=round_material_direction_continuous_at_ideal_point rp p p
  have pl:Tendsto π (𝓝[U] (p:ℂ)) (𝓝 p):=by simpa only [fix] using cont.continuousWithinAt.tendsto (s:=U)
  have nl:Tendsto (fun z:ℂ=>‖z‖) (𝓝[U] (p:ℂ)) (𝓝 r):=by simpa only [p.property] using continuous_norm.continuousAt.continuousWithinAt.tendsto (s:=U) (x:=(p:ℂ))
  refine ⟨1+L*(1+K),by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,nl.eventually (gt_mem_nhds rh),pl.eventually control] with z outer small near
  intro eq
  have lo:r<‖z‖:=outer
  have nz:z≠0:=norm_pos_iff.mp (rp.trans lo)
  have ident:roundIdealRadialPoint (π z) ‖z‖=z:=roundIdealRadialPoint_direction rp p nz
  have bound:=radial (π z) ‖z‖ lo small
  rw [ident,eq] at bound
  have radialDist:dist z (π z:ℂ)=‖z‖-r:=by
    rw [round_material_direction_realizes_distance rp p nz,abs_of_pos (sub_pos.mpr lo)]
  have chord:dist (π z:ℂ) (B (π z):ℂ)≤(1+K)*(‖z‖-r):=by
    calc _ ≤ dist (π z:ℂ) z+dist z (B (π z):ℂ):=dist_triangle _ _ _
         _ ≤ (‖z‖-r)+K*(‖z‖-r):=add_le_add (by rw [dist_comm,radialDist]) bound
         _ = _:=by ring
  calc dist z (p:ℂ) ≤ dist z (π z:ℂ)+dist (π z:ℂ) p:=dist_triangle _ _ _
       _ ≤ (‖z‖-r)+L*((1+K)*(‖z‖-r)):=add_le_add radialDist.le (near.trans (mul_le_mul_of_nonneg_left chord lp))
       _ = _:=by ring
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.original_fixed_material_points_approach_each_reflection_end_nontangentially
