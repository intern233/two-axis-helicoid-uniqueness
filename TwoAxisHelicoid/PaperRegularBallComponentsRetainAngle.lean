import TwoAxisHelicoid.PaperBoundedSpeedMaterialDiskAngle
import TwoAxisHelicoid.PaperTangentDiskBoundsPhysicalComponent
import TwoAxisHelicoid.PaperUniformConcentrationTangentDisks
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Metric Function Filter Topology
open scoped Topology ContDiff Manifold
/-- Each component of a sufficiently small fixed regular physical ball
which meets its middle ball has asymptotically constant ideal angle
on the ENTIRE component, uniformly in the choice of material component. -/
theorem regular_blowdown_ball_components_retain_ideal_angle
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) (j:s.carrier≃ₜM)
    (jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    {N:E3→E3} (normal:IsGeometricUnitNormalField M N) {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (d:OpenPartialHomeomorph M ℂ) (hd:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    (core:IsCompact d.sourceᶜ) {r R:ℝ} (rp:0<r)
    (target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R}) (lim:Tendsto (fun p:M=>‖d p‖) (cocompact M) (𝓝 r))
    {a:ℕ→ℝ} {l:Filter ℕ} (pos:∀i,0<a i) (shr:Tendsto a l (𝓝 0))
    {x:E3} (nz:x≠0)
    (reg:∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ i in l,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V→
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B):
    ∃t:ℝ,0<t ∧ ∀ρ:ℝ,0<ρ→ρ≤t→∀ε:ℝ,0<ε→∀ᶠ i in l,
      let Z:=fun p:s.carrier=>a i • coordinateToEuclidean (s.position p)
      ∀p:s.carrier,dist (Z p) x<ρ→∀q∈connectedComponentIn (Z ⁻¹' ball x (2*ρ)) p,
        j q∈d.source ∧ dist (d (j q)) (d (j p))<ε:=by
  obtain ⟨nc,un,orth⟩:=original_geometric_normal_in_physical_chart s hs normal
  obtain ⟨B,D,_,Dp,_,graphs⟩:=local_curvature_gives_uniform_tangent_disks s pos reg _ nc un orth
  have xp:0<‖x‖:=norm_pos_iff.mpr nz
  let t:=min (D/64) (‖x‖/128)
  have tp:0<t:=lt_min (by positivity) (by positivity)
  refine ⟨t,tp,?_⟩
  intro ρ hr hρ ε ep
  have sD:ρ≤D/64:=hρ.trans (min_le_left _ _)
  have sx:ρ≤‖x‖/128:=hρ.trans (min_le_right _ _)
  let η:=‖x‖/2
  have ηp:0<η:=half_pos xp
  have osc:=bounded_speed_material_disks_retain_ideal_angle s hs j jp normal hS d hd core rp target lim pos shr ηp ep
  have far:=blowdown_points_away_from_origin_in_collar d core target lim pos shr ηp zero_lt_one
  filter_upwards [graphs,osc,far] with i disks little tail
  intro Z p near q member
  obtain ⟨G⟩:=disks p (near.trans_le (by linarith))
  let W:=G.complexPosition (un p)
  let f:=j ∘ G.complexParameter (un p)
  let H:=16*ρ
  have Hp:0<H:=by dsimp [H];positivity
  have cap:H<D:=by dsimp [H];linarith
  have sub:ball (0:ℂ) H⊆ball 0 D:=ball_subset_ball cap.le
  have zpos(w:ℂ):a i • (f w:E3)=W w:=by
    change a i • (j (G.complexParameter _ w):E3)=coordinateToEuclidean (a i • _)
    rw [jp,map_smul]
  obtain ⟨e,fn,src⟩:=actual_single_tangent_graph_is_partial_diffeomorphism (pos i) G (un p)
  have dom:ball (0:ℂ) H⊆e.source:=src ▸ sub
  have cont:ContinuousOn f (ball 0 H):=by
    change ContinuousOn (j ∘ G.complexParameter _) _
    rw [←fn]
    exact j.continuous.comp_continuousOn (e.contMDiffOn_toFun.continuousOn.mono dom)
  have inj:InjOn f (ball 0 H):=by
    intro v hv w hw h
    apply e.toOpenPartialHomeomorph.injOn (dom hv) (dom hw)
    change e v=e w
    rw [fn]
    exact j.injective h
  have away(w:ℂ)(hw:w∈ball 0 H):η≤‖a i • (f w:E3)‖:=by
    have v:=G.complexPosition_variation (un p) (mem_ball_self Dp) (sub hw)
    rw [G.complexPosition_zero,sub_zero,map_smul] at v
    have diff:dist (W w) (Z p)≤2*‖w‖:=v
    have b:=norm_le_norm_add_norm_sub (W w) x
    rw [←dist_eq_norm,dist_comm (W w) x] at b
    have tr:=dist_triangle_right x (W w) (Z p)
    rw [dist_comm x (Z p),dist_comm (W w) (Z p)] at tr
    rw [zpos]
    have cz:dist (Z p) (W w)≤2*‖w‖:=(dist_comm _ _).le.trans diff
    dsimp [η]
    have hw':‖w‖<16*ρ:=mem_ball_zero_iff.mp hw
    linarith
  have diameter:=little H Hp f W cont (fun w hw=>(G.complexPosition_smooth (un p) (sub hw)).contDiffWithinAt) inj
    (fun w hw=>⟨away w hw,zpos w,fun v=>⟨G.complexPosition_speed_lower (un p) (sub hw) v,
      G.complexPosition_speed (un p) (sub hw) v⟩⟩)
  obtain ⟨w,hw,ew⟩:=raw_tangent_disk_traps_connected_component (pos i) G (un p) hr (by linarith) near member
  have wsmall:w∈closedBall (0:ℂ) (H/4):=by simpa only [show H/4=4*ρ by dsimp [H];ring] using hw
  have wh:w∈ball (0:ℂ) H:=closedBall_subset_ball (by linarith : H/4<H) wsmall
  have cen:f 0=j p:=by dsimp [f];rw [G.complexParameter_zero]
  have endp:f w=j q:=congrArg j ew
  have included: f w∈d.source:=(tail (f w) (away w wh)).1
  have res:=diameter w wsmall 0 (mem_closedBall_self (by positivity))
  rw [←endp,←cen]
  exact ⟨included,res⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.regular_blowdown_ball_components_retain_ideal_angle
