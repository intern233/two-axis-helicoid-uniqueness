import TwoAxisHelicoid.PaperOriginalBoundedDistortionMaterialDisksEscapingTheCompactCoreRetainTheirIdealAngleAtAnyMovingMagnification
import TwoAxisHelicoid.PaperTangentDiskBoundsPhysicalComponent
import TwoAxisHelicoid.PaperUniformConcentrationTangentDisks
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Metric Function Filter Topology
open scoped Topology ContDiff Manifold RealInnerProductSpace
/-- Uniform curvature in a fixed ball produces a fixed size true tangent disk at each
nearby source point and along the same scale filter. -/
theorem moving_spatial_curvature_windows_give_uniform_original_tangent_disks
    (s:PaperSurface) {l:Filter ℕ} {a:ℕ→ℝ} (ap:∀j,0<a j) (x:ℕ→E3)
    (regular:∃ R>0,∃ B:ℝ,∀ᶠ j in l,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∈ball (x j) R→
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (N:s.carrier→E3) (continuous:Continuous N) (unit:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0):
    ∃B D:ℝ,0≤B ∧ 0<D ∧ 4*B*D≤1/4 ∧ ∀ᶠ j in l,∀p:s.carrier,
      dist (a j • coordinateToEuclidean (s.position p)) (x j)<D/8→Nonempty (UniformTangentGraph (fun q=>a j • s.position q) N p B D):=by
  obtain ⟨R,Rp,B₀,bound⟩:=regular
  let B:=max B₀ 1
  have Bp:0<B:=zero_lt_one.trans_le (le_max_right _ _)
  let D:=min (R/16) (1/(32*B))
  have Dp:0<D:=lt_min (div_pos Rp (by norm_num)) (one_div_pos.mpr (mul_pos (by norm_num) Bp))
  have DR:D≤R/16:=min_le_left _ _
  have DB:D*(32*B)≤1:=(le_div_iff₀ (mul_pos (by norm_num) Bp)).mp (min_le_right _ _)
  refine ⟨B,D,Bp.le,Dp,by nlinarith only [DB],?_⟩
  filter_upwards [bound] with j bj
  intro p center
  let Y:s.carrier→Fin 3→ℝ:=fun q=>a j • s.position q
  have emb:IsClosedEmbedding Y:=(Homeomorph.smulOfNeZero (a j) (ap j).ne').isClosedEmbedding.comp s.closedEmbedding
  have reg:∀ q,RegularImmersionChart Y (chartAt ℂ q):=fun q=>by
    simpa only [sub_zero] using regular_chart_positive_dilation (s.regular_charts q) (ap j) 0
  have minimal:∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0:=fun q=>by
    simpa only [Y,Function.comp_def,sub_zero] using coordinate_minimal_dilation_translation (ap j).ne' 0 (s.minimal q)
  have tangent:∀ q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0:=by
    intro q v
    have deq:fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=a j • fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q):=
      (((s.regular_charts q ((chartAt ℂ q) q) ((chartAt ℂ q).map_source (mem_chart_source ℂ q))).1.differentiableAt (by simp)).hasFDerivAt.const_smul (a j)).fderiv
    rw [deq,smul_apply,map_smul,real_inner_smul_left,orth q v,mul_zero]
  have curvature:∀ q,dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y p))≤R/2 →
      surfaceCurvatureScale Y q≤B:=by
    intro q hq
    have tri:=dist_triangle (a j • coordinateToEuclidean (s.position q)) (a j • coordinateToEuclidean (s.position p)) (x j)
    simp only [Y,map_smul] at hq
    apply (bj q (mem_ball.mpr (by linarith))).trans (le_max_left _ _)
  obtain ⟨G⟩:=minimal_curvature_ball_uniform_tangent_graph emb reg minimal continuous unit tangent p Bp.le Dp (show 4*D≤R/2 by linarith) (by nlinarith only [DB]) curvature
  exact ⟨G⟩

/-- Each component of a sufficiently small fixed regular physical ball
which meets its middle ball has asymptotically constant ideal angle
on the ENTIRE component, uniformly in the choice of material component. -/
theorem original_ball_components_in_remote_moving_curvature_windows_have_vanishing_ideal_oscillation
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) (j:s.carrier≃ₜM)
    (jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    {N:E3→E3} (normal:IsGeometricUnitNormalField M N) {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (d:OpenPartialHomeomorph M ℂ) (hd:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    (core:IsCompact d.sourceᶜ) {r R:ℝ} (rp:0<r)
    (target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R}) (lim:Tendsto (fun p:M=>‖d p‖) (cocompact M) (𝓝 r))
    {a:ℕ→ℝ} {l:Filter ℕ} (pos:∀i,0<a i) (shr:Tendsto a l (𝓝 0))
    (b:ℕ→ℝ)(bp:∀i,0<b i)(x:ℕ→E3)
    (reg:∃R>0,∃B:ℝ,∀ᶠ i in l,∀p:s.carrier,b i • coordinateToEuclidean (s.position p)∈ball (x i) R→
      surfaceCurvatureScale (fun q=>b i • s.position q) p≤B)
    {η:ℝ}(ηp:0<η)
    (remote:∀ᶠ i in l,∀p:M,b i • (p:E3)∈ball (x i) 1→η≤‖a i • (p:E3)‖):
    ∃t:ℝ,0<t ∧ ∀ρ:ℝ,0<ρ→ρ≤t→∀ε:ℝ,0<ε→∀ᶠ i in l,
      let Z:=fun p:s.carrier=>b i • coordinateToEuclidean (s.position p)
      ∀p:s.carrier,dist (Z p) (x i)<ρ→∀q∈connectedComponentIn (Z ⁻¹' ball (x i) (2*ρ)) p,
        j q∈d.source ∧ dist (d (j q)) (d (j p))<ε:=by
  obtain ⟨nc,un,orth⟩:=original_geometric_normal_in_physical_chart s hs normal
  obtain ⟨B,D,_,Dp,_,graphs⟩:=moving_spatial_curvature_windows_give_uniform_original_tangent_disks s bp x reg _ nc un orth
  let t:=min (D/64) ((1/128:ℝ))
  have tp:0<t:=lt_min (by positivity) (by positivity)
  refine ⟨t,tp,?_⟩
  intro ρ hr hρ ε ep
  have sD:ρ≤D/64:=hρ.trans (min_le_left _ _)
  have sx:ρ≤(1/128:ℝ):=hρ.trans (min_le_right _ _)
  have osc:=remote_material_disks_of_bounded_speed_in_arbitrary_independent_units_retain_their_ideal_angle s hs j jp normal hS d hd core rp target lim pos shr ηp ep
  have far:=blowdown_points_away_from_origin_in_collar d core target lim pos shr ηp zero_lt_one
  filter_upwards [graphs,osc,far,remote] with i disks little tail escaping
  intro Z p near q member
  obtain ⟨G⟩:=disks p (near.trans_le (by linarith))
  let W:=G.complexPosition (un p)
  let f:=j ∘ G.complexParameter (un p)
  let H:=16*ρ
  have Hp:0<H:=by dsimp [H];positivity
  have cap:H<D:=by dsimp [H];linarith
  have sub:ball (0:ℂ) H⊆ball 0 D:=ball_subset_ball cap.le
  have zpos(w:ℂ):b i • (f w:E3)=W w:=by
    change b i • (j (G.complexParameter _ w):E3)=coordinateToEuclidean (b i • _)
    rw [jp,map_smul]
  obtain ⟨e,fn,src⟩:=actual_single_tangent_graph_is_partial_diffeomorphism (bp i) G (un p)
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
    apply escaping (f w)
    rw [zpos]
    apply mem_ball.mpr
    have hw':‖w‖<16*ρ:=mem_ball_zero_iff.mp hw
    exact (dist_triangle (W w) (Z p) (x i)).trans_lt (by linarith only [diff,hw',near,sx])
  have diameter:=little (b i) H (bp i) Hp f W cont (fun w hw=>(G.complexPosition_smooth (un p) (sub hw)).contDiffWithinAt) inj
    (fun w hw=>⟨away w hw,zpos w,fun v=>⟨G.complexPosition_speed_lower (un p) (sub hw) v,
      G.complexPosition_speed (un p) (sub hw) v⟩⟩)
  obtain ⟨w,hw,ew⟩:=raw_tangent_disk_traps_connected_component (bp i) G (un p) hr (by linarith) near member
  have wsmall:w∈closedBall (0:ℂ) (H/4):=by simpa only [show H/4=4*ρ by dsimp [H];ring] using hw
  have wh:w∈ball (0:ℂ) H:=closedBall_subset_ball (by linarith : H/4<H) wsmall
  have cen:f 0=j p:=by dsimp [f];rw [G.complexParameter_zero]
  have endp:f w=j q:=congrArg j ew
  have included: f w∈d.source:=(tail (f w) (away w wh)).1
  have res:=diameter w wsmall 0 (mem_closedBall_self (by positivity))
  rw [←endp,←cen]
  exact ⟨included,res⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.moving_spatial_curvature_windows_give_uniform_original_tangent_disks
#print axioms TwoAxisHelicoid.Paper.original_ball_components_in_remote_moving_curvature_windows_have_vanishing_ideal_oscillation
