import TwoAxisHelicoid.PaperEveryShortMaterialArcWhoseTrueNormalsStayNearTheSouthPoleHasSmallOppositeHorizontalPrimitiveChordsOnTheSameArc
import TwoAxisHelicoid.PaperPhysicalEnclosingProjectedCirclesWithSmallOppositePrimitiveChordsForceNorthPoleSamplesOnTheOriginalEmbeddedMinimalSurface
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Complex Function
open scoped Topology Manifold ContDiff unitInterval NNReal

/-- An actual end of the raw embedded surface cannot admit separating loops
with these three simultaneous properties: an exact round horizontal trace,
uniformly short physical arcs in that same loop, and normals approaching
the south pole everywhere on the loop. -/
theorem no_filled_original_surface_has_uniformly_south_polar_normals_on_enclosing_round_projected_material_circles_with_bounded_physical_arcs
    {M:Set E3}(raw:IsEmbeddedMinimalPuncturedTorus M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {T:ChartedSpace ℂ M}(hT:IsComplexStructureOf M N T):
    letI:=T
    ∀(E:PuncturedComplexEnd M),E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
    let X:=fun z=>(E.coord.symm z:E3)
    let Y:=(fun p:M=>WithLp.ofLp (p:E3)) ∘ E.coord.symm
    ∀ {ι:Type*}{l:Filter ι}[l.NeBot](U:ι→Set ℂ),(∀i,IsOpen (U i))→(∀i,(0:ℂ)∈U i)→
    (∀δ>0,∀ᶠ i in l,closure (U i)⊆ball 0 δ)→
    ∀(a:ι→ℝ),(∀i,0<a i)→Tendsto a l (𝓝 0)→
    ∀(g:ι→sphere (0:ℂ) 1→ℂ),(∀ᶠ i in l,IsEmbedding (g i) ∧ range (g i)=frontier (U i))→
    let D:=fun i t=>a i • ((Y (g i t) 0:ℂ)-Complex.I*(Y (g i t) 1:ℂ))
    (∀ᶠ i in l,(∀t,‖D i t‖=1) ∧ ∀t v,‖D i t-D i v‖=‖(t:ℂ)-(v:ℂ)‖) →
    (∀ᶠ i in l,∀t v:sphere (0:ℂ) 1,∃β:C(unitInterval,sphere (0:ℂ) 1),β 0=t ∧ β 1=v ∧
      LipschitzWith (8*nndist t v) (fun u=>a i • X (g i (β u)))) →
    ¬(∀ε>0,∀ᶠ i in l,∀t:sphere (0:ℂ) 1,1+N (X (g i t)) 2≤ε):=by
  let _:=T
  intro E he X Y ι l inst U op owns shr a pos van g loop D round arcs south
  obtain ⟨W,law,force⟩:=actual_enclosing_round_projected_material_loops_with_small_opposite_horizontal_primitive_chords_force_north_pole_samples raw normal hT E he
  let K:=fun z=>W 0 z+Complex.I*W 1 z
  have mk:∀ᶠ z in 𝓝[≠](0:ℂ),HasDerivAt K (nullHorizontalPlus (immersionComplexCoefficient Y z)) z:=
    ((law 0).and (law 1)).mono (fun z h=>h.1.2.add (h.2.2.const_mul Complex.I))
  have target:∀ᶠ z in 𝓝[≠](0:ℂ),z∈E.coord.target:=by
    rw [E.target_eq]
    exact inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ E.radius_pos)) self_mem_nhdsWithin
  obtain ⟨R,pr,deep⟩:=Metric.mem_nhdsWithin_iff.mp (target.and mk)
  have small:∀ε>0,∀ᶠ i in l,∀t v,a i*‖K (g i t)-K (g i v)‖≤ε*‖(t:ℂ)-(v:ℂ)‖:=by
    intro ε ep
    let η:=min (ε/32) (1/2)
    have hp:0<η:=lt_min (by positivity) (by norm_num)
    filter_upwards [loop,shr R pr,arcs,south η hp] with i gi tiny paths pole t v
    obtain ⟨β,bt,bv,lip⟩:=paths t v
    let γ:C(unitInterval,ℂ):=⟨g i ∘ β,gi.1.continuous.comp β.continuous⟩
    have along(u:unitInterval):γ u∈E.coord.target ∧ HasDerivAt K (nullHorizontalPlus (immersionComplexCoefficient Y (γ u))) (γ u)
        ∧ N (X (γ u)) 2<1 ∧ 1+N (X (γ u)) 2≤η:=by
      have fr:γ u∈frontier (U i):=gi.2 ▸ mem_range_self (β u)
      have nz:γ u≠0:=fun eq=>fr.2 ((op i).interior_eq.symm ▸ (eq ▸ owns i))
      obtain ⟨inT,der⟩:=deep ⟨tiny (frontier_subset_closure fr),nz⟩
      have bound:1+N (X (γ u)) 2≤η:=pole (β u)
      exact ⟨inT,der,by linarith [min_le_right (ε/32) (1/2:ℝ)],bound⟩
    have vbound:=the_actual_opposite_horizontal_primitive_changes_little_on_a_physically_short_material_arc_with_south_polar_normals raw normal hT E.coord he K γ (a i) η (8*nndist t v) (pos i) hp lip along
    have gt:γ 0=g i t:=congrArg (g i) bt
    have gv:γ 1=g i v:=congrArg (g i) bv
    rw [gv,gt,norm_sub_rev] at vbound
    have cc:((nndist t v):ℝ)=‖(t:ℂ)-(v:ℂ)‖:=by
      change dist (t:ℂ) (v:ℂ)=_
      exact dist_eq_norm _ _
    push_cast at vbound
    change a i*‖K (g i t)-K (g i v)‖≤4*η*(8*dist t v) at vbound
    change dist t v=‖(t:ℂ)-(v:ℂ)‖ at cc
    rw [cc] at vbound
    have hη:32*η≤ε:=by linarith [min_le_left (ε/32) (1/2:ℝ)]
    linarith [mul_le_mul_of_nonneg_right hη (norm_nonneg ((t:ℂ)-(v:ℂ)))]
  have north:=force U op owns shr a pos van g loop round small 0 (by norm_num)
  obtain ⟨i,⟨t,nt⟩,st⟩:=(north.and (south (1/2:ℝ) (by norm_num))).exists
  have neare:=st t
  change 0<N (X (g i t)) 2 at nt
  linarith
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.no_filled_original_surface_has_uniformly_south_polar_normals_on_enclosing_round_projected_material_circles_with_bounded_physical_arcs
