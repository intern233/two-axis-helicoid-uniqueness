import TwoAxisHelicoid.PaperAHorizontalNullPrimitiveWithSublinearOppositeTraceOnEssentialProjectedUnitCirclesHasEmbeddedEscapingBoundaryValues
import TwoAxisHelicoid.PaperAnActualEscapingSimpleHorizontalPrimitiveTraceForcesNorthPoleNormalsOnEveryLateEnclosingLoopOfTheSameOriginalSurface
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Complex Function
open scoped Topology Manifold ContDiff ComplexConjugate

/-- The two genuine horizontal primitives on the original filled material
chart cannot have small opposite chords along exact round projected
enclosing loops while the Gauss normal stays away from the north pole. -/
theorem actual_enclosing_round_projected_material_loops_with_small_opposite_horizontal_primitive_chords_force_north_pole_samples
    {M:Set E3}(raw:IsEmbeddedMinimalPuncturedTorus M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {T:ChartedSpace ℂ M}(hT:IsComplexStructureOf M N T):
    letI:=T
    ∀(E:PuncturedComplexEnd M),E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
    let Y:=(fun p:M=>WithLp.ofLp (p:E3)) ∘ E.coord.symm
    ∃W:Fin 3→ℂ→ℂ,(∀k,∀ᶠ z in 𝓝[≠](0:ℂ),(W k z).re=Y z k ∧ HasDerivAt (W k) (immersionComplexCoefficient Y z k) z) ∧
    let K:=fun z=>W 0 z+I*W 1 z
    ∀ {ι:Type*}{l:Filter ι}[l.NeBot](U:ι→Set ℂ),(∀i,IsOpen (U i))→(∀i,(0:ℂ)∈U i)→
    (∀δ>0,∀ᶠ i in l,closure (U i)⊆ball 0 δ)→
    ∀(a:ι→ℝ),(∀i,0<a i)→Tendsto a l (𝓝 0)→
    ∀(g:ι→sphere (0:ℂ) 1→ℂ),(∀ᶠ i in l,IsEmbedding (g i) ∧ range (g i)=frontier (U i))→
    let D:=fun i t=>a i • ((Y (g i t) 0:ℂ)-I*(Y (g i t) 1:ℂ))
    (∀ᶠ i in l,(∀t,‖D i t‖=1) ∧ ∀t v,‖D i t-D i v‖=‖(t:ℂ)-(v:ℂ)‖) →
    (∀ε>0,∀ᶠ i in l,∀t v,a i*‖K (g i t)-K (g i v)‖≤ε*‖(t:ℂ)-(v:ℂ)‖) →
    ∀c:ℝ,c<1 → ∀ᶠ i in l,∃ t:sphere (0:ℂ) 1,c<N (E.coord.symm (g i t):E3) 2:=by
  let _:=T
  intro E he Y
  obtain ⟨_,_,_,_,W,law⟩:=raw_annular_horizontal_chart_data raw normal hT E he
  refine ⟨W,law,?_⟩
  intro K ι l inst U op owns shr a pos van g loop D circle small c cp
  let H:=fun z=>W 0 z-I*W 1 z
  have mh:∀ᶠ z in 𝓝[≠](0:ℂ),HasDerivAt H (nullHorizontalMinus (immersionComplexCoefficient Y z)) z:=
    ((law 0).and (law 1)).mono (fun z h=>h.1.2.sub (h.2.2.const_mul I))
  have mk:∀ᶠ z in 𝓝[≠](0:ℂ),HasDerivAt K (nullHorizontalPlus (immersionComplexCoefficient Y z)) z:=
    ((law 0).and (law 1)).mono (fun z h=>h.1.2.add (h.2.2.const_mul I))
  obtain ⟨R,rp,all⟩:=Metric.mem_nhdsWithin_iff.mp (((law 0).and (law 1)).and (mh.and mk))
  let Ω:Set ℂ:={z|0<‖z‖ ∧ ‖z‖<R}
  have oΩ:IsOpen Ω:=(isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hd(z:ℂ)(hz:z∈Ω):=all ⟨mem_ball_zero_iff.mpr hz.2,norm_pos_iff.mp hz.1⟩
  have ch:ContinuousOn H Ω:=fun z hz=>(hd z hz).2.1.continuousAt.continuousWithinAt
  have dk:DifferentiableOn ℂ K Ω:=fun z hz=>(hd z hz).2.2.differentiableAt.differentiableWithinAt
  have round:∀ᶠ i in l,(∀t,‖D i t‖=1 ∧ a i • (H (g i t)+conj (K (g i t)))=(2:ℝ) • D i t) ∧
      ∀t v,‖D i t-D i v‖=‖(t:ℂ)-(v:ℂ)‖:=by
    filter_upwards [loop,circle,shr R rp] with i gi ci tiny
    refine ⟨fun t=>⟨ci.1 t,?_⟩,ci.2⟩
    let z:=g i t
    have fr:z∈frontier (U i):=gi.2 ▸ mem_range_self t
    have zm:z∈Ω:=⟨norm_pos_iff.mpr (fun e=>fr.2 ((op i).interior_eq.symm ▸ (e ▸ owns i))),mem_ball_zero_iff.mp (tiny (frontier_subset_closure fr))⟩
    have zz:H z+conj (K z)=(2:ℝ) • ((Y z 0:ℂ)-I*(Y z 1:ℂ)):=by
      apply Complex.ext <;> simp [H,K,Y,Complex.mul_re,Complex.mul_im,(hd z zm).1.1.1,(hd z zm).1.2.1] <;> ring
    change a i • (H z+conj (K z))=(2:ℝ) • (a i • _)
    rw [zz,smul_comm]
  obtain ⟨em,esc⟩:=a_round_physical_horizontal_projection_with_vanishing_opposite_primitive_chord_slopes_has_embedded_escaping_dominant_primitive_traces rp H K ch (dk.analyticOnNhd oΩ) U op owns shr a pos van g loop D round small
  have hits:=an_escaping_embedded_horizontal_primitive_trace_of_a_filled_original_end_forces_north_pole_samples_on_all_families_of_separating_loops raw normal hT E he H mh U op owns shr
    ((loop.and em).mono (fun i h=>⟨g i,h.1.1,h.1.2,h.2⟩)) esc U op owns shr c cp
  filter_upwards [hits,loop] with i h li
  obtain ⟨z,hz,hi⟩:=h
  obtain ⟨t,rfl⟩:=li.2.symm ▸ hz
  exact ⟨t,hi⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actual_enclosing_round_projected_material_loops_with_small_opposite_horizontal_primitive_chords_force_north_pole_samples
