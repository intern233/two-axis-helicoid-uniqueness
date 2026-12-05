import TwoAxisHelicoid.PaperAHorizontalPrimitiveWithEmbeddedEscapingTracesOnShrinkingMaterialJordanLoopsHasAGenuinePoleAndEventuallyNonzeroDerivative
import TwoAxisHelicoid.PaperEveryShrinkingSeparatingBoundaryOfAnOriginalEndWithMeromorphicHorizontalMinusHasNormalsArbitrarilyCloseToTheNorthPole
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Complex Function
open scoped Topology Manifold ContDiff

/-- An escaping simple horizontal primitive on one family of enclosing
material loops forces north-pole accumulation on every family of enclosing
loops of that same surface and specified puncture chart. -/
theorem an_escaping_embedded_horizontal_primitive_trace_of_a_filled_original_end_forces_north_pole_samples_on_all_families_of_separating_loops
    {M:Set E3}(raw:IsEmbeddedMinimalPuncturedTorus M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {T:ChartedSpace ℂ M}(hT:IsComplexStructureOf M N T):
    letI:=T
    ∀(E:PuncturedComplexEnd M),E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
    let Y:=(fun p:M=>WithLp.ofLp (p:E3)) ∘ E.coord.symm
    ∀(H:ℂ→ℂ),(∀ᶠ z in 𝓝[≠](0:ℂ),HasDerivAt H (nullHorizontalMinus (immersionComplexCoefficient Y z)) z) →
    ∀ {ι:Type*}{l:Filter ι}[l.NeBot](U:ι→Set ℂ),(∀i,IsOpen (U i))→(∀i,(0:ℂ)∈U i)→
    (∀δ>0,∀ᶠ i in l,closure (U i)⊆ball 0 δ)→
    (∀ᶠ i in l,∃g:sphere (0:ℂ) 1→ℂ,IsEmbedding g ∧ range g=frontier (U i) ∧ IsEmbedding (H ∘ g)) →
    (∀B:ℝ,∀ᶠ i in l,∀z∈frontier (U i),B<‖H z‖) →
    ∀ {κ:Type*}{t:Filter κ}(V:κ→Set ℂ),(∀j,IsOpen (V j))→(∀j,(0:ℂ)∈V j)→
    (∀δ>0,∀ᶠ j in t,closure (V j)⊆ball 0 δ)→
    ∀ c : ℝ, c < 1 → ∀ᶠ j in t,∃ z ∈ frontier (V j),c < N (E.coord.symm z:E3) 2:=by
  let _:=T
  intro E he Y H dh ι l inst U op owns sh emb esc κ t V ov hv shrink
  obtain ⟨R,pr,all⟩:=Metric.mem_nhdsWithin_iff.mp dh
  let D:Set ℂ:={z|0<‖z‖ ∧ ‖z‖<R}
  have od:IsOpen D:=(isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have diff:DifferentiableOn ℂ H D:=fun z hz=>(all ⟨mem_ball_zero_iff.mpr hz.2,norm_pos_iff.mp hz.1⟩).differentiableAt.differentiableWithinAt
  obtain ⟨_,_,mer,nz⟩:=escaping_embedded_jordan_traces_of_a_single_valued_holomorphic_puncture_force_a_genuine_pole_and_eventually_nonzero_meromorphic_derivative pr H
    (diff.analyticOnNhd od) U op owns sh emb esc
  have law:deriv H=ᶠ[𝓝[≠](0:ℂ)] (fun z=>nullHorizontalMinus (immersionComplexCoefficient Y z)):=dh.mono (fun _ d=>d.deriv)
  exact a_nonvanishing_meromorphic_horizontal_minus_of_an_actual_unmarked_end_forces_north_pole_samples_on_every_late_separating_material_boundary
    raw normal hT E he (mer.congr law) ((nz.and law).mono (fun _ h eq=>h.1 (h.2.trans eq))) V ov hv shrink

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_escaping_embedded_horizontal_primitive_trace_of_a_filled_original_end_forces_north_pole_samples_on_all_families_of_separating_loops
