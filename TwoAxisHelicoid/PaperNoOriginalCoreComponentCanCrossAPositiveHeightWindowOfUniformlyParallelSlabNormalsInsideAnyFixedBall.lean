import TwoAxisHelicoid.PaperTheWholeBoundedComponentOfAnyInteriorMaterialSeedInAParallelNormalSlabStaysAtThatSeedsHeight
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

/-- A fixed material point converges to height zero. Its connected component in any
bounded observation ball cannot cross the midpoint of a positive parallel-normal
slab, even along an arbitrarily long material path. -/
theorem no_bounded_material_component_of_a_fixed_original_point_crosses_the_middle_of_a_positive_parallel_normal_slab
    {ι:Type*}(f:Filter ι){u w:ℝ}(up:0<u)(uw:u<w)
    (s:PaperSurface)(core:s.carrier){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    (a:ι→ℝ)(ap:∀i,0<a i)(sh:Tendsto a f (𝓝 0)){n:E3}(un:‖n‖=1):
    let X:=coordinateToEuclidean ∘ s.position
    (∀K:Set E3,IsCompact K→(∀x∈K,u≤ inner ℝ x n ∧ inner ℝ x n≤w)→∀η>0,∀ᶠ i in f,∀q:s.carrier,
        a i • X q∈K→‖N (X q)-n‖<η ∨ ‖N (X q)+n‖<η)→
    ∀B:ℝ,∀ᶠ i in f,∀q:s.carrier,q∈connectedComponentIn ((fun t=>a i • X t) ⁻¹' ball 0 B) core→
      inner ℝ (a i • X q) n<(u+w)/2:=by
  intro X all B
  let mid:=(u+w)/2
  let δ:=(w-u)/2
  have dp:0<δ:=half_pos (sub_pos.mpr uw)
  have mp:0< mid:=by dsimp [mid];linarith
  have halfp:0< mid/2:=half_pos mp
  have ctrl:=parallel_normals_on_a_finite_slab_trap_the_entire_bounded_original_material_component_of_each_interior_seed f uw.le s normal a ap un all B δ (mid/2) dp halfp
  have at0:Tendsto (fun i=>inner ℝ (a i • X core) n) f (𝓝 0):=by
    simpa only [zero_smul,inner_zero_left] using (sh.smul_const (X core)).inner (𝕜:=ℝ) (tendsto_const_nhds (x:=n))
  filter_upwards [ctrl,at0.eventually_lt_const halfp] with i estimate small q qv
  let Y:=fun t:s.carrier=>a i • X t
  let V:=connectedComponentIn (Y ⁻¹' ball 0 B) core
  let h:=fun t:s.carrier=>inner ℝ (Y t) n
  have ch:Continuous h:=((coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous).const_smul (a i)).inner continuous_const
  have cv:core∈V:=mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨q,qv⟩)
  change h core< mid/2 at small
  change h q< mid
  by_contra! big
  have pre:IsPreconnected V:=isPreconnected_connectedComponentIn
  obtain ⟨p,pv,eq⟩:=pre.intermediate_value cv qv ch.continuousOn (show mid∈Icc (h core) (h q) from ⟨by linarith, big⟩)
  have inB:‖Y p‖<B:=mem_ball_zero_iff.mp (connectedComponentIn_subset (Y ⁻¹' ball 0 B) core pv)
  have back:core∈connectedComponentIn (Y ⁻¹' ball 0 B) p:=(connectedComponentIn_eq pv) ▸ cv
  change inner ℝ (Y p) n=mid at eq
  have close:=((estimate p inB (by change u+δ≤ inner ℝ (Y p) n;rw [eq];dsimp [mid,δ];linarith) (by change inner ℝ (Y p) n≤w-δ;rw [eq];dsimp [mid,δ];linarith)).2 core back).1
  change |h core-inner ℝ (Y p) n|< mid/2 at close
  rw [eq] at close
  linarith only [small,(abs_lt.mp close).1]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.no_bounded_material_component_of_a_fixed_original_point_crosses_the_middle_of_a_positive_parallel_normal_slab
