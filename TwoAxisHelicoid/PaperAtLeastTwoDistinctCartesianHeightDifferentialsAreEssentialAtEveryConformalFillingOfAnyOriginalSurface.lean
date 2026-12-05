import TwoAxisHelicoid.PaperAnyTwoMeromorphicPhysicalHeightDirectionsOfAnyUnmarkedMinimalPuncturedTorusAreParallel
import TwoAxisHelicoid.PaperEveryHolomorphicOnePointFillingOfTheActualSurfaceSuppliesAGenuineHolomorphicPuncturedDiskChart
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Topology Matrix
open scoped Topology Manifold ContDiff

/-- In any actual puncture chart of an unmarked original surface, at
least two distinct Cartesian height coefficients have an essential
singularity. The single possible meromorphic direction is derived on
the same surface, without a symmetry plane or contained straight line. -/
theorem at_least_two_different_cartesian_height_differentials_of_any_original_filled_end_are_essential
    {M:Set E3}(raw:IsEmbeddedMinimalPuncturedTorus M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {T:ChartedSpace ℂ M}(hT:IsComplexStructureOf M N T):
    letI:=T
    ∀(E:PuncturedComplexEnd M),E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
      let Y:=(fun p:M=>WithLp.ofLp (p:E3)) ∘ E.coord.symm
      ∃i j:Fin 3,i≠j ∧ ¬MeromorphicAt (fun z=>immersionComplexCoefficient Y z i) 0 ∧
        ¬MeromorphicAt (fun z=>immersionComplexCoefficient Y z j) 0:=by
  let _:=T
  intro E he Y
  let P:=immersionComplexCoefficient Y
  let m(k:Fin 3):E3:=EuclideanSpace.single k 1
  let mer(k:Fin 3):=MeromorphicAt (fun z=>P z k) 0
  have target:∀ᶠ z in 𝓝[≠] (0:ℂ),z∈E.coord.target:=by
    rw [E.target_eq]
    exact inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ E.radius_pos)) self_mem_nhdsWithin
  have convert(k:Fin 3)(hk:mer k):MeromorphicAt (paperChartDirectionalHeight N E.coord (m k)) 0:=by
    apply hk.congr
    filter_upwards [target] with z hz
    rw [paper_chart_directional_height_actual raw hT normal.continuous normal.unit E.coord he z hz]
    change P z k=(fun j=>(m k j:ℂ)) ⬝ᵥ P z
    fin_cases k <;> simp [m,dotProduct,Fin.sum_univ_three]
  have unique(i j:Fin 3)(hi:mer i)(hj:mer j):i=j:=by
    have cross:=any_two_meromorphic_physical_height_directions_of_any_unmarked_minimal_punctured_torus_are_parallel raw normal hT E he (m i) (m j) (convert i hi) (convert j hj)
    by_contra dif
    have b0:=congrArg (fun v:E3=>v 0) cross
    have b1:=congrArg (fun v:E3=>v 1) cross
    have b2:=congrArg (fun v:E3=>v 2) cross
    fin_cases i <;> fin_cases j
    · exact dif rfl
    · simp [m,cross3,crossProduct] at b2
    · simp [m,cross3,crossProduct] at b1
    · simp [m,cross3,crossProduct] at b2
    · exact dif rfl
    · simp [m,cross3,crossProduct] at b0
    · simp [m,cross3,crossProduct] at b1
    · simp [m,cross3,crossProduct] at b0
    · exact dif rfl
  change ∃i j:Fin 3,i≠j ∧ ¬mer i ∧ ¬mer j
  by_cases h0:mer 0
  · exact ⟨1,2,by decide,fun h=>(by decide:(0:Fin 3)≠1) (unique 0 1 h0 h),fun h=>(by decide:(0:Fin 3)≠2) (unique 0 2 h0 h)⟩
  by_cases h1:mer 1
  · exact ⟨0,2,by decide,h0,fun h=>(by decide:(1:Fin 3)≠2) (unique 1 2 h1 h)⟩
  exact ⟨0,1,by decide,h0,h1⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.at_least_two_different_cartesian_height_differentials_of_any_original_filled_end_are_essential

